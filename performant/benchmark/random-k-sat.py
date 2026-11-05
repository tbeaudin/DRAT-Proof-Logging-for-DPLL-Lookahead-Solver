#!/usr/bin/env python3
"""
Random k-SAT benchmark for the C solvers in performant/, modelled on benchmark/random-k-sat.py.
Generation and the sweep are the same, so the same --seed and sizes give the same formulas as the
Python benchmark. On top of that it records the size of each search tree, next to the lemmas logged.

Every logger is solved on the SAME generated formulas, so their proofs can be
compared instance by instance. For each number of variables n, the sweep starts
at a clause/variable ratio far from the satisfiability threshold (easy) and
steps toward it. A logger drops out of an (n, side) sweep once too many of its
runs at a ratio time out; the sweep continues while any logger is still active.

    UNSAT side (default)   ratio starts at start_factor x threshold, moves down
    SAT side               ratio starts at sat_start x threshold, moves up

Logger interface. A logger is a folder under performant/ that contains an executable named
`solve` (build them with `make` in performant/). A Python prototype can be compared too, by
path: a folder with dpll.py is run with python3, and has no tree statistics.

    <entry> FORMULA.cnf PROOF.drat
    stdout: "s SATISFIABLE" + "v ... 0" lines, or "s UNSATISFIABLE"
            optional "c solve-time <seconds>" (otherwise wall time is used)
            optional "c skipped-resolution-rate <fraction>"
            optional "c tree-nodes <n>", "c tree-inner-nodes <n>", "c tree-leaves <n>",
            "c logged-lemmas <n>", "c proof-literals <n>", "c failed-literals <n>",
            "c probes <n>", "c propagations <n>"

Choosing loggers (--solver, repeatable; default: every logger found):
    --solver dpll-logger-failed-paths-up                      by folder name
    --solver performant/no-lookahead/up/my-logger             by path
    --solver py=prototypes/no-lookahead/up/my-logger          with a custom label

C writes proofs fast enough to fill a disk within the default timeout, so a proof over
--max-proof-mb stops that run (status PROOF_LIMIT, treated like a timeout), and the sweep stops
once the proofs kept pass --max-disk-gb.

Output, by default in <common parent of the loggers>/benchmarks/<run>/
(e.g. performant/no-lookahead/benchmarks/ for no-lookahead loggers):

    cnf/<id>.cnf                    every generated formula (shared)
    proofs/<label>/<id>.drat        each logger's proof for each UNSAT formula
    results.csv                     one row per (formula, logger)
    run.json                        settings and the logger list (in order)

Analyse with:  python performant/benchmark/visualize-benchmarks.py <run folder>

The same --seed and sizes always generate the same formulas, so separate runs
with different loggers are still comparable formula by formula.
"""

import argparse
import csv
import json
import os
import random
import re
import signal
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
PERFORMANT = HERE.parent
REPO = PERFORMANT.parent

# Satisfiability thresholds (clauses per variable) for random k-SAT, n -> infinity.
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}

RESULT_FIELDS = [
    "id", "k", "n", "m", "ratio", "distance", "side", "step", "seed",
    "solver", "status", "time_s", "wall_s",
    "logged_lemmas", "proof_lemmas", "proof_literals", "skipped_resolution_rate",
    "tree_nodes", "tree_inner_nodes", "tree_leaves", "lemmas_per_branch", "lemmas_per_node",
    "failed_literals", "probes", "propagations", "note",
]


# --------------------------------------------------------------------------
# Loggers
# --------------------------------------------------------------------------

def entry_point(folder):
    """The command that runs a logger folder, or None if it has no entry point."""
    folder = Path(folder)
    if (folder / "solve").is_file() and os.access(folder / "solve", os.X_OK):
        return [str(folder / "solve")]
    if (folder / "dpll.py").is_file():
        return [sys.executable, str(folder / "dpll.py")]
    return None


def discover_loggers():
    """Every folder under performant/ (up to three levels down) with an entry point."""
    found = []
    for d in (sorted(PERFORMANT.glob("*/*/*")) + sorted(PERFORMANT.glob("*/*"))
              + sorted(PERFORMANT.glob("*"))):
        if (d.is_dir() and "benchmarks" not in d.relative_to(PERFORMANT).parts
                and entry_point(d)):
            found.append(d.resolve())
    return list(dict.fromkeys(found))


def short_label(folder):
    return re.sub(r"^dpll-logger-", "", folder.name)


def resolve_loggers(specs):
    """Turn --solver arguments into an ordered list of (label, folder, command)."""
    available = discover_loggers()
    chosen = []  # (label or None, folder)
    for spec in specs or [str(p) for p in available]:
        label, _, target = spec.rpartition("=") if "=" in spec else (None, "", spec)
        path = Path(target)
        candidates = [path, Path.cwd() / path, REPO / path]
        folder = next((c.resolve() for c in candidates if c.exists()), None)
        if folder is None:  # a bare folder name like dpll-logger-failed-paths
            matches = [a for a in available if a.name == target or short_label(a) == target]
            if len(matches) > 1:
                sys.exit(f"--solver {target} is ambiguous: "
                         + ", ".join(str(m.relative_to(REPO)) for m in matches))
            folder = matches[0] if matches else None
        if folder is None:
            names = ", ".join(a.name for a in available) or "none found"
            sys.exit(f"--solver {target}: no such logger (available: {names})")
        if folder.is_file():
            folder = folder.parent
        if not entry_point(folder):
            sys.exit(f"{folder} has neither dpll.py nor an executable 'solve'")
        chosen.append((label, folder))

    if not chosen:
        sys.exit(f"no loggers found under {PERFORMANT}: run 'make' there first")

    # Labels: short folder names, prefixed by their family if two would clash.
    shorts = [short_label(f) for _, f in chosen]
    loggers = []
    for (label, folder), short in zip(chosen, shorts):
        if not label:
            label = short if shorts.count(short) == 1 else f"{folder.parent.name}/{short}"
        loggers.append((label, folder, entry_point(folder)))
    labels = [l for l, _, _ in loggers]
    if len(set(labels)) != len(labels):
        sys.exit(f"duplicate solver labels: {labels}")
    return loggers


# --------------------------------------------------------------------------
# Generation
# --------------------------------------------------------------------------

def random_k_sat(n, m, k, rng):
    """m clauses, each with k distinct variables from 1..n and random signs."""
    if k > n:
        raise ValueError(f"k={k} needs at least k variables, got n={n}")
    return [[v if rng.random() < 0.5 else -v for v in rng.sample(range(1, n + 1), k)]
            for _ in range(m)]


def write_dimacs(path, clauses, n, comment=""):
    with open(path, "w") as f:
        if comment:
            f.write(f"c {comment}\n")
        f.write(f"p cnf {n} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(map(str, c)) + " 0\n")


def ratio_schedule(threshold, side, steps, start_factor, sat_start, stop_factor):
    """Ratios ordered from easy to hard, as (ratio, side) pairs, evenly spaced in
    log(ratio / threshold) so they bunch up near the threshold."""
    def geom(a, b):
        if steps == 1:
            return [a]
        return [a * (b / a) ** (i / (steps - 1)) for i in range(steps)]

    out = []
    if side in ("unsat", "both"):
        out += [(threshold * f, "unsat") for f in geom(start_factor, stop_factor)]
    if side in ("sat", "both"):
        out += [(threshold * f, "sat") for f in geom(sat_start, 1 / stop_factor)]
    return out


# --------------------------------------------------------------------------
# Running a logger on one formula
# --------------------------------------------------------------------------

_TIME_RE = re.compile(r"^c solve-time\s+([0-9.eE+-]+)", re.M)
_SKIPPED_RE = re.compile(r"^c skipped-resolution-rate\s+([0-9.eE+-]+)", re.M)
_COUNT_RE = re.compile(r"^c ([a-z-]+)\s+([0-9]+)$", re.M)

# What a run can report about itself: stdout name -> results column
_COUNTS = {"tree-nodes": "tree_nodes", "tree-inner-nodes": "tree_inner_nodes",
           "tree-leaves": "tree_leaves", "failed-literals": "failed_literals",
           "probes": "probes", "propagations": "propagations"}


def proof_size(path):
    """(lemmas, literals) in a DRAT proof, ignoring deletion lines."""
    lemmas = literals = 0
    with open(path) as f:
        for line in f:
            if line.startswith("d") or not line.strip():
                continue
            lemmas += 1
            literals += len(line.split()) - 1
    return lemmas, literals


def check_model(clauses, stdout):
    """True if the 'v' lines satisfy every clause."""
    true = set()
    for line in stdout.splitlines():
        if line.startswith("v "):
            true.update(int(t) for t in line.split()[1:] if t != "0")
    return all(any(l in true for l in c) for c in clauses)


def run_logger(command, cnf_path, proof_path, timeout, clauses, max_proof_mb):
    """Solve one formula with one logger. Returns a dict of result columns."""
    # `ulimit -f` makes the kernel stop the run (SIGXFSZ) if the proof gets too big. It counts in
    # blocks of 512 bytes here; a shell that counts in 1024 would only make the limit looser.
    limited = ["/bin/sh", "-c", 'ulimit -f "$0"; exec "$@"', str(int(max_proof_mb * 2048))]
    start = time.perf_counter()
    try:
        proc = subprocess.run(limited + command + [str(cnf_path), str(proof_path)],
                              capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        proof_path.unlink(missing_ok=True)
        return {"status": "TIMEOUT", "time_s": timeout, "wall_s": timeout}
    wall = time.perf_counter() - start
    # A write that crosses the limit fails with EFBIG; a later one would raise the signal.
    if (proc.returncode in (-signal.SIGXFSZ, 128 + signal.SIGXFSZ)
            or "File too large" in proc.stderr):
        proof_path.unlink(missing_ok=True)
        return {"status": "PROOF_LIMIT", "time_s": wall, "wall_s": round(wall, 6),
                "note": f"proof over {max_proof_mb} MB"}

    out = proc.stdout
    verdict = next((l for l in out.splitlines() if l.startswith("s ")), "")
    mt = _TIME_RE.search(out)
    secs = float(mt.group(1)) if mt else wall
    row = {"time_s": round(secs, 6), "wall_s": round(wall, 6)}
    ms = _SKIPPED_RE.search(out)
    if ms:
        row["skipped_resolution_rate"] = float(ms.group(1))

    reported = dict(_COUNT_RE.findall(out))
    for name, column in _COUNTS.items():
        if name in reported:
            row[column] = int(reported[name])

    if "logged-lemmas" in reported:   # no need to read back a proof of many gigabytes
        logged = (int(reported["logged-lemmas"]), int(reported["proof-literals"]))
        if not proof_path.exists():
            logged = (None, None)
    else:
        logged = proof_size(proof_path) if proof_path.exists() else (None, None)
    row["logged_lemmas"] = logged[0]

    # Is a lemma logged at every branch? 1 is one per branching node, 2 is one per child.
    if logged[0] is not None and row.get("tree_inner_nodes"):
        row["lemmas_per_branch"] = round(logged[0] / row["tree_inner_nodes"], 4)
    if logged[0] is not None and row.get("tree_nodes"):
        row["lemmas_per_node"] = round(logged[0] / row["tree_nodes"], 4)

    if verdict == "s UNSATISFIABLE":
        row.update(status="UNSAT", proof_lemmas=logged[0], proof_literals=logged[1])
        if logged[0] is None:
            row["note"] = "no proof file"
    elif verdict == "s SATISFIABLE":
        row["status"] = "SAT"
        proof_path.unlink(missing_ok=True)  # failed branches only, not a refutation
        if not check_model(clauses, out):
            row.update(status="ERROR", note="model does not satisfy the formula")
    else:
        proof_path.unlink(missing_ok=True)
        err = (proc.stderr.strip().splitlines() or ["no output"])[-1][:120]
        row.update(status="ERROR", note=f"exit {proc.returncode}: {err}")
    return row


# --------------------------------------------------------------------------
# Sweep
# --------------------------------------------------------------------------

def default_out(loggers):
    parents = [str(folder.parent) for _, folder, _ in loggers]
    return Path(os.path.commonpath(parents)) / "benchmarks"


def sweep(args):
    threshold = args.threshold or THRESHOLDS.get(args.k)
    if threshold is None:
        sys.exit(f"no known threshold for k={args.k}; pass --threshold")
    loggers = resolve_loggers(args.solver)
    labels = [l for l, _, _ in loggers]

    run = args.name or datetime.now().strftime(f"k{args.k}_%Y%m%d_%H%M%S")
    out = (Path(args.out) if args.out else default_out(loggers)) / run
    if out.exists():
        sys.exit(f"{out} already exists; pick another --name")
    disk_used = 0
    cnf_dir = out / "cnf"
    cnf_dir.mkdir(parents=True)
    for label in labels:
        (out / "proofs" / label).mkdir(parents=True)

    (out / "run.json").write_text(json.dumps({
        "run": run, "k": args.k, "threshold": threshold, "n": args.n,
        "per_ratio": args.per_ratio, "steps": args.steps, "side": args.side,
        "start_factor": args.start_factor, "sat_start": args.sat_start,
        "stop_factor": args.stop_factor, "timeout": args.timeout,
        "max_timeout_frac": args.max_timeout_frac, "seed": args.seed, "jobs": args.jobs,
        "max_proof_mb": args.max_proof_mb, "max_disk_gb": args.max_disk_gb,
        "solvers": [{"label": l, "path": os.path.relpath(f, REPO), "command": c[-1]}
                    for l, f, c in loggers],
        "started": datetime.now().isoformat(timespec="seconds"),
    }, indent=2) + "\n")

    schedule = ratio_schedule(threshold, args.side, args.steps,
                              args.start_factor, args.sat_start, args.stop_factor)
    rng = random.Random(args.seed)
    width = max(len(l) for l in labels)

    print(f"run: {out}")
    print(f"k={args.k}, threshold ~ {threshold}, n = {args.n}, "
          f"{args.per_ratio} formulas per ratio, timeout {args.timeout}s")
    print("loggers: " + ", ".join(f"{l} ({os.path.relpath(f, REPO)})" for l, f, _ in loggers))

    disagreements = 0
    stop_sweep = False
    with open(out / "results.csv", "w", newline="") as f, \
            ThreadPoolExecutor(max_workers=args.jobs) as pool:
        writer = csv.DictWriter(f, fieldnames=RESULT_FIELDS)
        writer.writeheader()

        for n in args.n:
            if stop_sweep:
                break
            for side in ("unsat", "sat"):
                ratios = [r for r, s in schedule if s == side]
                if not ratios or stop_sweep:
                    continue
                active = list(loggers)
                print(f"\n== n={n}, {side} side ==")
                print(f"  {'ratio':>6} {'m':>5}  {'logger':<{width}}  {'SAT':>4} {'UNSAT':>5}"
                      f" {'T/O':>4} {'ERR':>4}  {'median s':>9}  {'median nodes':>12}"
                      f"  {'median lemmas':>13}  {'lemmas/branch':>13}")

                for step, ratio in enumerate(ratios):
                    if not active:
                        break
                    m = max(1, round(ratio * n))
                    instances = []
                    for i in range(args.per_ratio):
                        seed = rng.randrange(2**31)
                        iid = f"k{args.k}_n{n}_{side}{step:02d}_m{m}_{i:03d}"
                        clauses = random_k_sat(n, m, args.k, random.Random(seed))
                        write_dimacs(cnf_dir / f"{iid}.cnf", clauses, n,
                                     f"random {args.k}-SAT n={n} m={m} ratio={m / n:.3f} seed={seed}")
                        instances.append((iid, seed, clauses))

                    base = {"k": args.k, "n": n, "m": m, "ratio": f"{m / n:.4f}",
                            "distance": f"{m / n / threshold:.4f}", "side": side, "step": step}
                    answers = {iid: {} for iid, _, _ in instances}
                    still_active = []
                    for label, folder, command in active:
                        jobs = [(iid, seed, clauses, pool.submit(
                                    run_logger, command, cnf_dir / f"{iid}.cnf",
                                    out / "proofs" / label / f"{iid}.drat", args.timeout, clauses,
                                    args.max_proof_mb))
                                for iid, seed, clauses in instances]
                        counts = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "PROOF_LIMIT": 0, "ERROR": 0}
                        times, lemmas, nodes, per_branch = [], [], [], []
                        for iid, seed, clauses, fut in jobs:
                            row = fut.result()
                            counts[row["status"]] += 1
                            if row["status"] in ("SAT", "UNSAT"):
                                times.append(row["time_s"])
                                answers[iid][label] = row["status"]
                                if row.get("tree_nodes") is not None:
                                    nodes.append(row["tree_nodes"])
                            if row["status"] == "UNSAT" and row.get("lemmas_per_branch") is not None:
                                per_branch.append(row["lemmas_per_branch"])
                            if row["status"] == "UNSAT" and row.get("proof_lemmas") is not None:
                                lemmas.append(row["proof_lemmas"])
                            writer.writerow({**base, "id": iid, "seed": seed, "solver": label, **row})
                            kept = out / "proofs" / label / f"{iid}.drat"
                            if kept.exists():
                                disk_used += kept.stat().st_size
                        f.flush()

                        mt = f"{statistics.median(times):.3f}" if times else "-"
                        ml = f"{statistics.median(lemmas):g}" if lemmas else "-"
                        mn = f"{statistics.median(nodes):g}" if nodes else "-"
                        mb = f"{statistics.median(per_branch):.3f}" if per_branch else "-"
                        print(f"  {m / n:6.2f} {m:5d}  {label:<{width}}  {counts['SAT']:4d} "
                              f"{counts['UNSAT']:5d} {counts['TIMEOUT'] + counts['PROOF_LIMIT']:4d} "
                              f"{counts['ERROR']:4d}  {mt:>9}  {mn:>12}  {ml:>13}  {mb:>13}")

                        if disk_used > args.max_disk_gb * 2**30:
                            print(f"WARNING: proofs passed --max-disk-gb ({args.max_disk_gb}); "
                                  f"stopping the sweep here. The results so far are complete.")
                            stop_sweep = True
                            break

                        hard = counts["TIMEOUT"] + counts["PROOF_LIMIT"] + counts["ERROR"]
                        if hard / args.per_ratio > args.max_timeout_frac:
                            print(f"  {'':>12}  {label}: too hard ({hard}/{args.per_ratio} "
                                  f"timed out or failed); dropping it for n={n}, {side} side")
                        else:
                            still_active.append((label, folder, command))
                    active = still_active
                    if stop_sweep:
                        active = []

                    # Every logger that finished must agree on SAT vs UNSAT.
                    for iid, by_label in answers.items():
                        if len(set(by_label.values())) > 1:
                            disagreements += 1
                            print(f"  !! loggers disagree on {iid}: {by_label}")

    print(f"\nresults: {out / 'results.csv'}")
    if disagreements:
        print(f"WARNING: {disagreements} formulas got different SAT/UNSAT answers")
        sys.exit(2)


def main():
    p = argparse.ArgumentParser(
        description="Benchmark the C DPLL loggers on random k-SAT, sweeping toward the threshold.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("--solver", action="append", metavar="[LABEL=]LOGGER",
                   help="logger folder, path or name (repeatable; default: all found)")
    p.add_argument("--list", action="store_true", help="list the loggers found and exit")
    p.add_argument("-k", type=int, default=3, help="literals per clause")
    p.add_argument("-n", type=int, nargs="+", default=[40, 60, 80],
                   help="numbers of variables to sweep")
    p.add_argument("--per-ratio", type=int, default=10, help="formulas generated at each ratio")
    p.add_argument("--steps", type=int, default=10,
                   help="ratios per side, from far to near the threshold")
    p.add_argument("--side", choices=["unsat", "sat", "both"], default="unsat",
                   help="approach the threshold from above (unsat), below (sat), or both")
    p.add_argument("--start-factor", type=float, default=3.0,
                   help="UNSAT side starts at this multiple of the threshold")
    p.add_argument("--sat-start", type=float, default=0.4,
                   help="SAT side starts at this multiple of the threshold")
    p.add_argument("--stop-factor", type=float, default=1.0,
                   help="closest approach: threshold*f (UNSAT) or threshold/f (SAT)")
    p.add_argument("--threshold", type=float, default=None,
                   help="override the clause/variable threshold for k")
    p.add_argument("--timeout", type=float, default=10.0, help="seconds allowed per formula")
    p.add_argument("--max-timeout-frac", type=float, default=0.5,
                   help="drop a logger once more than this fraction of its runs time out")
    p.add_argument("--max-proof-mb", type=float, default=1024,
                   help="stop a run if its proof passes this size (status PROOF_LIMIT)")
    p.add_argument("--max-disk-gb", type=float, default=40,
                   help="stop the sweep once the proofs kept pass this total")
    p.add_argument("--jobs", type=int, default=1,
                   help="formulas solved in parallel (>1 is faster but adds timing noise)")
    p.add_argument("--seed", type=int, default=0, help="master random seed")
    p.add_argument("--out", default=None,
                   help="output root (default: <common parent of the loggers>/benchmarks)")
    p.add_argument("--name", default=None, help="run folder name (default: timestamp)")
    args = p.parse_args()

    if args.list:
        for f in discover_loggers():
            print(f"{short_label(f):<24} {os.path.relpath(f, REPO)}")
        return
    sweep(args)


if __name__ == "__main__":
    main()
