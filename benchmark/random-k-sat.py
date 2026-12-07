#!/usr/bin/env python3
"""
Random k-SAT benchmark for any set of DPLL loggers.

Every logger is solved on the SAME generated formulas, so their proofs can be
compared instance by instance. For each clause width k and number of variables
n, the sweep starts at a clause/variable ratio far from the satisfiability
threshold (easy) and steps toward it. A logger drops out of a (k, n, side) sweep
once too many of its runs at a ratio time out; the sweep continues while any
logger is still active.

    UNSAT side (default)   ratio starts at start_factor x threshold, moves down
    SAT side               ratio starts at sat_start x threshold, moves up

Which loggers (default: the C solvers in performant/ of the up-fld and up-fld-hbr families,
failed literal detection without and with hyper binary resolution: in each, failed paths, with a
DRAT proof, and resolution refutation, with an LRAT proof; up and no-up are too slow for the
default sizes):
    --impl c | python | both    C solvers (performant/), Python prototypes, or both
    --families F [F ...]        families to run: up-fld and up-fld-hbr (default), up, no-up, or all
    --solver NAME | PATH | LABEL=PATH   pick loggers explicitly (repeatable)

Logger interface (any language). A logger is a folder containing either an
executable named `solve` or dpll.py (run with python3):

    <entry> FORMULA.cnf PROOF
    PROOF:  a DRAT or an LRAT proof; which one is read from the file (see proof_format)
    stdout: "s SATISFIABLE" + "v ... 0" lines, or "s UNSATISFIABLE"
            optional "c solve-time <seconds>" (otherwise wall time is used)
            optional "c skipped-resolution-rate <fraction>"
            optional, printed by the C solvers with DPLL_STATS=1 (set here):
            "c tree-nodes <n>", "c failed-literals <n>", "c hbr-clauses <n>",
            "c logged-lemmas <n>", "c proof-literals <n>"

Output, by default in <folder holding the logger families>/benchmarks/<run>/:
performant/no-lookahead/benchmarks/ for the C solvers, whichever families run.

    cnf/<id>.cnf                    every generated formula (shared)
    results.csv                     one row per (formula, logger), with the proof's size and,
                                    with --verify, its check (checker, verdict, check_s,
                                    core_lemmas)
    run.json                        settings and the logger list (in order)
    proofs/<label>/<id>.drat        with --keep-proofs: each logger's proof for each UNSAT
                     or <id>.lrat   formula (.lrat for an LRAT proof, see proof_format)
    trimmed-proofs/<label>/<id>.*   with --keep-trimmed: each verified proof as its checker
                                    trimmed it

Disk: a proof exists only while it's measured and checked (--verify checks it right after its
solve, in the same worker), so a run needs room for --jobs proofs at a time, not all of them.
Before each batch the sweep checks there's that much free space (--jobs x --max-proof-mb, twice
that with --keep-trimmed, + 1 GB), and stops early (exit 3), keeping its results, if not. The
proofs can be regenerated from cnf/: the solvers are deterministic.

Analyse with:  python benchmark/visualize-benchmarks.py <run folder>

The same --seed, k and sizes always generate the same formulas, so separate
runs with different loggers are still comparable formula by formula.
"""

import argparse
import csv
import json
import os
import random
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from checkers import drat_trim_check, find_drat_trim, find_lrat_trim, lrat_trim_check  # noqa: E402
REPO = HERE.parent
PROTOTYPES = REPO / "prototypes"
PERFORMANT = REPO / "performant"

# Satisfiability thresholds (clauses per variable) for random k-SAT, n -> infinity.
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}

# Default sizes, for every k. A logger that gets too slow at some n (more than
# --max-timeout-frac of its runs time out) drops out of that sweep, so the larger
# sizes only cost time for the loggers that can still finish them.
DEFAULT_N = [50, 100, 150, 200, 250]

# Families run by default (--families); a logger named with --solver always runs.
FAMILIES = ["no-up", "up", "up-fld", "up-fld-hbr"]
DEFAULT_FAMILIES = ["up-fld", "up-fld-hbr"]   # each: failed paths (DRAT) and resolution refutation (LRAT)

RESULT_FIELDS = [
    "id", "k", "n", "m", "ratio", "distance", "side", "step", "seed",
    "solver", "status", "time_s", "wall_s", "tree_nodes", "failed_literals",
    "hbr_clauses", "logged_lemmas", "proof_literals", "skipped_resolution_rate", "proof_format",
    "checker", "verdict", "check_s", "core_lemmas", "note",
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


def discover_loggers(impl, families=None):
    """Logger folders for `impl` ("c", "python" or "both"), up to three levels down."""
    roots = {"c": [PERFORMANT], "python": [PROTOTYPES], "both": [PERFORMANT, PROTOTYPES]}[impl]
    found = []
    for root in roots:
        for d in sorted(root.glob("*/*/*")) + sorted(root.glob("*/*")) + sorted(root.glob("*")):
            parts = d.relative_to(root).parts
            if (d.is_dir() and "benchmarks" not in parts and "tests" not in parts
                    and entry_point(d)
                    and (families is None or d.parent.name in families)):
                found.append(d.resolve())
    return list(dict.fromkeys(found))


def short_label(folder):
    return re.sub(r"^dpll-logger-", "", folder.name)


def resolve_loggers(specs, impl, families):
    """Turn --solver arguments into an ordered list of (label, folder, command)."""
    available = discover_loggers(impl)  # a named logger is always allowed
    defaults = discover_loggers(impl, None if "all" in families else families)
    chosen = []  # (label or None, folder)
    for spec in specs or [str(p) for p in defaults]:
        label, _, target = spec.rpartition("=") if "=" in spec else (None, "", spec)
        path = Path(target)
        candidates = [path, Path.cwd() / path, REPO / path]
        folder = next((c.resolve() for c in candidates if c.exists()), None)
        if folder is None:  # a bare name like failed-paths-up, or py-failed-paths-up with --impl both
            def names(a):
                prefix = "py-" if impl == "both" and PROTOTYPES in a.parents else ""
                return {prefix + a.name, prefix + short_label(a)}
            matches = [a for a in available if target in names(a)]
            if len(matches) > 1:
                sys.exit(f"--solver {target} is ambiguous: "
                         + ", ".join(str(m.relative_to(REPO)) for m in matches))
            folder = matches[0] if matches else None
        if folder is None:
            names = ", ".join(short_label(a) for a in available) or "none found"
            sys.exit(f"--solver {target}: no such logger for --impl {impl} (available: {names})")
        if folder.is_file():
            folder = folder.parent
        if not entry_point(folder):
            sys.exit(f"{folder} has neither an executable 'solve' nor dpll.py")
        chosen.append((label, folder))

    if not chosen:
        hint = " (run 'make' in performant/ first)" if impl in ("c", "both") else ""
        sys.exit(f"no loggers found for --impl {impl}{hint}")

    # Labels: short folder names. Python prototypes run next to C solvers get a
    # py- prefix; any other clash is resolved with the family name.
    mixed = any(PERFORMANT in f.parents for _, f in chosen)
    shorts = [("py-" if mixed and PROTOTYPES in f.parents else "") + short_label(f)
              for _, f in chosen]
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
_COUNTS = {"tree-nodes": "tree_nodes", "failed-literals": "failed_literals",
           "hbr-clauses": "hbr_clauses"}
SOLVER_ENV = {**os.environ, "DPLL_STATS": "1"}  # the C solvers' extra counts


def proof_format(path):
    """"lrat" or "drat", from the first line that isn't a comment: an LRAT line starts with a
    clause ID, and has two 0s if it adds a clause (after the literals, after the hints) or a "d"
    second if it deletes, where a DRAT line has a single 0, at the end, or a "d" first. A proof
    without such a line (only comments) counts as DRAT."""
    with open(path) as f:
        for line in f:
            tokens = line.split()
            if not tokens or tokens[0] == "c" or line.startswith("c"):
                continue
            lrat = (len(tokens) > 1 and tokens[1] == "d") or tokens.count("0") >= 2
            return "lrat" if lrat else "drat"
    return "drat"


def proof_size(path):
    """(lemmas, literals) in a DRAT or LRAT proof, ignoring deletion and comment lines. An LRAT
    lemma's literals are those between its ID and the first 0, before its hints."""
    lrat = proof_format(path) == "lrat"
    lemmas = literals = 0
    with open(path) as f:
        for line in f:
            tokens = line.split()
            if not tokens or line.startswith(("d", "c")) or (lrat and tokens[1] == "d"):
                continue
            lemmas += 1
            literals += tokens.index("0", 1) - 1 if lrat else len(tokens) - 1
    return lemmas, literals


def check_model(clauses, stdout):
    """True if the 'v' lines satisfy every clause."""
    true = set()
    for line in stdout.splitlines():
        if line.startswith("v "):
            true.update(int(t) for t in line.split()[1:] if t != "0")
    return all(any(l in true for l in c) for c in clauses)


@lru_cache(maxsize=None)
def ulimit_blocks_per_mb():
    """How many of /bin/sh's `ulimit -f` blocks make a MB: POSIX says blocks of 512 bytes, but
    bash (macOS's /bin/sh) counts 1024. Found by writing 600 bytes under a limit of one block."""
    with tempfile.TemporaryDirectory() as d:
        probe = Path(d) / "probe"
        subprocess.run(["/bin/sh", "-c", 'ulimit -f 1; printf "%0600d" 0 > "$0"', str(probe)],
                       capture_output=True)
        fits = probe.exists() and probe.stat().st_size == 600
    return 1024 if fits else 2048


def check_proof(row, cnf_path, proof_file, check):
    """Check the proof just written (random-k-sat.py --verify), into row's checker columns.
    `check`: the checkers' paths, the time limit, and where to keep the trimmed proof (or None)."""
    lrat = row["proof_format"] == "lrat"
    trimmed = check["trimmed_dir"] / proof_file.name if check["trimmed_dir"] else None
    res = (lrat_trim_check if lrat else drat_trim_check)(
        cnf_path, proof_file, check["lrat_trim"] if lrat else check["drat_trim"], check["timeout"],
        trimmed)
    row["checker"] = "lrat-trim" if lrat else "drat-trim"
    row.update(res)


def run_logger(command, cnf_path, proof_path, timeout, clauses, max_proof_mb, check=None,
               keep_proof=True):
    """Solve one formula with one logger. Returns a dict of result columns.

    time_s is the logger's own solve time (c solve-time), wall_s the whole process
    (startup, parsing, writing the proof). A proof over max_proof_mb stops the run
    (status PROOF_LIMIT, treated like a timeout): the C solvers write fast enough to
    fill a disk well within the timeout.

    With `check` (see check_proof), an UNSAT run's proof is checked right after the solve, in
    the same worker, so the check never runs alongside this solve. The proof is then deleted
    unless `keep_proof`: its size, and the check's results, are in the row."""
    # `ulimit -f` makes the kernel stop the run (SIGXFSZ) if the proof gets too big.
    limited = ["/bin/sh", "-c", 'ulimit -f "$0"; exec "$@"',
               str(int(max_proof_mb * ulimit_blocks_per_mb()))]
    start = time.perf_counter()
    try:
        proc = subprocess.run(limited + command + [str(cnf_path), str(proof_path)],
                              capture_output=True, text=True, timeout=timeout, env=SOLVER_ENV)
    except subprocess.TimeoutExpired:
        proof_path.unlink(missing_ok=True)
        return {"status": "TIMEOUT", "time_s": timeout, "wall_s": timeout}
    wall = time.perf_counter() - start
    # A write that crosses the limit fails with EFBIG; a later one would raise the signal.
    if (proc.returncode in (-signal.SIGXFSZ, 128 + signal.SIGXFSZ)
            or "File too large" in proc.stderr):
        proof_path.unlink(missing_ok=True)
        return {"status": "PROOF_LIMIT", "time_s": round(wall, 6), "wall_s": round(wall, 6),
                "note": f"proof over {max_proof_mb} MB"}

    out = proc.stdout
    verdict = next((l for l in out.splitlines() if l.startswith("s ")), "")
    mt = _TIME_RE.search(out)
    row = {"time_s": round(float(mt.group(1)) if mt else wall, 6), "wall_s": round(wall, 6)}
    ms = _SKIPPED_RE.search(out)
    if ms:
        row["skipped_resolution_rate"] = float(ms.group(1))
    reported = dict(_COUNT_RE.findall(out))
    for name, column in _COUNTS.items():
        if name in reported:
            row[column] = int(reported[name])

    if not proof_path.exists():
        logged = (None, None)
    elif "logged-lemmas" in reported and "proof-literals" in reported:
        logged = (int(reported["logged-lemmas"]), int(reported["proof-literals"]))
    else:
        logged = proof_size(proof_path)
    row["logged_lemmas"], row["proof_literals"] = logged

    if verdict == "s UNSATISFIABLE":
        row["status"] = "UNSAT"
        if logged[0] is None:
            row["note"] = "no proof file"
        else:
            # Named for its format, so the analysis checks it with the right checker.
            row["proof_format"] = proof_format(proof_path)
            proof_file = proof_path.with_suffix("." + row["proof_format"])
            proof_path.rename(proof_file)
            if check:
                check_proof(row, cnf_path, proof_file, check)
            if not keep_proof:
                proof_file.unlink()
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

class Progress:
    """A one-line progress bar, redrawn in place on the terminal.

    It is drawn only when stdout is a terminal, on stdout itself: the bar and the
    output lines must share one stream, or a line that arrives late (say, through
    a pipe) lands at the end of a redrawn bar. say() prints a normal output line:
    it clears the bar first and flushes, so lines appear as they happen, and also
    appends the line to `log` if given (run-benchmarks.sh saves its log that way
    rather than through tee, so the bar stays out of the log).

    The bar counts finished (k, n, side) sweeps, plus the share of ratios done in
    the current one. A sweep whose loggers all drop out early counts as done.
    It redraws every second, so the clock keeps going while a formula is slow."""

    def __init__(self, sweeps, log=None):
        self.sweeps, self.done = sweeps, 0
        self.start = time.monotonic()
        self.tty = sys.stdout if sys.stdout.isatty() else None
        self.log = open(log, "a") if log else None
        self.where = ""
        self.state = None  # the arguments of the last show()
        self.lock = threading.Lock()
        if self.tty:
            threading.Thread(target=self._tick, daemon=True).start()

    def _tick(self):
        while True:
            time.sleep(1)
            with self.lock:
                if self.state:
                    self._draw(*self.state)

    def say(self, *args, **kwargs):
        with self.lock:
            self._clear()
            print(*args, **kwargs, flush=True)
            if self.log:
                print(*args, **kwargs, file=self.log, flush=True)

    def clear(self):
        with self.lock:
            self.state = None
            self._clear()

    def _clear(self):
        if self.tty:
            self.tty.write("\r\033[K")
            self.tty.flush()

    def show(self, step, steps, label, finished, total):
        if not self.tty:
            return
        with self.lock:
            self.state = (step, steps, label, finished, total)
            self._draw(*self.state)

    def _draw(self, step, steps, label, finished, total):
        frac = (self.done + step / steps) / self.sweeps
        width = 24
        bar = "#" * int(frac * width) + "-" * (width - int(frac * width))
        secs = int(time.monotonic() - self.start)
        line = (f"[{bar}] {100 * frac:3.0f}%  sweep {self.done + 1}/{self.sweeps} ({self.where})"
                f"  ratio {step + 1}/{steps}  {label} {finished}/{total}"
                f"  {secs // 3600}:{secs // 60 % 60:02d}:{secs % 60:02d}")
        cols = shutil.get_terminal_size((120, 20)).columns
        self.tty.write("\r\033[K" + line[:cols - 1])
        self.tty.flush()


def default_out(loggers):
    """<folder holding the logger families>/benchmarks, whichever families run: e.g.
    performant/no-lookahead/benchmarks for the C solvers (logger folders sit at
    <that folder>/<family>/<logger>). C and Python loggers together: the common parent."""
    roots = [str(folder.parent.parent) for _, folder, _ in loggers]
    return Path(os.path.commonpath(roots)) / "benchmarks"


def sizes_for(args):
    """k -> the numbers of variables to sweep."""
    out = {}
    for k in args.k:
        out[k] = [n for n in args.n if n >= k] or sys.exit(f"k={k} needs n >= {k}")
    return out


class LowDisk(Exception):
    """Too little free disk for the next batch: the sweep stops, keeping what it has."""


def sweep(args):
    if args.threshold is not None and len(args.k) > 1:
        sys.exit("--threshold only makes sense with a single -k")
    thresholds = {k: args.threshold or THRESHOLDS.get(k) for k in args.k}
    missing = [k for k, t in thresholds.items() if t is None]
    if missing:
        sys.exit(f"no known threshold for k={missing}; pass --threshold")
    sizes = sizes_for(args)
    loggers = resolve_loggers(args.solver, args.impl, args.families)
    labels = [l for l, _, _ in loggers]

    run = args.name or datetime.now().strftime("run_%Y%m%d_%H%M%S")
    out = (Path(args.out) if args.out else default_out(loggers)) / run
    if out.exists():
        sys.exit(f"{out} already exists; pick another --name")
    cnf_dir = out / "cnf"
    cnf_dir.mkdir(parents=True)
    for label in labels:
        (out / "proofs" / label).mkdir(parents=True)
        if args.keep_trimmed:
            (out / "trimmed-proofs" / label).mkdir(parents=True)

    check = None
    if args.verify:
        drat_trim, lrat_trim = find_drat_trim(), find_lrat_trim()
        for name, path in (("drat-trim", drat_trim), ("lrat-trim", lrat_trim)):
            if not path or not Path(path).exists():
                sys.exit(f"{name} not found: build it with 'make' at the repo root, or set "
                         f"{name.upper().replace('-', '_')}=/path/to/{name}")
        check = {"drat_trim": drat_trim, "lrat_trim": lrat_trim, "timeout": args.check_timeout}

    (out / "run.json").write_text(json.dumps({
        "run": run, "k": args.k, "thresholds": thresholds, "n": sizes,
        "per_ratio": args.per_ratio, "budget": args.budget, "steps": args.steps, "side": args.side,
        "start_factor": args.start_factor, "sat_start": args.sat_start,
        "stop_factor": args.stop_factor, "timeout": args.timeout,
        "max_timeout_frac": args.max_timeout_frac, "max_proof_mb": args.max_proof_mb,
        "seed": args.seed, "jobs": args.jobs,
        "verify": args.verify, "check_timeout": args.check_timeout,
        "keep_proofs": args.keep_proofs, "keep_trimmed": args.keep_trimmed,
        "impl": args.impl,
        "solvers": [{"label": l, "path": os.path.relpath(f, REPO), "command": c[-1]}
                    for l, f, c in loggers],
        "started": datetime.now().isoformat(timespec="seconds"),
    }, indent=2) + "\n")

    width = max(len(l) for l in labels)
    sides = [s for s in ("unsat", "sat") if any(side == s for _, side in
             ratio_schedule(1.0, args.side, args.steps, args.start_factor, args.sat_start,
                            args.stop_factor))]
    progress = Progress(sum(len(sizes[k]) for k in args.k) * len(sides), args.log)
    print = progress.say  # every line flushed at once, below the progress bar
    print(f"run: {out}")
    print("k (threshold): n = " + "; ".join(f"{k} ({thresholds[k]}): {sizes[k]}" for k in args.k))
    per_ratio = (f"{args.per_ratio} formulas per ratio" if args.budget is None
                 else f"as many formulas as fit in {args.budget:g} s of solving per sweep, split over its ratios")
    print(f"{per_ratio}, {args.steps} ratios per side, timeout {args.timeout}s")
    print("loggers: " + ", ".join(f"{l} ({os.path.relpath(f, REPO)})" for l, f, _ in loggers))
    print(("proofs checked as they're written (check timeout {:g}s)".format(args.check_timeout)
           if args.verify else "proofs not checked")
          + ("; proofs kept" if args.keep_proofs else "; proofs deleted once measured")
          + ("; trimmed proofs kept" if args.keep_trimmed and args.verify else ""))

    # Free space each batch needs: every run in flight (--jobs) may write a proof up to the
    # limit, and its trimmed copy if kept; plus a margin for everything else.
    need_mb = args.jobs * args.max_proof_mb * (2 if args.keep_trimmed else 1) + 1024

    disagreements = 0
    low_disk = None
    # (k, side) -> loggers that couldn't finish even the easiest ratio at some n:
    # a larger n is only harder, so they sit out the rest of that k.
    hopeless = {}
    with open(out / "results.csv", "w", newline="") as f, \
            ThreadPoolExecutor(max_workers=args.jobs) as pool:
        writer = csv.DictWriter(f, fieldnames=RESULT_FIELDS)
        writer.writeheader()

        try:
            for k in args.k:
                threshold = thresholds[k]
                schedule = ratio_schedule(threshold, args.side, args.steps,
                                          args.start_factor, args.sat_start, args.stop_factor)
                rng = random.Random(f"{args.seed}:{k}")  # each k's formulas don't depend on the others
                for n in sizes[k]:
                    for side in ("unsat", "sat"):
                        ratios = [r for r, s in schedule if s == side]
                        if not ratios:
                            continue
                        # Every seed of the sweep, drawn up front in step order, so the formulas
                        # of later sweeps don't depend on when loggers drop out of this one. With
                        # --budget the number of formulas isn't known: one base seed per ratio, from
                        # which formula i's seed is derived (seed_of).
                        if args.budget is None:
                            seeds = [[rng.randrange(2**31) for _ in range(args.per_ratio)] for _ in ratios]
                        else:
                            bases = [rng.randrange(2**31) for _ in ratios]

                        def seed_of(step, i):
                            if args.budget is None:
                                return seeds[step][i]
                            return random.Random(f"{bases[step]}:{i}").randrange(2**31)
                        skip = hopeless.setdefault((k, side), set())
                        active = [lg for lg in loggers if lg[0] not in skip]
                        progress.where = f"k={k} n={n} {side}"
                        print(f"\n== k={k}, n={n}, {side} side ==")
                        if skip:
                            print(f"  skipping (too hard at a smaller n): {', '.join(sorted(skip))}")
                        if not active:
                            progress.done += 1
                            continue
                        print(f"  {'ratio':>6} {'m':>5}  {'logger':<{width}}  {'SAT':>4} {'UNSAT':>5}"
                              f" {'T/O':>4} {'ERR':>4}  {'median s':>9}  {'median nodes':>12}"
                              f"  {'median lemmas':>13}")

                        sweep_started = time.monotonic()
                        for step, ratio in enumerate(ratios):
                            if not active:
                                break
                            m = max(1, round(ratio * n))
                            # --budget is for the whole sweep: this ratio gets an equal share of what's
                            # left, so a ratio that ran over takes it from the later ones.
                            if args.budget is not None:
                                left = args.budget - (time.monotonic() - sweep_started)
                                ratio_budget = left / (len(ratios) - step)
                            base = {"k": k, "n": n, "m": m, "ratio": f"{m / n:.4f}",
                                    "distance": f"{m / n / threshold:.4f}", "side": side, "step": step}
                            tally = {label: {"counts": {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "PROOF_LIMIT": 0,
                                                        "ERROR": 0},
                                             "times": [], "nodes": [], "lemmas": []}
                                     for label, _, _ in active}
                            # The formulas at this ratio, in batches: all --per-ratio at once, or with
                            # --budget, --jobs at a time until its share is spent (a batch started
                            # before then runs to the end; there's always at least one).
                            started = time.monotonic()
                            total = 0
                            while True:
                                if args.budget is None:
                                    if total >= args.per_ratio:
                                        break
                                    size = args.per_ratio
                                else:
                                    if total and time.monotonic() - started >= ratio_budget:
                                        break
                                    size = args.jobs
                                free_mb = shutil.disk_usage(out).free / 2**20
                                if free_mb < need_mb:
                                    raise LowDisk(f"{free_mb / 1024:.1f} GB free, a batch needs "
                                                  f"{need_mb / 1024:.1f} GB (--jobs x --max-proof-mb"
                                                  f"{' x 2 for --keep-trimmed' if args.keep_trimmed else ''}"
                                                  f" + 1 GB)")
                                instances = []
                                for i in range(total, total + size):
                                    seed = seed_of(step, i)
                                    iid = f"k{k}_n{n}_{side}{step:02d}_m{m}_{i:03d}"
                                    clauses = random_k_sat(n, m, k, random.Random(seed))
                                    write_dimacs(cnf_dir / f"{iid}.cnf", clauses, n,
                                                 f"random {k}-SAT n={n} m={m} ratio={m / n:.3f} seed={seed}")
                                    instances.append((iid, seed, clauses))
                                total += size

                                answers = {iid: {} for iid, _, _ in instances}
                                for label, folder, command in active:
                                    t = tally[label]
                                    mine = check and {**check, "trimmed_dir": (out / "trimmed-proofs" / label
                                                                               if args.keep_trimmed else None)}
                                    jobs = [(iid, seed, pool.submit(
                                                run_logger, command, cnf_dir / f"{iid}.cnf",
                                                out / "proofs" / label / f"{iid}.drat", args.timeout, clauses,
                                                args.max_proof_mb, mine, args.keep_proofs))
                                            for iid, seed, clauses in instances]
                                    for done, (iid, seed, fut) in enumerate(jobs):
                                        progress.show(step, len(ratios), label, total - size + done, total)
                                        row = fut.result()
                                        t["counts"][row["status"]] += 1
                                        # a run that didn't finish counts as infinitely slow, as in the analysis
                                        t["times"].append(row["time_s"] if row["status"] in ("SAT", "UNSAT")
                                                          else float("inf"))
                                        if row["status"] in ("SAT", "UNSAT"):
                                            answers[iid][label] = row["status"]
                                            if row.get("tree_nodes") is not None:
                                                t["nodes"].append(row["tree_nodes"])
                                        if row["status"] == "UNSAT" and row.get("logged_lemmas") is not None:
                                            t["lemmas"].append(row["logged_lemmas"])
                                        writer.writerow({**base, "id": iid, "seed": seed, "solver": label,
                                                         **row})
                                    f.flush()

                                # Every logger that finished must agree on SAT vs UNSAT.
                                for iid, by_label in answers.items():
                                    if len(set(by_label.values())) > 1:
                                        disagreements += 1
                                        print(f"  !! loggers disagree on {iid}: {by_label}")

                            if args.budget is not None:
                                print(f"  {m / n:6.2f} {m:5d}  {total} formulas in "
                                      f"{time.monotonic() - started:.0f} s (share {max(0, ratio_budget):.0f} s)")

                            def med(xs, fmt):
                                if not xs or statistics.median(xs) == float("inf"):
                                    return "-"
                                return format(statistics.median(xs), fmt)
                            still_active = []
                            for label, folder, command in active:
                                t = tally[label]
                                counts = t["counts"]
                                print(f"  {m / n:6.2f} {m:5d}  {label:<{width}}  {counts['SAT']:4d} "
                                      f"{counts['UNSAT']:5d} {counts['TIMEOUT'] + counts['PROOF_LIMIT']:4d} "
                                      f"{counts['ERROR']:4d}"
                                      f"  {med(t['times'], '.3f'):>9}  {med(t['nodes'], 'g'):>12}"
                                      f"  {med(t['lemmas'], 'g'):>13}")

                                hard = counts["TIMEOUT"] + counts["PROOF_LIMIT"] + counts["ERROR"]
                                if hard / total > args.max_timeout_frac:
                                    if step == 0:
                                        skip.add(label)
                                    where = f"k={k}, n >= {n}" if step == 0 else f"k={k}, n={n}"
                                    print(f"  {'':>12}  {label}: too hard ({hard}/{total} "
                                          f"timed out or failed); dropping it for {where}, {side} side")
                                else:
                                    still_active.append((label, folder, command))
                            active = still_active
                        progress.done += 1
        except LowDisk as e:
            low_disk = str(e)

    progress.clear()
    if not args.keep_proofs:   # the proofs went as they were measured
        shutil.rmtree(out / "proofs", ignore_errors=True)
    print(f"\nresults: {out / 'results.csv'}")
    if disagreements:
        print(f"WARNING: {disagreements} formulas got different SAT/UNSAT answers")
    if low_disk:
        print(f"WARNING: stopped early, low on disk space: {low_disk}")
    if disagreements:
        sys.exit(2)
    if low_disk:
        sys.exit(3)


def main():
    p = argparse.ArgumentParser(
        description="Benchmark DPLL loggers on random k-SAT, sweeping toward the threshold.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("--solver", action="append", metavar="[LABEL=]LOGGER",
                   help="logger folder, path or name (repeatable; default: all found for --impl)")
    p.add_argument("--impl", choices=["c", "python", "both"], default="c",
                   help="run the C solvers (performant/), the Python prototypes, or both")
    p.add_argument("--families", nargs="+", choices=FAMILIES + ["all"], default=DEFAULT_FAMILIES,
                   help="logger families to run (ignored for loggers named with --solver)")
    p.add_argument("--list", action="store_true", help="list the loggers found and exit")
    p.add_argument("-k", type=int, nargs="+", default=[3], help="clause widths to sweep, one or more")
    p.add_argument("-n", type=int, nargs="+", default=DEFAULT_N,
                   help="numbers of variables, for every k")
    p.add_argument("--per-ratio", type=int, default=10, help="formulas generated at each ratio")
    p.add_argument("--budget", type=float, default=None, metavar="SECONDS",
                   help="instead of --per-ratio: SECONDS of solving for each (k, n, side) sweep, "
                        "split over its ratios; each ratio keeps generating formulas (--jobs at a "
                        "time) and solving them with every logger until its share of what's left is "
                        "spent (the last batch runs to the end)")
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
                   help="override the clause/variable threshold (single -k only)")
    p.add_argument("--timeout", type=float, default=10.0, help="seconds allowed per formula")
    p.add_argument("--max-timeout-frac", type=float, default=0.5,
                   help="drop a logger once more than this fraction of its runs time out")
    p.add_argument("--max-proof-mb", type=float, default=500,
                   help="stop a run whose proof grows past this many MB (counted as a timeout)")
    p.add_argument("--verify", action="store_true",
                   help="check each UNSAT proof as soon as it's written (drat-trim for DRAT, "
                        "lrat-trim for LRAT), in the same worker, and record the results")
    p.add_argument("--check-timeout", type=float, default=60, help="seconds per proof check")
    p.add_argument("--keep-proofs", action="store_true",
                   help="keep the proofs (default: deleted once measured and checked)")
    p.add_argument("--keep-trimmed", action="store_true",
                   help="with --verify, keep each verified proof as its checker trimmed it")
    p.add_argument("--jobs", type=int, default=1,
                   help="formulas solved in parallel (>1 is faster but adds timing noise; with "
                        "--verify, a check can then run alongside another formula's solve)")
    p.add_argument("--seed", type=int, default=0, help="master random seed")
    p.add_argument("--out", default=None,
                   help="output root (default: performant/no-lookahead/benchmarks for the C solvers)")
    p.add_argument("--name", default=None, help="run folder name (default: timestamp)")
    p.add_argument("--log", default=None,
                   help="also append the output lines (not the progress bar) to this file")
    args = p.parse_args()

    if args.list:
        for impl in ("c", "python"):
            for f in discover_loggers(impl):
                slow = "" if f.parent.name in DEFAULT_FAMILIES else \
                    f"  (only with --families {f.parent.name})"
                print(f"{impl:<7} {short_label(f):<30} {os.path.relpath(f, REPO)}{slow}")
        return
    sweep(args)


if __name__ == "__main__":
    main()
