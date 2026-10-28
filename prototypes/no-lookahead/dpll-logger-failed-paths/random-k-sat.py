#!/usr/bin/env python3
"""
Random k-SAT generator and difficulty sweep for the proof-logging DPLL solver.

For each number of variables n, the sweep starts at a clause/variable ratio far
from the satisfiability threshold (where formulas are easy) and steps toward it.
At every ratio it generates a batch of random formulas, solves each one with
dpll.py under a time limit, and records the outcome. Once too many instances at
a ratio time out, that n is "too hard" there and the sweep moves on to the next n.

    UNSAT side (default)   ratio starts at start_factor x threshold, moves down
    SAT side               ratio starts at sat_start x threshold, moves up

Output (one folder per run):

    benchmarks/<run>/cnf/<id>.cnf            every generated formula
    benchmarks/<run>/raw_proofs/<id>.drat    proof for every UNSAT instance
    benchmarks/<run>/results.csv             one row per instance

Analyse a run with:  python visualize-benchmarks.py benchmarks/<run>

Examples:
    python random-k-sat.py                            # 3-SAT, n = 40 60 80 100
    python random-k-sat.py -k 3 -n 50 100 150 --per-ratio 20 --timeout 30
    python random-k-sat.py --side both --steps 12
    python random-k-sat.py -k 4 -n 15 20 25 --name k4_test
"""

import argparse
import csv
import multiprocessing as mp
import random
import sys
import time
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from dpll import parse_dimacs, solve  # noqa: E402

# Satisfiability thresholds (clauses per variable) for random k-SAT, n -> infinity.
THRESHOLDS = {2: 1.0, 3: 4.267, 4: 9.931, 5: 21.117, 6: 43.37, 7: 87.79}

RESULT_FIELDS = [
    "id", "k", "n", "m", "ratio", "distance", "side", "seed",
    "status", "time_s", "failed_nodes", "proof_lemmas", "proof_literals",
]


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
    """Ratios ordered from easy to hard, as (ratio, side) pairs.

    UNSAT side: start_factor*t down to stop_factor*t (stop_factor >= 1).
    SAT side:   sat_start*t up to t/stop_factor.
    Steps are evenly spaced in log(ratio / threshold), so they bunch up near
    the threshold where hardness changes fastest.
    """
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
# Solving with a time limit
# --------------------------------------------------------------------------

def _solve_worker(cnf_path, proof_path, queue):
    clauses = parse_dimacs(cnf_path)
    start = time.perf_counter()
    with open(proof_path, "w") as proof:
        model = solve(clauses, proof)
    queue.put(("UNSAT" if model is None else "SAT", time.perf_counter() - start))


def proof_size(path):
    """(lemmas, literals) in a DRAT proof, ignoring deletion lines."""
    lemmas = literals = 0
    with open(path) as f:
        for line in f:
            if line.startswith("d"):
                continue
            lemmas += 1
            literals += len(line.split()) - 1
    return lemmas, literals


def run_instance(cnf_path, proof_path, timeout):
    """Solve in a child process so a slow instance can be killed.

    Returns (status, seconds, failed_nodes, proof_lemmas, proof_literals).
    failed_nodes counts every failed search node (= lines the solver logged),
    which measures search effort for SAT instances too.
    """
    queue = mp.Queue()
    proc = mp.Process(target=_solve_worker, args=(str(cnf_path), str(proof_path), queue))
    proc.start()
    proc.join(timeout)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        proof_path.unlink(missing_ok=True)
        return "TIMEOUT", timeout, "", "", ""
    if queue.empty():  # crashed (e.g. recursion limit or out of memory)
        proof_path.unlink(missing_ok=True)
        return "ERROR", "", "", "", ""

    status, seconds = queue.get()
    lemmas, literals = proof_size(proof_path)
    if status == "SAT":
        proof_path.unlink()  # not a refutation, nothing to check
        return status, seconds, lemmas, "", ""
    return status, seconds, lemmas, lemmas, literals


# --------------------------------------------------------------------------
# Sweep
# --------------------------------------------------------------------------

def sweep(args):
    threshold = args.threshold or THRESHOLDS.get(args.k)
    if threshold is None:
        sys.exit(f"no known threshold for k={args.k}; pass --threshold")

    run = args.name or datetime.now().strftime(f"k{args.k}_%Y%m%d_%H%M%S")
    out = Path(args.out) / run
    cnf_dir, proof_dir = out / "cnf", out / "raw_proofs"
    cnf_dir.mkdir(parents=True, exist_ok=True)
    proof_dir.mkdir(parents=True, exist_ok=True)

    schedule = ratio_schedule(threshold, args.side, args.steps,
                              args.start_factor, args.sat_start, args.stop_factor)
    rng = random.Random(args.seed)

    print(f"run: {out}")
    print(f"k={args.k}, threshold ~ {threshold}, n = {args.n}, "
          f"{args.per_ratio} formulas per ratio, timeout {args.timeout}s")

    with open(out / "results.csv", "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=RESULT_FIELDS)
        writer.writeheader()

        for n in args.n:
            for side in ("unsat", "sat"):
                ratios = [r for r, s in schedule if s == side]
                if not ratios:
                    continue
                print(f"\n== n={n}, {side} side ==")
                print(f"  {'ratio':>6} {'m':>5}  {'SAT':>4} {'UNSAT':>5} {'T/O':>4}"
                      f"  {'median s':>9}  {'median lemmas':>13}")

                for step, ratio in enumerate(ratios):
                    m = max(1, round(ratio * n))
                    counts = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "ERROR": 0}
                    times, lemmas = [], []

                    for i in range(args.per_ratio):
                        seed = rng.randrange(2**31)
                        iid = f"k{args.k}_n{n}_{side}{step:02d}_m{m}_{i:03d}"  # unique even if m repeats
                        cnf_path = cnf_dir / f"{iid}.cnf"
                        write_dimacs(cnf_path, random_k_sat(n, m, args.k, random.Random(seed)), n,
                                     f"random {args.k}-SAT n={n} m={m} ratio={m / n:.3f} seed={seed}")
                        status, secs, nodes, plemmas, plits = run_instance(
                            cnf_path, proof_dir / f"{iid}.drat", args.timeout)

                        counts[status] += 1
                        if status in ("SAT", "UNSAT"):
                            times.append(secs)
                        if status == "UNSAT":
                            lemmas.append(plemmas)
                        writer.writerow({
                            "id": iid, "k": args.k, "n": n, "m": m,
                            "ratio": f"{m / n:.4f}",
                            "distance": f"{m / n / threshold:.4f}",
                            "side": side, "seed": seed, "status": status,
                            "time_s": f"{secs:.4f}" if secs != "" else "",
                            "failed_nodes": nodes, "proof_lemmas": plemmas,
                            "proof_literals": plits,
                        })
                    f.flush()

                    # medians over finished instances only (timeouts excluded)
                    med = lambda xs: sorted(xs)[len(xs) // 2] if xs else None
                    mt, ml = med(times), med(lemmas)
                    mt_s = "-" if mt is None else f"{mt:.3f}"
                    ml_s = "-" if ml is None else str(ml)
                    print(f"  {m / n:6.2f} {m:5d}  {counts['SAT']:4d} {counts['UNSAT']:5d} "
                          f"{counts['TIMEOUT']:4d}  {mt_s:>9}  {ml_s:>13}")

                    hard = counts["TIMEOUT"] + counts["ERROR"]
                    if hard / args.per_ratio > args.max_timeout_frac:
                        print(f"  too hard: {hard}/{args.per_ratio} instances timed out "
                              f"at ratio {m / n:.2f}; stopping this side for n={n}")
                        break

    print(f"\nresults: {out / 'results.csv'}")


def main():
    p = argparse.ArgumentParser(
        description="Generate random k-SAT and sweep toward the threshold.",
        formatter_class=argparse.ArgumentDefaultsHelpFormatter)
    p.add_argument("-k", type=int, default=3, help="literals per clause")
    p.add_argument("-n", type=int, nargs="+", default=[40, 60, 80, 100],
                   help="numbers of variables to sweep")
    p.add_argument("--per-ratio", type=int, default=10,
                   help="formulas generated at each ratio")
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
    p.add_argument("--timeout", type=float, default=10.0,
                   help="seconds allowed per formula")
    p.add_argument("--max-timeout-frac", type=float, default=0.5,
                   help="stop approaching once more than this fraction time out")
    p.add_argument("--seed", type=int, default=0, help="master random seed")
    p.add_argument("--out", default=str(HERE / "benchmarks"), help="output root")
    p.add_argument("--name", default=None, help="run folder name (default: timestamp)")
    sweep(p.parse_args())


if __name__ == "__main__":
    main()