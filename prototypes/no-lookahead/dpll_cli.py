"""
The command line interface (see benchmark/README) shared by both skeletons,
up/dpll_skeleton.py and no-up/dpll_skeleton.py:

    python dpll.py FORMULA.cnf [PROOF.drat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
             c skipped-resolution-rate <frac> (see ProofLogger.skipped_resolution_rate)
    exit     10 = SAT, 20 = UNSAT
"""

import os
import sys
import time


def parse_dimacs(path):
    clauses, current = [], []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] in "cp%":
                continue
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(current)
                    current = []
                else:
                    current.append(lit)
    if current:
        clauses.append(current)
    return clauses


def solve(dpll, clauses, proof, logger):
    """Return a satisfying set of literals, or None if UNSAT (proof written).
    `dpll(clauses, logger)` is a skeleton's search."""
    model, refutation = dpll(clauses, logger)
    logger.export_proof(refutation, proof)
    return model


def main(dpll, make_logger):
    if len(sys.argv) not in (2, 3):
        print("usage: python dpll.py FORMULA.cnf [PROOF.drat]", file=sys.stderr)
        sys.exit(1)
    clauses = parse_dimacs(sys.argv[1])
    proof_path = sys.argv[2] if len(sys.argv) == 3 else os.devnull

    logger = make_logger()
    start = time.perf_counter()
    with open(proof_path, "w") as proof:
        model = solve(dpll, clauses, proof, logger)
    elapsed = time.perf_counter() - start

    if model is None:
        print("s UNSATISFIABLE")
    else:
        print("s SATISFIABLE")
        print("v " + " ".join(str(l) for l in sorted(model, key=abs)) + " 0")
    print(f"c solve-time {elapsed:.6f}")
    print(f"c skipped-resolution-rate {logger.skipped_resolution_rate():.6f}")
    sys.exit(20 if model is None else 10)
