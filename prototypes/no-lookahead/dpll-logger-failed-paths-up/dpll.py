#!/usr/bin/env python3
"""
DPLL logger: failed paths.

Plain recursive DPLL with unit propagation. Every time a branch is found UNSAT,
the solver logs the negation of the decision literals on the current path.
For example, with decisions v1=1, v2=0, v3=1 it logs

    -1 2 -3 0

Each logged clause is RUP, so the proof is valid DRAT:
  * conflict leaf: setting the path literals and unit propagating over the
    original clauses reproduces the conflict;
  * inner node: both children (path + x and path + -x) were logged before it,
    so under the path literals those two clauses force x and -x.
The root logs the empty clause "0", which completes the proof.

Command line (the interface every logger implements, see benchmark/README):

    python dpll.py FORMULA.cnf [PROOF.drat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
    exit     10 = SAT, 20 = UNSAT
    PROOF    DRAT proof; written for SAT formulas too (the failed branches),
             so it also measures search effort. Omit it to skip logging.
"""

import os
import sys
import time

sys.setrecursionlimit(100000)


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


def unit_propagate(clauses, assignment):
    """Extend `assignment` (a set of true literals) by unit propagation.
    Returns the extended set, or None on conflict."""
    assignment = set(assignment)
    changed = True
    while changed:
        changed = False
        for clause in clauses:
            if any(lit in assignment for lit in clause):
                continue  # clause satisfied
            unassigned = [lit for lit in clause if -lit not in assignment]
            if not unassigned:
                return None  # all literals false: conflict
            if len(unassigned) == 1:
                assignment.add(unassigned[0])
                changed = True
    return assignment


def solve(clauses, proof):
    """Return a satisfying set of literals, or None if UNSAT (proof logged)."""
    variables = sorted({abs(lit) for c in clauses for lit in c})

    def log(path):
        # Negation of the branching literals on this path.
        proof.write(" ".join([str(-lit) for lit in path] + ["0"]) + "\n")

    def dpll(path):
        assignment = unit_propagate(clauses, path)
        if assignment is None:
            log(path)
            return None
        free = [v for v in variables if v not in assignment and -v not in assignment]
        if not free:
            return assignment  # SAT
        x = free[0]
        for lit in (x, -x):
            result = dpll(path + [lit])
            if result is not None:
                return result
        log(path)  # both branches UNSAT
        return None

    return dpll([])


def main():
    if len(sys.argv) not in (2, 3):
        print("usage: python dpll.py FORMULA.cnf [PROOF.drat]", file=sys.stderr)
        sys.exit(1)
    clauses = parse_dimacs(sys.argv[1])
    proof_path = sys.argv[2] if len(sys.argv) == 3 else os.devnull

    start = time.perf_counter()
    with open(proof_path, "w") as proof:
        model = solve(clauses, proof)
    elapsed = time.perf_counter() - start

    if model is None:
        print("s UNSATISFIABLE")
    else:
        print("s SATISFIABLE")
        print("v " + " ".join(str(l) for l in sorted(model, key=abs)) + " 0")
    print(f"c solve-time {elapsed:.6f}")
    sys.exit(20 if model is None else 10)


if __name__ == "__main__":
    main()
