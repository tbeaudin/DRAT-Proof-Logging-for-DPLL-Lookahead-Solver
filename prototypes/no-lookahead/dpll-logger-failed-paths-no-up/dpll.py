#!/usr/bin/env python3
"""
DPLL logger: failed paths, without unit propagation.

Plain backtracking search: branch on the variables in a fixed order, and stop a
branch as soon as some clause has every literal falsified by the decisions.
Every time a branch is found UNSAT, the solver logs the negation of the
decision literals on the current path. For example, with decisions
v1=1, v2=0, v3=1 it logs

    -1 2 -3 0

Each logged clause is RUP, so the proof is valid DRAT:
  * conflict leaf: the path itself falsifies a clause of the formula, so
    asserting the path literals gives a conflict immediately;
  * inner node: both children (path + x and path + -x) were logged before it,
    so under the path literals those two clauses force x and -x.
The root logs the empty clause "0", which completes the proof.

Compared with dpll-logger-failed-paths, the only change is that no literal is
ever set by propagation: every variable is a decision, so the search tree (and
the proof) is larger, but each leaf is checked by a single clause.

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


def falsified(clauses, assignment):
    """True if some clause has every literal falsified by `assignment`."""
    return any(all(-lit in assignment for lit in clause) for clause in clauses)


def solve(clauses, proof):
    """Return a satisfying set of literals, or None if UNSAT (proof logged)."""
    variables = sorted({abs(lit) for c in clauses for lit in c})
    assignment = set()  # the literals on the current path, updated in place

    def log(path):
        # Negation of the branching literals on this path.
        proof.write(" ".join([str(-lit) for lit in path] + ["0"]) + "\n")

    def dpll(path):
        if falsified(clauses, assignment):
            log(path)
            return None
        if len(path) == len(variables):
            return set(assignment)  # every variable set, no clause falsified: SAT
        x = variables[len(path)]   # next variable in the fixed order
        for lit in (x, -x):
            assignment.add(lit)
            result = dpll(path + [lit])
            assignment.discard(lit)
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