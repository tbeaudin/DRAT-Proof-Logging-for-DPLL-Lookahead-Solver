#!/usr/bin/env python3
"""
Minimal DPLL with DRAT proof logging.

Every time a branch is found UNSAT, the solver logs the negation of the
branching literals on the current path. For example, with v1=1, v2=0, v3=1:

    -1 2 -3 0

Each logged clause is RUP (reverse unit propagation), so it is also valid DRAT:
  * At a conflict leaf: setting the path literals and unit propagating over the
    original clauses reproduces the conflict.
  * At an inner node: both children (path + x and path + -x) were already
    logged, so under the path literals those two clauses force x and -x.
The root of the search logs the empty clause "0", which completes the proof.

Usage:
    python dpll.py [PROOF_DIR]
Solves every tests/*.cnf and writes each proof to PROOF_DIR/<name>.drat
(PROOF_DIR defaults to proofs/raw_proofs/ next to this script).
run_proofs.sh runs this and then checks every proof with drat-trim.
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TESTS_DIR = HERE / "tests"
DEFAULT_PROOFS_DIR = HERE / "proofs" / "raw_proofs"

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
                return None  # empty clause
            if len(unassigned) == 1:
                assignment.add(unassigned[0])
                changed = True
    return assignment


def solve(clauses, proof):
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
    proofs_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_PROOFS_DIR
    proofs_dir.mkdir(parents=True, exist_ok=True)
    tests = sorted(TESTS_DIR.glob("*.cnf"))
    if not tests:
        print(f"no .cnf files found in {TESTS_DIR}")
        sys.exit(1)
    for cnf in tests:
        clauses = parse_dimacs(cnf)
        proof_path = proofs_dir / (cnf.stem + ".drat")
        with open(proof_path, "w") as proof:
            model = solve(clauses, proof)
        if model is None:
            print(f"{cnf.name}: UNSAT  -> {proof_path.relative_to(HERE)}")
        else:
            proof_path.unlink()  # no refutation for a satisfiable formula
            lits = " ".join(str(l) for l in sorted(model, key=abs))
            print(f"{cnf.name}: SAT    model: {lits}")

if __name__ == "__main__":
    main()