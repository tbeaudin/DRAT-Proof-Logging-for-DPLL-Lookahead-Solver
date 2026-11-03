#!/usr/bin/env python3
"""
Shared skeleton for the no-lookahead DPLL solvers without unit propagation.

The search is the same for both failed paths and resolution refutation solvers: branch on the variables in a fixed
order, trying x before -x, and stop a branch as soon as some clause has every
literal falsified by the decisions. What is recorded along the way is up to a
ProofLogger (see proof_logger.py), which is told about every falsified
clause and every branch where both children failed, and writes the DRAT proof
at the end.

Each logger's dpll.py implements the command line interface (see
../dpll_cli.py and benchmark/README) with

    if __name__ == "__main__":
        main(MyLogger)
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import dpll_cli
from proof_logger import ProofLogger

sys.setrecursionlimit(100000)


def falsified(clauses, assignment):
    """The first clause with every literal falsified by `assignment`, or None."""
    return next((clause for clause in clauses
                 if all(-lit in assignment for lit in clause)), None)


def dpll(clauses, logger: ProofLogger):
    """Return (model, None) if SAT, or (None, refutation of the root) if UNSAT."""
    variables = sorted({abs(lit) for c in clauses for lit in c})
    assignment = set()  # the literals on the current path, updated in place

    def search(path):
        clause = falsified(clauses, assignment)
        if clause is not None:
            return None, logger.conflict_base_case(path, clause)
        if len(path) == len(variables):
            return set(assignment), None  # every variable set, no clause falsified: SAT
        x = variables[len(path)]  # next variable in the fixed order
        refs = []
        for lit in (x, -x):
            assignment.add(lit)
            model, ref = search(path + [lit])
            assignment.discard(lit)
            if model is not None:
                return model, None
            refs.append(ref)
        return None, logger.conflict_inductive_case(path, x, *refs)

    return search([])


def main(make_logger):
    dpll_cli.main(dpll, make_logger)
