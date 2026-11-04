#!/usr/bin/env python3
"""
Shared skeleton for the no-lookahead DPLL solvers with unit propagation.

The search is the same for both failed paths and resolution refutation solvers: unit propagate the decisions on the
current path, stop the branch if that falsifies a clause, and otherwise branch
on the first unassigned variable (in a fixed order), trying x before -x. What
is recorded along the way is up to a ProofLogger (see proof_logger.py),
which is told about every conflict found by unit propagation and every branch
where both children failed, and writes the DRAT proof at the end.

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


def propagate(clauses, decisions):
    """Unit propagation from the decision literals.

    Returns (conflict, trail, reason):
      conflict  a clause of `clauses` falsified by the propagated assignment, or None
      trail     true literals in the order they were assigned
      reason    literal -> clause that forced it (None for decisions)
    """
    reason = {d: None for d in decisions}
    trail = list(decisions)
    changed = True
    while changed:
        changed = False
        for clause in clauses:
            if any(lit in reason for lit in clause):
                continue  # clause satisfied
            unassigned = [lit for lit in clause if -lit not in reason]
            if not unassigned:
                return clause, trail, reason  # all literals false: conflict
            if len(unassigned) == 1:
                reason[unassigned[0]] = clause
                trail.append(unassigned[0])
                changed = True
    return None, trail, reason


def dpll(clauses, logger: ProofLogger):
    """Return (model, None) if SAT, or (None, refutation of the root) if UNSAT."""
    variables = sorted({abs(lit) for c in clauses for lit in c})

    def search(path):
        conflict, trail, reason = propagate(clauses, path)
        if conflict is not None:
            return None, logger.conflict_base_case(path, conflict, trail, reason)
        free = [v for v in variables if v not in reason and -v not in reason]
        if not free:
            return set(reason), None  # every variable set, no clause falsified: SAT
        x = free[0]
        refs = []
        for lit in (x, -x):
            # seach(path + [lit]) instead of search(trail + [lit]) since failed path solver shouldn't log 
            # literals that are implied by unit prop
            model, ref = search(path + [lit])
            if model is not None:
                return model, None
            refs.append(ref)
        return None, logger.conflict_inductive_case(path, x, *refs)

    return search([])


def main(make_logger):
    dpll_cli.main(dpll, make_logger)
