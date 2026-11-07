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
from typing import Callable

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import dpll_cli
from proof_logger import FailedLit, ProofLogger, UnitProp

sys.setrecursionlimit(100000)

def propagate(clauses, trail, reason):
    """Unit propagation, extending the assignment in `trail` and `reason`.
    The arguments are copied, so the caller's assignment is left unchanged.

    Returns (conflict, trail, reason):
      conflict  a clause of `clauses` falsified by the propagated assignment, or None
      trail     true literals in the order they were assigned
      reason    literal -> Reason (see proof_logger): None for decisions, UnitProp(clause) if forced
    """
    reason = dict(reason)
    trail = list(trail)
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
                reason[unassigned[0]] = UnitProp(clause)
                trail.append(unassigned[0])
                changed = True
    return None, trail, reason

def preselect(clauses, variables, reason):
    """The variables to probe under the current assignment: for now, every unassigned one."""
    return [v for v in variables if v not in reason and -v not in reason]


MOMS_K = 10  # how heavily moms favours total occurrences over balance between polarities


def moms(clauses, trail, variable, trail_pos, trail_neg):
    """The default decision heuristic, MOMs (Maximum Occurrences in clauses of Minimum Size):
    (f(x) + f(-x)) * 2^k + f(x) * f(-x), where f(l) counts the occurrences of l in the shortest
    clauses not yet satisfied under `trail`, with falsified literals removed.
    The probe trails aren't used; other heuristics can use them.
    """
    assigned = set(trail)
    reduced = [[lit for lit in clause if -lit not in assigned]
               for clause in clauses if not any(lit in assigned for lit in clause)]
    if not reduced:
        return 0
    smallest = min(len(clause) for clause in reduced)
    shortest = [clause for clause in reduced if len(clause) == smallest]
    pos = sum(variable in clause for clause in shortest)
    neg = sum(-variable in clause for clause in shortest)
    return (pos + neg) * 2 ** MOMS_K + pos * neg


def lookahead(path, variables, trail, reason, clauses, logger: ProofLogger, decision_heuristic=moms):
    """Failed literal detection, repeated until no literal fails, then choose a branching variable.

    `trail` and `reason` give the current assignment tau, already unit propagated without
    conflict. `decision_heuristic(clauses, trail, variable, trail_pos, trail_neg)` weights each
    variable that survives probing, given the trails of its two probes; the highest weight is
    branched on.

    Returns (refutation, trail, reason, x):
      refutation  a refutation of `clauses` under `path`, or None
      trail     tau extended by the failed literals and what they imply
      reason    as in propagate; a failed literal's negation maps to FailedLit(refutation)
      x         the variable to branch on, or None if there was a conflict or nothing is left unassigned
    """
    changed = True
    while changed:
        changed = False
        weights: dict[int, int] = {}  # rebuilt each pass: a failed literal makes earlier weights stale
        for variable in preselect(clauses, variables, reason):
            if variable in reason or -variable in reason:
                continue  # assigned by a failed literal earlier in this pass
            probes = {}
            for lit in (variable, -variable):
                conflict, probe_trail, probe_reason = propagate(clauses, trail + [lit], {**reason, lit: None})
                if conflict is not None:
                    # lit failed, so -lit holds. If -lit also fails, this propagate finds the conflict.
                    refutation = logger.failed_literal(path, lit, conflict, probe_trail, probe_reason)
                    if -lit in logger.view_refutation_clause(refutation):
                        conflict, trail, reason = propagate(clauses, trail + [-lit], {**reason, -lit: FailedLit(refutation)})
                        if conflict is not None:
                            return logger.conflict_base_case(path, conflict, trail, reason), trail, reason, None
                        changed = True
                        break
                    else:
                        return refutation, trail, reason, None
                probes[lit] = probe_trail
            else:  # neither polarity failed
                weights[variable] = decision_heuristic(clauses, trail, variable, probes[variable], probes[-variable])
    x = max(weights, key=lambda v: weights[v], default=None)
    return None, trail, reason, x


def dpll(clauses, logger: ProofLogger):
    """Return (model, None) if SAT, or (None, refutation of the root) if UNSAT."""
    variables = sorted({abs(lit) for c in clauses for lit in c})

    def search(path, trail, reason):
        conflict, trail, reason = propagate(clauses, trail, reason)
        if conflict is not None:
            return None, logger.conflict_base_case(path, conflict, trail, reason)
        free = [v for v in variables if v not in reason and -v not in reason]
        if not free:
            return set(reason), None  # every variable set, no clause falsified: SAT
        refutation, trail, reason, x = lookahead(path, free, trail, reason, clauses, logger)
        if refutation is not None:
            return None, refutation
        if x is None:
            return set(reason), None
        refs = []
        for lit in (x, -x):
            # path holds only the decisions, since the loggers shouldn't log literals implied by unit prop.
            # trail and reason hold the whole assignment, so implied literals keep their original reasons.
            model, ref = search(path + [lit], trail + [lit], {**reason, lit: None})
            if model is not None:
                return model, None
            refs.append(ref)
        return None, logger.conflict_inductive_case(path, x, *refs)

    return search([], [], {})


def main(make_logger: Callable[[], ProofLogger]):
    dpll_cli.main(dpll, make_logger)
