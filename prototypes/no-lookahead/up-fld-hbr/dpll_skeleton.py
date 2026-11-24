#!/usr/bin/env python3
"""
DPLL skeleton with failed literal detection and hyper binary resolution (HBR), used by the
failed paths and resolution refutation solvers. It is ../up-fld/dpll_skeleton.py plus HBR.

Hyper binary resolution during probing
--------------------------------------
Probing a literal `lit` under the current assignment tau unit propagates tau + lit. When a
literal x is forced by a clause

    R = (x | -a1 | ... | -ak)     with k >= 2 of the ai assigned by the probe,

each ai is implied by lit under tau, so tau |= (-lit | ai), and resolving R with those binary
clauses gives the hyper binary resolvent (-lit | x) under tau. Plain unit propagation only
uses it forwards (lit gives x, which it does anyway, through R). Its contrapositive is new:
-x now propagates -lit, which R alone doesn't do until k - 1 of the ai are false. So a later
probe of -x can propagate further, fail where it didn't, and fix x at this node instead of
in the subtree. If only one ai was assigned by the probe (it's lit itself, or R is binary
under tau), (-lit | x) follows from a single implication and would teach nothing.

The logger supplies the clause that is learned (`ProofLogger.hyper_binary`): it contains
-lit and x, and every other literal is false under tau. So under tau it is the binary
(-lit | x), and in every node below tau it acts the same, whichever logger made it. The
search is the same for every logger.

Choices (C reproduces them exactly):
  - Clauses are learned only from probes that don't fail, in trail order, right after the
    probe; they're appended to the clause list, after the formula, oldest first.
  - A clause is learned once per pair {-lit, x}; repeats are skipped.
  - Learning doesn't start another lookahead pass; only a failed literal does, as before.
  - A clause learned at a node is used in that node's subtree and dropped when the search
    leaves it (it may mention the node's decisions and failed literals, which are false only
    there). The proof keeps it if it was used (see below): a logged clause stays valid.
  - MOMs scores the formula's clauses only, so the decision heuristic is the up-fld one.

Pruning of HBR lemmas
---------------------------------------
An attempt is made to only log the HBR lemmas that appear in the proof. We use the 
following sufficient check for the "neededness" of an HBR lemma:

An HBR lemma L is deemed "needed" if at least one of the following hold: 

1. the conflict argument to logger.{base_case, inductive_case, failed_lit} was derived by 
unit propagating through L 

2. An HBR lemma L' was derived by unit propagating through L, and L' is "needed"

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
from proof_logger import FailedLit, HbrLemma, ProofLogger, UnitProp

sys.setrecursionlimit(100000)

def propagate(clauses, trail, reason):
    """Unit propagation, extending the assignment in `trail` and `reason`.
    The arguments are copied, so the caller's assignment is left unchanged.

    Returns (conflict, trail, reason):
      conflict  a clause of `clauses` falsified by the propagated assignment, or None
      trail     true literals in the order they were assigned
      reason    literal -> Reason (see proof_logger): None for decisions, UnitProp(reason clause) if forced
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


def used_hbr_lemmas(clause, trail, reason):
    """ Given a falsified `clause` under `trail`, uses `reason` to find the HBR lemmas responsible 
    for the conflict. 
    """
    hbr_lemmas = [clause] if isinstance(clause, HbrLemma) else []
    lits = set(clause)
    for l in reversed(trail):
        r = reason[l]
        if -l in lits and isinstance(r, UnitProp):  # decisions and failed literals end the walk
            lits.update(r.clause)
            if isinstance(r.clause, HbrLemma):
                hbr_lemmas.append(r.clause)
    return hbr_lemmas


def mark_hbr_lemmas_used(clause, trail, reason):
    """ Marks as used every HBR lemma in `used_hbr_lemmas(clause, trail, reason)`
    """
    for lemma in used_hbr_lemmas(clause, trail, reason):
        lemma.mark_used()


def hyper_binary_resolution(path, lit, start, probe_trail, probe_reason, learned, logger: ProofLogger):
    """After a probe of `lit` that didn't fail, learn the hyper binary resolvents (see above).

    `probe_trail[start]` is `lit`, and what follows it is what the probe propagated.
    `learned` is the list of (key, clause) learned in this subtree so far, extended in place.
    """
    probed = set(probe_trail[start:])
    seen = {key for key, _ in learned}
    for x in probe_trail[start + 1:]:
        r = probe_reason[x]
        # How many of the reason's literals the probe falsified (distinct: `1 1` counts once).
        if not isinstance(r, UnitProp) or len({l for l in r.clause if -l in probed}) < 2:
            continue
        key = frozenset((-lit, x))
        if key in seen:
            continue
        seen.add(key) 
        # lemma reduces to `lit` |-> `x`` under `path`
        lemma = logger.hyper_binary(path, lit, x, probe_trail, probe_reason)
        lemma.deps = used_hbr_lemmas(r.clause, probe_trail, probe_reason)
        learned.append((key, lemma))


def database(clauses, learned):
    """The clauses propagation scans: the formula, then the learned clauses, oldest first."""
    return clauses + [clause for _, clause in learned]


def lookahead(path, variables, trail, reason, clauses, learned, logger: ProofLogger, decision_heuristic=moms):
    """Failed literal detection with hyper binary resolution, repeated until no literal fails,
    then choose a branching variable.

    `trail` and `reason` give the current assignment tau, already unit propagated without
    conflict over the formula `clauses` and the `learned` clauses (see hyper_binary_resolution).
    `decision_heuristic(clauses, trail, variable, trail_pos, trail_neg)` weights each variable
    that survives probing, given the trails of its two probes; the highest weight is branched
    on. It sees the formula's clauses only.

    Returns (refutation, trail, reason, x, learned):
      refutation  a refutation of `clauses` under `path`, or None if no conflict detected
      trail     `path` extended by the failed literals and what they imply
      reason    as in propagate; a failed literal's negation maps to FailedLit(refutation)
      x         the variable to branch on, or None if there was a conflict or nothing is left unassigned
      learned   `learned` and the clauses learned here: the ones to use in this node's subtree
    """
    learned = list(learned)
    db = database(clauses, learned)
    changed = True
    while changed:
        changed = False
        weights: dict[int, int] = {}  # rebuilt each pass: a failed literal makes earlier weights stale
        for variable in preselect(clauses, variables, reason):
            if variable in reason or -variable in reason:
                continue  # assigned by a failed literal earlier in this pass
            probes = {}
            for lit in (variable, -variable):
                conflict, probe_trail, probe_reason = propagate(db, trail + [lit], {**reason, lit: None})
                if conflict is not None:
                    mark_hbr_lemmas_used(conflict, probe_trail, probe_reason)
                    # lit failed, so -lit holds. If -lit also fails, this propagate finds the conflict.
                    refutation = logger.failed_literal(path, lit, conflict, probe_trail, probe_reason)
                    if -lit in logger.view_refutation_clause(refutation):
                        conflict, trail, reason = propagate(db, trail + [-lit], {**reason, -lit: FailedLit(refutation)})
                        if conflict is not None:
                            mark_hbr_lemmas_used(conflict, trail, reason)
                            # the conflict was detected before choosing a decision variable, so this is 
                            # a base case conflict
                            return logger.conflict_base_case(path, conflict, trail, reason), trail, reason, None, learned
                        changed = True
                        break
                    else:
                        # the `refutation` already falsifies `path`, since we knew it falsified path + [lit] and we know 
                        # -lit is not in `view_refutation_clause(refutation)`
                        return refutation, trail, reason, None, learned
                count = len(learned)
                hyper_binary_resolution(path, lit, len(trail), probe_trail, probe_reason, learned, logger)
                if len(learned) != count:
                    db = database(clauses, learned)
                probes[lit] = probe_trail
            else:  # neither polarity failed
                weights[variable] = decision_heuristic(clauses, trail, variable, probes[variable], probes[-variable])
    x = max(weights, key=lambda v: weights[v], default=None)
    return None, trail, reason, x, learned


def dpll(clauses, logger: ProofLogger):
    """Return (model, None) if SAT, or (None, refutation of the root) if UNSAT."""
    variables = sorted({abs(lit) for c in clauses for lit in c})

    def search(path, trail, reason, learned):
        conflict, trail, reason = propagate(database(clauses, learned), trail, reason)
        if conflict is not None:
            mark_hbr_lemmas_used(conflict, trail, reason)
            return None, logger.conflict_base_case(path, conflict, trail, reason)
        free = [v for v in variables if v not in reason and -v not in reason]
        if not free:
            return set(reason), None  # every variable set, no clause falsified: SAT
        refutation, trail, reason, x, learned = lookahead(path, free, trail, reason, clauses, learned, logger)
        if refutation is not None:
            """
            At this point, I'd like to know which lemmas from `learned` are necessary for producing `refutation`. 
            """
            return None, refutation
        if x is None:
            return set(reason), None
        refs = []
        for lit in (x, -x):
            # path holds only the decisions, since the loggers shouldn't log literals implied by unit prop.
            # trail and reason hold the whole assignment, so implied literals keep their original reasons.
            # Both children start from this node's learned clauses; a child's own die with it.
            model, ref = search(path + [lit], trail + [lit], {**reason, lit: None}, learned)
            if model is not None:
                return model, None
            refs.append(ref)
        return None, logger.conflict_inductive_case(path, x, *refs)

    return search([], [], {}, [])


def main(make_logger: Callable[[], ProofLogger]):
    dpll_cli.main(dpll, make_logger)
