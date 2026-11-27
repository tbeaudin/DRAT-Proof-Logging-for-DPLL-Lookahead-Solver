#!/usr/bin/env python3
"""
DPLL solver: failed paths.

When a branch is found UNSAT, the solver logs the negation of the decision
literals on the current path, unless that branch is the second child tried at
its parent. For example, with decisions v1=1, v2=0, v3=1 it logs

    -1 -3 0

The negation of the path would be -1 2 -3; the 2 is left out because v2=0 is a second
branch: the first branch's lemma -1 -2, written before, forces v2=0 once v1=1, so
the checker recovers it by unit propagation (see written).

Each logged clause is RUP, so the proof is valid DRAT:
  * conflict leaf: setting the path literals and unit propagating over the
    original clauses reproduces the conflict;
  * inner node: the first child's clause (for path + x) was logged before it,
    so under the path literals it forces -x. That puts the checker on the
    second child's path, which unit propagation refutes in the same way, so
    the second child's clause never needs to be written;
  * failed literal: if unit propagating the path and a literal l gives a conflict,
    the solver logs the negated path together with -l. Setting the path literals
    and l reproduces the conflict, using the clauses logged so far. Unit propagation
    can't rediscover a failed literal, so this clause is written whenever some
    conflict's replay needs it, and only then (see failed_literals_in_cone): many
    are found in a lookahead cascade the final conflict doesn't go through.
The root logs the empty clause "0", which completes the proof.

Command line (the interface every logger implements, see benchmark/README):

    python dpll.py FORMULA.cnf [PROOF.drat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
             c skipped-resolution-rate <frac> (see ProofLogger.skipped_resolution_rate)
    exit     10 = SAT, 20 = UNSAT
    PROOF    DRAT proof; written for SAT formulas too (the failed branches that
             were tried first), so it also measures search effort. Omit it to
             skip logging.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from dpll_skeleton import main
import proof_comments
from proof_logger import FailedLit, ProofLogger, UnitProp


def written(path):
    """The clause written for a refuted node at `path`: the negations of its first-branch
    (positive) decisions only. A negative decision -x is always the second child of x, whose
    lemma (the negated first-branch decisions above it, and -x) was written before anything in
    this subtree: given the positive decisions it forces -x, so the checker gets the whole path
    back by unit propagation, and -(-x) would be a redundant literal."""
    return [-d for d in path if d > 0]


class FailedLitLemma(list):
    """A failed literal's lemma: the negated path and -lit (the refutation the skeleton keeps as
    the reason of -lit). It's written only if some conflict needs it (see failed_literals_in_cone):
      deps  the failed literal lemmas its probe's conflict needs: its RUP check replays that probe
      used  set (with every dep, transitively) once a conflict at a search node needs it
    """

    def __init__(self, clause):
        super().__init__(clause)
        self.deps: list["FailedLitLemma"] = []
        self.used = False

    def mark_used(self):
        stack = [self]
        while stack:
            lemma = stack.pop()
            if not lemma.used:
                lemma.used = True
                stack.extend(lemma.deps)


def failed_literals_in_cone(clause, trail, reason):
    """The failed literal lemmas the conflict on `clause` needs under the assignment.

    A RUP check that replays the conflict only needs its cone: the clause and, walking back
    along the trail, the reason of every literal whose negation is already in the cone. A
    failed literal's negation ends the walk: the checker gets it in one step from that failed
    literal's lemma, which must then be in the proof. Every conflict at a search node needs its
    cone, logged or not: the lemma of a first child, or of the node above a second child, is
    checked by replaying the second child's conflicts. A failed literal found while probing
    needs its probe's cone only if its own lemma is needed (its deps)."""
    lemmas = []
    lits = set(clause)
    for l in reversed(trail):
        if -l in lits:
            r = reason[l]
            if isinstance(r, UnitProp):
                lits.update(r.clause)
            elif isinstance(r, FailedLit):
                lemmas.append(r.refutation)
    return lemmas


class FailedPaths(ProofLogger):
    """A ProofLogger (see ../proof_logger.py) that logs the root, each failed path
    that was tried first at its parent, and each failed literal."""

    def __init__(self):
        # (comment, clause written, FailedLitLemma or None) of each logged clause, in the order derived
        self.lemmas = []

    def log(self, path, comment):
        # Negation of the branching literals on this path.
        lemma = [-lit for lit in path]
        # The skeleton tries x before -x, so a positive last literal means this
        # was the first child tried; the second child follows by unit propagation.
        if not path or path[-1] > 0:
            self.lemmas.append((comment, written(path), None))
        return lemma

    def conflict_base_case(self, path, clause, trail, reason):
        for lemma in failed_literals_in_cone(clause, trail, reason):
            lemma.mark_used()
        return self.log(path, proof_comments.fp_conflict(path, clause))

    def conflict_inductive_case(self, path, lit, ref_pos, ref_neg):
        return self.log(path, proof_comments.fp_branch(path, lit))

    def failed_literal(self, path, lit, conflict, trail, reason):
        # Skips the filter in log: the first-child test doesn't apply to a failed literal.
        lemma = FailedLitLemma([-l for l in path] + [-lit])
        lemma.deps = failed_literals_in_cone(conflict, trail, reason)
        self.lemmas.append((proof_comments.fp_failed_literal(path, lit, conflict), written(path) + [-lit], lemma))
        return lemma

    def view_refutation_clause(self, refutation):
        return refutation

    def export_proof(self, refutation, proof):
        proof.write(proof_comments.FAILED_PATHS_HEADER)
        for comment, clause, lemma in self.lemmas:
            if lemma is not None and not lemma.used:
                continue  # no conflict needs this failed literal
            proof.write(comment)
            proof.write(" ".join([str(lit) for lit in clause] + ["0"]) + "\n")

    def skipped_resolution_rate(self):
        # dummy value for failed path solver
        return 0.0


if __name__ == "__main__":
    main(FailedPaths)
