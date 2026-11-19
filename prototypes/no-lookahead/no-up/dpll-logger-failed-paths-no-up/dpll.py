#!/usr/bin/env python3
"""
DPLL solver: failed paths, without unit propagation.

Plain backtracking search: branch on the variables in a fixed order, and stop a
branch as soon as some clause has every literal falsified by the decisions.
When a branch is found UNSAT, the solver logs the negation of the decision
literals on the current path, unless that branch is the second child tried at
its parent. For example, with decisions v1=1, v2=0, v3=1 it logs

    -1 -3 0

The negation of the path would be -1 2 -3; the 2 is left out because v2=0 is a second
branch: the first branch's lemma -1 -2, written before, forces v2=0 once v1=1, so
the checker recovers it by unit propagation (see written).

Each logged clause is RUP, so the proof is valid DRAT:
  * conflict leaf: the path itself falsifies a clause of the formula, so
    asserting the path literals gives a conflict immediately;
  * inner node: the first child's clause (for path + x) was logged before it,
    so under the path literals it forces -x. That puts the checker on the
    second child's path, which unit propagation refutes in the same way, so
    the second child's clause never needs to be written.
The root logs the empty clause "0", which completes the proof.

The search itself is the shared skeleton in ../dpll_skeleton.py; this file only
implements the ProofLogger interface (../proof_logger.py): what is logged at
a conflict leaf and at an inner node, and how it is written out.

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


def written(path):
    """The clause written for a refuted node at `path`: the negations of its first-branch
    (positive) decisions only. A negative decision -x is always the second child of x, whose
    lemma (the negated first-branch decisions above it, and -x) was written before anything in
    this subtree: given the positive decisions it forces -x, so the checker gets the whole path
    back by unit propagation, and -(-x) would be a redundant literal."""
    return [-d for d in path if d > 0]


class FailedPaths:
    """A ProofLogger (see ../proof_logger.py) that logs the root and each failed
    path that was tried first at its parent."""

    def __init__(self):
        # (comment, clause written, Lemma or None) of each logged clause, in the order derived
        self.lemmas = []

    def log(self, path, comment):
        # Negation of the branching literals on this path.
        lemma = [-lit for lit in path]
        # The skeleton tries x before -x, so a positive last literal means this
        # was the first child tried; the second child follows by unit propagation.
        if not path or path[-1] > 0:
            self.lemmas.append((comment, written(path), None))
        return lemma

    def conflict_base_case(self, path, clause):
        return self.log(path, proof_comments.fp_conflict(path, clause))

    def conflict_inductive_case(self, path, lit, ref_pos, ref_neg):
        return self.log(path, proof_comments.fp_branch(path, lit))

    def export_proof(self, refutation, proof):
        # The logged clauses are the proof; for SAT formulas they are the failed
        # branches that were tried first.
        proof.write(proof_comments.FAILED_PATHS_HEADER)
        for comment, clause, _ in self.lemmas:
            proof.write(comment)
            proof.write(" ".join([str(lit) for lit in clause] + ["0"]) + "\n")

    def skipped_resolution_rate(self):
        # Every inner node logs a new lemma: nothing is ever skipped.
        return 0.0


if __name__ == "__main__":
    main(FailedPaths)
