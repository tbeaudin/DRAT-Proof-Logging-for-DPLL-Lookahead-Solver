#!/usr/bin/env python3
"""
DPLL solver: failed paths, with failed literal detection and hyper binary resolution.

It is ../../up-fld/dpll-logger-failed-paths-up-fld plus one kind of lemma: when probing l
under the path learns x by hyper binary resolution (see ../dpll_skeleton.py), it logs

    -path | -l | x

at once, and the solver propagates with it from then on. It's RUP: setting the path
literals, l and -x, unit propagation over what was logged before (the failed literal and
hyper binary lemmas of this node and its ancestors included) recovers the node's assignment,
then replays the probe of l, which forces x: a conflict. Every lemma that later relies on
it (through a propagation or a probe that uses it) is logged after it. Only the hyper binary
lemmas the skeleton marks used are written (see ../dpll_skeleton.py), in their place.

The rest is as in failed paths with failed literal detection:

When a branch is found UNSAT, the solver logs the negation of the decision
literals on the current path, unless that branch is the second child tried at
its parent. For example, with decisions v1=1, v2=0, v3=1 it logs

    -1 -3 0

The negation of the path would be -1 2 -3; the 2 is left out because v2=0 is a second
branch: the first branch's lemma -1 -2, written before, forces v2=0 once v1=1, so
the checker recovers it by unit propagation (see written).

Each logged clause is RUP, so the proof is valid DRAT:
  * conflict leaf: setting the path literals and unit propagating over the
    original clauses and the lemmas logged so far reproduces the conflict;
  * inner node: the first child's clause (for path + x) was logged before it,
    so under the path literals it forces -x. That puts the checker on the
    second child's path, which unit propagation refutes in the same way, so
    the second child's clause never needs to be written;
  * failed literal: if unit propagating the path and a literal l gives a conflict,
    the solver logs the negated path together with -l. Setting the path literals
    and l reproduces the conflict, using the clauses logged so far. This clause
    is always written, since unit propagation can't rediscover a failed literal;
  * hyper binary resolvent: see above.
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
from proof_logger import Lemma, ProofLogger


def written(path):
    """The clause written for a refuted node at `path`: the negations of its first-branch
    (positive) decisions only. A negative decision -x is always the second child of x, whose
    lemma (the negated first-branch decisions above it, and -x) was written before anything in
    this subtree: given the positive decisions it forces -x, so the checker gets the whole path
    back by unit propagation, and -(-x) would be a redundant literal."""
    return [-d for d in path if d > 0]


class FailedPaths(ProofLogger):
    """A ProofLogger (see ../proof_logger.py) that logs the root, each failed path
    that was tried first at its parent, each failed literal and each hyper binary resolvent."""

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

    def conflict_base_case(self, path, clause, trail, reason):
        return self.log(path, proof_comments.fp_conflict(path, clause))

    def conflict_inductive_case(self, path, lit, ref_pos, ref_neg):
        return self.log(path, proof_comments.fp_branch(path, lit))

    def failed_literal(self, path, lit, conflict, trail, reason):
        # Skips the filter in log: the first-child test doesn't apply to a failed literal.
        lemma = [-l for l in path] + [-lit]
        self.lemmas.append((proof_comments.fp_failed_literal(path, lit, conflict), written(path) + [-lit], None))
        return lemma

    def hyper_binary(self, path, lit, x, trail, reason):
        # The solver propagates with the whole clause (so the search doesn't change); the proof
        # gets it without the second-branch decisions, see written.
        lemma = Lemma([-l for l in path] + [-lit, x])
        self.lemmas.append((proof_comments.fp_hyper_binary(path, lit, x), written(path) + [-lit, x], lemma))
        return lemma

    def view_refutation_clause(self, refutation):
        return refutation

    def export_proof(self, refutation, proof):
        proof.write(proof_comments.FAILED_PATHS_HEADER)
        for comment, clause, lemma in self.lemmas:
            if lemma is not None and not lemma.used:
                continue  # no logged clause was derived through it
            proof.write(comment)
            proof.write(" ".join([str(lit) for lit in clause] + ["0"]) + "\n")

    def skipped_resolution_rate(self):
        # dummy value for failed path solver
        return 0.0


if __name__ == "__main__":
    main(FailedPaths)
