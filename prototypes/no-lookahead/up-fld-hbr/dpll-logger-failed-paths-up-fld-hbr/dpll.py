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
it (through a propagation or a probe that uses it) is logged after it.

Failed literal and hyper binary lemmas are written only if the proof needs them, in their
place: if a conflict at a search node needs them (its cone, see lemmas_in_cone), or a lemma
the proof needs does (the replay of the probe that found it). The skeleton's own marking
(HbrLemma.used) isn't used: it marks the lemmas of every failed literal's probe, including
failed literals no conflict needs, which aren't written.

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
from proof_logger import FailedLit, HbrLemma, ProofLogger, UnitProp


def written(path):
    """The clause written for a refuted node at `path`: the negations of its first-branch
    (positive) decisions only. A negative decision -x is always the second child of x, whose
    lemma (the negated first-branch decisions above it, and -x) was written before anything in
    this subtree: given the positive decisions it forces -x, so the checker gets the whole path
    back by unit propagation, and -(-x) would be a redundant literal."""
    return [-d for d in path if d > 0]


class FailedLitLemma(list):
    """A failed literal's lemma: the negated path and -lit, the refutation the skeleton keeps as
    the reason of -lit."""


def lemmas_in_cone(clause, trail, reason, deps):
    """The failed literal lemmas and hyper binary lemmas the conflict on `clause` needs under the
    assignment (as ../../up-fld/dpll-logger-failed-paths-up-fld's failed_literals_in_cone, which
    explains the cone): the failed literals whose negations end the walk, and the hyper binary
    lemmas it goes through, but only those used backwards. For the reason of a literal x on the
    trail, it's what the replay of the probe that forced x needs.

    A hyper binary lemma -path | -lit | x (`deps` maps it to what its probe's replay needs) only
    adds the backward step, -x to -lit. Forwards, lit to x, it's the probe of lit, which unit
    propagation replays below the node that learned it (the only place the solver uses it), as
    long as the proof has what the probe needed: so a forward use needs the lemma's deps, not the
    lemma. As the conflict, it's needed itself."""
    found = [clause] if isinstance(clause, HbrLemma) else []
    lits = set(clause)
    for l in reversed(trail):
        if -l in lits:
            r = reason[l]
            if isinstance(r, UnitProp):
                lits.update(r.clause)
                if isinstance(r.clause, HbrLemma):
                    if l == r.clause[-1]:   # forwards: it forced its x
                        found.extend(deps[id(r.clause)])
                    else:
                        found.append(r.clause)
            elif isinstance(r, FailedLit):
                found.append(r.refutation)
    return found


class FailedPaths(ProofLogger):
    """A ProofLogger (see ../proof_logger.py) that logs the root, each failed path
    that was tried first at its parent, each failed literal and each hyper binary resolvent."""

    def __init__(self):
        # (comment, clause written, the failed literal or hyper binary lemma, or None) of each
        # logged clause, in the order derived
        self.lemmas = []
        # Which failed literals and hyper binary lemmas the proof needs, by id(lemma). The
        # skeleton's own HbrLemma.used marks a lemma for every probe conflict through it, even of
        # a failed literal that ends up not written; this follows only what written clauses need.
        self.deps = {}       # id(lemma) -> the lemmas its RUP check needs (lemmas_in_cone)
        self.needed = set()  # id(lemma) of the ones the proof needs

    def need(self, lemmas):
        """Some conflict at a search node needs `lemmas`: so do the lemmas they need, transitively."""
        stack = list(lemmas)
        while stack:
            lemma = stack.pop()
            if id(lemma) not in self.needed:
                self.needed.add(id(lemma))
                stack.extend(self.deps[id(lemma)])

    def log(self, path, comment):
        # Negation of the branching literals on this path.
        lemma = [-lit for lit in path]
        # The skeleton tries x before -x, so a positive last literal means this
        # was the first child tried; the second child follows by unit propagation.
        if not path or path[-1] > 0:
            self.lemmas.append((comment, written(path), None))
        return lemma

    def conflict_base_case(self, path, clause, trail, reason):
        # Every conflict at a search node needs its cone, logged or not (see
        # ../../up-fld/dpll-logger-failed-paths-up-fld's failed_literals_in_cone).
        self.need(lemmas_in_cone(clause, trail, reason, self.deps))
        return self.log(path, proof_comments.fp_conflict(path, clause))

    def conflict_inductive_case(self, path, lit, ref_pos, ref_neg):
        return self.log(path, proof_comments.fp_branch(path, lit))

    def failed_literal(self, path, lit, conflict, trail, reason):
        # Skips the filter in log: the first-child test doesn't apply to a failed literal.
        # A list subclass, so id() names it for as long as the reason of -lit holds it.
        lemma = FailedLitLemma([-l for l in path] + [-lit])
        self.deps[id(lemma)] = lemmas_in_cone(conflict, trail, reason, self.deps)   # its probe's replay
        self.lemmas.append((proof_comments.fp_failed_literal(path, lit, conflict), written(path) + [-lit], lemma))
        return lemma

    def hyper_binary(self, path, lit, x, trail, reason):
        lemma = HbrLemma([-l for l in path] + [-lit, x])
        self.deps[id(lemma)] = lemmas_in_cone(reason[x].clause, trail, reason, self.deps)   # replay of the probe up to x
        self.lemmas.append((proof_comments.fp_hyper_binary(path, lit, x), written(path) + [-lit, x], lemma))
        return lemma

    def view_refutation_clause(self, refutation):
        return refutation

    def export_proof(self, refutation, proof):
        proof.write(proof_comments.FAILED_PATHS_HEADER)
        for comment, clause, lemma in self.lemmas:
            if lemma is not None and id(lemma) not in self.needed:
                continue  # no conflict at a search node needs it
            proof.write(comment)
            proof.write(" ".join([str(lit) for lit in clause] + ["0"]) + "\n")

    def skipped_resolution_rate(self):
        # dummy value for failed path solver
        return 0.0


if __name__ == "__main__":
    main(FailedPaths)
