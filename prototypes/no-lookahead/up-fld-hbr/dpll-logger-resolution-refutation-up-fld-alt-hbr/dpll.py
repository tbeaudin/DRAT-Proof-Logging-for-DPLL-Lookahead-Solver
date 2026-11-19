#!/usr/bin/env python3
"""
DPLL solver: resolution refutation, with each failed literal resolved once, at its node.

Like ../dpll-logger-resolution-refutation-up-fld, the solver either finds a model or produces a
resolution proof of a clause C from G with C | tau the empty clause, for every refuted node tau.
The difference is how a failed literal enters the proof.

There, the failed literal's refutation F is the reason for -lit, and every conflict analysis in
the subtree that passes through -lit resolves with F. F becomes a parent of many nodes, and the
export, which doesn't remember what it wrote, writes F (and what F depends on) once per use.

Here a failed literal is treated as an implicit branch whose `lit` side was closed at once by F:

  - Conflict analysis treats -lit as a decision: it stops there, so the clauses of the subtree
    keep the literal `lit` instead of being resolved with F.
  - The node remembers (lit, F) for each of its failed literals.
  - When the node's refutation D is final, it is resolved with F on `lit`, newest failed
    literal first, skipping any F whose literal D doesn't contain. An earlier failed literal's
    refutation can contain a later one's literal only the other way around (F_j may mention
    the earlier lit_i, as -lit_i was assigned when lit_j was probed), so newest first removes
    every one of them.

A node's refutation is final when its parent combines it with its sibling's (in
conflict_inductive_case, before anything else) or, for the root, at export. Every F is then
used at most once, so the proof is a tree again.

Each clause written is RUP: an analysis result is derived from G by trivial resolution, with
the failed literals' negations playing the part of decisions, and a closing step resolves two
clauses written before it.

Command line: see ../dpll-logger-resolution-refutation-up-fld/dpll.py.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from dpll_skeleton import main
from proof_logger import FailedLit, Lemma, ProofLogger, UnitProp


class ProofNode:
    """A clause with the resolution proof that derives it: see
    ../dpll-logger-resolution-refutation-up-fld/dpll.py."""

    def __init__(self, clause, parent1=None, parent2=None, derived=False):
        self.clause = tuple(sorted(set(clause)))
        self.derived = derived
        self.parent1 = parent1
        self.parent2 = parent2


def analyze(conflict, trail, reason):
    """Resolve the conflict clause with the reasons of propagated literals, latest first, until
    only negated decisions remain. The negation of a failed literal counts as a decision, so
    its literal stays in the clause until the node that found it closes it (see close).

    Every step resolves with a clause of the formula, so the result is RUP and is the only
    clause that needs logging.
    """
    C = ProofNode(clause=conflict)
    for lit in reversed(trail):
        R = reason[lit]
        if R is None or isinstance(R, FailedLit) or -lit not in C.clause:
            continue  # a decision, a failed literal's negation, or not in the clause
        if not isinstance(R, UnitProp):
            raise TypeError(f"not a propagation reason: {R!r}")
        resolvent = (set(C.clause) - {-lit}) | (set(R.clause) - {lit})
        C = ProofNode(clause=resolvent, derived=True)
    return C


class ResolutionRefutation(ProofLogger):
    """A ProofLogger (see ../proof_logger.py) that builds a resolution proof tree, resolving
    each failed literal's refutation once, when the node that found it is refuted."""

    def __init__(self):
        self.inductive_calls = 0  # calls to conflict_inductive_case
        self.skipped = 0          # of those, how many reused a child's node
        self.pending = {}         # tuple(path) -> [(lit, F)] of the node's failed literals, oldest first
        self.lemmas = []          # the hyper binary lemmas, as written

    def close(self, path, node):
        """`node` is the final refutation of `path`: resolve away the node's failed literals."""
        for lit, F in reversed(self.pending.pop(tuple(path), [])):
            if lit in node.clause:   # the subtree used -lit
                resolvent = (set(F.clause) - {-lit}) | (set(node.clause) - {lit})
                node = ProofNode(clause=resolvent, parent1=F, parent2=node, derived=True)
        return node

    def conflict_base_case(self, path, clause, trail, reason):
        # No decisions involved: the conflict clause itself is the proof leaf
        if all(reason[l] is None for l in trail) and not path:
            return ProofNode(clause=clause)
        return analyze(clause, trail, reason)

    def conflict_inductive_case(self, path, p, node_pos, node_neg):
        node_pos = self.close(path + [p], node_pos)
        node_neg = self.close(path + [-p], node_neg)
        self.inductive_calls += 1
        # If the sub-proof doesn't use ~p, it's valid for tau alone
        if -p not in node_pos.clause:
            self.skipped += 1
            return node_pos

        # If the sub-proof doesn't use p, it's valid for tau alone
        if p not in node_neg.clause:
            self.skipped += 1
            return node_neg

        resolvent = sorted((set(node_pos.clause) - {-p}) | (set(node_neg.clause) - {p}))
        return ProofNode(clause=resolvent, parent1=node_pos, parent2=node_neg, derived=True)

    def failed_literal(self, path, lit, conflict, trail, reason):
        F = self.conflict_base_case(path + [lit], conflict, trail, reason)
        # The skeleton assigns -lit only if F mentions it; otherwise F refutes `path` itself.
        if -lit in F.clause:
            self.pending.setdefault(tuple(path), []).append((lit, F))
        return F

    def hyper_binary(self, path, lit, x, trail, reason):
        D = Lemma(analyze(reason[x].clause, trail, reason).clause)
        self.lemmas.append(D)
        return D

    def view_refutation_clause(self, refutation):
        if refutation is None:
            raise ValueError("cannot view clause of an empty refutation")
        return refutation.clause

    def export_proof(self, proof_root, proof_file):
        """Write the used hyper binary lemmas (see ../dpll_skeleton.py), then close the root and
        write the derived clauses of the proof tree, parents first."""
        for clause in self.lemmas:
            if clause.used:
                proof_file.write(" ".join(str(lit) for lit in clause) + " 0\n")
        if proof_root is None:  # SAT: no refutation to write
            return
        proof_root = self.close([], proof_root)

        # Root is an input clause (G contains the empty clause): emit the empty clause explicitly
        if not proof_root.derived:
            proof_file.write("0\n")
            return

        for node in linearize_resolution_proof_tree(proof_root):
            # Input leaves are already in the CNF formula; DRAT only records derived steps
            if node.derived:
                proof_file.write(" ".join(str(lit) for lit in node.clause) + " 0\n")

    def skipped_resolution_rate(self):
        return self.skipped / self.inductive_calls if self.inductive_calls else 0.0


def linearize_resolution_proof_tree(root_node):
    """Topologically sorts the resolution proof tree using post-order DFS traversal."""
    order = []

    def dfs(node):
        if node is None:
            return
        dfs(node.parent1)
        dfs(node.parent2)
        order.append(node)

    dfs(root_node)
    return order


if __name__ == "__main__":
    main(ResolutionRefutation)
