#!/usr/bin/env python3
"""
DPLL solver: resolution refutation, with failed literal detection and hyper binary resolution.

It is ../../up-fld/dpll-logger-resolution-refutation-up-fld plus the clauses learned by hyper
binary resolution (see ../dpll_skeleton.py): a lemma is D = analyze(reason of x), which stops at
failed literals' negations as every analysis here does, so it is derived from clauses the checker
has. The lemmas the proof needs are written first, in the order learned, then the proof tree:
those the derivation of a kept clause goes through (hbr_in_cone): a conflict at a search node,
the probe of a failed literal whose refutation is used, and the lemmas these need in turn.

Given a formula G and a non-failing partial assignment tau, the solver either extends tau to a
satisfying assignment for G or produces a resolution proof of a clause C from G such that C | tau
is the empty clause. At the top level, tau is empty, so a resolution proof of the empty clause is
produced from G if G is UNSAT.

A failed literal is treated as an implicit branch whose `lit` side was closed at once by its
refutation F:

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
used at most once, so the proof is a tree. (Resolving with F wherever an analysis passes
through -lit instead would make F a parent of many nodes, and the export would write F, and
what it depends on, once per use.)

Each clause written is RUP: an analysis result is derived from G by trivial resolution, with
the failed literals' negations playing the part of decisions. A closing step resolves F with the
node's refutation D, which is written before it; F itself isn't written. The closing step is
still RUP: under its negation D forces lit, and F, being derived by trivial resolution, is
RUP, so unit propagation from lit reaches F's conflict. The close is F's only use, so the proof
never needs F, which halves what each failed literal costs it.

Command line: see ../../up-fld/dpll-logger-resolution-refutation-up-fld/dpll.py.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from dpll_skeleton import main
from proof_logger import FailedLit, HbrLemma, ProofLogger, UnitProp
import proof_comments


class ProofNode:
    """A clause with the resolution proof that derives it. `derived` is False for a clause of
    the formula (never written), True for one derived by resolution (written, after
    `comment`, unless `written` is False: a failed literal's refutation, see close)."""

    def __init__(self, clause, parent1=None, parent2=None, derived=False):
        self.clause = tuple(sorted(set(clause)))
        self.derived = derived
        self.parent1 = parent1
        self.parent2 = parent2
        self.comment = None  # the line written before the clause (see ../../proof_comments.py)
        self.written = True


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


def hbr_in_cone(clause, trail, reason, deps, xs):
    """The hyper binary lemmas the derivation of a clause from the conflict on `clause` needs:
    analyze resolves with the reasons of exactly this cone (see the failed paths logger's
    lemmas_in_cone), stopping at decisions and failed literals' negations, so a RUP check
    replays it. A hyper binary lemma used forwards (as the reason of its own x, xs[id]) is the
    probe that learned it, which unit propagation replays below that node, where alone the
    solver uses it: only what that probe needed (deps[id]) is needed then."""
    found = [clause] if isinstance(clause, HbrLemma) else []
    lits = set(clause)
    for l in reversed(trail):
        if -l in lits:
            r = reason[l]
            if isinstance(r, UnitProp):
                lits.update(r.clause)
                if isinstance(r.clause, HbrLemma):
                    if xs[id(r.clause)] == l:
                        found.extend(deps[id(r.clause)])
                    else:
                        found.append(r.clause)
    return found


class ResolutionRefutation(ProofLogger):
    """A ProofLogger (see ../proof_logger.py) that builds a resolution proof tree, resolving
    each failed literal's refutation once, when the node that found it is refuted."""

    def __init__(self):
        self.inductive_calls = 0  # calls to conflict_inductive_case
        self.skipped = 0          # of those, how many reused a child's node
        self.pending = {}         # tuple(path) -> [(lit, F)] of the node's failed literals, oldest first
        self.lemmas = []          # (comment, lemma) of each hyper binary lemma, as learned
        # Which hyper binary lemmas the proof needs, by id(lemma): the ones the derivation of a
        # clause it keeps goes through (hbr_in_cone). The skeleton's HbrLemma.used marks the
        # lemmas of every failed literal's probe, even when its refutation is never used.
        self.deps = {}            # id(lemma) -> the lemmas its own derivation needs
        self.xs = {}              # id(lemma) -> its x
        self.needed = set()

    def need(self, lemmas):
        stack = list(lemmas)
        while stack:
            lemma = stack.pop()
            if id(lemma) not in self.needed:
                self.needed.add(id(lemma))
                stack.extend(self.deps[id(lemma)])

    def close(self, path, node):
        """`node` is the final refutation of `path`: resolve away the node's failed literals."""
        for lit, F in reversed(self.pending.pop(tuple(path), [])):
            if lit in node.clause:   # the subtree used -lit
                resolvent = (set(F.clause) - {-lit}) | (set(node.clause) - {lit})
                # F is needed to compute the resolvent, but not in the proof: the resolvent is RUP
                # without it (node forces lit, and unit propagation from lit replays F's analysis).
                # This close is F's only use: analyze stops at failed literals, and F is pending
                # only if it has -lit, so it's never a node's refutation itself.
                F.written = False
                self.need(F.hbr)   # the close's RUP check replays F's analysis
                node = ProofNode(clause=resolvent, parent1=F, parent2=node, derived=True)
                node.comment = proof_comments.rr_close(len(path), lit)
        return node

    def conflict_base_case(self, path, clause, trail, reason):
        # No decisions involved: the conflict clause itself is the proof leaf
        if all(reason[l] is None for l in trail) and not path:
            return ProofNode(clause=clause)
        node = analyze(clause, trail, reason)
        node.comment = proof_comments.rr_conflict(path)
        self.need(hbr_in_cone(clause, trail, reason, self.deps, self.xs))
        return node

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
        node = ProofNode(clause=resolvent, parent1=node_pos, parent2=node_neg, derived=True)
        node.comment = proof_comments.rr_branch(len(path), p)
        return node

    def failed_literal(self, path, lit, conflict, trail, reason):
        # conflict_base_case(path + [lit], ...), which always analyzes: path + [lit] isn't empty
        F = analyze(conflict, trail, reason)
        F.comment = proof_comments.rr_failed_literal(len(path), lit)
        F.hbr = hbr_in_cone(conflict, trail, reason, self.deps, self.xs)
        # The skeleton assigns -lit only if F mentions it; otherwise F refutes `path` itself.
        if -lit in F.clause:
            self.pending.setdefault(tuple(path), []).append((lit, F))   # needed if it's closed
        else:
            self.need(F.hbr)
        return F

    def hyper_binary(self, path, lit, x, trail, reason):
        D = HbrLemma(analyze(reason[x].clause, trail, reason).clause)
        self.deps[id(D)] = hbr_in_cone(reason[x].clause, trail, reason, self.deps, self.xs)
        self.xs[id(D)] = x
        self.lemmas.append((proof_comments.rr_hyper_binary(len(path), lit, x), D))
        return D

    def view_refutation_clause(self, refutation):
        if refutation is None:
            raise ValueError("cannot view clause of an empty refutation")
        return refutation.clause

    def export_proof(self, proof_root, proof_file):
        """Close the root (which may need more hyper binary lemmas), write the hyper binary lemmas
        the proof needs, then write the derived clauses of the proof tree, parents first."""
        proof_file.write(proof_comments.RESOLUTION_HEADER)
        if proof_root is not None:
            proof_root = self.close([], proof_root)
        for comment, clause in self.lemmas:
            if id(clause) in self.needed:
                proof_file.write(comment)
                proof_file.write(" ".join(str(lit) for lit in clause) + " 0\n")
        if proof_root is None:  # SAT: no refutation to write
            return

        # Root is an input clause (G contains the empty clause): emit the empty clause explicitly
        if not proof_root.derived:
            proof_file.write(proof_comments.EMPTY_CLAUSE)
            proof_file.write("0\n")
            return

        for node in linearize_resolution_proof_tree(proof_root):
            # Input leaves are already in the CNF formula; DRAT only records derived steps
            if node.derived and node.written:
                proof_file.write(node.comment)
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
