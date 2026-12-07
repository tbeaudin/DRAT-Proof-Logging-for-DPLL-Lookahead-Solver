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

The proof is written in LRAT: each clause with an ID and, as hints, the clauses unit
propagation goes through to refute its negation (see export_proof). The formula's clauses are
numbered 1, 2, ... in the order of the file, so the logger is told the formula before the
search (see dpll below). The needed lemmas come next, numbered in the order learned, then the
proof tree's clauses.

Each clause written is RUP, with these hints: an analysis result is derived from G by trivial
resolution, with the failed literals' negations playing the part of decisions, and its hints
are the reason clauses it was resolved with, in trail order, then the conflict clause. A
lemma is an analysis result too, from the reason of x, with its hints recorded when it is
learned. A reason clause may itself be a lemma learned before, and the logger marks needed
every lemma an analysis goes through (hbr_in_cone, whose walk is analyze's), so every hint
names a clause written before. Only the needed lemmas are written, so a lemma's ID isn't known until export: an
analysis names it by a provisional ID, the formula's last clause ID + 1 + its number in the
order learned (see hyper_binary), which export maps to the ID written (see lrat_id). A
resolvent's hints are its two parents. A closing step resolves F with the node's refutation D,
which is written before it; F itself isn't written. The closing step is still RUP: under its
negation D forces lit, and F, being derived by trivial resolution, is RUP, so unit propagation
from lit reaches F's conflict. Its hints are D, then F's own hints in place of F. The close is
F's only use, so the proof never needs F, which halves what each failed literal costs it.

Command line (the interface every logger implements, see benchmark/README):

    python dpll.py FORMULA.cnf [PROOF.lrat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
             c skipped-resolution-rate <frac> (see ProofLogger.skipped_resolution_rate)
    exit     10 = SAT, 20 = UNSAT
    PROOF    LRAT proof, each lemma after a comment saying why it was logged (see
             ../../proof_comments.py). Omit it to skip logging. Check it with
             lrat-trim FORMULA.cnf PROOF.lrat.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import dpll_skeleton
import dpll_cli  # importable once dpll_skeleton has put its folder on the path
from proof_logger import FailedLit, HbrLemma, ProofLogger, UnitProp
import proof_comments


class ProofNode:
    """A clause with the resolution proof that derives it. `derived` is False for a clause of
    the formula (never written), True for one derived by resolution (written, after
    `comment`, unless `written` is False: a failed literal's refutation, see close).

    `id` is the clause's LRAT ID: its number in the formula (or a lemma's provisional ID, see
    hyper_binary) if it isn't derived, else given when it's written. `hints` are the clauses an
    analysis result was resolved from (see analyze); a node with parents has its hints from them
    (see lrat_hints)."""

    def __init__(self, clause, parent1=None, parent2=None, derived=False, id=None, hints=()):
        self.clause = tuple(sorted(set(clause)))
        self.derived = derived
        self.parent1 = parent1
        self.parent2 = parent2
        self.comment = None  # the line written before the clause (see ../../proof_comments.py)
        self.written = True
        self.id = id
        self.hints = list(hints)


def analyze(conflict, trail, reason, clause_id):
    """Resolve the conflict clause with the reasons of propagated literals, latest first, until
    only negated decisions remain. The negation of a failed literal counts as a decision, so
    its literal stays in the clause until the node that found it closes it (see close).

    Every step resolves with a clause of the formula or a lemma, so the result is RUP and is the
    only clause that needs logging. Its LRAT hints are the reasons resolved with, in trail order
    (under the result's negation, each forces its literal in turn), then the conflict clause,
    which they falsify. `clause_id` gives a clause's ID.
    """
    C = ProofNode(clause=conflict, id=clause_id(conflict))
    used = []  # the reasons resolved with, latest first
    for lit in reversed(trail):
        R = reason[lit]
        if R is None or isinstance(R, FailedLit) or -lit not in C.clause:
            continue  # a decision, a failed literal's negation, or not in the clause
        if not isinstance(R, UnitProp):
            raise TypeError(f"not a propagation reason: {R!r}")
        resolvent = (set(C.clause) - {-lit}) | (set(R.clause) - {lit})
        used.append(clause_id(R.clause))
        C = ProofNode(clause=resolvent, derived=True)
    if C.derived:
        C.hints = used[::-1] + [clause_id(conflict)]
    return C


def hbr_in_cone(clause, trail, reason):
    """The hyper binary lemmas the derivation of a clause from the conflict on `clause` needs:
    analyze resolves with the reasons of exactly this cone (see the failed paths logger's
    lemmas_in_cone), stopping at decisions and failed literals' negations, so these are exactly
    the lemmas its LRAT hints name. Each must be written, even one used as the reason of its own
    x (where a RUP check could replay the probe that learned it instead): an LRAT hint names a
    clause by ID. What a lemma needs in turn (its deps) is added by need()."""
    found = [clause] if isinstance(clause, HbrLemma) else []
    lits = set(clause)
    for l in reversed(trail):
        if -l in lits:
            r = reason[l]
            if isinstance(r, UnitProp):
                lits.update(r.clause)
                if isinstance(r.clause, HbrLemma):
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
        self.deps = {}            # id(lemma) -> the lemmas its own derivation needs
        self.needed = set()
        self.ids = {}             # id() of each formula clause -> its LRAT ID (see set_formula)
        self.nclauses = 0

    def set_formula(self, clauses):
        """Number the formula's clauses as LRAT does: 1, 2, ... in order. The search hands the
        logger these very clause objects (as conflicts and reasons), so they're told apart by
        identity, which keeps repeated clauses apart too."""
        self.ids = {id(clause): i for i, clause in enumerate(clauses, 1)}
        self.nclauses = len(clauses)

    def clause_id(self, clause):
        return self.ids[id(clause)]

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
                node.comment = proof_comments.rr_close_lrat(len(path), lit)
        return node

    def conflict_base_case(self, path, clause, trail, reason):
        # No decisions involved: the conflict clause itself is the proof leaf
        if all(reason[l] is None for l in trail) and not path:
            return ProofNode(clause=clause, id=self.clause_id(clause))
        node = analyze(clause, trail, reason, self.clause_id)
        node.comment = proof_comments.rr_conflict(path)
        self.need(hbr_in_cone(clause, trail, reason))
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
        F = analyze(conflict, trail, reason, self.clause_id)
        F.comment = proof_comments.rr_failed_literal(len(path), lit)
        F.hbr = hbr_in_cone(conflict, trail, reason)
        # The skeleton assigns -lit only if F mentions it; otherwise F refutes `path` itself.
        if -lit in F.clause:
            self.pending.setdefault(tuple(path), []).append((lit, F))   # needed if it's closed
        else:
            self.need(F.hbr)
        return F

    def hyper_binary(self, path, lit, x, trail, reason):
        node = analyze(reason[x].clause, trail, reason, self.clause_id)
        D = HbrLemma(node.clause)
        self.ids[id(D)] = self.nclauses + 1 + len(self.lemmas)
        hints = node.hints if node.derived else [node.id]
        self.lemmas.append((proof_comments.rr_hyper_binary(len(path), lit, x), D, hints))
        self.deps[id(D)] = hbr_in_cone(reason[x].clause, trail, reason)
        return D

    def lrat_id(self, id):
        """The ID written for a clause of the formula or a lemma, given its ID or provisional ID
        (see hyper_binary): a lemma's is given when export writes it."""
        return id if id <= self.nclauses else self.lemma_ids[id]

    def view_refutation_clause(self, refutation):
        if refutation is None:
            raise ValueError("cannot view clause of an empty refutation")
        return refutation.clause

    def export_proof(self, proof_root, proof_file):
        """Close the root (which may need more hyper binary lemmas), write the hyper binary lemmas
        the proof needs, then write the derived clauses of the proof tree, parents first."""
        proof_file.write(proof_comments.RESOLUTION_LRAT_HEADER)
        if proof_root is not None:
            proof_root = self.close([], proof_root)
        next_id = self.nclauses + 1
        self.lemma_ids = {}  # provisional ID of each needed lemma -> its ID
        for comment, clause, hints in self.lemmas:
            if id(clause) in self.needed:
                self.lemma_ids[self.clause_id(clause)] = next_id
                proof_file.write(comment)
                proof_file.write(lrat_line(next_id, clause, [self.lrat_id(h) for h in hints]))
                next_id += 1
        if proof_root is None:  # SAT: no refutation to write
            return

        # Root is an input clause (G contains the empty clause): emit the empty clause explicitly,
        # with that clause as its hint
        if not proof_root.derived:
            proof_file.write(proof_comments.EMPTY_CLAUSE)
            proof_file.write(lrat_line(next_id, (), [self.lrat_id(proof_root.id)]))
            return

        for node in linearize_resolution_proof_tree(proof_root):
            # Input leaves are already in the CNF formula or written as lemmas; LRAT only records
            # derived steps
            if node.derived and node.written:
                node.id = next_id
                next_id += 1
                proof_file.write(node.comment)
                proof_file.write(lrat_line(node.id, node.clause, lrat_hints(node, self.lrat_id)))

    def skipped_resolution_rate(self):
        return self.skipped / self.inductive_calls if self.inductive_calls else 0.0


def lrat_line(id, clause, hints):
    return " ".join(str(x) for x in (id, *clause, 0, *hints, 0)) + "\n"


def lrat_hints(node, lrat_id):
    """The hints of a written node, once its parents have IDs.

    An analysis result (no parents) has its own (see analyze), which name lemmas by their
    provisional IDs: `lrat_id` maps them to the IDs written. A resolvent's negation makes one
    parent unit on the pivot and then falsifies the other, so its hints are the parents' IDs, a
    clause of the formula or one written before it. A failed literal's refutation F isn't
    written (see close): in the close's hints its own hints stand in for it, after the node's
    refutation, which forces the literal they start from."""
    if node.parent1 is None:
        return [lrat_id(h) for h in node.hints]
    parents = [p for p in (node.parent1, node.parent2) if p is not None]
    inlined = [p for p in parents if p.derived and not p.written]
    return ([p.id for p in parents if p not in inlined]
            + [h for p in inlined for h in lrat_hints(p, lrat_id)])


def dpll(clauses, logger):
    """The skeleton's search, once the logger knows the formula's clause IDs."""
    logger.set_formula(clauses)
    return dpll_skeleton.dpll(clauses, logger)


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
    dpll_cli.main(dpll, ResolutionRefutation)
