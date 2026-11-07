#!/usr/bin/env python3
"""
DPLL solver: resolution refutation with unit propagation

Given a formula G and a non-failing partial assignment tau, the solver either extends tau to a satisfying assignment for G or
produces a resolution proof of a clause C from G such that C | tau is the empty clause. At the top level, tau is empty, so
a resolution proof of the empty clause is produced from G if G is UNSAT.

Each logged clause is RUP, so it is also valid DRAT: the logged clauses are precisely the resolvents from the resolution
proof of Bottom from the original formula G. So:
  * Leaf resolvent case: if the resolvent C is produced by resolving D and E on variable p, where D and E are clauses in G, then negating C falsifies
    either D or E. So, C is RUP.
  * Node resolvent case: if the resolvent C is produced by resolving D and E on variable p, where D and E are RUP, then negating C again
    falsifies either D or E. So, C is RUP.

The search itself is the shared skeleton in ../dpll_skeleton.py; this file only implements the ProofLogger interface
(../proof_logger.py): how the conflict found by unit propagation is turned into a proof leaf, how the proof tree is
built at a branch where both sides fail, and how the tree is written out as DRAT.

Command line (the interface every logger implements, see benchmark/README):

    python dpll.py FORMULA.cnf [PROOF.drat]

    stdout   s SATISFIABLE / s UNSATISFIABLE   (SAT competition format)
             v <model> 0                      (SAT only)
             c solve-time <seconds>           (solving time, excluding startup)
             c skipped-resolution-rate <frac> (see ProofLogger.skipped_resolution_rate)
    exit     10 = SAT, 20 = UNSAT
    PROOF    DRAT proof; written for SAT formulas too (the failed branches),
             so it also measures search effort. Omit it to skip logging.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from dpll_skeleton import main
from proof_logger import FailedLit, ProofLogger, UnitProp


class ProofNode:
    """Represents a node in the resolution proof tree."""
    def __init__(self, clause, parent1=None, parent2=None, pivot=None, derived=False):
        self.clause = tuple(sorted(set(clause)))
        # True if the clause was derived by resolution, False if it is a clause of the formula.
        # Not implied by the parents: analyze drops the formula clauses it resolves with.
        self.derived = derived
        self.parent1 = parent1
        self.parent2 = parent2
        self.pivot = pivot


def reason_clause(r):
    """The clause behind a non-decision Reason: the formula clause for UnitProp, or
    the clause of the failed literal's ProofNode for FailedLit."""
    if isinstance(r, UnitProp):
        return r.clause
    if isinstance(r, FailedLit):
        return r.refutation.clause
    raise TypeError(f"not a propagation reason: {r!r}")


def analyze(logger, conflict, trail, reason):
    """Resolve the conflict clause with the reasons of propagated literals, latest
    first, until only negated decisions remain. The result C has C | tau empty.

    Each step is a resolution on a propagated variable; the final clause is RUP
    (it is derived by trivial resolution from G), so only it needs logging.
    """
    C = ProofNode(clause=conflict)
    for lit in reversed(trail):
        R = reason[lit]
        C_view = logger.view_refutation_clause(C)
        if R is not None and -lit in C_view:
            resolvent = (set(C_view) - {-lit}) | (set(reason_clause(R)) - {lit})
            if isinstance(R, UnitProp):
                C = ProofNode(clause=resolvent, parent1=C.parent1, parent2=C.parent2, derived=True)
            elif isinstance(R, FailedLit):
                C = ProofNode(clause=resolvent, parent1=C, parent2=R.refutation, derived=True)
            else: 
                raise TypeError(f"not a propagation reason: {R!r}")
    return C


class ResolutionRefutation(ProofLogger):
    """
    A ProofLogger (see ../proof_logger.py) that builds a resolution proof tree.
    The refutation of a branch tau is a ProofNode whose clause C is derived from G by resolution, with C | tau the
    empty clause. C mentions only decision literals, so the branching logic is unchanged.
    """

    def __init__(self):
        self.inductive_calls = 0  # calls to conflict_inductive_case
        self.skipped = 0          # of those, how many reused a child's node

    def conflict_base_case(self, path, clause, trail, reason):
        # No decisions involved: the conflict clause itself is the proof leaf
        if all(reason[l] is None for l in trail) and not path:
            return ProofNode(clause=clause)
        return analyze(self, clause, trail, reason)

    def conflict_inductive_case(self, path, p, node_pos, node_neg):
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
        return ProofNode(clause=resolvent, parent1=node_pos, parent2=node_neg, pivot=p, derived=True)

    def failed_literal(self, path, lit, conflict, trail, reason):
        return self.conflict_base_case(path + [lit], conflict, trail, reason)

    def view_refutation_clause(self, refutation):
        if refutation is None:
            raise ValueError("cannot view clause of an empty refutation")
        return refutation.clause

    def export_proof(self, proof_root, proof_file):
        """
        Traverses the proof resolution proof tree and writes the derived resolution steps
        to a DRAT proof file format.
        """
        if proof_root is None:  # SAT: no refutation to write
            return

        # Root is an input clause (G contains the empty clause): emit the empty clause explicitly
        if not proof_root.derived:
            proof_file.write("0\n")
            return

        nodes = linearize_resolution_proof_tree(proof_root)

        for node in nodes:
            # Input leaves are already in the CNF formula; DRAT only records derived steps
            if not node.derived:
                continue

            # Format clause as space-separated literals terminated by 0
            clause_str = " ".join(str(lit) for lit in node.clause) + " 0\n"
            proof_file.write(clause_str)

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
