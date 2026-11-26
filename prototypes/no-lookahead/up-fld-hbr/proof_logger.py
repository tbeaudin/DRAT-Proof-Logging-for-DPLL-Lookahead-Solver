"""
Defines the interface used by the DPLL skeleton for building proofs (DRAT, or LRAT for
resolution refutation): the one of
../up-fld/proof_logger.py, plus hyper_binary for the clauses learned by hyper binary resolution.
"""

from dataclasses import dataclass
from typing import Any, Optional, Protocol, TextIO, Union

"""
We introduce the concept of a "refutation". Given the formula G and a partial assignment T, 
a refutation, informally, is a "proof" of why G is FALSE under the assignment T.
"""

"""
Defines the sum type Reason, which represents the "reason" why a particular literal has been learned. 
It has two constructors:
    1. UnitProp(reason clause): represents a literal learned by unit propagation.

    2. FailedLit(refutation): represents a literal l learned by failed literal detection; 
    If l was learned under the assignment T, then refutation is a proof that T and -l falsifies the formula. 
    So, this acts as a reason for knowing l under T.

Reason could also be None, which represents decision literals which don't have a "reason" for being true.
"""
@dataclass(frozen=True)
class UnitProp:
    clause: list


@dataclass(frozen=True)
class FailedLit:
    refutation: Any


Reason = Optional[Union[UnitProp, FailedLit]]


class HbrLemma(list):
    """A clause learned by hyper binary resolution (see ProofLogger.hyper_binary).
    An HBRLemma has the form HBRLemma{clause, deps, used}:
        `clause` is the globally valid HBR lemma 
        `deps` is a list of HBRLemmas that the derivation of `clause` depends on 
        `used` tracks whether this HBRLemma may appear in the proof
    """

    def __init__(self, clause):
        super().__init__(clause)
        self.deps: list["HbrLemma"] = []
        self.used = False

    def mark_used(self):
        stack = [self]
        while stack:
            lemma = stack.pop()
            if not lemma.used:
                lemma.used = True
                stack.extend(lemma.deps)


class ProofLogger(Protocol):
    def conflict_base_case(self, path: list, clause: list, trail: list, reason: dict[int, Reason]) -> Any:
        """The decisions on `path`, extended by unit propagation, falsify
        `clause` (a clause of the formula).

        `trail` lists the true literals in the order they were assigned, and
        `reason` maps each of them to why it holds: None for a decision,
        UnitProp(reason clause) if it was learned by unit propagation, or
        FailedLit(refutation) if it was learned by failed literal detection.

        Returns a refutation for `path`."""
        ...

    def conflict_inductive_case(self, path: list, lit: int, ref_pos: Any, ref_neg: Any) -> Any:
        """Both children of `path` (path + lit and path + -lit) were refuted:
        combine their refutations into one for `path`."""
        ...

    def failed_literal(self, path: list, lit: int, conflict: list, trail: list, reason: dict[int, Reason]) -> Any:
        """Unit propagating the current assignment with the probed literal `lit`
        falsifies `conflict` (a clause of the formula), so -lit holds under `path`.

        `trail` and `reason` are as in `conflict_base_case`, with `lit` recorded as
        a decision.

        Returns a refutation for path + [lit]."""
        ...

    def hyper_binary(self, path: list, lit: int, x: int, trail: list, reason: dict[int, Reason]) -> HbrLemma:
        """Probing `lit` under `path` (unit propagating the current assignment with `lit`, which
        didn't fail) forced `x` through reason[x], a clause with at least two literals the probe
        falsified. So -lit | x holds under the current assignment (see dpll_skeleton.py).

        `trail` and `reason` are as in `failed_literal`, with `lit` recorded as a decision.

        Returns the clause to learn, as an HbrLemma: it contains -lit and x, and its other literals
        are false under the current assignment. The solver then propagates with it like any
        clause of the formula (as UnitProp(lemma)). The logger keeps the HbrLemma object in the
        order it was learned and, at export, writes it only if `lemma.used`, in that same
        position: it is RUP with respect to the formula and the used lemmas before it."""
        ...

    def view_refutation_clause(self, refutation):
        """Given a refutation of the formula under the ambient partial assignment `path`, 
        returns the conrete clause which is redundant with respect to the formula and is 
        falsified by `path`. 
        """
        ...

    def export_proof(self, refutation: Optional[Any], proof: TextIO) -> None:
        """Write a proof to `proof` from what was logged during the search: DRAT for failed
        paths, LRAT for resolution refutation.
        `refutation` is the one returned for the root, or None if SAT."""
        ...

    def skipped_resolution_rate(self):
        """The fraction of `conflict_inductive_case` calls so far that reused a
        child's refutation instead of creating a new one (0 if there were none)."""
        ...
