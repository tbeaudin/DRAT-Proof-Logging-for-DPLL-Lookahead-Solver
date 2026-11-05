"""
The proof logging interface shared by the no-lookahead DPLL solvers with unit
propagation.

The DPLL solver skeleton uses this interface when it reaches a conflict:
    1. `conflict_base_case`: called when unit prop derives a conflict 
    2. `conflict_inductive_case`: called when both branches on a decision variable fail

Both functions return a "refutation", which is to be thought of as evidence demonstrating that
formula under the current partial assignment is UNSAT.

The solver's lookahead also uses it when a probed literal fails:
    3. `failed_literal`: called when unit prop on a probed literal derives a conflict

This function returns the clause that justifies the literal's negation.

Each solver's dpll.py implements this interface with a class of its own, and
hands that class to dpll_skeleton.main.
"""

from typing import Any, Optional, Protocol, TextIO


class ProofLogger(Protocol):
    def conflict_base_case(self, path: list, clause: list, trail: list, reason: dict) -> Any:
        """The decisions on `path`, extended by unit propagation, falsify
        `clause` (a clause of the formula).

        `trail` lists the true literals in the order they were assigned, and
        `reason` maps each of them to the clause that forced it, or None for a
        decision. That clause is one of the formula, or for the negation of a
        failed literal, the one returned by `failed_literal`.

        Returns a refutation for `path`."""

    def conflict_inductive_case(self, path: list, lit: int, ref_pos: Any, ref_neg: Any) -> Any:
        """Both children of `path` (path + lit and path + -lit) were refuted:
        combine their refutations into one for `path`."""

    def failed_literal(self, path: list, lit: int, conflict: list, trail: list, reason: dict) -> list:
        """Unit propagating the current assignment with the probed literal `lit`
        falsifies `conflict` (a clause of the formula), so -lit holds under `path`.

        `trail` and `reason` are as in `conflict_base_case`, with `lit` recorded as
        a decision.

        Returns a clause containing -lit that is false apart from -lit under the
        current assignment; the skeleton records it as the reason for -lit."""

    def export_proof(self, refutation: Optional[Any], proof: TextIO) -> None:
        """Write a DRAT proof to `proof` from what was logged during the search.
        `refutation` is the one returned for the root, or None if SAT."""

    def skipped_resolution_rate(self):
        """The fraction of `conflict_inductive_case` calls so far that reused a
        child's refutation instead of creating a new one (0 if there were none)."""
