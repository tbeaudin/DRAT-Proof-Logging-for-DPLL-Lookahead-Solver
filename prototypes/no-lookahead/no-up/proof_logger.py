"""
The proof logging interface shared by the no-lookahead DPLL solvers without unit
propagation.

The DPLL solver skeleton uses this interface when it reaches a conflict:
    1. `conflict_base_case`: called when the current partial assignment derives a conflict 
    2. `conflict_inductive_case`: called when both branches on a decision variable fail

Both functions return a "refutation", which is to be thought of as evidence demonstrating that 
formula under the current partial assignment is UNSAT. 

Each solver's dpll.py implements this interface with a class of its own, and
hands that class to dpll_skeleton.main.
"""

from typing import Any, Optional, Protocol, TextIO


class ProofLogger(Protocol):
    def conflict_base_case(self, path: list, clause: list) -> Any:
        """A clause of the formula is falsified by the decisions on `path`:
        return a refutation of that branch."""

    def conflict_inductive_case(self, path: list, lit: int, ref_pos: Any, ref_neg: Any) -> Any:
        """Both children of `path` (path + lit and path + -lit) were refuted:
        combine their refutations into one for `path`."""

    def export_proof(self, refutation: Optional[Any], proof: TextIO) -> None:
        """Write a DRAT proof to `proof` from what was logged during the search.
        `refutation` is the one returned for the root, or None if SAT."""

    def skipped_resolution_rate(self):
        """The fraction of `conflict_inductive_case` calls so far that reused a
        child's refutation instead of creating a new one (0 if there were none)."""
