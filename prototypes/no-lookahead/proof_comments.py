"""
The comments the loggers write into their proofs (DRAT, or LRAT for the resolution
refutation): one `c ...` line before each lemma, saying where in the search tree it comes
from and why it was logged. drat-trim and lrat-trim skip them.

Every function returns the whole line, newline included. The C solvers write the same text
(performant/no-lookahead/proof_comments.c), so the proofs stay identical byte for byte.

The failed paths loggers write a lemma as soon as they derive it, so their comments show the
whole path of decisions. The resolution loggers write theirs at the end, from a proof tree
whose nodes keep only the depth of the search node they come from, so their comments give
the depth (and, at a conflict, the last decision).

drat-trim guesses whether a proof is binary from its first characters, and takes punctuation
there as binary. So every comment starts with at least ten letters, digits or spaces.
"""


def _lits(lits):
    return " ".join(str(lit) for lit in lits)


def _under(path):
    """Where a node is, from its decisions."""
    return f"under decisions {_lits(path)}" if path else "at the root"


def _at(depth):
    """Where a node is, from its depth."""
    return f"at depth {depth}" if depth else "at the root"


def _clause(clause):
    lits = sorted(set(clause))
    return f"clause {_lits(lits)}" if lits else "the empty clause"


# Failed paths --------------------------------------------------------------------------------

FAILED_PATHS_HEADER = "c failed paths proof: each lemma negates the first-branch decisions of a refuted node\n"


def fp_conflict(path, clause):
    """The node at `path` falsifies `clause`, a clause the solver propagates with."""
    return f"c conflict {_under(path)}: {_clause(clause)} is falsified\n"


def fp_branch(path, var):
    """Both branches on `var` below `path` were refuted."""
    return f"c both branches on {var} refuted {_under(path)}\n"


def fp_failed_literal(path, lit, clause):
    """Probing `lit` at `path` falsified `clause`."""
    return f"c failed literal {lit} {_under(path)}: probing it falsifies {_clause(clause)}\n"


def fp_hyper_binary(path, lit, x):
    """Probing `lit` at `path` forced `x` through a clause with two or more literals it falsified."""
    return f"c hyper binary resolvent {_under(path)}: probing {lit} forces {x}\n"


# Resolution refutation -----------------------------------------------------------------------

RESOLUTION_HEADER = "c resolution refutation proof: each lemma is a resolvent derived from the search\n"

EMPTY_CLAUSE = "c the formula contains the empty clause\n"


def rr_conflict(path):
    """Conflict analysis at the node `path`."""
    last = f", last decision {path[-1]}" if path else ""
    return f"c conflict analysis {_at(len(path))}{last}\n"


def rr_failed_literal(depth, lit):
    """Conflict analysis of the probe of `lit`, at a node of depth `depth`."""
    return f"c failed literal {lit} {_at(depth)}: conflict analysis of its probe\n"


def rr_branch(depth, var):
    """Both branches on `var` at a node of depth `depth` were refuted, and resolved on it."""
    return f"c both branches on {var} refuted {_at(depth)}: resolve them on {var}\n"


def rr_close(depth, lit):
    """The node at depth `depth` is refuted: resolve its failed literal `lit` away (up-fld)."""
    return (f"c failed literal {lit} closed {_at(depth)}: resolve with its refutation on {abs(lit)}"
            f" (not written: unit propagation rederives it)\n")


# up-fld and up-fld-hbr write their resolution refutations in LRAT, with the same comments but these two.

RESOLUTION_LRAT_HEADER = ("c resolution refutation proof in LRAT: each lemma is a resolvent derived from the search,"
                          " its hints the clauses it was resolved from\n")


def rr_close_lrat(depth, lit):
    """rr_close, for the LRAT proof: the refutation isn't written, its hints stand in for it."""
    return (f"c failed literal {lit} closed {_at(depth)}: resolve with its refutation on {abs(lit)}"
            f" (not written: its hints stand in for it)\n")


def rr_hyper_binary(depth, lit, x):
    """Probing `lit` at a node of depth `depth` forced `x`: the hyper binary resolvent."""
    return f"c hyper binary resolvent {_at(depth)}: probing {lit} forces {x}\n"
