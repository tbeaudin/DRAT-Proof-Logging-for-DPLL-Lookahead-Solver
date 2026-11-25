/*
 * Conflict analysis, the counterpart of analyze() in the resolution refutation
 * loggers with unit propagation.
 */
#ifndef ANALYZE_H
#define ANALYZE_H

#include <stdbool.h>

#include "proof_tree.h"
#include "propagate.h"

typedef struct Analyzer Analyzer;

Analyzer *analyzer_new(const UpState *s);

/* Resolve the conflict clause with the reasons of propagated literals, latest first, until only
 * negated decisions and negated failed literals remain. The negation of a failed literal
 * (REASON_FAILED_LIT) counts as a decision: the clause keeps the failed literal, and the up-fld
 * logger resolves it away once, when the node that found it is refuted.
 *
 * Every step resolves with a clause the solver propagates with, so the result has no parents.
 * It's derived if anything was resolved. If nothing was, it's the conflict clause itself: an
 * input clause in up-fld, but derived (and written) in up, where the prototype marks every
 * result of analyze as derived: pass `always_derived`. */
ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, bool always_derived);

/* analyze for up-fld's LRAT proof: the node also has its LRAT ID if it's the conflict clause itself
 * (NODE_INPUT), and its hints if it's derived (pt_leaf_hints): the reason clauses resolved with, in
 * trail order, then the conflict clause. Under the clause's negation each reason forces its
 * literal in turn, and then the conflict clause is falsified. A formula clause's ID is its index
 * plus one. */
ProofNode *analyze_lrat(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict);

/* The same, starting from clause number `clause` and the first `trail_n` literals of the trail
 * only: for a hyper binary resolvent (up-fld-hbr), the reason clause of the literal at
 * trail[trail_n]. Every other literal of that clause was assigned before it, so the rest of
 * the trail resolves nothing, and analyze over the whole trail gives the same node. */
ProofNode *analyze_prefix(Analyzer *a, ProofTree *tree, const UpState *s, int32_t clause, uint32_t trail_n,
                          bool always_derived);

#endif
