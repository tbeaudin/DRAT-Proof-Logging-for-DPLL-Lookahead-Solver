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

/* From now on, treat the negation of a failed literal (REASON_FAILED_LIT) as a decision: stop
 * there instead of resolving with its refutation, so the clause keeps the failed literal. For
 * the up-fld-alt logger, which resolves it away once, when the node that found it is refuted. */
void analyzer_stop_at_failed_literals(Analyzer *a);

/* Resolve the conflict clause with the reasons of propagated literals, latest first,
 * until only negated decisions remain.
 *
 * Resolving on a UnitProp reason only changes the clause. Resolving on a FailedLit reason
 * (up-fld) makes the clause so far and the failed literal's refutation the parents of the
 * new one, as the up-fld prototype does, so the export writes both before it.
 *
 * The result is derived if anything was resolved. If nothing was, it's the conflict clause
 * itself: an input clause in up-fld, but derived (and written) in up, where the prototype
 * marks every result of analyze as derived: pass `always_derived`. */
ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, bool always_derived);

/* The same, starting from clause number `clause` and the first `trail_n` literals of the trail
 * only: for a hyper binary resolvent (up-fld-hbr), the reason clause of the literal at
 * trail[trail_n]. Every other literal of that clause was assigned before it, so the rest of
 * the trail resolves nothing, and analyze over the whole trail gives the same node. */
ProofNode *analyze_prefix(Analyzer *a, ProofTree *tree, const UpState *s, int32_t clause, uint32_t trail_n,
                          bool always_derived);

#endif
