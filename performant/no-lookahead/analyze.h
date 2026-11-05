/*
 * Conflict analysis, the counterpart of analyze() in the resolution refutation
 * loggers with unit propagation.
 */
#ifndef ANALYZE_H
#define ANALYZE_H

#include "proof_tree.h"
#include "propagate.h"

typedef struct Analyzer Analyzer;

Analyzer *analyzer_new(const UpState *s);

/* Resolve the conflict clause with the reasons of propagated literals, latest first,
 * until only negated decisions remain. A reason that came from the logger is a
 * ProofNode, and the result depends on it: it must be written first. */
ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict);

#endif
