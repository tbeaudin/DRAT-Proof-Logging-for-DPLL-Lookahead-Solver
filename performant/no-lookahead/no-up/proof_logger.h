/*
 * The proof logging interface shared by the no-lookahead DPLL solvers without unit
 * propagation. See prototypes/no-lookahead/no-up/proof_logger.py.
 *
 * The skeleton uses this interface when it reaches a conflict:
 *     1. conflict_base_case: the current partial assignment falsifies a clause
 *     2. conflict_inductive_case: both branches on a decision variable failed
 *
 * Both return a "refutation": evidence that the formula is UNSAT under the current
 * partial assignment. Each solver's dpll.c implements this interface and hands a
 * constructor to dpll_skeleton_main.
 */
#ifndef PROOF_LOGGER_H
#define PROOF_LOGGER_H

#include "dpll_cli.h"

typedef struct ProofLogger {
    LoggerBase base;
    /* Clause number `clause` is falsified by the decisions on `path`. */
    void *(*conflict_base_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                uint32_t clause);
    /* Both children of `path` (path + lit and path + -lit) were refuted. */
    void *(*conflict_inductive_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                     Lit lit, void *ref_pos, void *ref_neg);
} ProofLogger;

#endif
