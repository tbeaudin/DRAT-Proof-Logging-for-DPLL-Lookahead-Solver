/*
 * The proof logging interface shared by the no-lookahead DPLL solvers with unit
 * propagation. See prototypes/no-lookahead/up/proof_logger.py.
 *
 * The skeleton uses this interface when it reaches a conflict:
 *     1. conflict_base_case: unit propagation derives a conflict
 *     2. conflict_inductive_case: both branches on a decision variable failed
 *
 * Both return a "refutation": evidence that the formula is UNSAT under the current
 * partial assignment. Each solver's dpll.c implements this interface and hands a
 * constructor to dpll_skeleton_main.
 */
#ifndef PROOF_LOGGER_H
#define PROOF_LOGGER_H

#include "dpll_cli.h"
#include "propagate.h"

typedef struct ProofLogger {
    LoggerBase base;
    /* The decisions on `path`, extended by unit propagation, falsify clause number
     * `clause`. state->trail and state->reason are the prototype's `trail` and `reason`. */
    void *(*conflict_base_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                int32_t clause, const UpState *state);
    /* Both children of `path` (path + lit and path + -lit) were refuted. */
    void *(*conflict_inductive_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                     Lit lit, void *ref_pos, void *ref_neg);
} ProofLogger;

#endif
