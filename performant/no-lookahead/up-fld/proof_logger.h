/*
 * The proof logging interface shared by the no-lookahead DPLL solvers with unit
 * propagation and failed literal detection.
 * See prototypes/no-lookahead/up-fld/proof_logger.py.
 *
 * The skeleton uses this interface when it reaches a conflict:
 *     1. conflict_base_case: unit propagation derives a conflict
 *     2. conflict_inductive_case: both branches on a decision variable failed
 * Both return a "refutation": evidence that the formula is UNSAT under the current
 * partial assignment.
 *
 * The solver's lookahead also uses it when a probed literal fails:
 *     3. failed_literal: unit propagation on a probed literal derives a conflict
 * This returns a handle for the clause justifying the literal's negation.
 */
#ifndef PROOF_LOGGER_H
#define PROOF_LOGGER_H

#include "dpll_cli.h"
#include "propagate.h"

typedef struct ProofLogger {
    LoggerBase base;
    /* The decisions on `path`, extended by unit propagation, falsify clause number
     * `clause`. state->trail and state->reason are the prototype's `trail` and `reason`.
     * A reason of REASON_LEMMA means state->lemma[var] holds the handle from failed_literal. */
    void *(*conflict_base_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                int32_t clause, const UpState *state);
    /* Both children of `path` (path + lit and path + -lit) were refuted. */
    void *(*conflict_inductive_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                     Lit lit, void *ref_pos, void *ref_neg);
    /* Unit propagating the current assignment with the probed literal `lit` falsifies
     * clause number `conflict`, so -lit holds under `path`. In `state`, `lit` is recorded
     * as a decision. The skeleton records the returned handle as the reason for -lit. */
    void *(*failed_literal)(struct ProofLogger *self, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state);
} ProofLogger;

#endif
