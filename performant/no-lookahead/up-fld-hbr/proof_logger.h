/*
 * The interface the DPLL skeleton uses to build proofs (DRAT, or LRAT for resolution refutation).
 * See prototypes/no-lookahead/up-fld-hbr/proof_logger.py: the up-fld interface, plus
 * hyper_binary for the clauses learned by hyper binary resolution.
 *
 * Given the formula G and a partial assignment tau, a "refutation" is, informally, a proof
 * of why G is false under tau. Each logger chooses what its refutations are; here they're
 * opaque handles.
 *
 * Every assigned literal has a reason (state->reason in UpState), the prototype's Reason:
 *     REASON_DECISION     None: a decision, with no reason
 *     a clause index      UnitProp(clause): forced by unit propagation on that clause
 *     REASON_FAILED_LIT   FailedLit(refutation): the negation of a failed literal l learned
 *                         under tau; state->refutation[var] refutes tau + l
 */
#ifndef PROOF_LOGGER_H
#define PROOF_LOGGER_H

#include <stdbool.h>

#include "dpll_cli.h"
#include "propagate.h"

/* The clauses learned by hyper binary resolution, the prototype's HbrLemma objects. They're
 * numbered from 0 in the order hyper_binary is called. The skeleton sets used[lemma] once some
 * clause the proof keeps is derived through it (see "Pruning of HBR lemmas" in the
 * prototype's dpll_skeleton.py); a logger writes only those, where it learned them. */
typedef struct {
    uint8_t *used;       /* lemma -> the proof needs it */
    uint32_t n;          /* lemmas learned so far */
    uint32_t *lemma_of;  /* added clause c -> its lemma, at c - nformula, for the clauses added now (UpState:
                          * a child's are dropped when the search leaves it, and their numbers reused) */
} HbrLemmas;

typedef struct ProofLogger {
    LoggerBase base;
    /* Set by the skeleton before the search; read by export_proof. */
    const HbrLemmas *lemmas;
    /* The decisions on `path`, extended by unit propagation, falsify clause number
     * `clause`. state->trail and state->reason are the prototype's `trail` and `reason`.
     * Returns a refutation for `path`. */
    void *(*conflict_base_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                int32_t clause, const UpState *state);
    /* Both children of `path` (path + lit and path + -lit) were refuted: combine their
     * refutations into one for `path`. */
    void *(*conflict_inductive_case)(struct ProofLogger *self, const Lit *path, uint32_t path_len,
                                     Lit lit, void *ref_pos, void *ref_neg);
    /* Unit propagating the current assignment with the probed literal `lit` falsifies
     * clause number `conflict`, so -lit holds under `path`. In `state`, `lit` is recorded
     * as a decision. Returns a refutation for path + [lit]. */
    void *(*failed_literal)(struct ProofLogger *self, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state);
    /* `lit in view_refutation_clause(refutation)` in the prototype: whether the clause behind
     * a refutation (redundant with respect to the formula, and falsified by the path it
     * refutes) contains `lit`. The skeleton only asks this of failed_literal's refutations. */
    bool (*refutation_contains)(struct ProofLogger *self, void *refutation, Lit lit);
    /* Probing `lit` under `path` (which didn't fail) forced x = state->trail[x_pos] through its
     * reason clause, which has at least two literals the probe falsified. In `state`, `lit` is
     * recorded as a decision, and the probe is still assigned. Writes the clause to learn to
     * `out` and returns its length: it contains -lit and x, and every other literal is false
     * under the current assignment. The solver then uses it as a clause like the formula's.
     * It's lemma number lemmas->n (see HbrLemmas): the logger keeps it in the order learned and
     * writes it only if lemmas->used says so, in that position. `out` has room for
     * nvars + 2 literals. */
    uint32_t (*hyper_binary)(struct ProofLogger *self, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out);
} ProofLogger;

#endif
