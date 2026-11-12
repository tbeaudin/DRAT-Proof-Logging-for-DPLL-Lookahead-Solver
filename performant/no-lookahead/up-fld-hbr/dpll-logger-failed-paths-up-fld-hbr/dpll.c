/*
 * DPLL solver: failed paths, with failed literal detection and hyper binary resolution.
 * See prototypes/no-lookahead/up-fld-hbr/dpll-logger-failed-paths-up-fld-hbr/dpll.py.
 *
 * It's ../../up-fld/dpll-logger-failed-paths-up-fld plus one kind of lemma: when probing l
 * learns x by hyper binary resolution, it writes -path | -l | x at once. It's RUP: setting
 * the path, l and -x, unit propagation over what was written before recovers the node's
 * assignment, then replays the probe of l, which forces x.
 *
 * When a branch is found UNSAT, the solver logs the negation of the decision literals
 * on the current path, unless that branch is the second child tried at its parent.
 * Each logged clause is RUP:
 *   - conflict leaf: setting the path literals and unit propagating reproduces the conflict;
 *   - inner node: the first child's clause forces -x under the path, which puts the
 *     checker on the second child's path, refuted in the same way, so the second
 *     child's clause never needs to be written;
 *   - failed literal: if unit propagating the path and a literal l gives a conflict, the
 *     solver logs the negated path together with -l. Setting the path literals and l
 *     reproduces the conflict, using the clauses logged so far. This clause is always
 *     written, since unit propagation can't rediscover a failed literal.
 * The root logs the empty clause "0", which completes the proof.
 */
#include <stdlib.h>

#include "dpll_skeleton.h"
#include "proof_logger.h"

typedef struct {
    ProofLogger logger;
    ProofWriter *proof;
} FailedPaths;

static void log_path(FailedPaths *self, const Lit *path, uint32_t path_len) {
    /* The skeleton tries x before -x, so a positive last literal means this was the
     * first child tried; the second child follows by unit propagation. */
    if (path_len == 0 || lit_is_pos(path[path_len - 1])) {
        for (uint32_t i = 0; i < path_len; i++) pw_lit(self->proof, lit_neg(path[i]));
        pw_end(self->proof);
    }
}

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, int32_t clause,
                                const UpState *state) {
    (void)clause, (void)state;
    log_path((FailedPaths *)logger, path, path_len);
    return NULL;
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)lit, (void)ref_pos, (void)ref_neg;
    log_path((FailedPaths *)logger, path, path_len);
    return NULL;
}

static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    (void)conflict, (void)state;
    FailedPaths *self = (FailedPaths *)logger;
    /* Skips the filter in log_path: the first-child test doesn't apply to a failed literal. */
    for (uint32_t i = 0; i < path_len; i++) pw_lit(self->proof, lit_neg(path[i]));
    pw_lit(self->proof, lit_neg(lit));
    pw_end(self->proof);
    return NULL;   /* the prototype returns the lemma; only refutation_contains looks at it */
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    FailedPaths *self = (FailedPaths *)logger;
    uint32_t n = 0;
    for (uint32_t i = 0; i < path_len; i++) out[n++] = lit_neg(path[i]);
    out[n++] = lit_neg(lit);
    out[n++] = state->trail[x_pos];
    for (uint32_t i = 0; i < n; i++) pw_lit(self->proof, out[i]);
    pw_end(self->proof);
    return n;
}

/* The prototype's view_refutation_clause is the lemma itself: the negated path and -lit. */
static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger, (void)refutation, (void)lit;
    return true;   /* only asked about -lit, which failed_literal's lemma always has */
}

/* The lemmas were written as they were derived. */
static void export_proof(void *self, void *refutation, ProofWriter *proof) {
    (void)self, (void)refutation, (void)proof;
}

/* Dummy value for the failed paths solver. */
static double skipped_resolution_rate(void *self) {
    (void)self;
    return 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    (void)formula;
    FailedPaths *self = calloc(1, sizeof *self);
    if (!self) exit(1);
    self->logger.base.export_proof = export_proof;
    self->logger.base.skipped_resolution_rate = skipped_resolution_rate;
    self->logger.conflict_base_case = conflict_base_case;
    self->logger.conflict_inductive_case = conflict_inductive_case;
    self->logger.failed_literal = failed_literal;
    self->logger.refutation_contains = refutation_contains;
    self->logger.hyper_binary = hyper_binary;
    self->proof = proof;
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
