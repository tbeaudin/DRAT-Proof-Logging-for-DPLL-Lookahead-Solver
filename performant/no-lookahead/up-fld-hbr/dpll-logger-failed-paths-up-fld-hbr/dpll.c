/*
 * DPLL solver: failed paths, with failed literal detection and hyper binary resolution.
 * See prototypes/no-lookahead/up-fld-hbr/dpll-logger-failed-paths-up-fld-hbr/dpll.py.
 *
 * It's ../../up-fld/dpll-logger-failed-paths-up-fld plus one kind of lemma: when probing l
 * learns x by hyper binary resolution, it logs -path | -l | x at once. It's RUP: setting
 * the path, l and -x, unit propagation over what was logged before recovers the node's
 * assignment, then replays the probe of l, which forces x.
 *
 * Only the lemmas the skeleton marks used are written (lemmas->used, see proof_logger.h), in the
 * place they were logged. Whether a lemma is used is known only at the end, so from the first
 * lemma on, the logged clauses are kept in memory, as the prototype keeps all of them, and
 * export_proof writes them.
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
    /* The clauses logged since the first lemma, each as: its lemma number + 1 (0 if it isn't a
     * lemma), its length, its literals. */
    uint32_t *log;
    size_t n, cap, start;   /* start: where the clause being logged begins */
    uint32_t nlemmas;       /* hyper_binary's calls so far: the next lemma's number */
} FailedPaths;

static void push(FailedPaths *self, uint32_t word) {
    if (self->n == self->cap) {
        self->cap = self->cap ? 2 * self->cap : 1u << 16;
        self->log = realloc(self->log, self->cap * sizeof *self->log);
        if (!self->log) exit(1);
    }
    self->log[self->n++] = word;
}

/* Logging a clause: begin, a literal at a time, end. Before the first lemma every clause is
 * written at once: nothing logged before it can be left out. */
static void begin(FailedPaths *self, uint32_t lemma_plus_1) {
    if (self->nlemmas == 0) return;
    self->start = self->n;
    push(self, lemma_plus_1);
    push(self, 0);
}

static void add(FailedPaths *self, Lit l) {
    if (self->nlemmas == 0) {
        pw_lit(self->proof, l);
        return;
    }
    push(self, l);
    self->log[self->start + 1]++;
}

static void end(FailedPaths *self) {
    if (self->nlemmas == 0) pw_end(self->proof);
}

static void log_path(FailedPaths *self, const Lit *path, uint32_t path_len) {
    /* The skeleton tries x before -x, so a positive last literal means this was the
     * first child tried; the second child follows by unit propagation. */
    if (path_len == 0 || lit_is_pos(path[path_len - 1])) {
        begin(self, 0);
        for (uint32_t i = 0; i < path_len; i++) add(self, lit_neg(path[i]));
        end(self);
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
    begin(self, 0);
    for (uint32_t i = 0; i < path_len; i++) add(self, lit_neg(path[i]));
    add(self, lit_neg(lit));
    end(self);
    return NULL;   /* the prototype returns the lemma; only refutation_contains looks at it */
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    FailedPaths *self = (FailedPaths *)logger;
    uint32_t n = 0;
    for (uint32_t i = 0; i < path_len; i++) out[n++] = lit_neg(path[i]);
    out[n++] = lit_neg(lit);
    out[n++] = state->trail[x_pos];
    uint32_t lemma = self->nlemmas++;   /* lemmas->n: see proof_logger.h */
    begin(self, lemma + 1);
    for (uint32_t i = 0; i < n; i++) add(self, out[i]);
    end(self);
    return n;
}

/* The prototype's view_refutation_clause is the lemma itself: the negated path and -lit. */
static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger, (void)refutation, (void)lit;
    return true;   /* only asked about -lit, which failed_literal's lemma always has */
}

/* Write the clauses kept since the first lemma, in order, but only the used lemmas. */
static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    (void)refutation;
    FailedPaths *self = logger;
    const uint8_t *used = self->logger.lemmas->used;
    for (size_t i = 0; i < self->n;) {
        uint32_t lemma_plus_1 = self->log[i], len = self->log[i + 1];
        const uint32_t *lits = self->log + i + 2;
        i += 2 + (size_t)len;
        if (lemma_plus_1 && !used[lemma_plus_1 - 1]) continue;   /* no logged clause was derived through it */
        for (uint32_t j = 0; j < len; j++) pw_lit(proof, lits[j]);
        pw_end(proof);
    }
    free(self->log);
    self->log = NULL;
    self->n = self->cap = 0;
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
