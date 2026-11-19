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
 * Only the negations of the first-branch (positive) decisions are written: the negative
 * ones follow by unit propagation from the first branches' lemmas.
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
#include "proof_comments.h"
#include "proof_logger.h"

/* What a logged clause is. Each is the negated path, then: */
typedef enum {
    LOG_CONFLICT,     /* nothing more */
    LOG_BRANCH,       /* nothing more */
    LOG_FAILED_LIT,   /* -lit */
    LOG_HYPER_BINARY  /* -lit, x */
} LogKind;

typedef struct {
    ProofLogger logger;
    ProofWriter *proof;
    /* The clauses logged since the first lemma, each as the words: its lemma number + 1 (0 if it
     * isn't a lemma), its LogKind, lit (or the variable branched on), x, the path's length, the
     * clause's length, the path, the clause (a conflict, for the comment). */
    uint32_t *log;
    size_t n, cap;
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

/* Write a clause and its comment. */
static void write_clause(ProofWriter *proof, LogKind kind, Lit lit, Lit x, const Lit *path, uint32_t path_len,
                         const Lit *clause, uint32_t clause_len) {
    switch (kind) {
    case LOG_CONFLICT: pc_fp_conflict(proof, path, path_len, clause, clause_len); break;
    case LOG_BRANCH: pc_fp_branch(proof, path, path_len, lit); break;
    case LOG_FAILED_LIT: pc_fp_failed_literal(proof, path, path_len, lit, clause, clause_len); break;
    case LOG_HYPER_BINARY: pc_fp_hyper_binary(proof, path, path_len, lit, x); break;
    }
    /* Only the first-branch (positive) decisions: a negative decision -x is the second child of x,
     * whose lemma, written before this subtree, forces -x given the positive decisions above it,
     * so the checker recovers it by unit propagation. */
    for (uint32_t i = 0; i < path_len; i++)
        if (lit_is_pos(path[i])) pw_lit(proof, lit_neg(path[i]));
    if (kind == LOG_FAILED_LIT || kind == LOG_HYPER_BINARY) pw_lit(proof, lit_neg(lit));
    if (kind == LOG_HYPER_BINARY) pw_lit(proof, x);
    pw_end(proof);
}

/* Log a clause. Before the first lemma it's written at once: nothing logged before it can be
 * left out. From then on it's kept for export_proof. */
static void log_clause(FailedPaths *self, uint32_t lemma_plus_1, LogKind kind, Lit lit, Lit x, const Lit *path,
                       uint32_t path_len, const Lit *clause, uint32_t clause_len) {
    if (self->nlemmas == 0) {
        write_clause(self->proof, kind, lit, x, path, path_len, clause, clause_len);
        return;
    }
    push(self, lemma_plus_1);
    push(self, kind);
    push(self, lit);
    push(self, x);
    push(self, path_len);
    push(self, clause_len);
    for (uint32_t i = 0; i < path_len; i++) push(self, path[i]);
    for (uint32_t i = 0; i < clause_len; i++) push(self, clause[i]);
}

/* The skeleton tries x before -x, so a positive last literal means this was the first child
 * tried; the second child follows by unit propagation. Only the first is logged. */
static bool logged(const Lit *path, uint32_t path_len) {
    return path_len == 0 || lit_is_pos(path[path_len - 1]);
}

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, int32_t clause,
                                const UpState *state) {
    if (logged(path, path_len))
        log_clause((FailedPaths *)logger, 0, LOG_CONFLICT, 0, 0, path, path_len, state->lits + state->start[clause],
                   state->start[clause + 1] - state->start[clause]);
    return NULL;
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)ref_pos, (void)ref_neg;
    if (logged(path, path_len)) log_clause((FailedPaths *)logger, 0, LOG_BRANCH, lit, 0, path, path_len, NULL, 0);
    return NULL;
}

static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    /* Skips the filter in `logged`: the first-child test doesn't apply to a failed literal. */
    log_clause((FailedPaths *)logger, 0, LOG_FAILED_LIT, lit, 0, path, path_len, state->lits + state->start[conflict],
               state->start[conflict + 1] - state->start[conflict]);
    return NULL;   /* the prototype returns the lemma; only refutation_contains looks at it */
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    FailedPaths *self = (FailedPaths *)logger;
    Lit x = state->trail[x_pos];
    uint32_t n = 0;
    for (uint32_t i = 0; i < path_len; i++) out[n++] = lit_neg(path[i]);
    out[n++] = lit_neg(lit);
    out[n++] = x;
    uint32_t lemma = self->nlemmas++;   /* lemmas->n: see proof_logger.h */
    log_clause(self, lemma + 1, LOG_HYPER_BINARY, lit, x, path, path_len, NULL, 0);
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
        const uint32_t *w = self->log + i;
        uint32_t lemma_plus_1 = w[0], path_len = w[4], clause_len = w[5];
        const Lit *path = w + 6, *clause = path + path_len;
        i += 6 + (size_t)path_len + clause_len;
        if (lemma_plus_1 && !used[lemma_plus_1 - 1]) continue;   /* no logged clause was derived through it */
        write_clause(proof, (LogKind)w[1], w[2], w[3], path, path_len, clause, clause_len);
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
    pc_fp_header(proof);
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
