/*
 * DPLL solver: failed paths, with failed literal detection.
 * See prototypes/no-lookahead/up-fld/dpll-logger-failed-paths-up-fld/dpll.py.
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
 *     reproduces the conflict, using the clauses logged so far. Unit propagation can't
 *     rediscover a failed literal, so this clause is written whenever some conflict's replay
 *     needs it, and only then (failed_literals_in_cone in the prototype, cone() here).
 * The root logs the empty clause "0", which completes the proof.
 *
 * Whether a failed literal is needed is known only at the end, so from the first failed literal
 * on, the logged clauses are kept in memory, as the prototype keeps all of them, and
 * export_proof writes them, leaving out the failed literals no conflict needs.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "dpll_skeleton.h"
#include "proof_comments.h"
#include "proof_logger.h"

/* What a logged clause is. Each is the negated path (its first-branch decisions), then: */
typedef enum {
    LOG_CONFLICT,     /* nothing more */
    LOG_BRANCH,       /* nothing more */
    LOG_FAILED_LIT    /* -lit */
} LogKind;

typedef struct {
    ProofLogger logger;
    ProofWriter *proof;
    /* The clauses logged since the first failed literal, each as the words: its failed literal
     * number + 1 (0 if it isn't one), its LogKind, lit (or the variable branched on), the
     * path's length, the clause's length, the path, the clause (a conflict, for the comment). */
    uint32_t *log;
    size_t n, cap;
    /* Failed literals, numbered from 0 in the order found: the prototype's FailedLitLemma. */
    uint32_t nfl, fl_cap, dep_start_cap;
    uint8_t *used;            /* failed literal -> some conflict needs its lemma */
    uint32_t *dep_start;      /* failed literal -> its deps are deps[dep_start[f] .. dep_start[f + 1]) */
    uint32_t *deps, ndeps, deps_cap;
    /* The cone walk */
    uint32_t *in_cone;        /* literal -> cone_id while it's in the current cone */
    uint32_t cone_id;
    uint32_t *found, nfound, found_cap;   /* the failed literals the walk found; then a stack */
} FailedPaths;

/* Room for `need` elements of `size` bytes; never NULL, so p + 0 and memcpy from it are defined. */
static void *grow(void *p, uint32_t *cap, uint32_t need, size_t size) {
    if (p && need <= *cap) return p;
    while (*cap < need || *cap == 0) *cap = *cap ? 2 * *cap : 1024;
    p = realloc(p, (size_t)*cap * size);
    if (!p) exit(1);
    return p;
}

static void push(FailedPaths *self, uint32_t word) {
    if (self->n == self->cap) {
        self->cap = self->cap ? 2 * self->cap : 1u << 16;
        self->log = realloc(self->log, self->cap * sizeof *self->log);
        if (!self->log) exit(1);
    }
    self->log[self->n++] = word;
}

/* failed_literals_in_cone in the prototype: the failed literals the conflict on clause number
 * `clause` needs under the current assignment, into self->found. Walking back along the trail,
 * each literal whose negation is in the cone brings in its reason clause; a failed literal's
 * negation ends the walk there, and its failed literal is needed. Stops once every false literal
 * in the cone is explained, where the prototype goes on to the start of the trail and finds
 * nothing more. */
static void cone(FailedPaths *self, const UpState *s, int32_t clause) {
    if (!self->in_cone) {
        self->in_cone = calloc(2 * ((size_t)s->nvars + 1), sizeof *self->in_cone);
        if (!self->in_cone) exit(1);
    }
    if (++self->cone_id == 0) {   /* wrapped: forget the old marks */
        memset(self->in_cone, 0, 2 * ((size_t)s->nvars + 1) * sizeof *self->in_cone);
        self->cone_id = 1;
    }
    self->nfound = 0;
    uint32_t open = 0;   /* false literals in the cone whose trail literal hasn't been reached */
    for (uint32_t i = s->start[clause]; i < s->start[clause + 1]; i++) {
        Lit l = s->lits[i];
        if (s->val[l] == -1 && self->in_cone[l] != self->cone_id) {
            self->in_cone[l] = self->cone_id;
            open++;
        }
    }
    for (uint32_t t = s->trail_n; open && t-- > 0;) {
        Lit lit = s->trail[t];
        if (self->in_cone[lit_neg(lit)] != self->cone_id) continue;
        open--;
        int32_t r = s->reason[lit_var(lit)];
        if (r == REASON_FAILED_LIT) {
            self->found = grow(self->found, &self->found_cap, self->nfound + 1, sizeof *self->found);
            self->found[self->nfound++] = (uint32_t)((uintptr_t)s->refutation[lit_var(lit)] - 1);
        } else if (r >= 0) {
            for (uint32_t i = s->start[r]; i < s->start[r + 1]; i++) {
                Lit l = s->lits[i];
                if (s->val[l] == -1 && self->in_cone[l] != self->cone_id) {
                    self->in_cone[l] = self->cone_id;
                    open++;
                }
            }
        }
    }
}

/* FailedLitLemma.mark_used in the prototype, for every failed literal in self->found: mark it
 * and its deps, transitively. */
static void mark_found_used(FailedPaths *self) {
    while (self->nfound) {
        uint32_t f = self->found[--self->nfound];
        if (self->used[f]) continue;
        self->used[f] = 1;
        uint32_t need = self->nfound + (self->dep_start[f + 1] - self->dep_start[f]);
        self->found = grow(self->found, &self->found_cap, need, sizeof *self->found);
        for (uint32_t i = self->dep_start[f]; i < self->dep_start[f + 1]; i++)
            self->found[self->nfound++] = self->deps[i];
    }
}

/* Write a clause and its comment. */
static void write_clause(ProofWriter *proof, LogKind kind, Lit lit, const Lit *path, uint32_t path_len,
                         const Lit *clause, uint32_t clause_len) {
    switch (kind) {
    case LOG_CONFLICT: pc_fp_conflict(proof, path, path_len, clause, clause_len); break;
    case LOG_BRANCH: pc_fp_branch(proof, path, path_len, lit); break;
    case LOG_FAILED_LIT: pc_fp_failed_literal(proof, path, path_len, lit, clause, clause_len); break;
    }
    /* Only the first-branch (positive) decisions: a negative decision -x is the second child of x,
     * whose lemma, written before this subtree, forces -x given the positive decisions above it,
     * so the checker recovers it by unit propagation. */
    for (uint32_t i = 0; i < path_len; i++)
        if (lit_is_pos(path[i])) pw_lit(proof, lit_neg(path[i]));
    if (kind == LOG_FAILED_LIT) pw_lit(proof, lit_neg(lit));
    pw_end(proof);
}

/* Log a clause. Before the first failed literal it's written at once: nothing logged before
 * it can be left out. From then on it's kept for export_proof. */
static void log_clause(FailedPaths *self, uint32_t fl_plus_1, LogKind kind, Lit lit, const Lit *path,
                       uint32_t path_len, const Lit *clause, uint32_t clause_len) {
    if (self->nfl == 0) {
        write_clause(self->proof, kind, lit, path, path_len, clause, clause_len);
        return;
    }
    push(self, fl_plus_1);
    push(self, kind);
    push(self, lit);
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
    FailedPaths *self = (FailedPaths *)logger;
    /* Every conflict at a search node needs its cone, logged or not (see the prototype). */
    if (self->nfl) {
        cone(self, state, clause);
        mark_found_used(self);
    }
    if (logged(path, path_len))
        log_clause(self, 0, LOG_CONFLICT, 0, path, path_len, state->lits + state->start[clause],
                   state->start[clause + 1] - state->start[clause]);
    return NULL;
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)ref_pos, (void)ref_neg;
    if (logged(path, path_len)) log_clause((FailedPaths *)logger, 0, LOG_BRANCH, lit, path, path_len, NULL, 0);
    return NULL;
}

/* Returns the failed literal's number + 1, as the skeleton's refutation[var] handle: the cone
 * walk reads it back. */
static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    FailedPaths *self = (FailedPaths *)logger;
    uint32_t f = self->nfl;
    /* Its deps: the failed literals its probe's conflict needs (none before the first). */
    if (f) cone(self, state, conflict);
    self->used = grow(self->used, &self->fl_cap, f + 1, sizeof *self->used);
    self->dep_start = grow(self->dep_start, &self->dep_start_cap, f + 2, sizeof *self->dep_start);
    if (f == 0) self->dep_start[0] = 0;
    self->used[f] = 0;
    uint32_t nd = f ? self->nfound : 0;
    self->deps = grow(self->deps, &self->deps_cap, self->ndeps + nd, sizeof *self->deps);
    for (uint32_t i = 0; i < nd; i++) self->deps[self->ndeps++] = self->found[i];
    self->dep_start[f + 1] = self->ndeps;
    self->nfl = f + 1;
    /* Skips the filter in `logged`: the first-child test doesn't apply to a failed literal. */
    log_clause(self, f + 1, LOG_FAILED_LIT, lit, path, path_len, state->lits + state->start[conflict],
               state->start[conflict + 1] - state->start[conflict]);
    return (void *)(uintptr_t)(f + 1);
}

/* The prototype's view_refutation_clause is the lemma itself: the negated path and -lit. */
static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger, (void)refutation, (void)lit;
    return true;   /* only asked about -lit, which failed_literal's lemma always has */
}

/* Write the clauses kept since the first failed literal, in order, but only the needed failed
 * literals. */
static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    (void)refutation;
    FailedPaths *self = logger;
    for (size_t i = 0; i < self->n;) {
        const uint32_t *w = self->log + i;
        uint32_t fl_plus_1 = w[0], path_len = w[3], clause_len = w[4];
        const Lit *path = w + 5, *clause = path + path_len;
        i += 5 + (size_t)path_len + clause_len;
        if (fl_plus_1 && !self->used[fl_plus_1 - 1]) continue;   /* no conflict needs it */
        write_clause(proof, (LogKind)w[1], w[2], path, path_len, clause, clause_len);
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
    self->proof = proof;
    pc_fp_header(proof);
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
