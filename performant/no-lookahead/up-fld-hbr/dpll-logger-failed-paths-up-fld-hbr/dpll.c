/*
 * DPLL solver: failed paths, with failed literal detection and hyper binary resolution.
 * See prototypes/no-lookahead/up-fld-hbr/dpll-logger-failed-paths-up-fld-hbr/dpll.py.
 *
 * It's ../../up-fld/dpll-logger-failed-paths-up-fld plus one kind of lemma: when probing l
 * learns x by hyper binary resolution, it logs -path | -l | x at once. It's RUP: setting
 * the path, l and -x, unit propagation over what was logged before recovers the node's
 * assignment, then replays the probe of l, which forces x.
 *
 * Failed literal and hyper binary lemmas ("items") are written only if the proof needs them, in
 * the place they were logged: if a conflict at a search node needs them (its cone, see cone()),
 * or an item the proof needs does (the replay of the probe that found it). The skeleton's own
 * marking (lemmas->used) isn't used: it marks the lemmas of every failed literal's probe,
 * including failed literals no conflict needs. Whether an item is needed is known only at the
 * end, so from the first item on, the logged clauses are kept in memory, as the prototype keeps
 * all of them, and export_proof writes them.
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
 *     rediscover a failed literal, so this clause is written whenever the proof needs it.
 * The root logs the empty clause "0", which completes the proof.
 */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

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
    /* The clauses logged since the first item, each as the words: its item number + 1 (0 if it
     * isn't one), its LogKind, lit (or the variable branched on), x, the path's length, the
     * clause's length, the path, the clause (a conflict, for the comment). */
    uint32_t *log;
    size_t n, cap;
    /* Items: failed literals and hyper binary lemmas, numbered from 0 in the order logged. */
    uint32_t nitems, items_cap, dep_start_cap;
    uint8_t *needed;          /* item -> the proof needs it */
    uint32_t *dep_start;      /* item -> its deps are deps[dep_start[i] .. dep_start[i + 1]) */
    uint32_t *deps, ndeps, deps_cap;
    uint32_t *clause_item;    /* added clause c -> its item, at c - nformula (the latest added there) */
    uint32_t clause_item_cap;
    Lit *item_x;              /* item -> the x of a hyper binary lemma (unused for a failed literal) */
    uint32_t item_x_cap;
    /* The cone walk */
    uint32_t *in_cone;        /* literal -> cone_id while it's in the current cone */
    uint32_t cone_id;
    uint32_t *found, nfound, found_cap;   /* the items the walk found; then a stack */
} FailedPaths;

/* Room for `need` elements of `size` bytes; never NULL, so p + 0 and memcpy from it are defined. */
static void *grow(void *p, uint32_t *cap, uint32_t need, size_t size) {
    if (p && need <= *cap) return p;
    while (*cap < need || *cap == 0) *cap = *cap ? 2 * *cap : 1024;
    p = realloc(p, (size_t)*cap * size);
    if (!p) exit(1);
    return p;
}

static void found_push(FailedPaths *self, uint32_t item) {
    self->found = grow(self->found, &self->found_cap, self->nfound + 1, sizeof *self->found);
    self->found[self->nfound++] = item;
}

/* Add the false literals of clause c to the cone. If c is a hyper binary lemma, it's found,
 * unless it's the reason of its own x (`forced`): forwards, lit to x, it's the probe of lit,
 * which unit propagation replays below the node that learned it (the only place the solver uses
 * it), so only its deps are (see the prototype's lemmas_in_cone). */
static void cone_add(FailedPaths *self, const UpState *s, uint32_t c, Lit forced, bool is_reason, uint32_t *open) {
    if (c >= s->nformula) {
        uint32_t item = self->clause_item[c - s->nformula];
        if (is_reason && self->item_x[item] == forced) {
            for (uint32_t i = self->dep_start[item]; i < self->dep_start[item + 1]; i++)
                found_push(self, self->deps[i]);
        } else {
            found_push(self, item);
        }
    }
    for (uint32_t i = s->start[c]; i < s->start[c + 1]; i++) {
        Lit l = s->lits[i];
        if (s->val[l] == -1 && self->in_cone[l] != self->cone_id) {
            self->in_cone[l] = self->cone_id;
            (*open)++;
        }
    }
}

/* lemmas_in_cone in the prototype: the items clause number `clause` needs under the assignment,
 * walking back from trail[trail_n - 1], into self->found. `clause` is a conflict (trail_n: the
 * whole trail), or the reason of trail[trail_n], whose other literals were all assigned before
 * it. Each literal whose negation is in the cone brings in its reason clause; a failed literal's
 * negation ends the walk there, and its failed literal is found. Stops once every false literal
 * in the cone is explained, where the prototype goes on to the start of the trail. */
static void cone(FailedPaths *self, const UpState *s, uint32_t clause, uint32_t trail_n) {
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
    cone_add(self, s, clause, 0, false, &open);
    for (uint32_t t = trail_n; open && t-- > 0;) {
        Lit lit = s->trail[t];
        if (self->in_cone[lit_neg(lit)] != self->cone_id) continue;
        open--;
        int32_t r = s->reason[lit_var(lit)];
        if (r == REASON_FAILED_LIT)
            found_push(self, (uint32_t)((uintptr_t)s->refutation[lit_var(lit)] - 1));
        else if (r >= 0)
            cone_add(self, s, (uint32_t)r, lit, true, &open);
    }
}

/* FailedPaths.need in the prototype, for every item in self->found: mark it and its deps,
 * transitively. */
static void need_found(FailedPaths *self) {
    while (self->nfound) {
        uint32_t item = self->found[--self->nfound];
        if (self->needed[item]) continue;
        self->needed[item] = 1;
        uint32_t need = self->nfound + (self->dep_start[item + 1] - self->dep_start[item]);
        self->found = grow(self->found, &self->found_cap, need, sizeof *self->found);
        for (uint32_t i = self->dep_start[item]; i < self->dep_start[item + 1]; i++)
            self->found[self->nfound++] = self->deps[i];
    }
}

/* A new item, whose deps are self->found (what the walk just found; nothing before the first
 * item). Returns its number. */
static uint32_t new_item(FailedPaths *self) {
    uint32_t item = self->nitems;
    self->needed = grow(self->needed, &self->items_cap, item + 1, sizeof *self->needed);
    self->dep_start = grow(self->dep_start, &self->dep_start_cap, item + 2, sizeof *self->dep_start);
    if (item == 0) self->dep_start[0] = 0;
    self->needed[item] = 0;
    uint32_t nd = item ? self->nfound : 0;
    self->deps = grow(self->deps, &self->deps_cap, self->ndeps + nd, sizeof *self->deps);
    for (uint32_t i = 0; i < nd; i++) self->deps[self->ndeps++] = self->found[i];
    self->dep_start[item + 1] = self->ndeps;
    self->nitems = item + 1;
    return item;
}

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

/* Log a clause. Before the first item it's written at once: nothing logged before it can be
 * left out. From then on it's kept for export_proof. */
static void log_clause(FailedPaths *self, uint32_t item_plus_1, LogKind kind, Lit lit, Lit x, const Lit *path,
                       uint32_t path_len, const Lit *clause, uint32_t clause_len) {
    if (self->nitems == 0) {
        write_clause(self->proof, kind, lit, x, path, path_len, clause, clause_len);
        return;
    }
    push(self, item_plus_1);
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
    FailedPaths *self = (FailedPaths *)logger;
    /* Every conflict at a search node needs its cone, logged or not (see the prototype). */
    if (self->nitems) {
        cone(self, state, (uint32_t)clause, state->trail_n);
        need_found(self);
    }
    if (logged(path, path_len))
        log_clause(self, 0, LOG_CONFLICT, 0, 0, path, path_len, state->lits + state->start[clause],
                   state->start[clause + 1] - state->start[clause]);
    return NULL;
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)ref_pos, (void)ref_neg;
    if (logged(path, path_len)) log_clause((FailedPaths *)logger, 0, LOG_BRANCH, lit, 0, path, path_len, NULL, 0);
    return NULL;
}

/* Returns the failed literal's item number + 1, as the skeleton's refutation[var] handle: the
 * cone walk reads it back. */
static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    FailedPaths *self = (FailedPaths *)logger;
    if (self->nitems) cone(self, state, (uint32_t)conflict, state->trail_n);   /* its probe's replay */
    uint32_t item = new_item(self);
    /* Skips the filter in `logged`: the first-child test doesn't apply to a failed literal. */
    log_clause(self, item + 1, LOG_FAILED_LIT, lit, 0, path, path_len, state->lits + state->start[conflict],
               state->start[conflict + 1] - state->start[conflict]);
    return (void *)(uintptr_t)(item + 1);
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    FailedPaths *self = (FailedPaths *)logger;
    Lit x = state->trail[x_pos];
    uint32_t n = 0;
    for (uint32_t i = 0; i < path_len; i++) out[n++] = lit_neg(path[i]);
    out[n++] = lit_neg(lit);
    out[n++] = x;
    /* Its deps: what the replay of the probe up to x needs, the cone of x's reason. */
    if (self->nitems) cone(self, state, (uint32_t)state->reason[lit_var(x)], x_pos);
    uint32_t item = new_item(self);
    self->item_x = grow(self->item_x, &self->item_x_cap, item + 1, sizeof *self->item_x);
    self->item_x[item] = x;
    /* The skeleton adds it as clause number state->nclauses (up_add_clause appends). An index is
     * reused only after the clause there was removed, which takes it out of every cone. */
    uint32_t c = state->nclauses - state->nformula;
    self->clause_item = grow(self->clause_item, &self->clause_item_cap, c + 1, sizeof *self->clause_item);
    self->clause_item[c] = item;
    log_clause(self, item + 1, LOG_HYPER_BINARY, lit, x, path, path_len, NULL, 0);
    return n;
}

/* The prototype's view_refutation_clause is the lemma itself: the negated path and -lit. */
static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger, (void)refutation, (void)lit;
    return true;   /* only asked about -lit, which failed_literal's lemma always has */
}

/* Write the clauses kept since the first item, in order, but only the items the proof needs. */
static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    (void)refutation;
    FailedPaths *self = logger;
    for (size_t i = 0; i < self->n;) {
        const uint32_t *w = self->log + i;
        uint32_t item_plus_1 = w[0], path_len = w[4], clause_len = w[5];
        const Lit *path = w + 6, *clause = path + path_len;
        i += 6 + (size_t)path_len + clause_len;
        if (item_plus_1 && !self->needed[item_plus_1 - 1]) continue;   /* the proof doesn't need it */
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
