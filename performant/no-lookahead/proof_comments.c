#include "proof_comments.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The text, a piece at a time. Each piece is far smaller than the buffer. */

static void put_str(ProofWriter *w, const char *s) {
    size_t n = strlen(s);
    pw_reserve(w, n);
    memcpy(w->buffer + w->used, s, n);
    w->used += n;
}

static void put_int(ProofWriter *w, int64_t v) {
    char digits[24];
    int n = 0;
    uint64_t u = v < 0 ? (uint64_t)(-v) : (uint64_t)v;
    do {
        digits[n++] = (char)('0' + u % 10);
        u /= 10;
    } while (u);
    pw_reserve(w, (size_t)n + 1);
    char *out = w->buffer + w->used;
    if (v < 0) *out++ = '-';
    while (n) *out++ = digits[--n];
    w->used = (size_t)(out - w->buffer);
}

/* A signed dense literal, by its name in the DIMACS file. */
static void put_dense(ProofWriter *w, int32_t dense) {
    int32_t ext = w->ext_var[(dense > 0 ? dense : -dense) - 1];
    put_int(w, dense < 0 ? -(int64_t)ext : ext);
}

static void put_lit(ProofWriter *w, Lit l) { put_dense(w, lit_dense(l)); }

static void put_var(ProofWriter *w, Lit l) { put_dense(w, (int32_t)lit_var(l) + 1); }

/* " at the root" or " under decisions 1 -2 3". */
static void put_under(ProofWriter *w, const Lit *path, uint32_t path_len) {
    if (!path_len) {
        put_str(w, " at the root");
        return;
    }
    put_str(w, " under decisions");
    for (uint32_t i = 0; i < path_len; i++) {
        put_str(w, " ");
        put_lit(w, path[i]);
    }
}

/* " at the root" or " at depth 3". */
static void put_at(ProofWriter *w, uint32_t depth) {
    if (!depth) {
        put_str(w, " at the root");
        return;
    }
    put_str(w, " at depth ");
    put_int(w, depth);
}

static int cmp_int32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

/* "clause -3 1 2" (sorted, no repeats, as sorted(set(clause))), or "the empty clause". */
static void put_clause(ProofWriter *w, const Lit *clause, uint32_t len) {
    static int32_t *sorted;
    static uint32_t cap;
    if (len > cap) {
        cap = len * 2;
        sorted = realloc(sorted, cap * sizeof *sorted);
        if (!sorted) {
            fprintf(stderr, "out of memory\n");
            exit(1);
        }
    }
    for (uint32_t i = 0; i < len; i++) sorted[i] = lit_dense(clause[i]);
    qsort(sorted, len, sizeof *sorted, cmp_int32);
    if (!len) {
        put_str(w, "the empty clause");
        return;
    }
    put_str(w, "clause");
    for (uint32_t i = 0; i < len; i++) {
        if (i && sorted[i] == sorted[i - 1]) continue;
        put_str(w, " ");
        put_dense(w, sorted[i]);
    }
}

/* Failed paths ----------------------------------------------------------------------------- */

void pc_fp_header(ProofWriter *w) {
    if (!w->file) return;
    put_str(w, "c failed paths proof: each lemma negates the first-branch decisions of a refuted node\n");
}

void pc_fp_conflict(ProofWriter *w, const Lit *path, uint32_t path_len, const Lit *clause, uint32_t clause_len) {
    if (!w->file) return;
    put_str(w, "c conflict");
    put_under(w, path, path_len);
    put_str(w, ": ");
    put_clause(w, clause, clause_len);
    put_str(w, " is falsified\n");
}

void pc_fp_branch(ProofWriter *w, const Lit *path, uint32_t path_len, Lit var) {
    if (!w->file) return;
    put_str(w, "c both branches on ");
    put_var(w, var);
    put_str(w, " refuted");
    put_under(w, path, path_len);
    put_str(w, "\n");
}

void pc_fp_failed_literal(ProofWriter *w, const Lit *path, uint32_t path_len, Lit lit, const Lit *clause,
                          uint32_t clause_len) {
    if (!w->file) return;
    put_str(w, "c failed literal ");
    put_lit(w, lit);
    put_under(w, path, path_len);
    put_str(w, ": probing it falsifies ");
    put_clause(w, clause, clause_len);
    put_str(w, "\n");
}

void pc_fp_hyper_binary(ProofWriter *w, const Lit *path, uint32_t path_len, Lit lit, Lit x) {
    if (!w->file) return;
    put_str(w, "c hyper binary resolvent");
    put_under(w, path, path_len);
    put_str(w, ": probing ");
    put_lit(w, lit);
    put_str(w, " forces ");
    put_lit(w, x);
    put_str(w, "\n");
}

/* Resolution refutation -------------------------------------------------------------------- */

void pc_rr_header(ProofWriter *w) {
    if (!w->file) return;
    put_str(w, "c resolution refutation proof: each lemma is a resolvent derived from the search\n");
}

void pc_rr_lrat_header(ProofWriter *w) {
    if (!w->file) return;
    put_str(w, "c resolution refutation proof in LRAT: each lemma is a resolvent derived from the search,"
               " its hints the clauses it was resolved from\n");
}

void pc_rr_empty_clause(ProofWriter *w) {
    if (!w->file) return;
    put_str(w, "c the formula contains the empty clause\n");
}

void pc_rr_node(ProofWriter *w, Why why, uint32_t depth, int32_t lit) {
    if (!w->file) return;
    switch (why) {
    case WHY_NONE:
        return;
    case WHY_CONFLICT:
        put_str(w, "c conflict analysis");
        put_at(w, depth);
        if (depth) {
            put_str(w, ", last decision ");
            put_dense(w, lit);
        }
        break;
    case WHY_FAILED_LIT:
        put_str(w, "c failed literal ");
        put_dense(w, lit);
        put_at(w, depth);
        put_str(w, ": conflict analysis of its probe");
        break;
    case WHY_BRANCH:
        put_str(w, "c both branches on ");
        put_dense(w, lit);
        put_str(w, " refuted");
        put_at(w, depth);
        put_str(w, ": resolve them on ");
        put_dense(w, lit);
        break;
    case WHY_CLOSE:
    case WHY_CLOSE_LRAT:
        put_str(w, "c failed literal ");
        put_dense(w, lit);
        put_str(w, " closed");
        put_at(w, depth);
        put_str(w, ": resolve with its refutation on ");
        put_dense(w, lit > 0 ? lit : -lit);
        put_str(w, why == WHY_CLOSE ? " (not written: unit propagation rederives it)"
                                    : " (not written: its hints stand in for it)");
        break;
    }
    put_str(w, "\n");
}

void pc_rr_hyper_binary(ProofWriter *w, uint32_t depth, int32_t lit, int32_t x) {
    if (!w->file) return;
    put_str(w, "c hyper binary resolvent");
    put_at(w, depth);
    put_str(w, ": probing ");
    put_dense(w, lit);
    put_str(w, " forces ");
    put_dense(w, x);
    put_str(w, "\n");
}
