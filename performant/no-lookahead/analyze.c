#include "analyze.h"

#include <stdio.h>
#include <stdlib.h>

struct Analyzer {
    bool *in_clause;     /* literal -> in C */
    Lit *touched;        /* every literal ever added to C */
    uint32_t ntouched;
    int32_t *out;
    int32_t *hints;      /* analyze_lrat: the IDs of the clauses resolved with, latest first */
    const uint32_t *lemma_of;   /* analyze_lrat_prefix's, for lrat_clause_id */
};

static void *checked(void *p) {
    if (!p) {
        fprintf(stderr, "out of memory\n");
        exit(1);
    }
    return p;
}

Analyzer *analyzer_new(const UpState *s) {
    Analyzer *a = checked(calloc(1, sizeof *a));
    size_t nl = 2 * ((size_t)s->nvars + 1);
    a->in_clause = checked(calloc(nl, sizeof *a->in_clause));
    a->touched = checked(malloc(nl * sizeof *a->touched));
    a->out = checked(malloc(nl * sizeof *a->out));
    a->hints = checked(malloc(((size_t)s->nvars + 1) * sizeof *a->hints));   /* a reason per variable, + the conflict */
    return a;
}

static inline void add(Analyzer *a, Lit l) {
    if (!a->in_clause[l]) {
        a->in_clause[l] = true;
        /* At most once per literal: once resolved away, a literal can't come back,
         * since a reason only has literals assigned before the one it forced. */
        a->touched[a->ntouched++] = l;
    }
}

/* C as a node, which empties it. With `nhints`, the node keeps a->hints[0 .. nhints). */
static ProofNode *take(Analyzer *a, ProofTree *tree, NodeKind kind, uint32_t nhints) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < a->ntouched; i++) {
        Lit l = a->touched[i];
        if (a->in_clause[l]) {
            a->in_clause[l] = false;
            a->out[n++] = lit_dense(l);
        }
    }
    return pt_leaf_hints(tree, kind, a->out, n, a->hints, nhints);
}

uint32_t lrat_clause_id(const UpState *s, int32_t c, const uint32_t *lemma_of) {
    uint32_t i = (uint32_t)c;
    return i < s->nformula ? i + 1 : s->nformula + 1 + lemma_of[i - s->nformula];
}

/* analyze_prefix, and with `lrat` the LRAT ID or hints of analyze_lrat_prefix. */
static ProofNode *run(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, uint32_t trail_n,
                      bool always_derived, bool lrat) {
    a->ntouched = 0;
    for (uint32_t i = s->start[conflict]; i < s->start[conflict + 1]; i++) add(a, s->lits[i]);

    bool resolved = false;   /* C.derived in the prototype */
    uint32_t nhints = 0;
    for (uint32_t t = trail_n; t-- > 0;) {
        Lit lit = s->trail[t];
        int32_t r = s->reason[lit_var(lit)];
        /* a decision, a failed literal's negation, or not in the clause */
        if (r == REASON_DECISION || r == REASON_FAILED_LIT || !a->in_clause[lit_neg(lit)]) continue;
        a->in_clause[lit_neg(lit)] = false;
        for (uint32_t i = s->start[r]; i < s->start[r + 1]; i++) {
            Lit l = s->lits[i];
            if (l != lit) add(a, l);
        }
        if (lrat) a->hints[nhints++] = (int32_t)lrat_clause_id(s, r, a->lemma_of);
        resolved = true;
    }
    if (!lrat) return take(a, tree, resolved || always_derived ? NODE_DERIVED : NODE_INPUT, 0);
    if (!resolved) {
        ProofNode *node = take(a, tree, NODE_INPUT, 0);
        node->id = lrat_clause_id(s, conflict, a->lemma_of);
        return node;
    }
    for (uint32_t i = 0, j = nhints - 1; i < j; i++, j--) {   /* to trail order */
        int32_t h = a->hints[i];
        a->hints[i] = a->hints[j];
        a->hints[j] = h;
    }
    a->hints[nhints++] = (int32_t)lrat_clause_id(s, conflict, a->lemma_of);
    return take(a, tree, NODE_DERIVED, nhints);
}

ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, bool always_derived) {
    return run(a, tree, s, conflict, s->trail_n, always_derived, false);
}

ProofNode *analyze_lrat(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict) {
    return analyze_lrat_prefix(a, tree, s, conflict, s->trail_n, NULL);
}

ProofNode *analyze_lrat_prefix(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, uint32_t trail_n,
                               const uint32_t *lemma_of) {
    a->lemma_of = lemma_of;
    return run(a, tree, s, conflict, trail_n, false, true);
}

ProofNode *analyze_prefix(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, uint32_t trail_n,
                          bool always_derived) {
    return run(a, tree, s, conflict, trail_n, always_derived, false);
}
