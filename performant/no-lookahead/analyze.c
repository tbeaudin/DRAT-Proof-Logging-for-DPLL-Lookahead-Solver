#include "analyze.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct Analyzer {
    bool *in_clause;     /* literal -> in C */
    Lit *touched;        /* every literal ever added to C */
    uint32_t ntouched;
    int32_t *out;
    ProofNode **deps;
    uint32_t ndeps, deps_cap;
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

ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict) {
    a->ntouched = 0;
    a->ndeps = 0;
    for (uint32_t i = s->start[conflict]; i < s->start[conflict + 1]; i++) add(a, s->lits[i]);

    for (uint32_t t = s->trail_n; t-- > 0;) {
        Lit lit = s->trail[t];
        uint32_t var = lit_var(lit);
        int32_t r = s->reason[var];
        if (r == REASON_DECISION || !a->in_clause[lit_neg(lit)]) continue;
        a->in_clause[lit_neg(lit)] = false;
        if (r == REASON_LEMMA) {
            ProofNode *dep = s->lemma[var];
            if (a->ndeps == a->deps_cap) {
                a->deps_cap = a->deps_cap ? a->deps_cap * 2 : 16;
                a->deps = checked(realloc(a->deps, a->deps_cap * sizeof *a->deps));
            }
            a->deps[a->ndeps++] = dep;
            for (uint32_t i = 0; i < dep->len; i++) {
                Lit l = lit_from_dense(dep->lits[i]);
                if (l != lit) add(a, l);
            }
        } else {
            for (uint32_t i = s->start[r]; i < s->start[r + 1]; i++) {
                Lit l = s->lits[i];
                if (l != lit) add(a, l);
            }
        }
    }

    uint32_t n = 0;
    for (uint32_t i = 0; i < a->ntouched; i++) {
        Lit l = a->touched[i];
        if (a->in_clause[l]) {
            a->in_clause[l] = false;
            a->out[n++] = lit_dense(l);
        }
    }
    ProofNode *node = pt_leaf(tree, NODE_DERIVED, a->out, n);
    if (a->ndeps) {
        node->deps = checked(malloc(a->ndeps * sizeof *node->deps));
        memcpy(node->deps, a->deps, a->ndeps * sizeof *node->deps);
        node->ndeps = a->ndeps;
    }
    return node;
}
