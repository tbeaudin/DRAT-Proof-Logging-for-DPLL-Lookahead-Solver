#include "analyze.h"

#include <stdio.h>
#include <stdlib.h>

struct Analyzer {
    bool *in_clause;     /* literal -> in C */
    Lit *touched;        /* every literal ever added to C */
    uint32_t ntouched;
    int32_t *out;
    bool stop_at_failed;   /* see analyzer_stop_at_failed_literals */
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

void analyzer_stop_at_failed_literals(Analyzer *a) { a->stop_at_failed = true; }

static inline void add(Analyzer *a, Lit l) {
    if (!a->in_clause[l]) {
        a->in_clause[l] = true;
        /* At most once per literal: once resolved away, a literal can't come back,
         * since a reason only has literals assigned before the one it forced. */
        a->touched[a->ntouched++] = l;
    }
}

/* C as it is now, as a node with the given parents. If `clear`, C is emptied. */
static ProofNode *current(Analyzer *a, ProofTree *tree, NodeKind kind, ProofNode *parent1,
                          ProofNode *parent2, bool clear) {
    uint32_t n = 0;
    for (uint32_t i = 0; i < a->ntouched; i++) {
        Lit l = a->touched[i];
        if (a->in_clause[l]) {
            if (clear) a->in_clause[l] = false;
            a->out[n++] = lit_dense(l);
        }
    }
    ProofNode *node = pt_leaf(tree, kind, a->out, n);
    node->parent1 = parent1;
    node->parent2 = parent2;
    return node;
}

ProofNode *analyze(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, bool always_derived) {
    return analyze_prefix(a, tree, s, conflict, s->trail_n, always_derived);
}

ProofNode *analyze_prefix(Analyzer *a, ProofTree *tree, const UpState *s, int32_t conflict, uint32_t trail_n,
                          bool always_derived) {
    a->ntouched = 0;
    for (uint32_t i = s->start[conflict]; i < s->start[conflict + 1]; i++) add(a, s->lits[i]);

    bool resolved = false;                       /* C.derived in the prototype */
    ProofNode *parent1 = NULL, *parent2 = NULL;  /* C.parent1, C.parent2 */
    for (uint32_t t = trail_n; t-- > 0;) {
        Lit lit = s->trail[t];
        uint32_t var = lit_var(lit);
        int32_t r = s->reason[var];
        if (r == REASON_DECISION || !a->in_clause[lit_neg(lit)]) continue;
        if (r == REASON_FAILED_LIT && a->stop_at_failed) continue;
        if (r == REASON_FAILED_LIT) {
            /* ProofNode(resolvent, parent1=C, parent2=R.refutation). C is the conflict clause
             * itself if nothing was resolved yet: an input clause, which writes nothing,
             * the same as no parent. */
            ProofNode *before = resolved ? current(a, tree, NODE_DERIVED, parent1, parent2, false) : NULL;
            ProofNode *ref = s->refutation[var];
            a->in_clause[lit_neg(lit)] = false;
            for (uint32_t i = 0; i < ref->len; i++) {
                Lit l = lit_from_dense(ref->lits[i]);
                if (l != lit) add(a, l);
            }
            parent1 = before;
            parent2 = ref;
        } else {   /* UnitProp: same parents */
            a->in_clause[lit_neg(lit)] = false;
            for (uint32_t i = s->start[r]; i < s->start[r + 1]; i++) {
                Lit l = s->lits[i];
                if (l != lit) add(a, l);
            }
        }
        resolved = true;
    }
    NodeKind kind = resolved || always_derived ? NODE_DERIVED : NODE_INPUT;
    return current(a, tree, kind, parent1, parent2, true);
}
