/*
 * Shared skeleton for the no-lookahead DPLL solvers without unit propagation.
 * See prototypes/no-lookahead/no-up/dpll_skeleton.py.
 *
 * Branch on the variables in a fixed order, trying x before -x, and stop a branch as
 * soon as some clause has every literal falsified by the decisions.
 *
 * The prototype rescans every clause at each node. Here each clause watches one
 * literal that isn't false. A clause can only become falsified when its watched
 * literal does, and the parent node had no falsified clause, so every clause falsified
 * at a node is on the watch list of the literal just falsified. Taking the lowest
 * numbered one gives the same clause as the prototype's first-match scan, so the
 * search and the proofs match it exactly.
 */
#include "dpll_skeleton.h"

#include <stdio.h>
#include <stdlib.h>

#include "proof_logger.h"

#define NO_CLAUSE UINT32_MAX

typedef struct {
    uint32_t *items;
    uint32_t n, cap;
} ClauseList;

typedef struct {
    const Formula *f;
    ProofLogger *logger;
    SearchStats *stats;
    int8_t *val;           /* literal -> 1 true, -1 false, 0 unassigned */
    ClauseList *watches;   /* literal -> clauses watching it */
    Lit *path;
    void **refutation;
} Search;

static void *checked(void *p) {
    if (!p) {
        fprintf(stderr, "out of memory\n");
        exit(1);
    }
    return p;
}

static inline void watch_push(ClauseList *l, uint32_t clause) {
    if (l->n == l->cap) {
        l->cap = l->cap ? l->cap * 2 : 4;
        l->items = checked(realloc(l->items, l->cap * sizeof *l->items));
    }
    l->items[l->n++] = clause;
}

/* Make `lit` true. Returns the lowest numbered clause this falsifies, or NO_CLAUSE. */
static uint32_t assign(Search *s, Lit lit) {
    Lit false_lit = lit_neg(lit);
    s->val[lit] = 1;
    s->val[false_lit] = -1;
    ClauseList *wl = &s->watches[false_lit];
    const uint32_t *start = s->f->start;
    const Lit *lits = s->f->lits;
    uint32_t falsified = NO_CLAUSE, j = 0;
    for (uint32_t i = 0; i < wl->n; i++) {
        uint32_t c = wl->items[i];
        bool moved = false;
        for (uint32_t k = start[c]; k < start[c + 1]; k++) {
            if (s->val[lits[k]] != -1) {
                watch_push(&s->watches[lits[k]], c);
                moved = true;
                break;
            }
        }
        if (!moved) {
            wl->items[j++] = c;   /* stays valid: undoing `lit` unfalsifies it */
            if (c < falsified) falsified = c;
        }
    }
    wl->n = j;
    return falsified;
}

static inline void undo(Search *s, Lit lit) {
    s->val[lit] = 0;
    s->val[lit_neg(lit)] = 0;
}

static bool search(Search *s, uint32_t path_len, uint32_t clause, void **ref) {
    s->stats->nodes++;
    if (clause != NO_CLAUSE) {
        s->stats->leaves++;
        *ref = s->logger->conflict_base_case(s->logger, s->path, path_len, clause);
        return false;
    }
    if (path_len == s->f->nvars) {   /* every variable set, no clause falsified: SAT */
        s->stats->leaves++;
        return true;
    }
    s->stats->inner_nodes++;
    uint32_t x = path_len;           /* next variable in the fixed order */
    Lit lits[2] = {lit_pos(x), lit_negative(x)};
    void *refs[2] = {NULL, NULL};
    for (int i = 0; i < 2; i++) {
        s->path[path_len] = lits[i];
        uint32_t falsified = assign(s, lits[i]);
        if (search(s, path_len + 1, falsified, &refs[i])) return true;
        undo(s, lits[i]);
    }
    *ref = s->logger->conflict_inductive_case(s->logger, s->path, path_len, lit_pos(x), refs[0], refs[1]);
    return false;
}

static bool dpll(const Formula *f, void *logger, SearchStats *stats, bool *model, void **refutation) {
    size_t nv = (size_t)f->nvars + 1;
    Search s = {.f = f, .logger = logger, .stats = stats};
    s.val = checked(calloc(2 * nv, sizeof *s.val));
    s.watches = checked(calloc(2 * nv, sizeof *s.watches));
    s.path = checked(malloc(nv * sizeof *s.path));

    uint32_t falsified = NO_CLAUSE;
    for (uint32_t c = 0; c < f->nclauses; c++) {
        if (f->start[c] == f->start[c + 1]) {
            if (falsified == NO_CLAUSE) falsified = c;   /* the empty clause */
        } else {
            watch_push(&s.watches[f->lits[f->start[c]]], c);
        }
    }
    bool sat = search(&s, 0, falsified, refutation);
    if (sat)
        for (uint32_t v = 0; v < f->nvars; v++) model[v] = s.val[lit_pos(v)] == 1;
    return sat;
}

int dpll_skeleton_main(int argc, char **argv, MakeLoggerFn make_logger) {
    return dpll_cli_main(argc, argv, dpll, make_logger);
}
