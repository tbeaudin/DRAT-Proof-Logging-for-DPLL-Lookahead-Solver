#include "propagate.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *checked(void *p) {
    if (!p) {
        fprintf(stderr, "out of memory\n");
        exit(1);
    }
    return p;
}

static inline void watch_push(WatchList *w, uint32_t clause, Lit blocker) {
    if (w->n == w->cap) {
        w->cap = w->cap ? w->cap * 2 : 4;
        w->items = checked(realloc(w->items, w->cap * sizeof *w->items));
    }
    w->items[w->n].clause = clause;
    w->items[w->n].blocker = blocker;
    w->n++;
}

void up_init(UpState *s, const Formula *f, SearchStats *stats) {
    memset(s, 0, sizeof *s);
    s->nvars = f->nvars;
    s->nclauses = f->nclauses;
    s->stats = stats;
    s->start = f->start;
    size_t nlits = f->start[f->nclauses];
    size_t nv = (size_t)f->nvars + 1;
    s->lits = checked(malloc((nlits + 1) * sizeof *s->lits));
    if (nlits) memcpy(s->lits, f->lits, nlits * sizeof *s->lits);
    s->val = checked(calloc(2 * nv, sizeof *s->val));
    s->reason = checked(malloc(nv * sizeof *s->reason));
    s->lemma = checked(calloc(nv, sizeof *s->lemma));
    s->trail = checked(malloc(nv * sizeof *s->trail));
    s->watches = checked(calloc(2 * nv, sizeof *s->watches));
    s->pending_conflict = NO_CONFLICT;

    /* Size the lists up front, so the first search doesn't reallocate them. */
    for (uint32_t c = 0; c < f->nclauses; c++) {
        uint32_t b = f->start[c], len = f->start[c + 1] - b;
        if (len == 0) {   /* an empty clause is false under every assignment */
            s->pending_conflict = (int32_t)c;
            return;
        }
        if (len >= 2) {
            s->watches[s->lits[b]].cap++;
            s->watches[s->lits[b + 1]].cap++;
        }
    }
    for (size_t l = 0; l < 2 * nv; l++) {
        if (s->watches[l].cap)
            s->watches[l].items = checked(malloc(s->watches[l].cap * sizeof(Watch)));
    }
    for (uint32_t c = 0; c < f->nclauses; c++) {
        uint32_t b = f->start[c], len = f->start[c + 1] - b;
        if (len >= 2) {
            watch_push(&s->watches[s->lits[b]], c, s->lits[b + 1]);
            watch_push(&s->watches[s->lits[b + 1]], c, s->lits[b]);
        } else if (s->pending_conflict == NO_CONFLICT) {
            Lit l = s->lits[b];
            if (s->val[l] == -1) s->pending_conflict = (int32_t)c;
            else if (s->val[l] == 0) up_assign(s, l, (int32_t)c);
        }
    }
}

int32_t up_propagate(UpState *s) {
    if (s->pending_conflict != NO_CONFLICT) {
        int32_t c = s->pending_conflict;
        s->pending_conflict = NO_CONFLICT;
        return c;
    }
    int8_t *val = s->val;
    Lit *lits = s->lits;
    const uint32_t *start = s->start;
    uint64_t propagated = 0;
    int32_t conflict = NO_CONFLICT;

    while (s->qhead < s->trail_n) {
        Lit p = s->trail[s->qhead++];
        Lit false_lit = lit_neg(p);
        WatchList *wl = &s->watches[false_lit];
        Watch *items = wl->items;
        uint32_t n = wl->n, i = 0, j = 0;
        propagated++;

        while (i < n) {
            Watch w = items[i++];
            if (val[w.blocker] == 1) {
                items[j++] = w;
                continue;
            }
            Lit *c = lits + start[w.clause];
            if (c[0] == false_lit) {   /* keep the falsified watch in position 1 */
                c[0] = c[1];
                c[1] = false_lit;
            }
            Lit first = c[0];
            w.blocker = first;
            if (val[first] == 1) {
                items[j++] = w;
                continue;
            }
            uint32_t len = start[w.clause + 1] - start[w.clause];
            bool moved = false;
            for (uint32_t k = 2; k < len; k++) {
                if (val[c[k]] != -1) {
                    c[1] = c[k];
                    c[k] = false_lit;
                    watch_push(&s->watches[c[1]], w.clause, first);
                    moved = true;
                    break;
                }
            }
            if (moved) continue;

            items[j++] = w;
            if (val[first] == -1) {   /* all literals false: conflict */
                conflict = (int32_t)w.clause;
                while (i < n) items[j++] = items[i++];
                s->qhead = s->trail_n;
            } else {                  /* unit */
                up_assign(s, first, (int32_t)w.clause);
            }
        }
        wl->n = j;
        if (conflict != NO_CONFLICT) break;
    }
    s->stats->propagations += propagated;
    return conflict;
}
