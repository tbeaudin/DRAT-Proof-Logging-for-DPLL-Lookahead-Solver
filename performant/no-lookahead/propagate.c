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
    s->nformula = f->nclauses;
    s->stats = stats;
    s->start = f->start;
    s->lits = f->lits;
    s->clause_cap = f->nclauses;
    size_t nlits = f->start[f->nclauses];
    size_t nv = (size_t)f->nvars + 1;
    s->val = checked(calloc(2 * nv, sizeof *s->val));
    s->reason = checked(malloc(nv * sizeof *s->reason));
    s->refutation = checked(calloc(nv, sizeof *s->refutation));
    s->trail = checked(malloc(nv * sizeof *s->trail));
    s->watches = checked(calloc(2 * nv, sizeof *s->watches));
    s->queue = checked(malloc(((size_t)f->nclauses + 1) * sizeof *s->queue));
    s->queued = checked(calloc((size_t)f->nclauses + 1, sizeof *s->queued));
    s->initial = checked(malloc(((size_t)f->nclauses + 1) * sizeof *s->initial));
    s->wstart = checked(malloc(((size_t)f->nclauses + 1) * sizeof *s->wstart));
    s->wlits = checked(malloc((nlits + 1) * sizeof *s->wlits));
    s->lits_cap = s->wlits_cap = (uint32_t)nlits;
    s->pass = 1;
    s->pos = -1;
    s->fresh = true;

    /* Each clause's distinct literals, for the watches. */
    uint32_t *seen = checked(calloc(2 * nv, sizeof *seen));   /* literal -> clause + 1 */
    uint32_t w = 0;
    for (uint32_t c = 0; c < f->nclauses; c++) {
        s->wstart[c] = w;
        for (uint32_t i = f->start[c]; i < f->start[c + 1]; i++) {
            Lit l = f->lits[i];
            if (seen[l] != c + 1) {
                seen[l] = c + 1;
                s->wlits[w++] = l;
            }
        }
        if (f->start[c + 1] - f->start[c] <= 1) s->initial[s->ninitial++] = c;
    }
    s->wstart[f->nclauses] = w;
    free(seen);

    /* Size the lists up front, so the first search doesn't reallocate them. */
    for (uint32_t c = 0; c < f->nclauses; c++) {
        uint32_t b = s->wstart[c], len = s->wstart[c + 1] - b;
        if (len >= 1) s->watches[s->wlits[b]].cap++;
        if (len >= 2) s->watches[s->wlits[b + 1]].cap++;
    }
    for (size_t l = 0; l < 2 * nv; l++) {
        if (s->watches[l].cap)
            s->watches[l].items = checked(malloc(s->watches[l].cap * sizeof(Watch)));
    }
    for (uint32_t c = 0; c < f->nclauses; c++) {
        uint32_t b = s->wstart[c], len = s->wstart[c + 1] - b;
        if (len >= 2) {
            watch_push(&s->watches[s->wlits[b]], c, s->wlits[b + 1]);
            watch_push(&s->watches[s->wlits[b + 1]], c, s->wlits[b]);
        } else if (len == 1) {   /* e.g. `1` or `1 1`: actionable once its literal is false */
            watch_push(&s->watches[s->wlits[b]], c, s->wlits[b]);
        }
    }
}

/* ------------------------------------------------------------------ adding clauses */

static void grow_clauses(UpState *s) {
    uint32_t cap = s->clause_cap ? 2 * s->clause_cap : 16;
    size_t n = (size_t)cap + 1;
    if (!s->owns_clauses) {   /* copy the formula's arrays, which aren't ours to grow */
        uint32_t *start = checked(malloc(n * sizeof *start));
        memcpy(start, s->start, ((size_t)s->nclauses + 1) * sizeof *start);
        s->start = start;
        Lit *lits = checked(malloc(((size_t)s->lits_cap + 1) * sizeof *lits));
        memcpy(lits, s->lits, (size_t)s->start[s->nclauses] * sizeof *lits);
        s->lits = lits;
        s->owns_clauses = true;
    } else {
        s->start = checked(realloc(s->start, n * sizeof *s->start));
    }
    s->wstart = checked(realloc(s->wstart, n * sizeof *s->wstart));
    s->queue = checked(realloc(s->queue, n * sizeof *s->queue));
    s->queued = checked(realloc(s->queued, n * sizeof *s->queued));
    memset(s->queued + s->clause_cap + 1, 0, (size_t)(cap - s->clause_cap) * sizeof *s->queued);
    s->clause_cap = cap;
}

uint32_t up_add_clause(UpState *s, const Lit *lits, uint32_t n, Lit w0, Lit w1) {
    if (s->nclauses == s->clause_cap || !s->owns_clauses) grow_clauses(s);
    uint32_t c = s->nclauses;
    uint32_t b = s->start[c], wb = s->wstart[c];
    if (b + n > s->lits_cap) {
        while (b + n > s->lits_cap) s->lits_cap = 2 * s->lits_cap + 16;
        s->lits = checked(realloc(s->lits, ((size_t)s->lits_cap + 1) * sizeof *s->lits));
    }
    if (wb + n > s->wlits_cap) {
        while (wb + n > s->wlits_cap) s->wlits_cap = 2 * s->wlits_cap + 16;
        s->wlits = checked(realloc(s->wlits, ((size_t)s->wlits_cap + 1) * sizeof *s->wlits));
    }
    memcpy(s->lits + b, lits, n * sizeof *lits);
    s->start[c + 1] = b + n;
    /* The distinct literals, the two watched ones first. */
    Lit *w = s->wlits + wb;
    uint32_t k = 0;
    w[k++] = w0;
    w[k++] = w1;
    for (uint32_t i = 0; i < n; i++) {
        bool seen = false;
        for (uint32_t j = 0; j < k && !seen; j++) seen = w[j] == lits[i];
        if (!seen) w[k++] = lits[i];
    }
    s->wstart[c + 1] = wb + k;
    watch_push(&s->watches[w0], c, w1);
    watch_push(&s->watches[w1], c, w0);
    s->nclauses = c + 1;
    return c;
}

static void unwatch(WatchList *wl, uint32_t c) {
    for (uint32_t i = wl->n; i-- > 0;) {   /* added late, so most likely near the end */
        if (wl->items[i].clause == c) {
            memmove(wl->items + i, wl->items + i + 1, (wl->n - i - 1) * sizeof *wl->items);
            wl->n--;
            return;
        }
    }
}

void up_remove_clauses(UpState *s, uint32_t n) {
    while (s->nclauses > n) {
        uint32_t c = --s->nclauses;
        /* Watched on its first two distinct literals, wherever the watches moved them. */
        unwatch(&s->watches[s->wlits[s->wstart[c]]], c);
        unwatch(&s->watches[s->wlits[s->wstart[c] + 1]], c);
    }
}

/* ------------------------------------------------------------------ the queue */

static void queue_push(UpState *s, uint64_t key) {
    uint64_t *q = s->queue;
    uint32_t i = s->queue_n++;
    while (i) {
        uint32_t parent = (i - 1) / 2;
        if (q[parent] <= key) break;
        q[i] = q[parent];
        i = parent;
    }
    q[i] = key;
}

static uint64_t queue_pop(UpState *s) {
    uint64_t *q = s->queue;
    uint64_t top = q[0], last = q[--s->queue_n];
    uint32_t n = s->queue_n, i = 0;
    for (;;) {
        uint32_t child = 2 * i + 1;
        if (child >= n) break;
        if (child + 1 < n && q[child + 1] < q[child]) child++;
        if (q[child] >= last) break;
        q[i] = q[child];
        i = child;
    }
    if (n) q[i] = last;
    return top;
}

/* Queue clause c for the prototype's next visit to it. Already queued: that visit comes
 * first, and it's the same one. */
static inline void schedule(UpState *s, uint32_t c) {
    if (s->queued[c]) return;
    s->queued[c] = 1;
    uint64_t pass = (int64_t)c > s->pos ? s->pass : (uint64_t)s->pass + 1;
    queue_push(s, pass << 32 | c);
}

/* ------------------------------------------------------------------ assigning */

void up_assign(UpState *s, Lit l, int32_t reason) {
    int8_t *val = s->val;
    Lit false_lit = lit_neg(l);
    val[l] = 1;
    val[false_lit] = -1;
    s->reason[lit_var(l)] = reason;
    s->trail[s->trail_n++] = l;
    s->stats->propagations++;

    /* The clauses watching false_lit: move the watch, or the clause may be actionable now. */
    WatchList *wl = &s->watches[false_lit];
    Watch *items = wl->items;
    Lit *wlits = s->wlits;
    const uint32_t *wstart = s->wstart;
    uint32_t n = wl->n, i = 0, j = 0;
    while (i < n) {
        Watch w = items[i++];
        if (val[w.blocker] == 1) {
            items[j++] = w;
            continue;
        }
        Lit *c = wlits + wstart[w.clause];
        uint32_t len = wstart[w.clause + 1] - wstart[w.clause];
        if (len >= 2) {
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
        }
        /* Every other distinct literal is false (or the clause is satisfied by c[0]):
         * the clause may be unit or falsified, depending on its repeats. */
        items[j++] = w;
        schedule(s, w.clause);
    }
    wl->n = j;
}

/* ------------------------------------------------------------------ propagate */

int32_t up_propagate(UpState *s) {
    if (s->fresh) {
        s->fresh = false;
        for (uint32_t i = 0; i < s->ninitial; i++) schedule(s, s->initial[i]);
    }
    const int8_t *val = s->val;
    int32_t conflict = NO_CONFLICT;
    while (s->queue_n) {
        uint64_t key = queue_pop(s);
        uint32_t c = (uint32_t)key;
        s->queued[c] = 0;
        s->pass = (uint32_t)(key >> 32);
        s->pos = c;

        /* The prototype's visit: satisfied, all false, or exactly one occurrence not false. */
        uint32_t unassigned = 0;
        Lit unit = 0;
        bool satisfied = false;
        for (uint32_t i = s->start[c]; i < s->start[c + 1]; i++) {
            Lit l = s->lits[i];
            if (val[l] == 1) {
                satisfied = true;
                break;
            }
            if (val[l] == 0) {
                unassigned++;
                unit = l;
            }
        }
        if (satisfied) continue;
        if (unassigned == 0) {
            conflict = (int32_t)c;
            break;
        }
        if (unassigned == 1) up_assign(s, unit, (int32_t)c);
    }
    /* After a conflict the rest of the scan doesn't happen. */
    for (uint32_t i = 0; i < s->queue_n; i++) s->queued[(uint32_t)s->queue[i]] = 0;
    s->queue_n = 0;
    s->pass = 1;
    s->pos = -1;
    return conflict;
}
