/*
 * Unit propagation with two watched literals, shared by the up and up-fld skeletons.
 * It's the counterpart of propagate() in their dpll_skeleton.py.
 *
 * Unit propagation has one fixed point, whatever the order, so this assigns the same
 * literals and finds a conflict in exactly the same cases as the prototypes' repeated
 * scan. The conflict clause and the reasons it picks can differ from theirs.
 *
 * Where the prototypes copy `trail` and `reason` down the recursion, this keeps one
 * trail and undoes it on the way back up. Watches need no repair when undoing.
 */
#ifndef PROPAGATE_H
#define PROPAGATE_H

#include <stdint.h>

#include "dpll_cli.h"
#include "formula.h"

#define REASON_DECISION (-1)   /* None in the prototypes */
#define REASON_LEMMA (-2)      /* forced by a clause from the logger: see lemma[] */
#define NO_CONFLICT (-1)

typedef struct {
    uint32_t clause;
    Lit blocker;               /* some literal of the clause: if true, nothing to do */
} Watch;

typedef struct {
    Watch *items;
    uint32_t n, cap;
} WatchList;

typedef struct {
    uint32_t nvars, nclauses;
    uint32_t *start;           /* as in Formula */
    Lit *lits;                 /* private copy: the first two of each clause are watched */
    int8_t *val;               /* literal -> 1 true, -1 false, 0 unassigned */
    int32_t *reason;           /* variable -> clause index, or REASON_* */
    void **lemma;              /* variable -> the logger's handle, if REASON_LEMMA */
    Lit *trail;                /* true literals in the order they were assigned */
    uint32_t trail_n;
    uint32_t qhead;            /* trail[qhead..] haven't been propagated yet */
    WatchList *watches;        /* literal -> clauses watching it */
    int32_t pending_conflict;  /* found while loading the formula */
    SearchStats *stats;
} UpState;

/* Loads the formula, and queues its unit clauses for the first up_propagate. */
void up_init(UpState *s, const Formula *f, SearchStats *stats);

/* Assign a literal known to be unassigned. */
static inline void up_assign(UpState *s, Lit l, int32_t reason) {
    s->val[l] = 1;
    s->val[lit_neg(l)] = -1;
    s->reason[lit_var(l)] = reason;
    s->trail[s->trail_n++] = l;
}

/* Returns a falsified clause's index, or NO_CONFLICT. */
int32_t up_propagate(UpState *s);

/* Back to the assignment that had `mark` literals. */
static inline void up_undo(UpState *s, uint32_t mark) {
    for (uint32_t i = mark; i < s->trail_n; i++) {
        Lit l = s->trail[i];
        s->val[l] = 0;
        s->val[lit_neg(l)] = 0;
    }
    s->trail_n = mark;
    s->qhead = mark;
}

#endif
