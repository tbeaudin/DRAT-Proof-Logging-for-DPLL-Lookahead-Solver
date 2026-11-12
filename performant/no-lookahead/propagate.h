/*
 * Unit propagation, shared by the up and up-fld skeletons. It's the counterpart of
 * propagate() in their dpll_skeleton.py, and reproduces it exactly: the same literals,
 * in the same trail order, with the same reason clauses, and the same conflict clause.
 *
 * The prototype scans the clauses in order, in passes, until a pass changes nothing.
 * At each clause it visits, it skips the clause if satisfied, returns it as the conflict
 * if every literal is false, and assigns the literal if exactly one occurrence isn't false
 * (so `1 1` is never unit). Call a clause "actionable" when it's one of the latter two.
 *
 * A clause only becomes actionable when one of its literals is falsified, and stays so
 * until it's visited. So the prototype acts on it at the first visit after that moment:
 * later in the same pass if its index is past the clause being visited, otherwise in the
 * next pass. Here two watched (distinct) literals per clause notice the moment, and the
 * clause is queued under that (pass, index) key. Popping keys in order replays the
 * prototype's scan, visiting only the clauses it acts on. Visiting a clause that isn't
 * actionable does nothing, as in the prototype, so queuing a clause too often is harmless.
 *
 * Literals assigned before up_propagate (decisions, a probe) count as assigned before the
 * first pass. Starting from an empty assignment, the clauses that are actionable already
 * (empty, or one literal) are queued too.
 *
 * Where the prototypes copy `trail` and `reason` down the recursion, this keeps one
 * trail and undoes it on the way back up. Watches need no repair when undoing.
 *
 * Clauses can be added after the formula's (up-fld-hbr: hyper binary resolvents), and removed
 * again, last added first. The prototype's scan visits them after the formula's, in the order
 * added, and so does the queue here, as their indices follow on.
 */
#ifndef PROPAGATE_H
#define PROPAGATE_H

#include <stdbool.h>
#include <stdint.h>

#include "dpll_cli.h"
#include "formula.h"

#define REASON_DECISION (-1)   /* None in the prototypes; a clause index is UnitProp(clause) */
#define REASON_FAILED_LIT (-2) /* FailedLit in the prototypes: the negation of a failed literal, see refutation[] */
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
    uint32_t nformula;         /* the formula's clauses: the first nformula; then the added ones */
    uint32_t *start;           /* the clauses, as in Formula, repeats included. The formula's own */
    Lit *lits;                 /* arrays until a clause is added, then copies that grow */
    bool owns_clauses;
    uint32_t clause_cap;       /* room in start, wstart, queue, queued: clause_cap + 1 */
    uint32_t lits_cap, wlits_cap;
    uint32_t *wstart;          /* clause -> its distinct literals, wlits[wstart[c] .. wstart[c + 1]) */
    Lit *wlits;                /* the first two of each clause are watched */
    uint32_t *initial;         /* clauses actionable under the empty assignment */
    uint32_t ninitial;
    int8_t *val;               /* literal -> 1 true, -1 false, 0 unassigned */
    int32_t *reason;           /* variable -> clause index, or REASON_* */
    void **refutation;         /* variable -> the logger's refutation, if REASON_FAILED_LIT */
    Lit *trail;                /* true literals in the order they were assigned */
    uint32_t trail_n;
    WatchList *watches;        /* literal -> clauses watching it */
    uint64_t *queue;           /* min-heap of (pass << 32 | clause): the visits still to make */
    uint32_t queue_n;
    uint8_t *queued;           /* clause -> in the queue */
    uint32_t pass;             /* the visit being made: clause `pos` in pass `pass` */
    int64_t pos;               /* -1 before the first visit */
    bool fresh;                /* nothing propagated since the assignment was empty */
    SearchStats *stats;
} UpState;

void up_init(UpState *s, const Formula *f, SearchStats *stats);

/* Assign a literal known to be unassigned. */
void up_assign(UpState *s, Lit l, int32_t reason);

/* Returns the falsified clause the prototype's propagate returns, or NO_CONFLICT. */
int32_t up_propagate(UpState *s);

/* Add a clause after the others. `w0` and `w1` are two distinct literals of it, the only ones
 * that may be unassigned or true: the clause is watched on them. No other literal may become
 * unassigned while the clause is there, so it must be removed (up_remove_clauses) before the
 * search backtracks past where they were assigned. Returns the clause's index. */
uint32_t up_add_clause(UpState *s, const Lit *lits, uint32_t n, Lit w0, Lit w1);

/* Remove the added clauses from index `n` on. Not during up_propagate. */
void up_remove_clauses(UpState *s, uint32_t n);

/* Back to the assignment that had `mark` literals. */
static inline void up_undo(UpState *s, uint32_t mark) {
    for (uint32_t i = mark; i < s->trail_n; i++) {
        Lit l = s->trail[i];
        s->val[l] = 0;
        s->val[lit_neg(l)] = 0;
    }
    s->trail_n = mark;
    if (mark == 0) s->fresh = true;
}

#endif
