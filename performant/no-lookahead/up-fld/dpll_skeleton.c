/*
 * Shared skeleton for the DPLL solvers with unit propagation and failed literal detection.
 * See prototypes/no-lookahead/up-fld/dpll_skeleton.py.
 *
 * After unit propagation, each node runs lookahead(): it probes both polarities of each
 * unassigned variable until no literal fails, then branches on the variable with the
 * highest MOMs weight, trying x before -x.
 *
 * The functions here mirror the prototype's preselect, moms and lookahead. One difference
 * in how the work is done: the prototype's moms rescans the clauses for every variable.
 * The assignment doesn't change within a pass that keeps its weights, so this scans once
 * per pass, on the first weight asked for, and gets the same weights.
 */
#include "dpll_skeleton.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "proof_logger.h"
#include "propagate.h"

#define MOMS_K 10   /* how heavily moms favours total occurrences over balance between polarities */

/* A decision heuristic: weights each variable that survives probing. */
typedef struct DecisionHeuristic {
    void *state;
    bool uses_probe_trails;    /* if not, the skeleton needn't keep the trails of the probes */
    void (*begin_pass)(void *state);
    int64_t (*weight)(void *state, const UpState *s, uint32_t variable,
                      const Lit *trail_pos, uint32_t trail_pos_n,
                      const Lit *trail_neg, uint32_t trail_neg_n);
} DecisionHeuristic;

typedef struct {
    UpState up;
    ProofLogger *logger;
    SearchStats *stats;
    DecisionHeuristic heuristic;
    Lit *path;
    uint32_t *candidates;      /* preselect's result */
    Lit *trail_pos;            /* copy of the positive probe's trail */
} Search;

/* ------------------------------------------------------------------ preselect */

/* The variables to probe under the current assignment: for now, every unassigned one. */
static uint32_t preselect(const UpState *s, uint32_t *out) {
    uint32_t n = 0;
    for (uint32_t v = 0; v < s->nvars; v++)
        if (s->val[lit_pos(v)] == 0) out[n++] = v;
    return n;
}

/* ------------------------------------------------------------------ moms */

/* MOMs (Maximum Occurrences in clauses of Minimum Size):
 * (f(x) + f(-x)) * 2^k + f(x) * f(-x), where f(l) counts the occurrences of l in the
 * shortest clauses not yet satisfied, with falsified literals removed. */
typedef struct {
    bool ready;
    uint64_t *occurrences;     /* literal -> f(l): the shortest clauses it's in */
    uint32_t *counted_in;      /* literal -> the clause + 1 that last counted it */
    uint32_t *reduced_len;     /* clause -> length with false literals removed; 0 if satisfied */
} Moms;

static void moms_begin_pass(void *state) { ((Moms *)state)->ready = false; }

static void moms_count(Moms *m, const UpState *s) {
    uint32_t smallest = UINT32_MAX;
    const int8_t *val = s->val;
    for (uint32_t c = 0; c < s->nclauses; c++) {
        uint32_t len = 0;
        bool satisfied = false;
        for (uint32_t i = s->start[c]; i < s->start[c + 1]; i++) {
            int8_t v = val[s->lits[i]];
            if (v == 1) {
                satisfied = true;
                break;
            }
            if (v == 0) len++;
        }
        m->reduced_len[c] = satisfied ? 0 : len;
        if (!satisfied && len < smallest) smallest = len;
    }
    memset(m->occurrences, 0, 2 * (size_t)s->nvars * sizeof *m->occurrences);
    memset(m->counted_in, 0, 2 * (size_t)s->nvars * sizeof *m->counted_in);
    for (uint32_t c = 0; c < s->nclauses; c++) {
        if (m->reduced_len[c] != smallest) continue;
        for (uint32_t i = s->start[c]; i < s->start[c + 1]; i++) {
            Lit l = s->lits[i];
            /* `variable in clause`: a repeated literal counts once */
            if (val[l] == 0 && m->counted_in[l] != c + 1) {
                m->counted_in[l] = c + 1;
                m->occurrences[l]++;
            }
        }
    }
    m->ready = true;
}

static int64_t moms(void *state, const UpState *s, uint32_t variable, const Lit *trail_pos,
                    uint32_t trail_pos_n, const Lit *trail_neg, uint32_t trail_neg_n) {
    (void)trail_pos, (void)trail_pos_n, (void)trail_neg, (void)trail_neg_n;
    Moms *m = state;
    if (!m->ready) moms_count(m, s);
    int64_t pos = (int64_t)m->occurrences[lit_pos(variable)];
    int64_t neg = (int64_t)m->occurrences[lit_negative(variable)];
    return ((pos + neg) << MOMS_K) + pos * neg;
}

static DecisionHeuristic moms_heuristic(const Formula *f) {
    Moms *m = calloc(1, sizeof *m);
    if (!m) exit(1);
    m->occurrences = malloc((2 * (size_t)f->nvars + 1) * sizeof *m->occurrences);
    m->counted_in = malloc((2 * (size_t)f->nvars + 1) * sizeof *m->counted_in);
    m->reduced_len = malloc(((size_t)f->nclauses + 1) * sizeof *m->reduced_len);
    if (!m->occurrences || !m->counted_in || !m->reduced_len) exit(1);
    return (DecisionHeuristic){.state = m, .uses_probe_trails = false,
                               .begin_pass = moms_begin_pass, .weight = moms};
}

/* ------------------------------------------------------------------ lookahead */

#define NO_VARIABLE UINT32_MAX

/* Failed literal detection, repeated until no literal fails, then choose a branching variable.
 *
 * s->up is the current assignment tau, already unit propagated without conflict. On return
 * it's tau extended by the failed literals and what they imply; the negation of a failed
 * literal has the reason FailedLit(refutation).
 *
 * Returns true if a conflict was detected, with *refutation a refutation of the formula under
 * `path`. Otherwise false, with *x the variable to branch on, or NO_VARIABLE if nothing is
 * left unassigned. */
static bool lookahead(Search *s, uint32_t path_len, uint32_t *x, void **refutation) {
    UpState *up = &s->up;
    DecisionHeuristic *h = &s->heuristic;
    uint32_t best = NO_VARIABLE;
    int64_t best_weight = 0;
    bool changed = true;
    *x = NO_VARIABLE;

    while (changed) {
        changed = false;
        best = NO_VARIABLE;    /* rebuilt each pass: a failed literal makes earlier weights stale */
        h->begin_pass(h->state);
        uint32_t ncandidates = preselect(up, s->candidates);
        for (uint32_t i = 0; i < ncandidates; i++) {
            uint32_t variable = s->candidates[i];
            if (up->val[lit_pos(variable)] != 0) continue;   /* assigned by a failed literal earlier in this pass */

            Lit probes[2] = {lit_pos(variable), lit_negative(variable)};
            uint32_t mark = up->trail_n, trail_pos_n = 0, trail_neg_n = 0;
            bool failed = false;
            for (int p = 0; p < 2; p++) {
                Lit lit = probes[p];
                s->stats->probes++;
                up_assign(up, lit, REASON_DECISION);
                int32_t conflict = up_propagate(up);
                if (conflict != NO_CONFLICT) {
                    /* lit failed, so -lit holds. If -lit also fails, this propagate finds the conflict. */
                    void *ref = s->logger->failed_literal(s->logger, s->path, path_len, lit, conflict, up);
                    s->stats->failed_literals++;
                    up_undo(up, mark);
                    if (!s->logger->refutation_contains(s->logger, ref, lit_neg(lit))) {
                        /* ref already refutes `path`: it refutes path + [lit], and its clause
                         * doesn't mention -lit. */
                        *refutation = ref;
                        return true;
                    }
                    up_assign(up, lit_neg(lit), REASON_FAILED_LIT);
                    up->refutation[lit_var(lit)] = ref;
                    conflict = up_propagate(up);
                    if (conflict != NO_CONFLICT) {
                        /* The conflict was detected before choosing a decision variable, so
                         * this is a base case conflict. */
                        *refutation = s->logger->conflict_base_case(s->logger, s->path, path_len, conflict, up);
                        return true;
                    }
                    changed = true;
                    failed = true;
                    break;
                }
                if (h->uses_probe_trails) {
                    uint32_t n = up->trail_n;
                    if (p == 0) {
                        trail_pos_n = n;
                        memcpy(s->trail_pos, up->trail, n * sizeof *up->trail);
                    } else {
                        trail_neg_n = n;
                    }
                }
                up_undo(up, mark);
            }
            /* Neither polarity failed. A pass with a failed literal will be repeated, so
             * its weights would be thrown away. */
            if (!failed && !changed) {
                int64_t weight = h->weight(h->state, up, variable, s->trail_pos, trail_pos_n,
                                           up->trail, trail_neg_n);
                if (best == NO_VARIABLE || weight > best_weight) {   /* ties: the first one, as max() does */
                    best = variable;
                    best_weight = weight;
                }
            }
        }
    }
    *x = best;
    return false;
}

/* ------------------------------------------------------------------ search */

static bool search(Search *s, uint32_t path_len, void **ref) {
    UpState *up = &s->up;
    s->stats->nodes++;
    int32_t conflict = up_propagate(up);
    if (conflict != NO_CONFLICT) {
        s->stats->leaves++;
        *ref = s->logger->conflict_base_case(s->logger, s->path, path_len, conflict, up);
        return false;
    }
    uint32_t x = NO_VARIABLE;
    if (lookahead(s, path_len, &x, ref)) {
        s->stats->leaves++;
        return false;
    }
    if (x == NO_VARIABLE) {   /* every variable set, no clause falsified: SAT */
        s->stats->leaves++;
        return true;
    }
    s->stats->inner_nodes++;
    Lit lits[2] = {lit_pos(x), lit_negative(x)};
    void *refs[2] = {NULL, NULL};
    for (int i = 0; i < 2; i++) {
        /* path holds only the decisions, since the loggers shouldn't log literals implied by unit prop. */
        uint32_t mark = up->trail_n;
        s->path[path_len] = lits[i];
        up_assign(up, lits[i], REASON_DECISION);
        if (search(s, path_len + 1, &refs[i])) return true;
        up_undo(up, mark);
    }
    *ref = s->logger->conflict_inductive_case(s->logger, s->path, path_len, lit_pos(x), refs[0], refs[1]);
    return false;
}

static bool dpll(const Formula *f, void *logger, SearchStats *stats, bool *model, void **refutation) {
    Search s = {.logger = logger, .stats = stats};
    up_init(&s.up, f, stats);
    size_t nv = (size_t)f->nvars + 1;
    s.path = malloc(nv * sizeof *s.path);
    s.candidates = malloc(nv * sizeof *s.candidates);
    s.trail_pos = malloc(nv * sizeof *s.trail_pos);
    if (!s.path || !s.candidates || !s.trail_pos) exit(1);
    s.heuristic = moms_heuristic(f);
    bool sat = search(&s, 0, refutation);
    if (sat)
        for (uint32_t v = 0; v < f->nvars; v++) model[v] = s.up.val[lit_pos(v)] == 1;
    return sat;
}

int dpll_skeleton_main(int argc, char **argv, MakeLoggerFn make_logger) {
    return dpll_cli_main(argc, argv, dpll, make_logger);
}
