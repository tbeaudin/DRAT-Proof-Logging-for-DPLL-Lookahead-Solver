/*
 * Shared skeleton for the DPLL solvers with unit propagation, failed literal detection and
 * hyper binary resolution. See prototypes/no-lookahead/up-fld-hbr/dpll_skeleton.py, which
 * explains the hyper binary resolution and the choices this reproduces.
 *
 * It's ../up-fld/dpll_skeleton.c plus: after a probe that doesn't fail, hyper_binary_resolution
 * learns clauses, which up_add_clause appends to the clauses propagation uses; search removes a
 * child's clauses when it's done with the child (the prototype passes each child the node's list).
 *
 * Only the learned clauses the proof needs are written, as in the prototype ("Pruning of HBR
 * lemmas"): each conflict that becomes a refutation marks the lemmas in its cone
 * used (mark_hbr_lemmas_used), and each lemma records the lemmas in the cone of its x, which are marked
 * with it (HbrLemmas in proof_logger.h, the deps here). The cone walk is the prototype's
 * used_hbr_lemmas, except that it stops once every false literal in the cone is explained, where
 * the prototype goes on to the start of the trail and finds nothing more.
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

/* The pairs {-lit, x} learned in the current subtree, the prototype's `seen`: a hash set whose
 * entries are a stack, one per learned clause, so removing the clauses pops their entries. */
typedef struct {
    uint64_t *keys;            /* entry -> key */
    int32_t *next;             /* entry -> the next entry in its bucket, or -1 */
    uint32_t n, cap;
    int32_t *buckets;          /* hash -> its latest entry, or -1 */
    uint32_t mask;             /* buckets - 1 */
} PairSet;

typedef struct {
    UpState up;
    ProofLogger *logger;
    SearchStats *stats;
    DecisionHeuristic heuristic;
    Lit *path;
    uint32_t *candidates;      /* preselect's result */
    Lit *trail_pos;            /* copy of the positive probe's trail */
    uint32_t *probed;          /* variable -> the probe that assigned it last (probe_id) */
    uint32_t probe_id;
    Lit *clause;               /* the clause hyper_binary writes */
    PairSet pairs;
    HbrLemmas lemmas;          /* logger->lemmas */
    uint32_t lemmas_cap;
    uint32_t *dep_start;       /* lemma -> its deps are deps[dep_start[lemma] .. dep_start[lemma + 1]) */
    uint32_t *deps;            /* lemmas; only those not yet used when it was learned */
    uint32_t ndeps, deps_cap;
    uint32_t *lemma_of;        /* added clause c -> its lemma, at c - up.nformula */
    uint32_t lemma_of_cap;
    uint32_t *in_cone;         /* literal -> cone_id while it's in the current cone */
    uint32_t cone_id;
    uint32_t *found;           /* the lemmas the cone walk found; then mark_found_used's stack */
    uint32_t nfound, found_cap;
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
    for (uint32_t c = 0; c < s->nformula; c++) {   /* the formula's clauses only */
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
    for (uint32_t c = 0; c < s->nformula; c++) {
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

/* ------------------------------------------------------------------ the lemmas the proof needs */

static void *grow(void *p, uint32_t *cap, uint32_t need, size_t size) {
    if (need <= *cap) return p;
    while (*cap < need) *cap = *cap ? 2 * *cap : 64;
    p = realloc(p, (size_t)*cap * size);
    if (!p) exit(1);
    return p;
}

static void push_found(Search *s, uint32_t lemma) {
    s->found = grow(s->found, &s->found_cap, s->nfound + 1, sizeof *s->found);
    s->found[s->nfound++] = lemma;
}

/* Clause c joins the cone: record it if it's a lemma, and count its false literals that are new
 * to the cone, each of which some earlier literal of the trail explains. */
static void cone_add(Search *s, uint32_t c, uint32_t *open) {
    const UpState *up = &s->up;
    if (c >= up->nformula) push_found(s, s->lemma_of[c - up->nformula]);
    for (uint32_t i = up->wstart[c]; i < up->wstart[c + 1]; i++) {
        Lit l = up->wlits[i];
        if (s->in_cone[l] != s->cone_id) {
            s->in_cone[l] = s->cone_id;
            if (up->val[l] == -1) (*open)++;
        }
    }
}

/* used_hbr_lemmas in the prototype: the lemmas among clause c and the reasons its false literals
 * depend on, walking back from trail[trail_n - 1], into s->found. c is a conflict, or the reason
 * of trail[trail_n]: its literals other than that one were all assigned before it. */
static void used_hbr_lemmas(Search *s, uint32_t c, uint32_t trail_n) {
    const UpState *up = &s->up;
    if (++s->cone_id == 0) {   /* wrapped: forget the old marks */
        memset(s->in_cone, 0, 2 * ((size_t)up->nvars + 1) * sizeof *s->in_cone);
        s->cone_id = 1;
    }
    s->nfound = 0;
    uint32_t open = 0;   /* false literals in the cone whose negation the walk hasn't reached */
    cone_add(s, c, &open);
    for (uint32_t t = trail_n; open && t-- > 0;) {
        Lit l = up->trail[t];
        if (s->in_cone[lit_neg(l)] != s->cone_id) continue;
        open--;
        int32_t r = up->reason[lit_var(l)];
        if (r >= 0) cone_add(s, (uint32_t)r, &open);   /* decisions and failed literals end the walk */
    }
}

/* HbrLemma.mark_used in the prototype, for every lemma in s->found: mark it and its deps, transitively. */
static void mark_found_used(Search *s) {
    while (s->nfound) {
        uint32_t lemma = s->found[--s->nfound];
        if (s->lemmas.used[lemma]) continue;
        s->lemmas.used[lemma] = 1;
        s->stats->hbr_used++;
        for (uint32_t i = s->dep_start[lemma]; i < s->dep_start[lemma + 1]; i++) push_found(s, s->deps[i]);
    }
}

/* mark_hbr_lemmas_used in the prototype: clause number `conflict` is falsified by the current assignment,
 * and the conflict becomes a refutation. */
static void mark_hbr_lemmas_used(Search *s, int32_t conflict) {
    used_hbr_lemmas(s, (uint32_t)conflict, s->up.trail_n);
    mark_found_used(s);
}

/* A new lemma, number s->lemmas.n, whose deps are the lemmas in s->found. Returns its number. */
static uint32_t new_lemma(Search *s) {
    uint32_t lemma = s->lemmas.n;
    if (lemma == s->lemmas_cap) {   /* used has lemmas_cap entries, dep_start one more */
        s->lemmas_cap = s->lemmas_cap ? 2 * s->lemmas_cap : 64;
        s->lemmas.used = realloc(s->lemmas.used, s->lemmas_cap * sizeof *s->lemmas.used);
        s->dep_start = realloc(s->dep_start, ((size_t)s->lemmas_cap + 1) * sizeof *s->dep_start);
        if (!s->lemmas.used || !s->dep_start) exit(1);
    }
    s->lemmas.used[lemma] = 0;
    s->dep_start[lemma] = s->ndeps;
    for (uint32_t i = 0; i < s->nfound; i++) {
        uint32_t dep = s->found[i];
        if (s->lemmas.used[dep]) continue;   /* written anyway */
        s->deps = grow(s->deps, &s->deps_cap, s->ndeps + 1, sizeof *s->deps);
        s->deps[s->ndeps++] = dep;
    }
    s->dep_start[lemma + 1] = s->ndeps;
    s->nfound = 0;
    s->lemmas.n = lemma + 1;
    return lemma;
}

/* ------------------------------------------------------------------ hyper binary resolution */

static uint32_t pair_hash(uint64_t key) { return (uint32_t)((key * 0x9E3779B97F4A7C15ull) >> 32); }

static bool pairs_contains(const PairSet *p, uint64_t key) {
    if (!p->buckets) return false;
    for (int32_t e = p->buckets[pair_hash(key) & p->mask]; e >= 0; e = p->next[e])
        if (p->keys[e] == key) return true;
    return false;
}

static void pairs_link(PairSet *p, uint32_t e) {
    uint32_t h = pair_hash(p->keys[e]) & p->mask;
    p->next[e] = p->buckets[h];
    p->buckets[h] = (int32_t)e;
}

static void pairs_push(PairSet *p, uint64_t key) {
    if (p->n == p->cap) {
        p->cap = p->cap ? 2 * p->cap : 256;
        p->keys = realloc(p->keys, p->cap * sizeof *p->keys);
        p->next = realloc(p->next, p->cap * sizeof *p->next);
        /* Twice as many buckets as entries; relinked oldest first, so each bucket's
         * latest entry is still at its head. */
        p->mask = 2 * p->cap - 1;
        p->buckets = realloc(p->buckets, 2 * (size_t)p->cap * sizeof *p->buckets);
        if (!p->keys || !p->next || !p->buckets) exit(1);
        memset(p->buckets, -1, 2 * (size_t)p->cap * sizeof *p->buckets);
        for (uint32_t e = 0; e < p->n; e++) pairs_link(p, e);
    }
    p->keys[p->n] = key;
    pairs_link(p, p->n++);
}

/* Remove the latest entries, down to n. Each is the head of its bucket when it's removed. */
static void pairs_truncate(PairSet *p, uint32_t n) {
    while (p->n > n) {
        uint32_t e = --p->n;
        p->buckets[pair_hash(p->keys[e]) & p->mask] = p->next[e];
    }
}

/* The clauses learned in the current subtree: the added clauses, one pair entry each. */
static uint32_t learned_mark(const Search *s) { return s->up.nclauses; }

static void forget_learned(Search *s, uint32_t mark) {
    up_remove_clauses(&s->up, mark);
    pairs_truncate(&s->pairs, mark - s->up.nformula);
}

/* hyper_binary_resolution in the prototype: the probe of `lit` (at trail[mark]) didn't fail,
 * and is still assigned. Learn a clause for each literal x it forced through a clause with at
 * least two literals the probe falsified, unless {-lit, x} was learned already. */
static void hyper_binary_resolution(Search *s, uint32_t path_len, Lit lit, uint32_t mark) {
    UpState *up = &s->up;
    if (++s->probe_id == 0) {   /* wrapped: forget the old marks */
        memset(s->probed, 0, ((size_t)up->nvars + 1) * sizeof *s->probed);
        s->probe_id = 1;
    }
    uint32_t id = s->probe_id, end = up->trail_n;
    for (uint32_t i = mark; i < end; i++) s->probed[lit_var(up->trail[i])] = id;
    for (uint32_t i = mark + 1; i < end; i++) {
        Lit x = up->trail[i];
        int32_t r = up->reason[lit_var(x)];
        if (r < 0) continue;
        /* The reason's distinct literals that the probe falsified. */
        uint32_t falsified = 0;
        for (uint32_t j = up->wstart[r]; j < up->wstart[r + 1] && falsified < 2; j++) {
            Lit l = up->wlits[j];
            if (up->val[l] == -1 && s->probed[lit_var(l)] == id) falsified++;
        }
        if (falsified < 2) continue;
        Lit a = lit_neg(lit), b = x;
        uint64_t key = a < b ? (uint64_t)a << 32 | b : (uint64_t)b << 32 | a;
        if (pairs_contains(&s->pairs, key)) continue;
        pairs_push(&s->pairs, key);
        used_hbr_lemmas(s, (uint32_t)r, i);   /* the new lemma's deps */
        uint32_t n = s->logger->hyper_binary(s->logger, s->path, path_len, lit, i, up, s->clause);
        uint32_t lemma = new_lemma(s);
        /* Added while the probe is assigned; it's undone right after, which leaves the two
         * watched literals unassigned and every other one false. */
        uint32_t c = up_add_clause(up, s->clause, n, lit_neg(lit), x) - up->nformula;
        s->lemma_of = grow(s->lemma_of, &s->lemma_of_cap, c + 1, sizeof *s->lemma_of);
        s->lemma_of[c] = lemma;
        s->stats->hbr_clauses++;
    }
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
                    mark_hbr_lemmas_used(s, conflict);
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
                        mark_hbr_lemmas_used(s, conflict);
                        *refutation = s->logger->conflict_base_case(s->logger, s->path, path_len, conflict, up);
                        return true;
                    }
                    changed = true;
                    failed = true;
                    break;
                }
                hyper_binary_resolution(s, path_len, lit, mark);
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
        mark_hbr_lemmas_used(s, conflict);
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
    uint32_t learned = learned_mark(s);
    for (int i = 0; i < 2; i++) {
        /* path holds only the decisions, since the loggers shouldn't log literals implied by unit prop. */
        uint32_t mark = up->trail_n;
        s->path[path_len] = lits[i];
        up_assign(up, lits[i], REASON_DECISION);
        if (search(s, path_len + 1, &refs[i])) return true;
        up_undo(up, mark);
        forget_learned(s, learned);   /* both children start from this node's learned clauses */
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
    s.probed = calloc(nv, sizeof *s.probed);
    s.clause = malloc((nv + 2) * sizeof *s.clause);
    s.in_cone = calloc(2 * nv, sizeof *s.in_cone);
    if (!s.path || !s.candidates || !s.trail_pos || !s.probed || !s.clause || !s.in_cone) exit(1);
    s.logger->lemmas = &s.lemmas;
    s.heuristic = moms_heuristic(f);
    bool sat = search(&s, 0, refutation);
    if (sat)
        for (uint32_t v = 0; v < f->nvars; v++) model[v] = s.up.val[lit_pos(v)] == 1;
    return sat;
}

int dpll_skeleton_main(int argc, char **argv, MakeLoggerFn make_logger) {
    return dpll_cli_main(argc, argv, dpll, make_logger);
}
