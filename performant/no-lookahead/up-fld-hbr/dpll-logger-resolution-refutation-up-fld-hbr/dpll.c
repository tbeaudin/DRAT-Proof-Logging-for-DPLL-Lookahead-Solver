/*
 * DPLL solver: resolution refutation, with failed literal detection and hyper binary resolution.
 * The proof is written in LRAT, as up-fld's is.
 * See prototypes/no-lookahead/up-fld-hbr/dpll-logger-resolution-refutation-up-fld-hbr/dpll.py.
 *
 * It's ../../up-fld/dpll-logger-resolution-refutation-up-fld plus the clauses learned by
 * hyper binary resolution: D = analyze(reason of x), which stops at failed literals' negations
 * as every analyze here does, so it's derived from clauses the checker has. From then on it's
 * a clause like the formula's. Its failed literals are closed with the others, when their node
 * is refuted. The lemmas are kept, and export_proof writes the ones the proof needs, in the
 * order learned, before the proof tree: those the derivation of a kept clause goes through (a
 * conflict at a search node, the probe of a failed literal whose refutation is used, and the
 * lemmas these need in turn; see cone()). The logger decides this itself, as the prototype does
 * (`needed`).
 *
 * In LRAT, a lemma's hints are those of its analysis (analyze_lrat_prefix), kept when it's
 * learned. Analyses name a lemma by its lemma number, as the clause numbers of added clauses are
 * reused once the search leaves their node (lrat_clause_id in analyze.h); export_proof numbers
 * the lemmas it writes and maps those names to their LRAT IDs (LratIds in proof_tree.h). Every
 * lemma an analysis goes through is in the cone of a kept clause, so it's needed, with what it
 * depends on: it's written, and before any clause naming it.
 *
 * A failed literal is treated as an implicit branch whose `lit` side its refutation F closed:
 *   - analyze() stops at the negation of a failed literal, as at a decision, so the clauses of
 *     the subtree keep `lit`;
 *   - the node remembers (lit, F) for each of its failed literals;
 *   - once the node's refutation D is final, it's resolved with each F on `lit`, newest first,
 *     skipping an F whose literal D doesn't contain (that F is recycled).
 * Every F then has at most one child, so the proof is a tree. F itself isn't written: the close
 * resolvent is RUP from the node's refutation (written before it), the formula and the needed
 * lemmas, as F came from conflict analysis (NODE_UNWRITTEN, see close_node); in LRAT, F's hints
 * stand in for it in the close's.
 *
 * A node's refutation is final when its parent combines it with its sibling's
 * (conflict_inductive_case) or, for the root, at export. The prototype keeps the failed
 * literals in a dict keyed by the node's path. Here they're one stack: the search is depth
 * first, so when a node combines its children, the second child's failed literals are on top,
 * the first child's below them, and every deeper node's were already closed. Each entry
 * records its node's depth and last decision, which tells the two children apart.
 */
#include <stdlib.h>

#include <stdint.h>
#include <string.h>

#include "analyze.h"
#include "dpll_skeleton.h"
#include "proof_logger.h"
#include "proof_tree.h"

typedef struct {
    uint32_t depth;     /* path_len of the node that found it */
    Lit last;           /* that node's last decision (unused at the root) */
    Lit lit;            /* the failed literal; its negation was assigned */
    ProofNode *ref;     /* F, which refutes the node + lit and contains -lit */
    uint32_t hbr;       /* F's hyper binary lemmas start at pending_hbr[hbr], up to the next entry's */
} Pending;

typedef struct {
    uint32_t depth;     /* path_len of the node whose probe learned it */
    int32_t lit, x;     /* probing lit forced x (dense) */
} LemmaNote;

typedef struct {
    ProofLogger logger;
    ProofTree *tree;
    ProofWriter *proof;
    Analyzer *analyzer;
    Pending *pending;
    uint32_t npending, cap;
    uint64_t inductive_calls;   /* calls to conflict_inductive_case */
    uint64_t skipped;           /* of those, how many reused a child's node */
    int32_t *lemma_lits;        /* the lemmas' literals (dense), one after the other */
    size_t nlits, lits_cap;
    size_t *lemma_end;          /* lemma -> where its literals end in lemma_lits */
    int32_t *lemma_hints;       /* the lemmas' hints (lrat_clause_id), one after the other */
    size_t nhints, hints_cap;
    size_t *hints_end;          /* lemma -> where its hints end in lemma_hints */
    LemmaNote *lemma_note;      /* lemma -> what its comment says */
    uint32_t nlemmas, lemmas_cap;
    /* Which lemmas the proof needs: the ones the derivation of a clause it keeps goes through
     * (cone(), the prototype's hbr_in_cone). */
    uint8_t *needed;            /* lemma -> the proof needs it */
    uint32_t needed_cap, dep_start_cap;
    uint32_t *dep_start;        /* lemma -> its deps are deps[dep_start[l] .. dep_start[l + 1]) */
    uint32_t *deps, ndeps, deps_cap;
    uint32_t *pending_hbr;      /* the pending failed literals' lemmas, a stack like `pending` */
    uint32_t npending_hbr, pending_hbr_cap;
    uint32_t *in_cone;          /* literal -> cone_id while it's in the current cone */
    uint32_t cone_id;
    uint32_t *found, nfound, found_cap;   /* the lemmas the walk found; then a stack */
    uint32_t nformula;          /* the formula's clauses, IDs 1 .. nformula in LRAT */
} ResolutionRefutation;

/* Room for `need` elements of `size` bytes; never NULL, so p + 0 and memcpy from it are defined. */
static void *grow(void *p, uint32_t *cap, uint32_t need, size_t size) {
    if (p && need <= *cap) return p;
    while (*cap < need || *cap == 0) *cap = *cap ? 2 * *cap : 1024;
    p = realloc(p, (size_t)*cap * size);
    if (!p) exit(1);
    return p;
}

static void found_push(ResolutionRefutation *self, uint32_t lemma) {
    self->found = grow(self->found, &self->found_cap, self->nfound + 1, sizeof *self->found);
    self->found[self->nfound++] = lemma;
}

/* Add the false literals of clause c to the cone. If c is a lemma (lemmas->lemma_of, which the
 * skeleton sets once hyper_binary returns, so a lemma's own clause is never in its cone) it's
 * found: an LRAT hint names it, even as the reason of its own x (see hbr_in_cone in the
 * prototype). */
static void cone_add(ResolutionRefutation *self, const UpState *s, uint32_t c, uint32_t *open) {
    if (c >= s->nformula) found_push(self, self->logger.lemmas->lemma_of[c - s->nformula]);
    for (uint32_t i = s->start[c]; i < s->start[c + 1]; i++) {
        Lit l = s->lits[i];
        if (s->val[l] == -1 && self->in_cone[l] != self->cone_id) {
            self->in_cone[l] = self->cone_id;
            (*open)++;
        }
    }
}

/* hbr_in_cone in the prototype: the lemmas the derivation from clause number `clause` goes
 * through, walking back from trail[trail_n - 1], into self->found (appended). `clause` is a
 * conflict (trail_n: the whole trail), or the reason of trail[trail_n]. The walk is analyze's:
 * the reasons of the literals whose negations are in the cone, stopping at decisions and at
 * failed literals' negations. It stops once every false literal in the cone is explained. */
static void cone(ResolutionRefutation *self, const UpState *s, uint32_t clause, uint32_t trail_n) {
    if (!self->nlemmas) return;   /* no lemma to find */
    if (!self->in_cone) {
        self->in_cone = calloc(2 * ((size_t)s->nvars + 1), sizeof *self->in_cone);
        if (!self->in_cone) exit(1);
    }
    if (++self->cone_id == 0) {   /* wrapped: forget the old marks */
        memset(self->in_cone, 0, 2 * ((size_t)s->nvars + 1) * sizeof *self->in_cone);
        self->cone_id = 1;
    }
    uint32_t open = 0;   /* false literals in the cone whose trail literal hasn't been reached */
    cone_add(self, s, clause, &open);
    for (uint32_t t = trail_n; open && t-- > 0;) {
        Lit lit = s->trail[t];
        if (self->in_cone[lit_neg(lit)] != self->cone_id) continue;
        open--;
        int32_t r = s->reason[lit_var(lit)];
        if (r >= 0) cone_add(self, s, (uint32_t)r, &open);
    }
}

/* need() in the prototype, for the lemmas list[0 .. n): mark them and their deps, transitively.
 * `list` may be self->found itself. */
static void need(ResolutionRefutation *self, const uint32_t *list, uint32_t n) {
    uint32_t base = self->nfound;
    if (list != self->found) {
        self->found = grow(self->found, &self->found_cap, base + n, sizeof *self->found);
        if (n) memcpy(self->found + base, list, n * sizeof *list);
        self->nfound = base + n;
    }
    while (self->nfound > (list == self->found ? 0 : base)) {
        uint32_t lemma = self->found[--self->nfound];
        if (self->needed[lemma]) continue;
        self->needed[lemma] = 1;
        uint32_t nd = self->dep_start[lemma + 1] - self->dep_start[lemma];
        self->found = grow(self->found, &self->found_cap, self->nfound + nd, sizeof *self->found);
        if (nd) memcpy(self->found + self->nfound, self->deps + self->dep_start[lemma], nd * sizeof *self->deps);
        self->nfound += nd;
    }
}

/* The cone of a conflict that the proof keeps: its lemmas are needed. */
static void need_cone(ResolutionRefutation *self, const UpState *s, uint32_t clause) {
    self->nfound = 0;
    cone(self, s, clause, s->trail_n);
    need(self, self->found, self->nfound);
}

static Analyzer *analyzer(ResolutionRefutation *self, const UpState *state) {
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    return self->analyzer;
}

/* close() in the prototype: `node` is the final refutation of the node at `depth` whose last
 * decision is `last`. Resolve away that node's failed literals, newest first. */
static ProofNode *close_node(ResolutionRefutation *self, uint32_t depth, Lit last, ProofNode *node) {
    while (self->npending) {
        Pending *top = &self->pending[self->npending - 1];
        if (top->depth != depth || (depth > 0 && top->last != last)) break;
        int32_t p = lit_dense(top->lit);
        if (pt_contains(node, p)) {   /* the subtree used -lit */
            /* F is needed to compute the resolvent, but not in the proof: the resolvent is RUP
             * without it (node forces lit, and unit propagation from lit replays F's analysis).
             * This close is F's only use: analyze stops at failed literals, and F is pending
             * only if it has -lit, so it's never a node's refutation itself. */
            if (top->ref->kind == NODE_DERIVED) top->ref->kind = NODE_UNWRITTEN;
            /* The close's RUP check replays F's analysis: F's lemmas are needed. */
            self->nfound = 0;
            if (self->npending_hbr > top->hbr)
                need(self, self->pending_hbr + top->hbr, self->npending_hbr - top->hbr);
            node = pt_note(pt_resolve(self->tree, top->ref, node, p), WHY_CLOSE_LRAT, depth, p);
        } else {
            pt_discard(self->tree, top->ref);
        }
        self->npending_hbr = top->hbr;
        self->npending--;
    }
    return node;
}

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, int32_t clause,
                                const UpState *state) {
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* No decisions involved: the conflict clause itself is the proof leaf. */
    if (path_len == 0 && state->trail_n == 0) {
        ProofNode *leaf = pt_leaf(self->tree, NODE_INPUT, NULL, 0);
        leaf->id = lrat_clause_id(state, clause, self->logger.lemmas->lemma_of);
        return leaf;
    }
    ProofNode *node = analyze_lrat_prefix(analyzer(self, state), self->tree, state, clause, state->trail_n,
                                          self->logger.lemmas->lemma_of);
    need_cone(self, state, (uint32_t)clause);
    return pt_note(node, WHY_CONFLICT, path_len, path_len ? lit_dense(path[path_len - 1]) : 0);
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* The second child's failed literals are on top of the first's. */
    ProofNode *node_neg = close_node(self, path_len + 1, lit_neg(lit), ref_neg);
    ProofNode *node_pos = close_node(self, path_len + 1, lit, ref_pos);
    int32_t p = lit_dense(lit);
    self->inductive_calls++;

    /* If the sub-proof doesn't use ~p, it's valid for tau alone. */
    if (!pt_contains(node_pos, -p)) {
        self->skipped++;
        pt_discard(self->tree, node_neg);
        return node_pos;
    }
    /* If the sub-proof doesn't use p, it's valid for tau alone. */
    if (!pt_contains(node_neg, p)) {
        self->skipped++;
        pt_discard(self->tree, node_pos);
        return node_neg;
    }
    return pt_note(pt_resolve(self->tree, node_pos, node_neg, p), WHY_BRANCH, path_len, p);
}

static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    ProofNode *node = analyze_lrat_prefix(analyzer(self, state), self->tree, state, conflict, state->trail_n,
                                          self->logger.lemmas->lemma_of);
    pt_note(node, WHY_FAILED_LIT, path_len, lit_dense(lit));
    /* The skeleton assigns -lit only if F mentions it; otherwise F refutes `path` itself. */
    if (pt_contains(node, lit_dense(lit_neg(lit)))) {
        if (self->npending == self->cap) {
            self->cap = self->cap ? 2 * self->cap : 64;
            self->pending = realloc(self->pending, self->cap * sizeof *self->pending);
            if (!self->pending) exit(1);
        }
        /* F's lemmas, needed if F is closed (close_node) */
        uint32_t begin = self->npending_hbr;
        self->nfound = 0;
        cone(self, state, (uint32_t)conflict, state->trail_n);
        self->pending_hbr = grow(self->pending_hbr, &self->pending_hbr_cap, begin + self->nfound,
                                 sizeof *self->pending_hbr);
        if (self->nfound) memcpy(self->pending_hbr + begin, self->found, self->nfound * sizeof *self->found);
        self->npending_hbr = begin + self->nfound;
        self->pending[self->npending++] = (Pending){
            .depth = path_len, .last = path_len ? path[path_len - 1] : 0, .lit = lit, .ref = node, .hbr = begin};
    } else {
        need_cone(self, state, (uint32_t)conflict);   /* F refutes the node itself */
    }
    return node;
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    Lit x = state->trail[x_pos];
    int32_t reason = state->reason[lit_var(x)];
    ProofNode *node = analyze_lrat_prefix(analyzer(self, state), self->tree, state, reason, x_pos,
                                          self->logger.lemmas->lemma_of);
    /* Its hints, as for any analysis result. (Something is always resolved: the reason has another
     * literal the probe falsified than -lit; if not, the lemma would be the reason, its own hint.) */
    const int32_t *hints = node->lits + node->len;
    uint32_t nhints = node->nhints;
    int32_t own = (int32_t)node->id;
    if (node->kind == NODE_INPUT) hints = &own, nhints = 1;
    /* Kept for export_proof, as lemma number nlemmas (lemmas->n). */
    if (self->nlemmas == self->lemmas_cap) {
        self->lemmas_cap = self->lemmas_cap ? 2 * self->lemmas_cap : 1024;
        self->lemma_end = realloc(self->lemma_end, self->lemmas_cap * sizeof *self->lemma_end);
        self->lemma_note = realloc(self->lemma_note, self->lemmas_cap * sizeof *self->lemma_note);
        self->hints_end = realloc(self->hints_end, self->lemmas_cap * sizeof *self->hints_end);
        if (!self->lemma_end || !self->lemma_note || !self->hints_end) exit(1);
    }
    if (self->nhints + nhints > self->hints_cap) {
        while (self->nhints + nhints > self->hints_cap) self->hints_cap = self->hints_cap ? 2 * self->hints_cap : 1u << 14;
        self->lemma_hints = realloc(self->lemma_hints, self->hints_cap * sizeof *self->lemma_hints);
        if (!self->lemma_hints) exit(1);
    }
    for (uint32_t i = 0; i < nhints; i++) self->lemma_hints[self->nhints++] = hints[i];
    self->hints_end[self->nlemmas] = self->nhints;
    if (self->nlits + node->len > self->lits_cap) {
        while (self->nlits + node->len > self->lits_cap) self->lits_cap = self->lits_cap ? 2 * self->lits_cap : 1u << 14;
        self->lemma_lits = realloc(self->lemma_lits, self->lits_cap * sizeof *self->lemma_lits);
        if (!self->lemma_lits) exit(1);
    }
    for (uint32_t i = 0; i < node->len; i++) {
        self->lemma_lits[self->nlits++] = node->lits[i];
        out[i] = lit_from_dense(node->lits[i]);
    }
    /* Its deps: the lemmas its analysis goes through (before it's a lemma itself). */
    uint32_t lemma = self->nlemmas;
    self->nfound = 0;
    cone(self, state, (uint32_t)state->reason[lit_var(x)], x_pos);
    self->needed = grow(self->needed, &self->needed_cap, lemma + 1, sizeof *self->needed);
    self->needed[lemma] = 0;
    self->dep_start = grow(self->dep_start, &self->dep_start_cap, lemma + 2, sizeof *self->dep_start);
    if (lemma == 0) self->dep_start[0] = 0;
    self->deps = grow(self->deps, &self->deps_cap, self->ndeps + self->nfound, sizeof *self->deps);
    if (self->nfound) memcpy(self->deps + self->ndeps, self->found, self->nfound * sizeof *self->found);
    self->ndeps += self->nfound;
    self->dep_start[lemma + 1] = self->ndeps;
    self->lemma_note[self->nlemmas] = (LemmaNote){.depth = path_len, .lit = lit_dense(lit), .x = lit_dense(x)};
    self->lemma_end[self->nlemmas++] = self->nlits;
    uint32_t n = node->len;
    pt_discard(self->tree, node);
    return n;
}

static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger;
    return pt_contains(refutation, lit_dense(lit));
}

/* export_proof in the prototype: close the root (which may need more lemmas), write the lemmas the
 * proof needs, then the proof tree, in LRAT: IDs count up from the formula's last clause, the
 * lemmas first. */
static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    ResolutionRefutation *self = logger;
    pc_rr_lrat_header(proof);
    if (refutation) refutation = close_node(self, 0, 0, refutation);
    uint32_t *lemma_id = calloc((size_t)self->nlemmas + 1, sizeof *lemma_id);   /* 0: not written */
    if (!lemma_id) exit(1);
    LratIds ids = {.nformula = self->nformula, .lemma_id = lemma_id};
    uint32_t next_id = self->nformula + 1;
    for (size_t l = 0, begin = 0, hbegin = 0; l < self->nlemmas; begin = self->lemma_end[l], hbegin = self->hints_end[l++]) {
        if (!self->needed[l]) continue;   /* no clause of the proof is derived through it */
        lemma_id[l] = next_id++;
        pc_rr_hyper_binary(proof, self->lemma_note[l].depth, self->lemma_note[l].lit, self->lemma_note[l].x);
        pw_id(proof, lemma_id[l]);
        for (size_t i = begin; i < self->lemma_end[l]; i++) pw_dense(proof, self->lemma_lits[i]);
        pw_id(proof, 0);
        /* The formula's clauses and lemmas learned before it, which are marked needed with it. */
        for (size_t i = hbegin; i < self->hints_end[l]; i++)
            pw_id(proof, lrat_id(&ids, (uint32_t)self->lemma_hints[i]));
        pw_end(proof);
    }
    pt_export_lrat_ids(refutation, proof, next_id, &ids);   /* nothing if SAT */
    free(lemma_id);
}

static double skipped_resolution_rate(void *logger) {
    ResolutionRefutation *self = logger;
    return self->inductive_calls ? (double)self->skipped / (double)self->inductive_calls : 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    ResolutionRefutation *self = calloc(1, sizeof *self);
    if (!self) exit(1);
    self->nformula = formula->nclauses;
    self->logger.base.export_proof = export_proof;
    self->logger.base.skipped_resolution_rate = skipped_resolution_rate;
    self->logger.conflict_base_case = conflict_base_case;
    self->logger.conflict_inductive_case = conflict_inductive_case;
    self->logger.failed_literal = failed_literal;
    self->logger.refutation_contains = refutation_contains;
    self->logger.hyper_binary = hyper_binary;
    self->proof = proof;
    self->tree = pt_new();
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
