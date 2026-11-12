/*
 * DPLL solver: resolution refutation, with each failed literal resolved once, at its node, and
 * hyper binary resolution.
 * See prototypes/no-lookahead/up-fld-hbr/dpll-logger-resolution-refutation-up-fld-alt-hbr/dpll.py.
 *
 * It's ../../up-fld/dpll-logger-resolution-refutation-up-fld-alt plus the clauses learned by
 * hyper binary resolution: D = analyze(reason of x), which stops at failed literals' negations
 * as every analyze here does, so it's derived from clauses the checker has and is written at
 * once. From then on it's a clause like the formula's. Its failed literals are closed with
 * the others, when their node is refuted.
 *
 * A failed literal is treated as an implicit branch whose `lit` side its refutation F closed:
 *   - analyze() stops at the negation of a failed literal, as at a decision, so the clauses of
 *     the subtree keep `lit` (analyzer_stop_at_failed_literals);
 *   - the node remembers (lit, F) for each of its failed literals;
 *   - once the node's refutation D is final, it's resolved with each F on `lit`, newest first,
 *     skipping an F whose literal D doesn't contain (that F is recycled).
 * Every F then has at most one child, so no node is shared and the proof is a tree.
 *
 * A node's refutation is final when its parent combines it with its sibling's
 * (conflict_inductive_case) or, for the root, at export. The prototype keeps the failed
 * literals in a dict keyed by the node's path. Here they're one stack: the search is depth
 * first, so when a node combines its children, the second child's failed literals are on top,
 * the first child's below them, and every deeper node's were already closed. Each entry
 * records its node's depth and last decision, which tells the two children apart.
 */
#include <stdlib.h>

#include "analyze.h"
#include "dpll_skeleton.h"
#include "proof_logger.h"
#include "proof_tree.h"

typedef struct {
    uint32_t depth;     /* path_len of the node that found it */
    Lit last;           /* that node's last decision (unused at the root) */
    Lit lit;            /* the failed literal; its negation was assigned */
    ProofNode *ref;     /* F, which refutes the node + lit and contains -lit */
} Pending;

typedef struct {
    ProofLogger logger;
    ProofTree *tree;
    ProofWriter *proof;
    Analyzer *analyzer;
    Pending *pending;
    uint32_t npending, cap;
    uint64_t inductive_calls;   /* calls to conflict_inductive_case */
    uint64_t skipped;           /* of those, how many reused a child's node */
} ResolutionRefutation;

static Analyzer *analyzer(ResolutionRefutation *self, const UpState *state) {
    if (!self->analyzer) {
        self->analyzer = analyzer_new(state);
        analyzer_stop_at_failed_literals(self->analyzer);
    }
    return self->analyzer;
}

/* close() in the prototype: `node` is the final refutation of the node at `depth` whose last
 * decision is `last`. Resolve away that node's failed literals, newest first. */
static ProofNode *close_node(ResolutionRefutation *self, uint32_t depth, Lit last, ProofNode *node) {
    while (self->npending) {
        Pending *top = &self->pending[self->npending - 1];
        if (top->depth != depth || (depth > 0 && top->last != last)) break;
        int32_t p = lit_dense(top->lit);
        if (pt_contains(node, p))   /* the subtree used -lit */
            node = pt_resolve(self->tree, top->ref, node, p);
        else
            pt_discard(self->tree, top->ref);
        self->npending--;
    }
    return node;
}

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, int32_t clause,
                                const UpState *state) {
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* No decisions involved: the conflict clause itself is the proof leaf. */
    if (path_len == 0 && state->trail_n == 0) return pt_leaf(self->tree, NODE_INPUT, NULL, 0);
    return analyze(analyzer(self, state), self->tree, state, clause, false);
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
    return pt_resolve(self->tree, node_pos, node_neg, p);
}

static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    ProofNode *node = analyze(analyzer(self, state), self->tree, state, conflict, false);
    /* The skeleton assigns -lit only if F mentions it; otherwise F refutes `path` itself. */
    if (pt_contains(node, lit_dense(lit_neg(lit)))) {
        if (self->npending == self->cap) {
            self->cap = self->cap ? 2 * self->cap : 64;
            self->pending = realloc(self->pending, self->cap * sizeof *self->pending);
            if (!self->pending) exit(1);
        }
        self->pending[self->npending++] = (Pending){
            .depth = path_len, .last = path_len ? path[path_len - 1] : 0, .lit = lit, .ref = node};
    }
    return node;
}

static uint32_t hyper_binary(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                             uint32_t x_pos, const UpState *state, Lit *out) {
    (void)path, (void)path_len, (void)lit;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    Lit x = state->trail[x_pos];
    ProofNode *node = analyze_prefix(analyzer(self, state), self->tree, state, state->reason[lit_var(x)], x_pos,
                                     false);
    pt_write(node, self->proof);   /* no parents: only the clause itself */
    for (uint32_t i = 0; i < node->len; i++) out[i] = lit_from_dense(node->lits[i]);
    uint32_t n = node->len;
    pt_discard(self->tree, node);
    return n;
}

static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger;
    return pt_contains(refutation, lit_dense(lit));
}

static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    ResolutionRefutation *self = logger;
    if (!refutation) return;   /* SAT: no refutation to write */
    pt_export(close_node(self, 0, 0, refutation), proof);
}

static double skipped_resolution_rate(void *logger) {
    ResolutionRefutation *self = logger;
    return self->inductive_calls ? (double)self->skipped / (double)self->inductive_calls : 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    (void)formula;
    ResolutionRefutation *self = calloc(1, sizeof *self);
    if (!self) exit(1);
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
