/*
 * DPLL solver: resolution refutation, with failed literal detection; each failed literal is
 * resolved once, at its node. The proof is written in LRAT (pt_export_lrat).
 * See prototypes/no-lookahead/up-fld/dpll-logger-resolution-refutation-up-fld/dpll.py.
 *
 * A failed literal is treated as an implicit branch whose `lit` side its refutation F closed:
 *   - analyze() stops at the negation of a failed literal, as at a decision, so the clauses of
 *     the subtree keep `lit`;
 *   - the node remembers (lit, F) for each of its failed literals;
 *   - once the node's refutation D is final, it's resolved with each F on `lit`, newest first,
 *     skipping an F whose literal D doesn't contain (that F is recycled).
 * Every F then has at most one child, so the proof is a tree. F itself isn't written: the close
 * resolvent is RUP from the node's refutation (written before it) and the formula, as F came
 * from conflict analysis (NODE_UNWRITTEN, see close_node); in LRAT, F's hints stand in for it in
 * the close's. (Resolving with F wherever an
 * analysis passes through -lit instead would write F, and what it depends on, once per use.)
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
    Analyzer *analyzer;
    Pending *pending;
    uint32_t npending, cap;
    uint64_t inductive_calls;   /* calls to conflict_inductive_case */
    uint64_t skipped;           /* of those, how many reused a child's node */
    uint32_t nformula;          /* the formula's clauses, IDs 1 .. nformula in LRAT */
} ResolutionRefutation;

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
            node = pt_note(pt_resolve(self->tree, top->ref, node, p), WHY_CLOSE_LRAT, depth, p);
        } else {
            pt_discard(self->tree, top->ref);
        }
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
        leaf->id = (uint32_t)clause + 1;
        return leaf;
    }
    ProofNode *node = analyze_lrat(analyzer(self, state), self->tree, state, clause);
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
    ProofNode *node = analyze_lrat(analyzer(self, state), self->tree, state, conflict);
    pt_note(node, WHY_FAILED_LIT, path_len, lit_dense(lit));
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

static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger;
    return pt_contains(refutation, lit_dense(lit));
}

static void export_proof(void *logger, void *refutation, ProofWriter *proof) {
    ResolutionRefutation *self = logger;
    pc_rr_lrat_header(proof);
    if (!refutation) return;   /* SAT: no refutation to write */
    pt_export_lrat(close_node(self, 0, 0, refutation), proof, self->nformula);
}

static double skipped_resolution_rate(void *logger) {
    ResolutionRefutation *self = logger;
    return self->inductive_calls ? (double)self->skipped / (double)self->inductive_calls : 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    (void)proof;
    ResolutionRefutation *self = calloc(1, sizeof *self);
    if (!self) exit(1);
    self->nformula = formula->nclauses;
    self->logger.base.export_proof = export_proof;
    self->logger.base.skipped_resolution_rate = skipped_resolution_rate;
    self->logger.conflict_base_case = conflict_base_case;
    self->logger.conflict_inductive_case = conflict_inductive_case;
    self->logger.failed_literal = failed_literal;
    self->logger.refutation_contains = refutation_contains;
    self->tree = pt_new();
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
