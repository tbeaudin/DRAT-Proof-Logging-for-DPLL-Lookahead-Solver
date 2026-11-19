/*
 * DPLL solver: resolution refutation with unit propagation.
 * See prototypes/no-lookahead/up/dpll-logger-resolution-refutation-up/dpll.py.
 *
 * The refutation of a branch tau is a clause C derived from G by resolution, with
 * C | tau the empty clause. At the root tau is empty, so C is the empty clause.
 * At a conflict, analyze() derives C by resolving away the implied literals, so C
 * mentions only decision literals, and is RUP. Only C is written, not the steps.
 */
#include <stdlib.h>

#include "analyze.h"
#include "dpll_skeleton.h"
#include "proof_logger.h"
#include "proof_tree.h"

typedef struct {
    ProofLogger logger;
    const Formula *formula;
    ProofTree *tree;
    Analyzer *analyzer;
    uint64_t inductive_calls;   /* calls to conflict_inductive_case */
    uint64_t skipped;           /* of those, how many reused a child's node */
} ResolutionRefutation;

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, int32_t clause,
                                const UpState *state) {
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* No decisions involved: the conflict clause itself is the proof leaf. */
    if (path_len == 0 && state->trail_n == 0) return pt_leaf(self->tree, NODE_INPUT, NULL, 0);
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    ProofNode *node = analyze(self->analyzer, self->tree, state, clause, true);
    return pt_note(node, WHY_CONFLICT, path_len, path_len ? lit_dense(path[path_len - 1]) : 0);
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    ProofNode *node_pos = ref_pos, *node_neg = ref_neg;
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

static void export_proof(void *self, void *refutation, ProofWriter *proof) {
    (void)self;
    pc_rr_header(proof);
    pt_export(refutation, proof);
}

static double skipped_resolution_rate(void *logger) {
    ResolutionRefutation *self = logger;
    return self->inductive_calls ? (double)self->skipped / (double)self->inductive_calls : 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    (void)proof;
    ResolutionRefutation *self = calloc(1, sizeof *self);
    if (!self) exit(1);
    self->logger.base.export_proof = export_proof;
    self->logger.base.skipped_resolution_rate = skipped_resolution_rate;
    self->logger.conflict_base_case = conflict_base_case;
    self->logger.conflict_inductive_case = conflict_inductive_case;
    self->formula = formula;
    self->tree = pt_new();
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
