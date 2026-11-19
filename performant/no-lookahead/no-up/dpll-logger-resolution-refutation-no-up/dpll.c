/*
 * DPLL solver: resolution refutation, without unit propagation.
 * See prototypes/no-lookahead/no-up/dpll-logger-resolution-refutation-no-up/dpll.py.
 *
 * Given a formula G and a partial assignment tau, the solver either extends tau to a
 * satisfying assignment or produces a resolution proof of a clause C from G such that
 * C | tau is the empty clause. At the root tau is empty, so C is the empty clause.
 * Each resolvent is RUP, and the logged clauses are exactly those resolvents.
 */
#include <stdio.h>
#include <stdlib.h>

#include "dpll_skeleton.h"
#include "proof_logger.h"
#include "proof_tree.h"

typedef struct {
    ProofLogger logger;
    const Formula *formula;
    ProofTree *tree;
    int32_t *scratch;
    uint64_t inductive_calls;   /* calls to conflict_inductive_case */
    uint64_t skipped;           /* of those, how many reused a child's node */
} ResolutionRefutation;

/* Base case: a falsified clause of G forms a leaf. */
static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, uint32_t clause) {
    (void)path, (void)path_len;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    const Formula *f = self->formula;
    uint32_t len = f->start[clause + 1] - f->start[clause];
    for (uint32_t i = 0; i < len; i++) self->scratch[i] = lit_dense(f->lits[f->start[clause] + i]);
    return pt_leaf(self->tree, NODE_INPUT, self->scratch, len);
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
    uint32_t longest = 0;   /* repeats included */
    for (uint32_t c = 0; c < formula->nclauses; c++)
        if (formula->start[c + 1] - formula->start[c] > longest) longest = formula->start[c + 1] - formula->start[c];
    self->scratch = malloc(((size_t)longest + 1) * sizeof *self->scratch);
    if (!self->tree || !self->scratch) exit(1);
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
