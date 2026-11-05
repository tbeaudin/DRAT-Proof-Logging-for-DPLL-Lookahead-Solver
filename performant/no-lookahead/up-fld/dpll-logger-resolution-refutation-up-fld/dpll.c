/*
 * DPLL solver: resolution refutation, with failed literal detection.
 *
 * The prototype's logger in prototypes/no-lookahead/up-fld/ doesn't implement
 * failed_literal yet. This follows the design it was planned around (see README):
 *
 *   - A failed literal is analyzed like a conflict, with the probed literal as a decision,
 *     which gives D | -lit, where D only has negated decisions. Unlike a failed path's
 *     lemma, D only has the decisions that mattered.
 *   - That clause is recorded as the reason for -lit, so a later analyze() resolves on it
 *     just as it does on a clause of the formula: C still only mentions decisions.
 *   - A clause derived through it is only RUP if it's written first, so it's recorded as a
 *     dependency, and the proof is a DAG rather than a tree: one failed literal can be used
 *     by many leaves below it. A failed-literal clause no surviving node depends on is
 *     never written.
 */
#include <stdio.h>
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
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* No decisions involved: the conflict clause itself is the proof leaf. */
    if (path_len == 0 && state->trail_n == 0) return pt_leaf(self->tree, NODE_INPUT, NULL, 0);
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    return analyze(self->analyzer, self->tree, state, clause);
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)path, (void)path_len;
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
    return pt_resolve(self->tree, node_pos, node_neg, p);
}

static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    (void)path, (void)path_len;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    ProofNode *node = analyze(self->analyzer, self->tree, state, conflict);
    node->shared = true;
    /* If the conflict didn't depend on lit, propagation would have found it without the probe. */
    if (!pt_contains(node, -lit_dense(lit))) {
        fprintf(stderr, "internal error: failed-literal clause doesn't contain the literal's negation\n");
        abort();
    }
    return node;
}

static void export_proof(void *self, void *refutation, ProofWriter *proof) {
    (void)self;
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
    self->logger.failed_literal = failed_literal;
    self->formula = formula;
    self->tree = pt_new();
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
