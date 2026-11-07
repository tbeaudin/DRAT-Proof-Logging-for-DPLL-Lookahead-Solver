/*
 * DPLL solver: resolution refutation, with failed literal detection.
 * See prototypes/no-lookahead/up-fld/dpll-logger-resolution-refutation-up-fld/dpll.py.
 *
 * Given a formula G and a non-failing partial assignment tau, the solver either extends tau
 * to a satisfying assignment, or produces a resolution proof of a clause C from G such that
 * C | tau is the empty clause. At the top level tau is empty, so C is the empty clause.
 *
 *   - A failed literal is refuted like a conflict on path + [lit]: analyze gives D, where
 *     D only has negated decisions, normally including -lit.
 *   - That refutation is the reason for -lit (FailedLit), so a later analyze() resolves on
 *     its clause just as it does on a clause of the formula: C still only mentions decisions.
 *   - Resolving on it makes the clause so far and the refutation the parents of the resolvent,
 *     so both are written before it. One refutation can be the parent of many nodes, and the
 *     export writes it (and what it depends on) once for each, as the prototype does.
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
    (void)path;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    /* No decisions involved: the conflict clause itself is the proof leaf. */
    if (path_len == 0 && state->trail_n == 0) return pt_leaf(self->tree, NODE_INPUT, NULL, 0);
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    return analyze(self->analyzer, self->tree, state, clause, false);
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

/* conflict_base_case(path + [lit], ...) in the prototype. path + [lit] isn't empty, so
 * that's always analyze. */
static void *failed_literal(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                            int32_t conflict, const UpState *state) {
    (void)path, (void)path_len, (void)lit;
    ResolutionRefutation *self = (ResolutionRefutation *)logger;
    if (!self->analyzer) self->analyzer = analyzer_new(state);
    ProofNode *node = analyze(self->analyzer, self->tree, state, conflict, false);
    node->shared = true;   /* the reason for -lit: a parent of every node resolved on it */
    return node;
}

static bool refutation_contains(ProofLogger *logger, void *refutation, Lit lit) {
    (void)logger;
    return pt_contains(refutation, lit_dense(lit));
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
    self->logger.refutation_contains = refutation_contains;
    self->formula = formula;
    self->tree = pt_new();
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
