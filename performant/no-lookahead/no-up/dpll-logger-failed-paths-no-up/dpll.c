/*
 * DPLL solver: failed paths, without unit propagation.
 * See prototypes/no-lookahead/no-up/dpll-logger-failed-paths-no-up/dpll.py.
 *
 * When a branch is found UNSAT, the solver logs the negation of the decision literals
 * on the current path, unless that branch is the second child tried at its parent.
 * Only the negations of the first-branch (positive) decisions are written: the negative
 * ones follow by unit propagation from the first branches' lemmas.
 * Each logged clause is RUP:
 *   - conflict leaf: the path itself falsifies a clause of the formula;
 *   - inner node: the first child's clause forces -x under the path, which puts the
 *     checker on the second child's path, refuted in the same way, so the second
 *     child's clause never needs to be written.
 * The root logs the empty clause "0", which completes the proof.
 */
#include <stdlib.h>

#include "dpll_skeleton.h"
#include "proof_comments.h"
#include "proof_logger.h"

typedef struct {
    ProofLogger logger;
    ProofWriter *proof;
    const Formula *formula;
} FailedPaths;

/* The skeleton tries x before -x, so a positive last literal means this was the first child
 * tried; the second child follows by unit propagation. Only the first is logged. */
static bool logged(const Lit *path, uint32_t path_len) {
    return path_len == 0 || lit_is_pos(path[path_len - 1]);
}

/* Log the negated path, after its comment (written if logged). */
static void log_path(FailedPaths *self, const Lit *path, uint32_t path_len) {
    if (logged(path, path_len)) {
        /* Only the first-branch (positive) decisions: a negative decision -x is the second child of x,
         * whose lemma, written before this subtree, forces -x given the positive decisions above it,
         * so the checker recovers it by unit propagation. */
        for (uint32_t i = 0; i < path_len; i++)
            if (lit_is_pos(path[i])) pw_lit(self->proof, lit_neg(path[i]));
        pw_end(self->proof);
    }
}

static void *conflict_base_case(ProofLogger *logger, const Lit *path, uint32_t path_len, uint32_t clause) {
    FailedPaths *self = (FailedPaths *)logger;
    const Formula *f = self->formula;
    if (logged(path, path_len))
        pc_fp_conflict(self->proof, path, path_len, f->lits + f->start[clause], f->start[clause + 1] - f->start[clause]);
    log_path(self, path, path_len);
    return NULL;
}

static void *conflict_inductive_case(ProofLogger *logger, const Lit *path, uint32_t path_len, Lit lit,
                                     void *ref_pos, void *ref_neg) {
    (void)ref_pos, (void)ref_neg;
    FailedPaths *self = (FailedPaths *)logger;
    if (logged(path, path_len)) pc_fp_branch(self->proof, path, path_len, lit);
    log_path(self, path, path_len);
    return NULL;
}

/* The lemmas were written as they were derived. */
static void export_proof(void *self, void *refutation, ProofWriter *proof) {
    (void)self, (void)refutation, (void)proof;
}

/* Every inner node logs a new lemma: nothing is ever skipped. */
static double skipped_resolution_rate(void *self) {
    (void)self;
    return 0.0;
}

static void *make_logger(const Formula *formula, ProofWriter *proof) {
    FailedPaths *self = calloc(1, sizeof *self);
    if (!self) exit(1);
    self->logger.base.export_proof = export_proof;
    self->logger.base.skipped_resolution_rate = skipped_resolution_rate;
    self->logger.conflict_base_case = conflict_base_case;
    self->logger.conflict_inductive_case = conflict_inductive_case;
    self->proof = proof;
    self->formula = formula;
    pc_fp_header(proof);
    return self;
}

int main(int argc, char **argv) { return dpll_skeleton_main(argc, argv, make_logger); }
