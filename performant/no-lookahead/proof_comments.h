/*
 * The comments the loggers write into their DRAT proofs: one "c ..." line before each lemma,
 * saying where in the search tree it comes from and why it was logged. drat-trim skips them.
 * The counterpart of prototypes/no-lookahead/proof_comments.py, and the text is the same,
 * byte for byte.
 *
 * Comments aren't lemmas: they leave the writer's counts alone, and with no proof file
 * nothing is formatted.
 */
#ifndef PROOF_COMMENTS_H
#define PROOF_COMMENTS_H

#include <stdint.h>

#include "formula.h"
#include "proof_writer.h"

/* Failed paths: the comments show the node's whole path of decisions. A clause is printed
 * sorted, without repeats. */
void pc_fp_header(ProofWriter *w);
void pc_fp_conflict(ProofWriter *w, const Lit *path, uint32_t path_len, const Lit *clause, uint32_t clause_len);
void pc_fp_branch(ProofWriter *w, const Lit *path, uint32_t path_len, Lit var);   /* var: its positive literal */
void pc_fp_failed_literal(ProofWriter *w, const Lit *path, uint32_t path_len, Lit lit, const Lit *clause,
                          uint32_t clause_len);
void pc_fp_hyper_binary(ProofWriter *w, const Lit *path, uint32_t path_len, Lit lit, Lit x);

/* Resolution refutation: the comments give the depth of the search node. Literals are signed
 * dense, as in the proof tree. */
typedef enum {
    WHY_NONE,            /* no comment */
    WHY_CONFLICT,        /* conflict analysis at a node; lit: its last decision (0 at the root) */
    WHY_FAILED_LIT,      /* conflict analysis of the probe of lit */
    WHY_BRANCH,          /* both branches on lit (positive) refuted, resolved on it */
    WHY_CLOSE,           /* failed literal lit resolved away once its node was refuted */
    WHY_CLOSE_LRAT       /* the same, in an LRAT proof (up-fld, up-fld-hbr) */
} Why;

void pc_rr_header(ProofWriter *w);
void pc_rr_lrat_header(ProofWriter *w);   /* the LRAT proofs of up-fld and up-fld-hbr */
void pc_rr_empty_clause(ProofWriter *w);
void pc_rr_node(ProofWriter *w, Why why, uint32_t depth, int32_t lit);
void pc_rr_hyper_binary(ProofWriter *w, uint32_t depth, int32_t lit, int32_t x);

#endif
