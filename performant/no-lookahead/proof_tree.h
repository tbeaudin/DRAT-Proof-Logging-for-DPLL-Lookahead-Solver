/*
 * The resolution proof tree, the counterpart of ProofNode and the export code in
 * the prototypes' resolution refutation loggers.
 *
 * Clauses are sorted arrays of signed dense literals, so `sorted(set(...))`,
 * membership and resolvents are all cheap. Nodes come from a pool: when an inductive
 * step reuses one child, the other child's whole subtree can never be in the proof,
 * so it's recycled at once, and memory follows the live proof rather than the search.
 */
#ifndef PROOF_TREE_H
#define PROOF_TREE_H

#include <stdbool.h>
#include <stdint.h>

#include "proof_comments.h"
#include "proof_writer.h"

typedef enum {
    NODE_INPUT,      /* a clause of the formula: never written */
    NODE_DERIVED,    /* derived (a resolvent, or from conflict analysis): written */
    NODE_UNWRITTEN   /* derived, but the proof doesn't need it: not written (up-fld: a failed
                        literal's refutation, once its close is built, see close_node) */
} NodeKind;

typedef struct ProofNode {
    struct ProofNode *parent1, *parent2;
    uint32_t len;
    uint8_t kind;
    uint8_t why;               /* the comment written before it (Why, see proof_comments.h), */
    uint32_t depth;            /* with the depth of its search node */
    int32_t lit;               /* and the literal it names */
    int32_t lits[];            /* sorted, no repeats */
} ProofNode;

typedef struct ProofTree ProofTree;

ProofTree *pt_new(void);

/* A new node without parents. `lits` is unsorted, may have repeats, and is copied. */
ProofNode *pt_leaf(ProofTree *tree, NodeKind kind, const int32_t *lits, uint32_t len);

bool pt_contains(const ProofNode *node, int32_t dense);

/* Say why the node was derived: the comment written before it (see proof_comments.h). */
static inline ProofNode *pt_note(ProofNode *node, Why why, uint32_t depth, int32_t lit) {
    node->why = (uint8_t)why;
    node->depth = depth;
    node->lit = lit;
    return node;
}

/* (pos.clause \ {-p}) U (neg.clause \ {p}), with pos and neg as parents. */
ProofNode *pt_resolve(ProofTree *tree, ProofNode *pos, ProofNode *neg, int32_t p);

/* Recycle a node and its subtree. */
void pt_discard(ProofTree *tree, ProofNode *node);

/* Write a derived node and its subtree, parents first, as pt_export does below the root. */
void pt_write(ProofNode *node, ProofWriter *proof);

/* linearize_resolution_proof_tree plus the writing loop of export_proof: every derived node,
 * each after its comment. The caller writes the header first. */
void pt_export(ProofNode *root, ProofWriter *proof);

#endif
