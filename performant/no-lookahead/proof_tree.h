/*
 * The resolution proof tree, the counterpart of ProofNode and the export code in
 * the prototypes' resolution refutation loggers.
 *
 * Clauses are sorted arrays of signed dense literals, so `sorted(set(...))`,
 * membership and resolvents are all cheap. Nodes come from a pool: when an inductive
 * step reuses one child, the other child's whole subtree can never be in the proof,
 * so it's recycled at once, and memory follows the live proof rather than the search.
 *
 * With failed literals (up-fld) a node can have several children: a failed literal's
 * refutation is a parent of every node derived through it. Those nodes are marked
 * `shared` and never recycled. The export, like the prototype's, doesn't remember what
 * it has written, so a shared node's subtree is written once for every path to it.
 */
#ifndef PROOF_TREE_H
#define PROOF_TREE_H

#include <stdbool.h>
#include <stdint.h>

#include "proof_writer.h"

typedef enum {
    NODE_INPUT,      /* a clause of the formula: never written */
    NODE_DERIVED     /* derived (a resolvent, or from conflict analysis): written */
} NodeKind;

typedef struct ProofNode {
    struct ProofNode *parent1, *parent2;
    uint32_t len;
    uint8_t kind;
    bool shared;               /* a failed literal's refutation: may have several children */
    int32_t lits[];            /* sorted, no repeats */
} ProofNode;

typedef struct ProofTree ProofTree;

ProofTree *pt_new(void);

/* A new node without parents. `lits` is unsorted, may have repeats, and is copied. */
ProofNode *pt_leaf(ProofTree *tree, NodeKind kind, const int32_t *lits, uint32_t len);

bool pt_contains(const ProofNode *node, int32_t dense);

/* (pos.clause \ {-p}) U (neg.clause \ {p}), with pos and neg as parents. */
ProofNode *pt_resolve(ProofTree *tree, ProofNode *pos, ProofNode *neg, int32_t p);

/* Recycle a node and its subtree, sparing shared nodes. */
void pt_discard(ProofTree *tree, ProofNode *node);

/* Write a derived node and its subtree, parents first, as pt_export does below the root. */
void pt_write(ProofNode *node, ProofWriter *proof);

/* linearize_resolution_proof_tree plus the writing loop of export_proof. */
void pt_export(ProofNode *root, ProofWriter *proof);

#endif
