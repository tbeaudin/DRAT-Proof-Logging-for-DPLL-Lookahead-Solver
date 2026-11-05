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

#include "proof_writer.h"

typedef enum {
    NODE_INPUT,      /* a clause of the formula: never written */
    NODE_DERIVED,    /* parents "derived": a clause from conflict analysis */
    NODE_RESOLVENT   /* the resolvent of parent1 and parent2 */
} NodeKind;

typedef struct ProofNode {
    struct ProofNode *parent1, *parent2;
    struct ProofNode **deps;   /* failed-literal clauses that must be written first */
    uint32_t ndeps;
    uint32_t len;
    uint8_t kind;
    bool written;              /* visited by the export (a node can be reached twice) */
    bool shared;               /* a failed-literal clause: several nodes may depend on it */
    int32_t lits[];            /* sorted */
} ProofNode;

typedef struct ProofTree ProofTree;

ProofTree *pt_new(void);

/* A new leaf. `lits` is unsorted, without repeats, and is copied. */
ProofNode *pt_leaf(ProofTree *tree, NodeKind kind, const int32_t *lits, uint32_t len);

bool pt_contains(const ProofNode *node, int32_t dense);

/* (pos.clause \ {-p}) U (neg.clause \ {p}), with pos and neg as parents. */
ProofNode *pt_resolve(ProofTree *tree, ProofNode *pos, ProofNode *neg, int32_t p);

/* Recycle a node and its subtree, sparing failed-literal clauses. */
void pt_discard(ProofTree *tree, ProofNode *node);

/* linearize_resolution_proof_tree plus the writing loop of export_proof. */
void pt_export(ProofNode *root, ProofWriter *proof);

#endif
