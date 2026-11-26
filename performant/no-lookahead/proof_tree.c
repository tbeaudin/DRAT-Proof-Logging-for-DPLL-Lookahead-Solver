#include "proof_tree.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHUNK_BYTES ((size_t)1 << 20)

struct ProofTree {
    char *chunk;
    size_t chunk_left;
    ProofNode **free_by_len;   /* freed nodes, linked through parent1 */
    uint32_t free_cap;
    int32_t *scratch;
    uint32_t scratch_cap;
};

static void oom(void) {
    fprintf(stderr, "out of memory\n");
    exit(1);
}

ProofTree *pt_new(void) {
    ProofTree *t = calloc(1, sizeof *t);
    if (!t) oom();
    return t;
}

static ProofNode *node_alloc(ProofTree *t, uint32_t len) {
    ProofNode *n;
#ifdef CHECKED_ALLOC   /* each node on its own, so the checker sees overruns and use after free */
    (void)t;
    /* Rounded up to keep nodes aligned when each allocation ends at a guard page. */
    n = malloc((sizeof(ProofNode) + (size_t)len * sizeof(int32_t) + 7) & ~(size_t)7);
    if (!n) oom();
#else
    if (len < t->free_cap && t->free_by_len[len]) {
        n = t->free_by_len[len];
        t->free_by_len[len] = n->parent1;
    } else {
        size_t bytes = (sizeof(ProofNode) + (size_t)len * sizeof(int32_t) + 7) & ~(size_t)7;
        if (bytes > t->chunk_left) {
            size_t size = bytes > CHUNK_BYTES ? bytes : CHUNK_BYTES;
            t->chunk = malloc(size);
            if (!t->chunk) oom();
            t->chunk_left = size;
        }
        n = (ProofNode *)t->chunk;
        t->chunk += bytes;
        t->chunk_left -= bytes;
    }
#endif
    n->parent1 = n->parent2 = NULL;
    n->len = len;
    n->kind = NODE_INPUT;
    n->why = WHY_NONE;
    n->depth = 0;
    n->lit = 0;
    n->id = 0;
    n->nhints = 0;
    return n;
}

static void node_free(ProofTree *t, ProofNode *n) {
#ifdef CHECKED_ALLOC
    (void)t;
    free(n);
    return;
#else
    if (n->len >= t->free_cap) {
        uint32_t cap = t->free_cap ? t->free_cap : 64;
        while (cap <= n->len) cap *= 2;
        t->free_by_len = realloc(t->free_by_len, cap * sizeof *t->free_by_len);
        if (!t->free_by_len) oom();
        memset(t->free_by_len + t->free_cap, 0, (cap - t->free_cap) * sizeof *t->free_by_len);
        t->free_cap = cap;
    }
    n->parent1 = t->free_by_len[n->len];
    t->free_by_len[n->len] = n;
#endif
}

static int cmp_int32(const void *a, const void *b) {
    int32_t x = *(const int32_t *)a, y = *(const int32_t *)b;
    return (x > y) - (x < y);
}

ProofNode *pt_leaf(ProofTree *t, NodeKind kind, const int32_t *lits, uint32_t len) {
    return pt_leaf_hints(t, kind, lits, len, NULL, 0);
}

ProofNode *pt_leaf_hints(ProofTree *t, NodeKind kind, const int32_t *lits, uint32_t len, const int32_t *hints,
                         uint32_t nhints) {
    ProofNode *n = node_alloc(t, len + nhints);
    n->kind = (uint8_t)kind;
    if (len) memcpy(n->lits, lits, len * sizeof *lits);
    if (len <= 16) {   /* almost always: conflict clauses are short */
        for (uint32_t i = 1; i < len; i++) {
            int32_t x = n->lits[i];
            uint32_t j = i;
            while (j && n->lits[j - 1] > x) {
                n->lits[j] = n->lits[j - 1];
                j--;
            }
            n->lits[j] = x;
        }
    } else {
        qsort(n->lits, len, sizeof *n->lits, cmp_int32);
    }
    uint32_t k = 0;   /* drop repeats: the clause is a set */
    for (uint32_t i = 0; i < len; i++)
        if (k == 0 || n->lits[k - 1] != n->lits[i]) n->lits[k++] = n->lits[i];
    n->len = k;   /* node_free files it under k, which its allocation covers */
    if (nhints) memcpy(n->lits + k, hints, nhints * sizeof *hints);
    n->nhints = nhints;
    return n;
}

bool pt_contains(const ProofNode *n, int32_t d) {
    uint32_t lo = 0, hi = n->len;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        if (n->lits[mid] < d) lo = mid + 1;
        else if (n->lits[mid] > d) hi = mid;
        else return true;
    }
    return false;
}

ProofNode *pt_resolve(ProofTree *t, ProofNode *pos, ProofNode *neg, int32_t p) {
    uint32_t need = pos->len + neg->len;
    if (need > t->scratch_cap) {
        t->scratch_cap = need * 2;
        t->scratch = realloc(t->scratch, t->scratch_cap * sizeof *t->scratch);
        if (!t->scratch) oom();
    }
    int32_t *out = t->scratch;
    uint32_t i = 0, j = 0, k = 0;
    while (i < pos->len || j < neg->len) {
        int32_t v;
        if (j >= neg->len || (i < pos->len && pos->lits[i] <= neg->lits[j])) {
            v = pos->lits[i++];
            if (v == -p) continue;
            /* The same literal in both: take it once. */
            if (j < neg->len && neg->lits[j] == v) j++;
        } else {
            v = neg->lits[j++];
            if (v == p) continue;
        }
        out[k++] = v;
    }
    ProofNode *n = node_alloc(t, k);
    if (k) memcpy(n->lits, out, k * sizeof *out);
    n->kind = NODE_DERIVED;
    n->parent1 = pos;
    n->parent2 = neg;
    return n;
}

void pt_discard(ProofTree *t, ProofNode *n) {
    if (!n) return;
    pt_discard(t, n->parent1);
    pt_discard(t, n->parent2);
    node_free(t, n);
}

/* Post-order, as linearize_resolution_proof_tree. */
static void write_node(ProofNode *n, ProofWriter *proof) {
    if (n == NULL) return;
    write_node(n->parent1, proof);
    write_node(n->parent2, proof);
    if (n->kind != NODE_DERIVED) return;   /* in the formula already, or not needed */
    pc_rr_node(proof, (Why)n->why, n->depth, n->lit);
    if (n->len == 0) pw_space(proof);
    for (uint32_t i = 0; i < n->len; i++) pw_dense(proof, n->lits[i]);
    pw_end(proof);
}

void pt_write(ProofNode *node, ProofWriter *proof) { write_node(node, proof); }

void pt_export(ProofNode *root, ProofWriter *proof) {
    if (!root) return;   /* SAT: no refutation to write */
    if (root->kind == NODE_INPUT) {   /* the formula has the empty clause */
        pc_rr_empty_clause(proof);
        pw_end(proof);
        return;
    }
    write_node(root, proof);
}

uint32_t lrat_id(const LratIds *ids, uint32_t id) {
    if (id <= ids->nformula) return id;
    uint32_t written = ids->lemma_id[id - ids->nformula - 1];
    if (!written) {   /* the skeleton didn't mark it used: a bug, which the checker would find too */
        fprintf(stderr, "LRAT: a hint names lemma %u, which isn't written\n", id - ids->nformula - 1);
        abort();
    }
    return written;
}

/* LRAT: post-order too. Returns the node's ID, or 0 for a NODE_UNWRITTEN one, whose hints
 * stand in for it in its child's. */
static uint32_t write_lrat(ProofNode *n, ProofWriter *proof, uint32_t *next_id, const LratIds *ids) {
    if (n->kind == NODE_INPUT) return lrat_id(ids, n->id);
    ProofNode *parents[2] = {n->parent1, n->parent2};
    uint32_t pids[2] = {0, 0};
    for (int i = 0; i < 2; i++)
        if (parents[i]) pids[i] = write_lrat(parents[i], proof, next_id, ids);
    if (n->kind == NODE_UNWRITTEN) return 0;
    uint32_t id = (*next_id)++;
    pc_rr_node(proof, (Why)n->why, n->depth, n->lit);
    pw_id(proof, id);
    for (uint32_t i = 0; i < n->len; i++) pw_dense(proof, n->lits[i]);
    pw_id(proof, 0);
    if (!n->parent1) {   /* an analysis result */
        for (uint32_t i = 0; i < n->nhints; i++) pw_id(proof, lrat_id(ids, (uint32_t)n->lits[n->len + i]));
    } else {
        for (int i = 0; i < 2; i++)
            if (parents[i] && pids[i]) pw_id(proof, pids[i]);
        for (int i = 0; i < 2; i++)
            if (parents[i] && !pids[i])   /* NODE_UNWRITTEN: an analysis result, no parents */
                for (uint32_t j = 0; j < parents[i]->nhints; j++)
                    pw_id(proof, lrat_id(ids, (uint32_t)parents[i]->lits[parents[i]->len + j]));
    }
    pw_end(proof);
    return id;
}

void pt_export_lrat_ids(ProofNode *root, ProofWriter *proof, uint32_t next_id, const LratIds *ids) {
    if (!root) return;   /* SAT: no refutation to write */
    if (root->kind == NODE_INPUT) {   /* the formula has the empty clause: derive it from that */
        pc_rr_empty_clause(proof);
        pw_id(proof, next_id);
        pw_id(proof, 0);
        pw_id(proof, lrat_id(ids, root->id));
        pw_end(proof);
        return;
    }
    write_lrat(root, proof, &next_id, ids);
}

void pt_export_lrat(ProofNode *root, ProofWriter *proof, uint32_t nformula) {
    LratIds ids = {.nformula = nformula, .lemma_id = NULL};
    pt_export_lrat_ids(root, proof, nformula + 1, &ids);
}
