/*
 * Shared skeleton for the no-lookahead DPLL solvers with unit propagation.
 * See prototypes/no-lookahead/up/dpll_skeleton.py.
 *
 * Unit propagate the decisions on the current path, stop the branch if that falsifies
 * a clause, and otherwise branch on the first unassigned variable (in a fixed order),
 * trying x before -x.
 *
 * As in the prototype, each node propagates its decisions from scratch, not from its
 * parent's assignment: which clause becomes a literal's reason depends on where the scan
 * starts, and analyze() follows the reasons.
 */
#include "dpll_skeleton.h"

#include <stdio.h>
#include <stdlib.h>

#include "proof_logger.h"
#include "propagate.h"

typedef struct {
    UpState up;
    ProofLogger *logger;
    SearchStats *stats;
    Lit *path;
} Search;

/* All variables below `from` are assigned by unit propagation from the decisions. */
static bool search(Search *s, uint32_t path_len, uint32_t from, void **ref) {
    UpState *up = &s->up;
    s->stats->nodes++;
    up_undo(up, 0);
    for (uint32_t i = 0; i < path_len; i++) up_assign(up, s->path[i], REASON_DECISION);
    int32_t conflict = up_propagate(up);
    if (conflict != NO_CONFLICT) {
        s->stats->leaves++;
        *ref = s->logger->conflict_base_case(s->logger, s->path, path_len, conflict, up);
        return false;
    }
    uint32_t x = from;
    while (x < up->nvars && up->val[lit_pos(x)] != 0) x++;
    if (x == up->nvars) {   /* every variable set, no clause falsified: SAT */
        s->stats->leaves++;
        return true;
    }
    s->stats->inner_nodes++;
    Lit lits[2] = {lit_pos(x), lit_negative(x)};
    void *refs[2] = {NULL, NULL};
    for (int i = 0; i < 2; i++) {
        s->path[path_len] = lits[i];
        if (search(s, path_len + 1, x + 1, &refs[i])) return true;
    }
    *ref = s->logger->conflict_inductive_case(s->logger, s->path, path_len, lit_pos(x), refs[0], refs[1]);
    return false;
}

static bool dpll(const Formula *f, void *logger, SearchStats *stats, bool *model, void **refutation) {
    Search s = {.logger = logger, .stats = stats};
    up_init(&s.up, f, stats);
    s.path = malloc(((size_t)f->nvars + 1) * sizeof *s.path);
    if (!s.path) exit(1);
    bool sat = search(&s, 0, 0, refutation);
    if (sat)
        for (uint32_t v = 0; v < f->nvars; v++) model[v] = s.up.val[lit_pos(v)] == 1;
    return sat;
}

int dpll_skeleton_main(int argc, char **argv, MakeLoggerFn make_logger) {
    return dpll_cli_main(argc, argv, dpll, make_logger);
}
