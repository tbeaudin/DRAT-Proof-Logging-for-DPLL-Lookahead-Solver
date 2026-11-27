/*
 * The command line interface shared by all three skeletons, the counterpart of
 * prototypes/no-lookahead/dpll_cli.py:
 *
 *     solve FORMULA.cnf [PROOF.drat]
 *
 *     stdout   s SATISFIABLE / s UNSATISFIABLE     (SAT competition format)
 *              v <model> 0                         (SAT only)
 *              c solve-time <seconds>              (solving time, excluding startup)
 *              c skipped-resolution-rate <frac>    (see LoggerBase)
 *
 *              That's all the prototype prints. With DPLL_STATS=1 in the environment, also:
 *              c tree-nodes <n>                    search() calls: size of the DPLL tree
 *              c tree-inner-nodes <n>              nodes that branched
 *              c tree-leaves <n>                   conflicts, plus 1 if SAT
 *              c logged-lemmas <n>                 lemmas written to the proof
 *              c proof-literals <n>                literals in those lemmas
 *              c failed-literals <n>               literals found by probing (0 without it)
 *              c probes <n>                        literals probed (0 without it)
 *              c propagations <n>                  literals assigned by unit propagation or
 *                                                  before it (0 without it)
 *              c hbr-clauses <n>                   clauses learned by hyper binary resolution
 *                                                  (0 without it)
 *              c hbr-used <n>                      of those, the ones the skeleton marks used
 *                                                  (0 without it). The loggers now decide what
 *                                                  they write themselves, and write fewer: count
 *                                                  "c hyper binary" comments in the proof
 *     exit     10 = SAT, 20 = UNSAT
 *     PROOF    DRAT proof. Omit it to skip formatting and writing; counts are unaffected.
 */
#ifndef DPLL_CLI_H
#define DPLL_CLI_H

#include <stdbool.h>
#include <stdint.h>

#include "formula.h"
#include "proof_writer.h"

typedef struct {
    uint64_t nodes;            /* every call of search() */
    uint64_t inner_nodes;      /* nodes that picked a variable and branched */
    uint64_t leaves;           /* nodes ending in a conflict, or the satisfying one */
    uint64_t failed_literals;
    uint64_t probes;
    uint64_t propagations;
    uint64_t hbr_clauses;      /* clauses learned by hyper binary resolution */
    uint64_t hbr_used;         /* of those, how many the proof needs (and writes) */
} SearchStats;

/* What every family's ProofLogger starts with: the calls the command line makes. */
typedef struct {
    /* Write what's left of the proof. `refutation` is the root's, or NULL if SAT. */
    void (*export_proof)(void *self, void *refutation, ProofWriter *proof);
    /* The fraction of inductive calls that reused a child's refutation. */
    double (*skipped_resolution_rate)(void *self);
} LoggerBase;

/* A skeleton's search. Returns true if SAT, with `model[var]` true for each variable
 * set positive; otherwise false, with `*refutation` the root's refutation. */
typedef bool (*DpllFn)(const Formula *formula, void *logger, SearchStats *stats,
                       bool *model, void **refutation);

/* Builds a logger, the counterpart of the class a dpll.py hands to main(). */
typedef void *(*MakeLoggerFn)(const Formula *formula, ProofWriter *proof);

int dpll_cli_main(int argc, char **argv, DpllFn dpll, MakeLoggerFn make_logger);

#endif
