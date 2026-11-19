#include "dpll_cli.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct {
    const Formula *formula;
    DpllFn dpll;
    void *logger;
    ProofWriter *proof;
    SearchStats stats;
    bool *model;
    bool sat;
    double elapsed;
} Run;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
}

static void *solve(void *arg) {
    Run *r = arg;
    double start = now();
    void *refutation = NULL;
    r->sat = r->dpll(r->formula, r->logger, &r->stats, r->model, &refutation);
    LoggerBase *base = r->logger;
    base->export_proof(r->logger, r->sat ? NULL : refutation, r->proof);
    pw_close(r->proof);
    r->elapsed = now() - start;
    return NULL;
}

int dpll_cli_main(int argc, char **argv, DpllFn dpll, MakeLoggerFn make_logger) {
    if (argc != 2 && argc != 3) {
        fprintf(stderr, "usage: solve FORMULA.cnf [PROOF.drat]\n");
        return 1;
    }
    Formula formula;
    formula_parse(argv[1], &formula);
    ProofWriter proof;
    pw_open(&proof, argc == 3 ? argv[2] : NULL, &formula);

    Run run = {.formula = &formula, .dpll = dpll, .proof = &proof};
    run.logger = make_logger(&formula, &proof);
    run.model = calloc((size_t)formula.nvars + 1, sizeof *run.model);
    if (!run.model) {
        fprintf(stderr, "out of memory\n");
        return 1;
    }

    /* The search and the proof export recurse once per tree level: at most once per
     * variable, plus chains of failed literals. Give them a stack to match. */
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    size_t stack_unit = (size_t)1 << 20;   /* a multiple of the page size, as pthreads requires */
    size_t stack = ((size_t)64 << 20) + ((size_t)formula.nvars * 4096 + stack_unit - 1) / stack_unit * stack_unit;
    if (pthread_attr_setstacksize(&attr, stack) != 0) {
        fprintf(stderr, "could not set the solver's stack size\n");
        return 1;
    }
    pthread_t thread;
    if (pthread_create(&thread, &attr, solve, &run) != 0) {
        fprintf(stderr, "could not start the solver thread\n");
        return 1;
    }
    pthread_join(thread, NULL);

    puts(run.sat ? "s SATISFIABLE" : "s UNSATISFIABLE");
    if (run.sat) {
        fputs("v ", stdout);
        for (uint32_t v = 0; v < formula.nvars; v++) {
            printf("%s%" PRId32, v ? " " : "", run.model[v] ? formula.ext_var[v] : -formula.ext_var[v]);
        }
        puts(" 0");
    }
    LoggerBase *base = run.logger;
    printf("c solve-time %.6f\n", run.elapsed);
    printf("c skipped-resolution-rate %.6f\n", base->skipped_resolution_rate(run.logger));
    const char *stats = getenv("DPLL_STATS");
    if (stats && stats[0] == '1') {
        printf("c tree-nodes %" PRIu64 "\n", run.stats.nodes);
        printf("c tree-inner-nodes %" PRIu64 "\n", run.stats.inner_nodes);
        printf("c tree-leaves %" PRIu64 "\n", run.stats.leaves);
        printf("c logged-lemmas %" PRIu64 "\n", proof.lemmas);
        printf("c proof-literals %" PRIu64 "\n", proof.literals);
        printf("c failed-literals %" PRIu64 "\n", run.stats.failed_literals);
        printf("c probes %" PRIu64 "\n", run.stats.probes);
        printf("c propagations %" PRIu64 "\n", run.stats.propagations);
        printf("c hbr-clauses %" PRIu64 "\n", run.stats.hbr_clauses);
        printf("c hbr-used %" PRIu64 "\n", run.stats.hbr_used);
    }
    fflush(stdout);
    return run.sat ? 10 : 20;
}
