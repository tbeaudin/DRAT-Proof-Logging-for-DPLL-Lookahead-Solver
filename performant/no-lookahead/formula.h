/*
 * A CNF formula with its variables renamed to dense indices.
 *
 * The prototypes branch over `sorted({abs(lit) for c in clauses for lit in c})`.
 * Here each variable of that sorted list is named by its rank, so the order of
 * variables, and of literals as integers, is the same as in the prototypes, and
 * every per-variable table can be a flat array.
 */
#ifndef FORMULA_H
#define FORMULA_H

#include <stdbool.h>
#include <stdint.h>

/* A literal: 2 * variable, plus 1 if negative. Indexes per-literal tables. */
typedef uint32_t Lit;

static inline Lit lit_pos(uint32_t var) { return var << 1; }
static inline Lit lit_negative(uint32_t var) { return (var << 1) | 1; }
static inline Lit lit_neg(Lit l) { return l ^ 1; }
static inline uint32_t lit_var(Lit l) { return l >> 1; }
static inline bool lit_is_pos(Lit l) { return !(l & 1); }

/* The same literal as a signed integer: +-(rank + 1). Sorts like the original DIMACS literals. */
static inline int32_t lit_dense(Lit l) {
    return lit_is_pos(l) ? (int32_t)lit_var(l) + 1 : -((int32_t)lit_var(l) + 1);
}
static inline Lit lit_from_dense(int32_t d) {
    return d > 0 ? lit_pos((uint32_t)d - 1) : lit_negative((uint32_t)(-d) - 1);
}

typedef struct {
    uint32_t nvars;       /* variables that occur in some clause */
    uint32_t nclauses;
    int32_t *ext_var;     /* rank -> variable name in the DIMACS file */
    uint32_t *start;      /* clause i is lits[start[i] .. start[i + 1]) */
    Lit *lits;
} Formula;

/* Same grammar as parse_dimacs in prototypes/no-lookahead/dpll_cli.py. Exits on an error.
 * Clauses are kept as written, repeated literals included: in the prototypes `1 1` has two
 * unassigned occurrences, so it isn't unit. */
void formula_parse(const char *path, Formula *out);

#endif
