#include "formula.h"

#include <errno.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void die(const char *path, const char *what) {
    fprintf(stderr, "%s: %s\n", path, what);
    exit(1);
}

static char *read_file(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) die(path, strerror(errno));
    size_t cap = 1 << 16, n = 0;
    char *buf = malloc(cap + 1);
    if (!buf) die(path, "out of memory");
    for (;;) {
        size_t got = fread(buf + n, 1, cap - n, f);
        n += got;
        if (got == 0) break;
        if (n == cap) {
            cap *= 2;
            buf = realloc(buf, cap + 1);
            if (!buf) die(path, "out of memory");
        }
    }
    if (ferror(f)) die(path, "read error");
    fclose(f);
    buf[n] = '\0';
    *len = n;
    return buf;
}

typedef struct {
    int32_t *lits;      /* DIMACS literals; 0 ends a clause */
    size_t n, cap;
} Tokens;

static void push(Tokens *t, int32_t v, const char *path) {
    if (t->n == t->cap) {
        t->cap = t->cap ? t->cap * 2 : 1024;
        t->lits = realloc(t->lits, t->cap * sizeof *t->lits);
        if (!t->lits) die(path, "out of memory");
    }
    t->lits[t->n++] = v;
}

void formula_parse(const char *path, Formula *out) {
    size_t len;
    char *buf = read_file(path, &len);
    Tokens toks = {0};

    /* Line by line: blank lines and lines starting with c, p or % are skipped. */
    char *p = buf, *end = buf + len;
    while (p < end) {
        char *eol = memchr(p, '\n', (size_t)(end - p));
        if (!eol) eol = end;
        char *q = p;
        while (q < eol && (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\f' || *q == '\v')) q++;
        if (q < eol && *q != 'c' && *q != 'p' && *q != '%') {
            *eol = '\0';
            while (q < eol) {
                while (q < eol && (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\f' || *q == '\v')) q++;
                if (q >= eol) break;
                char *after;
                errno = 0;
                long v = strtol(q, &after, 10);
                if (after == q || (*after && *after != ' ' && *after != '\t' && *after != '\r'
                                   && *after != '\f' && *after != '\v'))
                    die(path, "expected an integer literal");
                if (errno == ERANGE || v >= INT32_MAX || v <= -INT32_MAX) die(path, "literal out of range");
                push(&toks, (int32_t)v, path);
                q = after;
            }
        }
        p = eol + 1;
    }
    free(buf);
    /* A last clause without a terminating 0 still counts. */
    if (toks.n && toks.lits[toks.n - 1] != 0) push(&toks, 0, path);

    /* Rank the variables that occur. */
    int32_t max_var = 0;
    uint32_t nclauses = 0;
    for (size_t i = 0; i < toks.n; i++) {
        int32_t a = abs(toks.lits[i]);
        if (a > max_var) max_var = a;
        if (toks.lits[i] == 0) nclauses++;
    }
    uint32_t *rank = calloc((size_t)max_var + 1, sizeof *rank);   /* 0 = absent, else rank + 1 */
    if (!rank) die(path, "out of memory");
    for (size_t i = 0; i < toks.n; i++)
        if (toks.lits[i]) rank[abs(toks.lits[i])] = 1;
    uint32_t nvars = 0;
    for (int32_t v = 1; v <= max_var; v++)
        if (rank[v]) rank[v] = ++nvars;

    out->nvars = nvars;
    out->nclauses = nclauses;
    out->ext_var = malloc((nvars + 1) * sizeof *out->ext_var);
    out->start = malloc(((size_t)nclauses + 1) * sizeof *out->start);
    out->lits = malloc((toks.n + 1) * sizeof *out->lits);
    if (!out->ext_var || !out->start || !out->lits) die(path, "out of memory");
    for (int32_t v = 1; v <= max_var; v++)
        if (rank[v]) out->ext_var[rank[v] - 1] = v;

    /* Fill clauses, dropping literals repeated within a clause. */
    uint32_t *seen = calloc(2 * (size_t)nvars + 1, sizeof *seen);   /* clause number + 1 */
    if (!seen) die(path, "out of memory");
    uint32_t c = 0, w = 0;
    out->start[0] = 0;
    for (size_t i = 0; i < toks.n; i++) {
        int32_t v = toks.lits[i];
        if (v == 0) {
            out->start[++c] = w;
        } else {
            uint32_t var = rank[abs(v)] - 1;
            Lit l = v > 0 ? lit_pos(var) : lit_negative(var);
            if (seen[l] != c + 1) {
                seen[l] = c + 1;
                out->lits[w++] = l;
            }
        }
    }
    free(seen);
    free(rank);
    free(toks.lits);
}
