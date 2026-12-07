/*
 * Buffered DRAT output. With no proof file nothing is formatted, and lemmas and
 * literals are still counted, so the search statistics don't depend on logging.
 */
#ifndef PROOF_WRITER_H
#define PROOF_WRITER_H

#include <stdint.h>
#include <stdio.h>

#include "formula.h"

#define PROOF_BUFFER_BYTES (1u << 20)

typedef struct {
    FILE *file;               /* NULL: count only */
    const int32_t *ext_var;   /* rank -> DIMACS variable */
    uint64_t lemmas;          /* lemmas written */
    uint64_t literals;        /* literals in them */
    size_t used;
    char *buffer;
} ProofWriter;

void pw_open(ProofWriter *w, const char *path, const Formula *formula);
void pw_close(ProofWriter *w);   /* flushes; exits on a write error */

void pw_flush(ProofWriter *w);

static inline void pw_reserve(ProofWriter *w, size_t bytes) {
    if (w->used + bytes > PROOF_BUFFER_BYTES) pw_flush(w);
}

/* Append one literal, given by its signed dense form, followed by a space. */
static inline void pw_dense(ProofWriter *w, int32_t dense) {
    w->literals++;
    if (!w->file) return;
    pw_reserve(w, 16);
    char *out = w->buffer + w->used;
    int32_t ext = w->ext_var[(dense > 0 ? dense : -dense) - 1];
    if (dense < 0) *out++ = '-';
    char digits[12];
    int n = 0;
    do {
        digits[n++] = (char)('0' + ext % 10);
        ext /= 10;
    } while (ext);
    while (n) *out++ = digits[--n];
    *out++ = ' ';
    w->used = (size_t)(out - w->buffer);
}

static inline void pw_lit(ProofWriter *w, Lit l) { pw_dense(w, lit_dense(l)); }

/* Append an LRAT clause ID (or the 0 ending an LRAT clause's literals), followed by a space.
 * Not a literal: it leaves the counts alone. */
static inline void pw_id(ProofWriter *w, uint64_t id) {
    if (!w->file) return;
    pw_reserve(w, 24);
    char *out = w->buffer + w->used;
    char digits[20];
    int n = 0;
    do {
        digits[n++] = (char)('0' + id % 10);
        id /= 10;
    } while (id);
    while (n) *out++ = digits[--n];
    *out++ = ' ';
    w->used = (size_t)(out - w->buffer);
}

/* Finish the current lemma with "0\n". */
static inline void pw_end(ProofWriter *w) {
    w->lemmas++;
    if (!w->file) return;
    pw_reserve(w, 2);
    w->buffer[w->used++] = '0';
    w->buffer[w->used++] = '\n';
}

/* A single space, for the " 0\n" the resolution prototypes write for an empty lemma. */
static inline void pw_space(ProofWriter *w) {
    if (!w->file) return;
    pw_reserve(w, 1);
    w->buffer[w->used++] = ' ';
}

#endif
