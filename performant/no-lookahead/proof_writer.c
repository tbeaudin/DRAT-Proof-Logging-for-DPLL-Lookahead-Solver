#include "proof_writer.h"

#include <errno.h>
#include <stdlib.h>
#include <string.h>

static void die(const char *what) {
    fprintf(stderr, "proof: %s: %s\n", what, strerror(errno));
    exit(1);
}

void pw_open(ProofWriter *w, const char *path, const Formula *formula) {
    memset(w, 0, sizeof *w);
    w->ext_var = formula->ext_var;
    if (!path) return;
    w->file = fopen(path, "w");
    if (!w->file) die(path);
    setvbuf(w->file, NULL, _IONBF, 0);   /* the buffer below is the only one */
    w->buffer = malloc(PROOF_BUFFER_BYTES);
    if (!w->buffer) die("out of memory");
}

void pw_flush(ProofWriter *w) {
    if (!w->file || !w->used) return;
    if (fwrite(w->buffer, 1, w->used, w->file) != w->used) die("write failed");
    w->used = 0;
}

void pw_close(ProofWriter *w) {
    if (!w->file) return;
    pw_flush(w);
    if (fclose(w->file) != 0) die("close failed");
    w->file = NULL;
    free(w->buffer);
    w->buffer = NULL;
}
