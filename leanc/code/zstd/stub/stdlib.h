/* zstd built with no C library: shim.c has these, which give no memory (the decoder is given its own) */
#include <stddef.h>
void *malloc(size_t n);
void *calloc(size_t n, size_t size);
void free(void *p);
