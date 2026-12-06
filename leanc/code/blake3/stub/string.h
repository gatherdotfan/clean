/* BLAKE3 built with no C library: a copy of known size is made in place (the builtins); others call
   entry.S's memcpy and memset */
#include <stddef.h>
void *memcpy(void *d, const void *s, size_t n);
void *memset(void *d, int c, size_t n);
#define memcpy(d, s, n) __builtin_memcpy(d, s, n)
#define memset(d, c, n) __builtin_memset(d, c, n)
#define strlen(s) __builtin_strlen(s)
