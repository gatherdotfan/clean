#pragma once
#include <stddef.h>
#define memcpy(d, s, n) __builtin_memcpy(d, s, n)
#define memset(d, c, n) __builtin_memset(d, c, n)
#define strlen(s) __builtin_strlen(s)
