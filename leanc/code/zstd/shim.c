/* The decoder of libzstd 1.5.7, as machine code the client runs (lib/Encoding/ZstdCode.lean): the glue.

There is no C library under this: memory comes from mmap itself, and the few C library functions the
compiler may call are here. The code is one piece with no relocations, entered at its first byte (zstd_entry),
by Fast.run: rdi = the words, rsi = the output's bytes, rdx = the input's bytes.

The words, in:  [0] 0 = decode, 1 = give the decoder's memory back; [1] the decoder (0: make one);
                [2] where the input starts; [3] where it ends; [4] room for output
           out: [1] the decoder; [2] how far the input was taken; [5] bytes of output;
                [6] 0 = it needs more input, 1 = the output is full (call again), 2 = an error;
                [7] which error (as Zstd.nativeError has them); [8] libzstd's error code;
                [9] frames ended; [10] the most output of one; [11] at the end; [12] inside a frame

It does what lib/Encoding/Zstd.lean's Decoder.feed does, and its fuzzing found no stream they treat apart
(tests/zstd_native.lean goes on looking):
- between frames, it takes a frame's header, or a frame to skip, only once all of it is there (leaving what
  is not for the next call), and makes the same checks of the header, in the same order;
- inside a frame, it gives libzstd whole blocks only (the last with its checksum, if the frame has one), so
  that each block's output comes in the same call; it checks each block's header as Decoder.feed does, and
  the frame's size at its end (which libzstd does not after an empty last block);
- libzstd decodes the blocks, with the checksum ignored, as Decoder.feed ignores it; leanc/code/zstd.py
  builds it to check what Decoder.feed checks (Huffman streams used up exactly, copies within the window).
Its refusals inside a block say less: libzstd says only that the block is corrupt. */

#define ZSTD_STATIC_LINKING_ONLY
#include "zstd.h"
#include "zstd_errors.h"
#include "decompress/zstd_decompress_internal.h" /* for windowLimit, which leanc/code/zstd.py adds */

typedef unsigned long u64;
typedef unsigned char u8;

__asm__(".section .text.entry,\"ax\",@progbits\n"
        ".globl zstd_entry\n"
        "zstd_entry:\n"
        "  push %rbp\n"
        "  mov %rsp, %rbp\n"
        "  and $-16, %rsp\n"
        "  cld\n"
        "  call zstd_main\n"
        "  mov %rbp, %rsp\n"
        "  pop %rbp\n"
        "  ret\n"
        ".text\n");

/* -------------------------------------------------- what the compiler may call */

__attribute__((used)) void *memcpy(void *d, const void *s, size_t n) {
  void *r = d;
  __asm__ volatile("rep movsb" : "+D"(d), "+S"(s), "+c"(n) : : "memory");
  return r;
}

__attribute__((used)) void *memmove(void *d, const void *s, size_t n) {
  u8 *dp = d;
  const u8 *sp = s;
  if (dp <= sp || dp >= sp + n) return memcpy(d, s, n);
  while (n) { n--; dp[n] = sp[n]; }
  return d;
}

__attribute__((used)) void *memset(void *d, int c, size_t n) {
  void *r = d;
  __asm__ volatile("rep stosb" : "+D"(d), "+c"(n) : "a"(c) : "memory");
  return r;
}

__attribute__((used)) int memcmp(const void *a, const void *b, size_t n) {
  const u8 *x = a, *y = b;
  for (size_t i = 0; i < n; i++)
    if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
  return 0;
}

/* libzstd is always given its own way to get memory (take and give, below): these are never called */
__attribute__((used)) void *malloc(size_t n) { (void)n; return NULL; }
__attribute__((used)) void *calloc(size_t n, size_t size) { (void)n; (void)size; return NULL; }
__attribute__((used)) void free(void *p) { (void)p; }

/* -------------------------------------------------- memory, from the system */

static long sys6(long n, long a, long b, long c, long d, long e, long f) {
  long r;
  register long r10 __asm__("r10") = d;
  register long r8 __asm__("r8") = e;
  register long r9 __asm__("r9") = f;
  __asm__ volatile("syscall" : "=a"(r) : "a"(n), "D"(a), "S"(b), "d"(c), "r"(r10), "r"(r8), "r"(r9)
                   : "rcx", "r11", "memory");
  return r;
}

/* mmap'd, with its length in the 64 bytes before it */
static void *take(void *opaque, size_t size) {
  (void)opaque;
  size_t len = (size + 64 + 4095) & ~(size_t)4095;
  long p = sys6(9, 0, (long)len, 3, 0x22, -1, 0);
  if ((unsigned long)p > (unsigned long)-4096L) return NULL;
  *(size_t *)p = len;
  return (u8 *)p + 64;
}

static void give(void *opaque, void *at) {
  (void)opaque;
  if (!at) return;
  u8 *p = (u8 *)at - 64;
  sys6(11, (long)p, (long)*(size_t *)p, 0, 0, 0, 0);
}

/* -------------------------------------------------- the decoder */

typedef struct {
  ZSTD_DStream *ds;
  u64 frames, largest, produced;
  u64 atEnd, inFrame;
  /* the frame has a checksum; how far its blocks are all there (in this call's input), and whether the
  header of the block that follows is not valid; that the call before ran out of room for output */
  u64 checked, limit, bad, resume;
  /* the most a block of the frame may hold: its window, or 128 KiB if that is less */
  u64 blockMax;
  /* the frame's output, as its header gives it (all ones: it does not) */
  u64 content;
} Decoder;

static void *here(void *p) {
  __asm__("" : "+r"(p));
  return p;
}

enum { E_NONE, E_NOT_ZSTD, E_RESERVED, E_DICTIONARY, E_WINDOW, E_MEMORY, E_CORRUPT, E_BLOCK_HEADER, E_BLOCK_SIZE, E_CONTENT_SIZE, E_TRUNCATED_BLOCK };

static u64 le(const u8 *p, int n) {
  u64 x = 0;
  for (int i = n - 1; i >= 0; i--) x = x << 8 | p[i];
  return x;
}

static int failed(u64 *w, int why, u64 code) {
  w[6] = 2;
  w[7] = (u64)why;
  w[8] = code;
  return 0;
}

__attribute__((used)) void zstd_main(u64 *w, u8 *outBytes, const u8 *in) {
  /* (each address made here, relative to the code: a table of them would hold addresses the link fixed) */
  ZSTD_customMem mem;
  mem.customAlloc = (ZSTD_allocFunction)here((void *)take);
  mem.customFree = (ZSTD_freeFunction)here((void *)give);
  mem.opaque = NULL;
  Decoder *d = (Decoder *)w[1];
  if (w[0] == 1) {
    if (d) {
      ZSTD_freeDStream(d->ds);
      give(NULL, d);
    }
    w[1] = 0;
    return;
  }
  w[5] = w[6] = w[7] = w[8] = 0;
  if (!d) {
    d = take(NULL, sizeof(Decoder));
    if (!d) { failed(w, E_MEMORY, 0); return; }
    d->ds = ZSTD_createDStream_advanced(mem);
    if (!d->ds) { give(NULL, d); failed(w, E_MEMORY, 0); return; }
    ZSTD_DCtx_setParameter(d->ds, ZSTD_d_windowLogMax, 27);
    ZSTD_DCtx_setParameter(d->ds, ZSTD_d_forceIgnoreChecksum, ZSTD_d_ignoreChecksum);
    d->frames = d->largest = d->produced = d->atEnd = d->inFrame = 0;
    d->checked = d->limit = d->bad = d->resume = d->blockMax = 0;
    w[1] = (u64)d;
  }
  u64 o = w[2], end = w[3];
  ZSTD_outBuffer out = {outBytes, (size_t)w[4], 0};
  for (;;) {
    if (!d->inFrame) {
      /* a frame's header, or a frame to skip: as Decoder.feed */
      u64 avail = end - o;
      if (avail < 4) break;
      const u8 *b = in + o;
      u64 magic = le(b, 4);
      if ((magic & 0xFFFFFFF0) == 0x184D2A50) {
        if (avail < 8 || avail < 8 + le(b + 4, 4)) break;
        o += 8 + le(b + 4, 4);
        continue;
      }
      if (magic != 0xFD2FB528) { failed(w, E_NOT_ZSTD, 0); break; }
      if (avail < 6) break;
      u64 descriptor = b[4];
      int single = (descriptor >> 5) & 1;
      u64 sizeFlag = descriptor >> 6;
      u64 dictionary = descriptor & 3;
      u64 dictionaryBytes = dictionary == 3 ? 4 : dictionary;
      u64 sizeBytes = sizeFlag == 0 ? (single ? 1 : 0) : sizeFlag == 1 ? 2 : sizeFlag == 2 ? 4 : 8;
      u64 headerSize = 5 + (single ? 0 : 1) + dictionaryBytes + sizeBytes;
      if (avail < headerSize) break;
      if (descriptor & 8) { failed(w, E_RESERVED, 0); break; }
      if (dictionary != 0 && le(b + 5 + (single ? 0 : 1), (int)dictionaryBytes) != 0) {
        failed(w, E_DICTIONARY, 0);
        break;
      }
      u64 windowSize;
      const u8 *at = b + 5 + (single ? 0 : 1) + dictionaryBytes;
      u64 content = sizeBytes == 0 ? ~(u64)0 : sizeBytes == 1 ? at[0] : sizeBytes == 2 ? le(at, 2) + 256
                                                                : le(at, (int)sizeBytes);
      if (single) {
        windowSize = content > 0x8000000 ? 0x8000001 : content;
      } else {
        u64 x = b[5];
        u64 base = (u64)1 << (10 + (x >> 3));
        windowSize = base + (base / 8) * (x & 7);
      }
      if (windowSize > 0x8000000) { failed(w, E_WINDOW, 0); break; }
      d->inFrame = 1;
      d->atEnd = 0;
      d->produced = 0;
      d->checked = (descriptor & 4) != 0;
      d->blockMax = windowSize < 131072 ? windowSize : 131072;
      d->content = content;
      d->resume = 0;
      /* The header alone first: given the whole frame at once, libzstd would decode it by another way, one
      that checks the sizes of blocks less than the way block by block does. */
      ZSTD_inBuffer header = {in, (size_t)(o + headerSize), (size_t)o};
      size_t r = ZSTD_decompressStream(d->ds, &out, &header);
      if (ZSTD_isError(r) || header.pos != o + headerSize) {
        failed(w, E_CORRUPT, ZSTD_isError(r) ? (u64)ZSTD_getErrorCode(r) : 0);
        break;
      }
      o += headerSize;
      d->limit = o;
      /* how far back a copy may reach, as Decoder.feed has it */
      d->ds->windowLimit = windowSize == 0 ? 1 : windowSize;
    } else if (!d->resume) {
      d->limit = o;
    }
    if (!d->resume) {
      /* libzstd is given whole blocks only (and the last with its checksum, if the frame has one), as
      Decoder.feed decodes them: each block's output comes in the same call either way */
      u64 p = d->limit;
      d->bad = 0;
      while (p + 3 <= end) {
        u64 header = le(in + p, 3);
        u64 last = header & 1, kind = (header >> 1) & 3, size = header >> 3;
        if (size > 131072 || kind == 3) { d->bad = E_BLOCK_HEADER; break; }
        u64 stored = kind == 1 ? 1 : size;
        if (stored > d->blockMax) { d->bad = E_BLOCK_SIZE; break; }
        u64 trailer = last && d->checked ? 4 : 0;
        if (p + 3 + stored + trailer > end) break;
        /* (libzstd takes a compressed block of no bytes for an empty one; RFC 8878 and Zstd.lean do not) */
        if (kind == 2 && size == 0) { d->bad = E_TRUNCATED_BLOCK; break; }
        p += 3 + stored + trailer;
        if (last) break;
      }
      d->limit = p;
    }
    /* (after the output ran out of room, libzstd may hold output it has not yet written, with no input left) */
    int flush = d->resume && w[0] == 0 && o == d->limit;
    d->resume = 0;
    if (o < d->limit || flush) {
      /* inside a frame: libzstd decodes it, and stops at its end */
      ZSTD_inBuffer input = {in, (size_t)d->limit, (size_t)o};
      size_t before = out.pos;
      u64 from = o;
      size_t r = ZSTD_decompressStream(d->ds, &out, &input);
      d->produced += out.pos - before;
      o = input.pos;
      if (ZSTD_isError(r)) {
        ZSTD_ErrorCode code = ZSTD_getErrorCode(r);
        failed(w, code == ZSTD_error_memory_allocation ? E_MEMORY : E_CORRUPT, (u64)code);
        break;
      }
      if (r == 0) {
        /* (libzstd checks this only after a last block that is not empty) */
        if (d->content != ~(u64)0 && d->produced != d->content) { failed(w, E_CONTENT_SIZE, 0); break; }
        d->inFrame = 0;
        d->atEnd = 1;
        d->frames++;
        if (d->produced > d->largest) d->largest = d->produced;
        continue;
      }
      if (out.pos == out.size) { d->resume = 1; w[6] = 1; break; }
      if (o < d->limit) {
        /* (libzstd takes all it is given while it has room for output: were it ever not to, the call ends) */
        if (o == from && out.pos == before) { failed(w, E_CORRUPT, 0); break; }
        d->resume = 1;
        continue;
      }
    }
    /* all the whole blocks there are taken: the next one is not valid, or not all there yet */
    if (d->bad) failed(w, (int)d->bad, 0);
    break;
  }
  if (w[6] == 0) d->atEnd = d->atEnd && o == end && !d->inFrame;
  w[2] = o;
  w[5] = out.pos;
  w[9] = d->frames;
  w[10] = d->largest;
  w[11] = d->atEnd;
  w[12] = d->inFrame;
}
