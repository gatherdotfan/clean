// The glue between the client and BLAKE3 1.8.9 (lib/, as upstream has it): the lattice hash's 2048 bytes of
// output of many inputs at once, with upstream's AVX-512 assembly (blake3_avx512_x86-64_unix.S) for every
// compression. The caller (Blake3.latticeNative) makes sure the processor has AVX-512 first.
//
// lattices(words, out, ro): words[0] = n; words[1 + 2i], words[2 + 2i] = the address and length of input i.
// out (2048 * n bytes) gets each input's first 2048 bytes of output, one after another.
//
// blake3.c, one input at a time, would hash a short input's chunks side by side (blake3_hash_many) only with
// its own other chunks: an input of 1 to 16 KiB fills 1 to 16 of the sixteen lanes. Here inputs of up to 16
// chunks go sixteen at a time: chunk c of each that has one, side by side (counter c in every lane), then the
// blocks of their last chunks before its last block (those with as many chunks and blocks together); then each
// one's tree, as blake3.c builds it (parents by blake3_compress_in_place), and its root's output
// (blake3_xof_many). Longer inputs go through blake3.c's hasher, which fills the lanes with their own chunks.
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "blake3.h"
#include "blake3_impl.h"

// in place of blake3_dispatch.c: AVX-512 always, and no state (the code may not write itself)
void blake3_compress_in_place(uint32_t cv[8], const uint8_t block[BLAKE3_BLOCK_LEN], uint8_t block_len,
                              uint64_t counter, uint8_t flags) {
  blake3_compress_in_place_avx512(cv, block, block_len, counter, flags);
}
void blake3_compress_xof(const uint32_t cv[8], const uint8_t block[BLAKE3_BLOCK_LEN], uint8_t block_len,
                         uint64_t counter, uint8_t flags, uint8_t out[64]) {
  blake3_compress_xof_avx512(cv, block, block_len, counter, flags, out);
}
void blake3_xof_many(const uint32_t cv[8], const uint8_t block[BLAKE3_BLOCK_LEN], uint8_t block_len,
                     uint64_t counter, uint8_t flags, uint8_t out[64], size_t outblocks) {
  blake3_xof_many_avx512(cv, block, block_len, counter, flags, out, outblocks);
}
void blake3_hash_many(const uint8_t *const *inputs, size_t num_inputs, size_t blocks, const uint32_t key[8],
                      uint64_t counter, bool increment_counter, uint8_t flags, uint8_t flags_start,
                      uint8_t flags_end, uint8_t *out) {
  blake3_hash_many_avx512(inputs, num_inputs, blocks, key, counter, increment_counter, flags, flags_start,
                          flags_end, out);
}
size_t blake3_simd_degree(void) { return 16; }

#define OUT 2048
#define MOST (16 * BLAKE3_CHUNK_LEN)

static void one(const uint8_t *p, size_t len, uint8_t *out) {
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, p, len);
  blake3_hasher_finalize(&h, out, OUT);
}

static void parent_cv(const uint8_t left[32], const uint8_t right[32], uint8_t out[32]) {
  uint8_t block[BLAKE3_BLOCK_LEN];
  uint32_t cv[8];
  memcpy(block, left, 32);
  memcpy(block + 32, right, 32);
  memcpy(cv, IV, 32);
  blake3_compress_in_place(cv, block, BLAKE3_BLOCK_LEN, 0, PARENT);
  store_cv_words(out, cv);
}

// up to sixteen inputs of at most MOST bytes: idx[j] is input j's number
static void group(const uint64_t *words, uint8_t *out, const uint64_t *idx, size_t g) {
  uint8_t cvs[16][15][32];  // [input][chunk]: the values of its whole chunks (all but its last)
  size_t whole[16], led[16], len[16];
  const uint8_t *base[16];
  for (size_t j = 0; j < g; j++) {
    len[j] = (size_t)words[2 + 2 * idx[j]];
    base[j] = (const uint8_t *)words[1 + 2 * idx[j]];
    whole[j] = len[j] == 0 ? 0 : (len[j] - 1) / BLAKE3_CHUNK_LEN;
    size_t rest = len[j] - BLAKE3_CHUNK_LEN * whole[j];
    led[j] = rest == 0 ? 0 : (rest - 1) / BLAKE3_BLOCK_LEN;  // blocks of the last chunk before its last
  }
  // 1. the whole chunks: chunk c of every input that has it, side by side
  for (size_t c = 0; c < 15; c++) {
    const uint8_t *ptrs[16];
    size_t lane[16], k = 0;
    for (size_t j = 0; j < g; j++)
      if (whole[j] > c) {
        ptrs[k] = base[j] + BLAKE3_CHUNK_LEN * c;
        lane[k++] = j;
      }
    if (k == 0) break;
    uint8_t made[16 * 32];
    blake3_hash_many(ptrs, k, BLAKE3_CHUNK_LEN / BLAKE3_BLOCK_LEN, IV, c, false, 0, CHUNK_START, CHUNK_END, made);
    for (size_t q = 0; q < k; q++) memcpy(cvs[lane[q]][c], made + 32 * q, 32);
  }
  // 2. the last chunks' blocks before their last: those with as many chunks before and blocks together
  uint32_t lastcv[16][8];
  bool done[16];
  for (size_t j = 0; j < g; j++) {
    done[j] = led[j] == 0;
    memcpy(lastcv[j], IV, 32);
  }
  for (size_t j = 0; j < g; j++) {
    if (done[j]) continue;
    const uint8_t *ptrs[16];
    size_t lane[16], k = 0;
    for (size_t q = j; q < g; q++)
      if (!done[q] && whole[q] == whole[j] && led[q] == led[j]) {
        ptrs[k] = base[q] + BLAKE3_CHUNK_LEN * whole[q];
        lane[k++] = q;
        done[q] = true;
      }
    uint8_t made[16 * 32];
    blake3_hash_many(ptrs, k, led[j], IV, whole[j], false, 0, CHUNK_START, 0, made);
    for (size_t q = 0; q < k; q++)
      for (size_t w = 0; w < 8; w++) lastcv[lane[q]][w] = load32(made + 32 * q + 4 * w);
  }
  // 3. each input's tree, and its root's output
  for (size_t j = 0; j < g; j++) {
    size_t at = BLAKE3_CHUNK_LEN * whole[j] + BLAKE3_BLOCK_LEN * led[j];
    uint8_t block[BLAKE3_BLOCK_LEN];
    memset(block, 0, BLAKE3_BLOCK_LEN);
    memcpy(block, base[j] + at, len[j] - at);
    uint8_t flags = (uint8_t)(CHUNK_END | (led[j] == 0 ? CHUNK_START : 0));
    uint8_t *to = out + OUT * idx[j];
    if (whole[j] == 0) {
      blake3_xof_many(lastcv[j], block, (uint8_t)(len[j] - at), 0, flags | ROOT, to, OUT / BLAKE3_BLOCK_LEN);
      continue;
    }
    // the subtrees, merged as blake3.c merges them (hasher_merge_cv_stack): before chunk c is added, as many
    // as c has bits set; the last chunk then rolled up with them from the right
    uint8_t stack[16][32];
    size_t height = 0;
    for (size_t c = 0; c <= whole[j]; c++) {
      size_t keep = (size_t)__builtin_popcountll(c);
      while (height > keep) {
        parent_cv(stack[height - 2], stack[height - 1], stack[height - 2]);
        height--;
      }
      if (c < whole[j]) memcpy(stack[height++], cvs[j][c], 32);
    }
    uint8_t right[32];
    uint32_t cv[8];
    memcpy(cv, lastcv[j], 32);
    blake3_compress_in_place(cv, block, (uint8_t)(len[j] - at), whole[j], flags);
    store_cv_words(right, cv);
    while (height > 1) {
      parent_cv(stack[height - 1], right, right);
      height--;
    }
    uint8_t root[BLAKE3_BLOCK_LEN];
    memcpy(root, stack[0], 32);
    memcpy(root + 32, right, 32);
    blake3_xof_many(IV, root, BLAKE3_BLOCK_LEN, 0, PARENT | ROOT, to, OUT / BLAKE3_BLOCK_LEN);
  }
}

void lattices(uint64_t *words, uint8_t *out, const uint8_t *ro) {
  (void)ro;
  uint64_t n = words[0];
  uint64_t idx[16];
  size_t g = 0;
  for (uint64_t i = 0; i < n; i++) {
    size_t len = (size_t)words[2 + 2 * i];
    if (len > MOST) {
      one((const uint8_t *)words[1 + 2 * i], len, out + OUT * i);
      continue;
    }
    idx[g++] = i;
    if (g == 16) {
      group(words, out, idx, g);
      g = 0;
    }
  }
  if (g > 0) group(words, out, idx, g);
}
