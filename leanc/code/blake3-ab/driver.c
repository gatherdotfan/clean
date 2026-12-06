// b3_driver(cpu, mem, ro): cpu[0] = n; cpu[1 + 2i], cpu[2 + 2i] = address and length of input i.
// mem gets each input's first 2048 bytes of BLAKE3 output, one after another (the lattice hash's).
// ro[0] = 0: the official hasher, input by input. ro[0] = 1: inputs of one chunk have their blocks before the
// last compressed sixteen inputs at a time (blake3_hash_many, those with as many blocks together), then each
// root's output (blake3_xof_many); longer inputs as with 0.
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "blake3.h"
#include "blake3_impl.h"

static void one(const uint8_t *p, size_t len, uint8_t *out) {
  blake3_hasher h;
  blake3_hasher_init(&h);
  blake3_hasher_update(&h, p, len);
  blake3_hasher_finalize(&h, out, 2048);
}

static void parent_cv(const uint8_t left[32], const uint8_t right[32], uint8_t out[32]) {
  uint8_t block[64];
  uint32_t cv[8];
  memcpy(block, left, 32);
  memcpy(block + 32, right, 32);
  memcpy(cv, IV, 32);
  blake3_compress_in_place(cv, block, 64, 0, PARENT);
  store_cv_words(out, cv);
}

// ro[0] = 2: inputs of up to 16 chunks, sixteen at a time: chunk c of each (those that have it) side by side
// (blake3_hash_many, counter c for all), then the leading blocks of their last chunks (those with as many
// chunks and blocks together), then each one's tree and its root's output.
static void group(const uint64_t *cpu, uint8_t *mem, const uint64_t *idx, size_t g) {
  uint8_t cvs[16][16][32];  // [input][chunk]
  size_t whole[16], nb[16];
  const uint8_t *base[16];
  for (size_t j = 0; j < g; j++) {
    size_t len = (size_t)cpu[2 + 2 * idx[j]];
    base[j] = (const uint8_t *)cpu[1 + 2 * idx[j]];
    whole[j] = len == 0 ? 0 : (len - 1) / BLAKE3_CHUNK_LEN;
    size_t rem = len - BLAKE3_CHUNK_LEN * whole[j];
    nb[j] = rem == 0 ? 0 : (rem - 1) / 64;
  }
  for (size_t c = 0; c < 15; c++) {
    const uint8_t *ptrs[16];
    size_t lane[16], k = 0;
    for (size_t j = 0; j < g; j++)
      if (whole[j] > c) { ptrs[k] = base[j] + BLAKE3_CHUNK_LEN * c; lane[k++] = j; }
    if (k == 0) break;
    uint8_t out[16 * 32];
    blake3_hash_many(ptrs, k, BLAKE3_CHUNK_LEN / 64, IV, c, false, 0, CHUNK_START, CHUNK_END, out);
    for (size_t q = 0; q < k; q++) memcpy(cvs[lane[q]][c], out + 32 * q, 32);
  }
  uint32_t lastcv[16][8];
  bool done[16];
  for (size_t j = 0; j < g; j++) { done[j] = nb[j] == 0; memcpy(lastcv[j], IV, 32); }
  for (size_t j = 0; j < g; j++) {
    if (done[j]) continue;
    const uint8_t *ptrs[16];
    size_t lane[16], k = 0;
    for (size_t q = j; q < g; q++)
      if (!done[q] && whole[q] == whole[j] && nb[q] == nb[j]) {
        ptrs[k] = base[q] + BLAKE3_CHUNK_LEN * whole[q]; lane[k++] = q; done[q] = true;
      }
    uint8_t out[16 * 32];
    blake3_hash_many(ptrs, k, nb[j], IV, whole[j], false, 0, CHUNK_START, 0, out);
    for (size_t q = 0; q < k; q++)
      for (int w = 0; w < 8; w++) lastcv[lane[q]][w] = load32(out + 32 * q + 4 * w);
  }
  for (size_t j = 0; j < g; j++) {
    size_t len = (size_t)cpu[2 + 2 * idx[j]];
    size_t at = BLAKE3_CHUNK_LEN * whole[j] + 64 * nb[j];
    uint8_t block[64];
    memset(block, 0, 64);
    memcpy(block, base[j] + at, len - at);
    uint8_t flags = (uint8_t)(CHUNK_END | (nb[j] == 0 ? CHUNK_START : 0));
    uint8_t *out = mem + 2048 * idx[j];
    if (whole[j] == 0) {
      blake3_xof_many(lastcv[j], block, (uint8_t)(len - at), 0, flags | ROOT, out, 32);
      continue;
    }
    // the stack of subtrees, merged as blake3.c merges it
    uint8_t stack[8][32];
    size_t sl = 0;
    for (size_t c = 0; c <= whole[j]; c++) {
      size_t keep = (size_t)__builtin_popcountll(c);
      while (sl > keep) { parent_cv(stack[sl - 2], stack[sl - 1], stack[sl - 2]); sl--; }
      if (c < whole[j]) memcpy(stack[sl++], cvs[j][c], 32);
    }
    uint8_t right[32];
    uint32_t cv[8];
    memcpy(cv, lastcv[j], 32);
    blake3_compress_in_place(cv, block, (uint8_t)(len - at), whole[j], flags);
    store_cv_words(right, cv);
    while (sl > 1) { parent_cv(stack[sl - 1], right, right); sl--; }
    uint8_t pb[64];
    memcpy(pb, stack[0], 32);
    memcpy(pb + 32, right, 32);
    blake3_xof_many(IV, pb, 64, 0, PARENT | ROOT, out, 32);
  }
}

void b3_driver(uint64_t *cpu, uint8_t *mem, const uint8_t *ro) {
  uint64_t n = cpu[0];
  if (ro[0] == 2) {
    uint64_t idx[16];
    size_t g = 0;
    for (uint64_t i = 0; i < n; i++) {
      size_t len = (size_t)cpu[2 + 2 * i];
      if (len > 16 * BLAKE3_CHUNK_LEN) { one((const uint8_t *)cpu[1 + 2 * i], len, mem + 2048 * i); continue; }
      idx[g++] = i;
      if (g == 16) { group(cpu, mem, idx, g); g = 0; }
    }
    if (g > 0) group(cpu, mem, idx, g);
    return;
  }
  if (ro[0] == 0) {
    for (uint64_t i = 0; i < n; i++)
      one((const uint8_t *)cpu[1 + 2 * i], (size_t)cpu[2 + 2 * i], mem + 2048 * i);
    return;
  }
  for (uint64_t i = 0; i < n; i++) {
    size_t len = (size_t)cpu[2 + 2 * i];
    if (len > BLAKE3_CHUNK_LEN)
      one((const uint8_t *)cpu[1 + 2 * i], len, mem + 2048 * i);
  }
  // blocks before the last: 0 to 15
  for (size_t nb = 0; nb < 16; nb++) {
    const uint8_t *ptrs[16];
    uint64_t which[16];
    uint8_t cvs[16 * 32];
    size_t k = 0;
    for (uint64_t i = 0; i <= n; i++) {
      if (i < n) {
        size_t len = (size_t)cpu[2 + 2 * i];
        if (len > BLAKE3_CHUNK_LEN || (len == 0 ? 0 : (len - 1) / 64) != nb)
          continue;
        ptrs[k] = (const uint8_t *)cpu[1 + 2 * i];
        which[k++] = i;
      }
      if (k == 16 || (i == n && k > 0)) {
        if (nb > 0)
          blake3_hash_many(ptrs, k, nb, IV, 0, false, 0, CHUNK_START, 0, cvs);
        for (size_t j = 0; j < k; j++) {
          uint32_t cv[8];
          if (nb > 0)
            for (int w = 0; w < 8; w++)
              cv[w] = load32(cvs + 32 * j + 4 * w);
          else
            memcpy(cv, IV, 32);
          size_t len = (size_t)cpu[2 + 2 * which[j]];
          uint8_t block[64];
          memset(block, 0, 64);
          size_t last = len - 64 * nb;
          memcpy(block, ptrs[j] + 64 * nb, last);
          blake3_xof_many(cv, block, (uint8_t)last, 0, (uint8_t)(CHUNK_END | ROOT | (nb == 0 ? CHUNK_START : 0)),
                          mem + 2048 * which[j], 32);
        }
        k = 0;
      }
    }
  }
}
