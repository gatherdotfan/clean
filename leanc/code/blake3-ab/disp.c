// In place of blake3_dispatch.c: AVX-512 always (the caller checks the processor first), and no state.
#include "blake3_impl.h"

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
