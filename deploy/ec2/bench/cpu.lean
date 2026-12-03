import Fast

/-! What the processor offers the client, as the client itself reads it (`lib/Fast.lean`):
`sha` the SHA-256 instructions (proof of history, Merkle roots), `wide` AVX-512 (BLAKE3, the lattice
hash), `ifma` AVX-512 IFMA, `anyShift` BMI2 (the JIT needs it), `jit` whether the 256 GiB code
reservation was granted. -/

def main : IO Unit := do
  IO.println s!"cpuBits={Fast.cpuBits} sha={Fast.sha} wide={Fast.wide} ifma={Fast.ifma} quick={Fast.quick} anyShift={Fast.anyShift} compiled={Fast.compiled} jit={Fast.codeReserve 4096 != 0}"
