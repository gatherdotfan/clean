import Crypto.Blake3
import Crypto.Blake3Code
import Encoding.Base64
import Sys

/-!
# BLAKE3 by upstream's AVX-512 code (`--blake3 native`)

The lattice hash takes 2048 bytes of BLAKE3 output of every account a block changes. `Blake3.code` is BLAKE3
1.8.9's own AVX-512 assembly with a little glue (`leanc/code/blake3/glue.c`), as machine code made by the pinned
toolchain's clang (`make check-blake3-code`). It is put where it can run through the code door (`Fast.codeReserve`,
`codeWrite`, `run`), and does what `rootNodes` and `Node.bytesInto` do for many inputs at once: sixteen of
their chunks side by side in each step, as `rootNodesWide` does. The bytes are the same
(`tests/blake3_native.lean`); under the official toolchain `codeReserve` declines, and the Lean code is used.
-/

namespace Blake3

/-- Where BLAKE3's code (`Blake3.code`) was put to be run, or 0 if it cannot be: 0 on a processor without
AVX-512 (`Fast.wide`), and always under the official toolchain, where `Fast.codeReserve` declines. -/
def nativeEntry : UInt64 :=
  if !Fast.wide then 0
  else
    let at_ := Fast.codeReserve (code.utf8ByteSize / 4 * 3)
    if at_ == 0 then 0 else Fast.codeWrite at_ (Base64.decode code)

/-- The 2048 bytes of output (as `LtHash` takes) of each of `inputs` from `start` to `stop`, one after another,
by the code at `entry` (`nativeEntry`, not 0): what `rootNodes` and `Node.bytesInto` make of them. The code
reads the inputs where they lie (their addresses go to it, each beside its length). -/
def latticeNative (entry : UInt64) (inputs : Array ByteArray) (start stop : Nat) : ByteArray := Id.run do
  let mut words : Array UInt64 := Array.emptyWithCapacity (1 + 2 * (stop.toUInt64 - start.toUInt64)).toNat
  words := words.push 0
  let mut n : UInt64 := 0
  for hk : k in [0:inputs.size] do
    if start <= k && k < stop then
      let b := inputs[k]
      words := (words.push (Unsafe.addr b + 24)).push b.size.toUInt64
      n := n + 1
  if h : 0 < words.size then
    words := words.set 0 n h
  return (Fast.run entry words (Fast.zeroed (2048 * n).toNat 0) (ByteArray.empty.push 0)).2

end Blake3
