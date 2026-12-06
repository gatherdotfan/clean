import Parallel

/-! BLAKE3's own AVX-512 code (`--blake3 native`: `Blake3.latticeNative`, `leanc/code/blake3`) against the Lean
code: the 2048 bytes of output the lattice hash takes, of many inputs at once, must be those of
`Parallel.hashes` with the Lean code (`rootNodes`, sixteen chunks at a time) and those of the plain definition, one
block at a time (`rootNodeBy b false`, `Node.bytes`), byte for byte. On every length from 0 to 3100; on lengths
about chunk and tree boundaries (a chunk less one byte, one, one more, and one block more, up to 1 MiB), in groups
of 1 to 40, each group also taken from its second input on; on 2000 random groups of 1 to 64 random inputs (mostly
short, as accounts are; one in eight up to 100,000 bytes); and on a chain of 20000 steps, each input made from
the last output. Native only: under the official toolchain no code can be run (`Blake3.nativeEntry` is 0). Where
the processor has no AVX-512 it is 0 too, and only the Lean code is compared with itself (said on stderr). -/

/-- splitmix64: the inputs are the same on every run. -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

def pool : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 1200000
  let mut x : UInt64 := 7
  for _ in [0:150000] do
    x := mix x
    b := Fast.push64 b x
  return b

/-- The plain definition's 2048 bytes of output of each of `xs` from `start` on, one after another. -/
def plain (xs : Array ByteArray) (start : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut k := 0
  for b in xs do
    if k >= start then
      out := out ++ (Blake3.rootNodeBy b false).bytes 2048
    k := k + 1
  return out

/-- How many of `xs` (from `start` on) the native code, the Lean code and the plain definition do not all agree on. -/
def differ (entry : UInt64) (xs : Array ByteArray) (start : Nat) : Nat := Id.run do
  let lean := Parallel.hashes xs start xs.size 0
  let native := if entry != 0 then Blake3.latticeNative entry xs start xs.size else lean
  let p := plain xs start
  let n := xs.size - start
  if lean.size != 2048 * n || native.size != 2048 * n || p.size != 2048 * n then
    return n
  let mut bad := 0
  for k in [0:n] do
    if !(Fast.sameAt native (2048 * k) p (2048 * k) 2048) || !(Fast.sameAt lean (2048 * k) p (2048 * k) 2048) then
      bad := bad + 1
  return bad

def main : IO Unit := do
  let entry := Blake3.nativeEntry
  IO.eprintln (if entry != 0 then "the native code runs here" else "no native code here: the Lean code against itself")
  let src := pool
  -- every length from 0 to 3100, and those about chunk and tree boundaries
  let mut lens : Array Nat := Array.emptyWithCapacity 3200
  for n in [0:3101] do
    lens := lens.push n
  for m in (#[4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257] : Array Nat) do
    lens := (((lens.push (1024 * m - 1)).push (1024 * m)).push (1024 * m + 1)).push (1024 * m + 64)
  lens := (lens.push (1024 * 1024)).push (1024 * 1024 + 1)
  let mut bad := 0
  let mut i := 0
  let mut g := 1
  let mut groups := 0
  while i < lens.size do
    let mut xs : Array ByteArray := Array.emptyWithCapacity g
    for k in [i:min lens.size (i + g)] do
      let n := if h : k < lens.size then lens[k] else 0
      xs := xs.push (src.extract (k % 4096) (k % 4096 + n))
    bad := bad + differ entry xs 0 + differ entry xs 1
    groups := groups + 1
    i := i + g
    g := if g == 40 then 1 else g + 1
  IO.println s!"edges: {lens.size} inputs in {groups} groups (and each group from its second input), differ {bad}"
  -- random groups of random inputs
  bad := 0
  let mut count := 0
  let mut x : UInt64 := 12345
  for _ in [0:2000] do
    x := mix x
    let g := (x % 64).toNat + 1
    let mut xs : Array ByteArray := Array.emptyWithCapacity g
    for _ in [0:g] do
      x := mix x
      let n := if x % 8 == 0 then ((x >>> 3) % 100001).toNat else ((x >>> 3) % 1201).toNat
      let at_ := ((x >>> 32) % 1000000).toNat
      xs := xs.push (src.extract at_ (at_ + n))
    bad := bad + differ entry xs 0
    count := count + g
  IO.println s!"random: {count} inputs in 2000 groups, differ {bad}"
  -- a chain: each input made of the last output, its length from that output too
  bad := 0
  let mut prev := src.extract 0 2048
  for _ in [0:20000] do
    let n := (Fast.le32 prev 0).toNat % 2049
    let input := prev.extract 4 (4 + n)
    let lean := Parallel.hashes #[input] 0 1 0
    let native := if entry != 0 then Blake3.latticeNative entry #[input] 0 1 else lean
    if !(Fast.sameAt native 0 lean 0 2048) then
      bad := bad + 1
    prev := native
  let last := (Blake3.rootNodeBy prev false).bytes 32
  IO.println s!"chain: 20000 steps, differ {bad}, ends {Hex.encode last}"
