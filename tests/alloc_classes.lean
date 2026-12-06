/-! The allocator's classes at their edges (rt/Rt.lean). A request over 1 KiB is in the class of the smallest
power of two from 2 KiB that holds it, found by `Rt.largeIndex`; it was found by two loops that doubled 2048
until it held the request (`largeClass`, then `largeSlot` for its free list), and the two must agree on every
size, here around each edge. And a block given back is the one the next request of its class gets: at 1024
bytes (the largest of the small classes, taken in `Rt.alloc` itself) and at 1025 (the smallest larger one, in
`Rt.allocSlow`), at 1 MiB (carved from a chunk) and past it (mapped on its own). Native only: it calls the
runtime. -/

/-- The class and the address of its free list, as the doubling loops found them. -/
def oldClass (sz : UInt64) : UInt64 := Id.run do
  let mut c : UInt64 := 2048
  while c < sz do
    c := c <<< 1
  return c

def oldSlot (cls : UInt64) : UInt64 := Id.run do
  let mut i : UInt64 := 65
  let mut c : UInt64 := 2048
  while c < cls do
    c := c <<< 1
    i := i + 1
  return Rt.freeLists + i * 8

def main : IO Unit := do
  let mut agree := 0
  let mut differ := 0
  let edges : Array UInt64 := #[1025, 2048, 4096, 8192, 65536, 1048576, 4194304, 67108864]
  for e in edges do
    let lo := if e > 1056 then e - 32 else 1025
    for size in [lo.toNat:(e + 33).toNat] do
      let sz := (size.toUInt64 + 15) &&& 0xFFFFFFFFFFFFFFF0
      let i := Rt.largeIndex sz
      if (2048 <<< i) == oldClass sz && Rt.largeSlot i == oldSlot (oldClass sz) then
        agree := agree + 1
      else
        differ := differ + 1
        IO.println s!"size {size}: class {2048 <<< i} at {Rt.largeSlot i}, was {oldClass sz} at {oldSlot (oldClass sz)}"
  IO.println s!"large classes around each edge: {agree} agree, {differ} differ"
  let sizes : Array UInt64 := #[16, 1024, 1025, 2048, 2049, 4096, 4097, 1048576 - 16, 1048576, 1048576 + 16]
  for size in sizes do
    let p ← Rt.alloc size
    Rt.free p size
    let q ← Rt.alloc size
    Rt.free q size
    IO.println s!"{size} bytes: given back, then asked for again: {if p == q then "the same block" else "another block"}"
