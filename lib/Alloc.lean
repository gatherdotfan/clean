import Sys

/-!
# What the allocator holds

rt/Rt.lean's allocator never gives back what it carved from its chunks, nor a block of 1 to 64 MiB mapped on its own:
a block let go of goes to the free list of its class, for the next request of that class only. So what a process holds
is, class by class, the most that class ever had in use at once, and a process whose mix of sizes shifts holds more
and more of them. These figures say where it is, for the `mem` lines of `leansol replay` (`RunReplay.memLines`) and
of its workers (`Parallel.worker`).

The runtime counts only where it asks the system for memory or carves a block (`Rt.mappedBytes`, `Rt.carved`,
`Rt.largeFree`): the few instructions that take a small block from its list or give one back, which leanc emits in
place, count nothing. So how much of a small class is free is found by walking its list, as far as `walkMost` blocks
in all (each a read of memory seldom in the cache), and is then at least that.
-/

namespace Alloc

/-- The bytes the allocator takes for a request of `size` bytes (`Rt.allocSlow`): up to 1 KiB, `size` rounded up to
16; up to 1 MiB, the power of two from 2 KiB that holds it and 64 more (carved so that an array's bytes start on a
64-byte boundary); up to 64 MiB, that power of two and the page mapped with it; beyond, the pages it covers and one. -/
def blockFor (size : UInt64) : UInt64 :=
  let sz := (size + 15) &&& 0xFFFFFFFFFFFFFFF0
  if sz <= 1024 then sz
  else if sz > Rt.hugeThreshold then ((sz + 4095) &&& Rt.errorFloor) + 4096
  else
    let cls := (2048 : UInt64) <<< Rt.largeIndex sz
    if sz >= Rt.bigThreshold then cls + 4096 else cls + 64

/-- What an array of `n` bytes takes (its 24 bytes of header with them); none for an empty one. -/
def bytesFor (n : Nat) : UInt64 := if n == 0 then 0 else blockFor (24 + n.toUInt64)

/-- A class's size, by its place among the free lists (`k`: `16 * k` bytes for 1 to 64, then the powers of two). -/
def classSize (k : Nat) : UInt64 := if k <= 64 then 16 * k.toUInt64 else (2048 : UInt64) <<< (k - 65).toUInt64

def mb (b : UInt64) : UInt64 := b / 1048576

@[inline] def at_ (a : Array UInt64) (k : Nat) : UInt64 := if h : k < a.size then a[k] else 0

@[inline] def put (a : Array UInt64) (k : Nat) (v : UInt64) : Array UInt64 := if h : k < a.size then a.set k v h else a

/-- The allocator's figures, as one line: bytes mapped; carved into the small classes (up to 1 KiB) and the larger
ones; free in the larger ones (counted) and in the small ones (walked, at least that if the walk stopped); the unused
end of the current chunk; what is left, in use; and the five classes that hold most. -/
def line (walkMost : UInt64) : IO String := do
  let mapped ← Mem.load64 Rt.mappedBytes
  let mut smallCarved : UInt64 := 0
  let mut largeCarved : UInt64 := 0
  let mut largeFree : UInt64 := 0
  let mut smallFree : UInt64 := 0
  let mut walked : UInt64 := 0
  let mut stopped := false
  let mut held : Array UInt64 := Array.replicate 97 0
  let mut free : Array UInt64 := Array.replicate 97 0
  for k in [1:97] do
    let c ← Mem.load64 (Rt.carved + 8 * k.toUInt64)
    held := put held k c
    if k <= 64 then
      smallCarved := smallCarved + c
      -- (the list walked while there is walk left: each block on it is free)
      let mut p ← Mem.load64 (Rt.freeLists + 8 * k.toUInt64)
      let mut n : UInt64 := 0
      while p != 0 && walked < walkMost do
        n := n + 1
        walked := walked + 1
        p ← Mem.load64 p
      if p != 0 then
        stopped := true
      smallFree := smallFree + n * 16 * k.toUInt64
      free := put free k (n * 16 * k.toUInt64)
    else
      largeCarved := largeCarved + c
      let f := (← Mem.load64 (Rt.largeFree + 8 * (k - 65).toUInt64)) * classSize k
      largeFree := largeFree + f
      free := put free k f
  let tail := (← Mem.load64 Rt.heapEnd) - (← Mem.load64 Rt.heapCur)
  let away := largeFree + smallFree + tail
  let inUse := if mapped > away then mapped - away else 0
  -- (the five classes that hold most, most first)
  let mut top := ""
  let mut taken : Array UInt64 := Array.replicate 97 0
  for _ in [0:5] do
    let mut best : Nat := 0
    for k in [1:97] do
      if at_ taken k == 0 && at_ held k > at_ held best then
        best := k
    if best != 0 && at_ held best >= 1048576 then
      taken := put taken best 1
      top := top ++ s!"{if top == "" then "" else ", "}{classSize best} B {mb (at_ held best)} MB ({mb (at_ free best)} free)"
  return s!"mapped {mb mapped} MB: small classes {mb smallCarved} MB carved, {if stopped then "at least " else ""}{mb smallFree} MB free ({walked} blocks walked); larger classes {mb largeCarved} MB carved, {mb largeFree} MB free; chunk end {mb tail} MB; in use {if stopped then "at most " else ""}{mb inUse} MB; most held: {if top == "" then "-" else top}"

end Alloc
