import Sys

/-!
# What the allocator holds

rt/Rt.lean's allocator never gives back what it carved from its chunks, nor a block of 1 to 64 MiB mapped on its own:
a block let go of goes to the free list of its class, for the next request of that class only. So what a process holds
is, class by class, the most that class ever had in use at once, and a process whose mix of sizes shifts holds more
and more of them, unless it gives the larger classes' free blocks back at times it chooses (`giveBack`). These figures
say where it is, for the `mem` lines of `leansol replay` (`RunReplay.memLines`) and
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

-- ------------------------------------------------------------ giving back

/-- What `giveBack` gave back: the bytes of free blocks of 2 to 64 MiB unmapped, and how many blocks; the bytes of
the pages of free blocks of 8 KiB to 1 MiB the kernel was told it may take (`MADV_DONTNEED`: some may have been gone
already), and how many blocks; and the bytes of free blocks kept as they were, each class's reserve. -/
structure Given where
  unmapped : UInt64 := 0
  unmappedBlocks : UInt64 := 0
  advised : UInt64 := 0
  advisedBlocks : UInt64 := 0
  kept : UInt64 := 0

/-- What this process has in memory (the second number of /proc/self/statm, in pages of 4 KiB), in bytes; 0 if
that cannot be read. -/
def resident : IO UInt64 := do
  let b ← Sys.readFile "/proc/self/statm" 256
  let mut field := 0
  let mut n : UInt64 := 0
  for h : k in [0:b.size] do
    let c := (b[k]'h.upper).toUInt64
    if c == 32 then
      field := field + 1
      if field == 2 then
        break
    else if field == 1 && c >= 48 && c <= 57 then
      n := n * 10 + (c - 48)
  return n * 4096

/-- Gives the system back the memory of free blocks of the larger classes, past a reserve of `reserve` bytes in each
class, for a process whose use of memory has fallen from a peak (at a safe point: the time it takes, and the page
faults of the blocks used again after it, come there and not on every request). In each class's free list, the blocks
at its head, the ones the next requests take, are kept as they are while they come to no more than `reserve` bytes;
of those after them:

- a block of 2 to 64 MiB, mapped on its own (`Rt.allocSlow`), is unmapped and leaves its list;
- a block of 8 KiB to 1 MiB stays on its list but is told to the kernel as not needed (`MADV_DONTNEED`), every page
  that lies wholly within it but the first, which holds its link in the list: those pages are the system's again
  until the block is next used, and then read as zeros, which is as good as anything else a block taken from a list
  holds. A block of 1 MiB may be carved from a chunk or mapped on its own, which its list does not tell apart, so that
  class too is only told so. Smaller blocks have no whole page past their first, and are left alone.

Blocks of up to 1 KiB, carved from chunks of 4 MiB, are not given back: a chunk could be unmapped only once every
block carved from it is free, and the allocator does not know that without counting, at every request and every
release, the blocks of each chunk in use (which leanc emits in place, a few instructions with no room for it), or
walking every free list to sum each chunk's free blocks, and with blocks that live long scattered through the
chunks few would ever be all free. A process whose memory is its arena (`Rt.arena`) gives nothing back: its memory
is meant to stay as it was mapped. The counts the `mem` lines read (`Rt.mappedBytes`, `Rt.carved`, `Rt.largeFree`)
follow what is unmapped. -/
def giveBack (reserve : UInt64) : IO Given := do
  if (← Mem.load64 Rt.arenaMode) != 0 then
    return {}
  let mut g : Given := {}
  -- (from 8 KiB, class 2, to 64 MiB, class 15)
  for ii in [2:16] do
    let i := ii.toUInt64
    let cls := (2048 : UInt64) <<< i
    let mapped := cls >= 2 * Rt.bigThreshold
    -- (`prev`: the word that points to `p`, the list's head or the link of the block before it)
    let mut prev := Rt.largeSlot i
    let mut p ← Mem.load64 prev
    let mut kept : UInt64 := 0
    while p != 0 do
      let next ← Mem.load64 p
      if kept + cls <= reserve then
        kept := kept + cls
        prev := p
      else if mapped then
        Mem.store64 prev next
        let _ ← Sys.syscall 11 (p - 40) (cls + 4096) 0 0 0 0
        Mem.store64 Rt.mappedBytes ((← Mem.load64 Rt.mappedBytes) - (cls + 4096))
        let c := Rt.carved + (65 + i) * 8
        Mem.store64 c ((← Mem.load64 c) - cls)
        Mem.store64 (Rt.largeFree + 8 * i) ((← Mem.load64 (Rt.largeFree + 8 * i)) - 1)
        g := { g with unmapped := g.unmapped + cls, unmappedBlocks := g.unmappedBlocks + 1 }
      else
        let a := (p + 8 + 4095) &&& Rt.errorFloor
        let b := (p + cls) &&& Rt.errorFloor
        if b > a then
          let _ ← Sys.syscall 28 a (b - a) 4 0 0 0
          g := { g with advised := g.advised + (b - a), advisedBlocks := g.advisedBlocks + 1 }
        prev := p
      p := next
    g := { g with kept := g.kept + kept }
  return g

/-- `giveBack`, said as a `mem` line: what it gave back, what the process had in memory before and after (`resident`),
and how long it took. -/
def giveBackLine (reserve : UInt64) : IO String := do
  let before ← resident
  let started ← Sys.nowUs
  let g ← giveBack reserve
  let took := (← Sys.nowUs) - started
  let after ← resident
  return s!"gave back {mb g.unmapped} MB unmapped ({g.unmappedBlocks} blocks of 2 to 64 MiB), {mb g.advised} MB not needed ({g.advisedBlocks} blocks of 8 KiB to 1 MiB), {mb g.kept} MB kept free in reserve; resident {mb before} MB before, {mb after} MB after · {took} us"

end Alloc
