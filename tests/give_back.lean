import Alloc

/-! Giving back the memory of free blocks (`Alloc.giveBack`, lib/Alloc.lean). Blocks of several of the larger
classes are asked for, written all through, and let go of: the process still has their memory (the allocator keeps
them on its lists). Given back, past a reserve of 4 MiB in each class, the process has far less: the blocks of 2 to
64 MiB past the reserve are unmapped (and the counts the `mem` lines read fall by as much), those of 256 KiB and
1 MiB are told to the kernel as not needed. Then the same blocks are asked for again, each written with a byte of
its own, and each must read back as written: no block given back overlaps another, and no list was broken. Then all
again with no reserve, then a third time; and each class's list must have as many blocks as its count says. Last,
a process whose memory is its arena gives nothing back. Native only: it calls the runtime. -/

/-- The sizes asked for: 40 of 200 KiB (the class of 256 KiB, carved from chunks), 8 of 700 KiB (1 MiB, carved),
8 of 1 MiB (1 MiB, mapped on its own), 12 of 3 MiB (4 MiB) and 4 of 20 MiB (32 MiB). -/
def sizes : Array UInt64 := Id.run do
  let mut out : Array UInt64 := Array.emptyWithCapacity 72
  for _ in [0:40] do
    out := out.push 204800
  for _ in [0:8] do
    out := out.push 716800
  for _ in [0:8] do
    out := out.push 1048576
  for _ in [0:12] do
    out := out.push 3145728
  for _ in [0:4] do
    out := out.push 20971520
  return out

/-- Asks for a block of each size, and writes each through with byte `seed + k` (of 1 to 250). -/
def take (seed : Nat) : IO (Array UInt64) := do
  let mut blocks : Array UInt64 := Array.emptyWithCapacity sizes.size
  for h : k in [0:sizes.size] do
    let size := sizes[k]'h.upper
    let p ← Rt.alloc size
    Mem.fill p (((seed + k) % 250 + 1).toUInt64) size
    blocks := blocks.push p
  return blocks

/-- How many blocks do not read back all their own byte (`ref`: a block of 20 MiB to compare with). -/
def wrong (blocks : Array UInt64) (seed : Nat) (ref : UInt64) : IO Nat := do
  let mut bad := 0
  for h : k in [0:blocks.size] do
    let size := if hs : k < sizes.size then sizes[k] else 0
    Mem.fill ref (((seed + k) % 250 + 1).toUInt64) size
    if !(← Mem.eq (blocks[k]'h.upper) ref size) then
      bad := bad + 1
  return bad

def letGo (blocks : Array UInt64) : IO Unit := do
  for h : k in [0:blocks.size] do
    Rt.free (blocks[k]'h.upper) (if hs : k < sizes.size then sizes[k] else 0)

/-- The classes (2 KiB to 64 MiB) whose free list has a different number of blocks than its count (`Rt.largeFree`). -/
def listsAstray : IO Nat := do
  let mut astray := 0
  for ii in [0:16] do
    let i := ii.toUInt64
    let mut n : UInt64 := 0
    let mut p ← Mem.load64 (Rt.largeSlot i)
    while p != 0 do
      n := n + 1
      p ← Mem.load64 p
    if n != (← Mem.load64 (Rt.largeFree + 8 * i)) then
      astray := astray + 1
  return astray

def mb (b : UInt64) : UInt64 := b / 1048576

def round (seed : Nat) (reserve : UInt64) (ref : UInt64) : IO Unit := do
  let blocks ← take seed
  let full ← Alloc.resident
  letGo blocks
  let freed ← Alloc.resident
  let mapped ← Mem.load64 Rt.mappedBytes
  let g ← Alloc.giveBack reserve
  let after ← Alloc.resident
  let mappedAfter ← Mem.load64 Rt.mappedBytes
  IO.println s!"reserve {mb reserve} MiB: let go of, the process still had their memory: {freed + 16 * 1048576 > full}"
  IO.println s!"  gave back {mb g.unmapped} MB unmapped in {g.unmappedBlocks} blocks, {g.advisedBlocks} blocks told not needed, {mb g.kept} MB kept"
  IO.println s!"  the process has more than 100 MB less: {freed > after + 100 * 1048576}"
  IO.println s!"  mapped fell by the blocks unmapped and a page each: {mapped - mappedAfter == g.unmapped + 4096 * g.unmappedBlocks}"
  IO.println s!"  lists whose count is astray: {← listsAstray}"
  let again ← take (seed + 7)
  IO.println s!"  asked for again and written through: {← wrong again (seed + 7) ref} blocks read back wrong"
  letGo again

def main : IO Unit := do
  -- (a block to compare with, kept to the end)
  let ref ← Rt.alloc 20971520
  round 0 (4 * 1048576) ref
  round 50 0 ref
  round 100 (4 * 1048576) ref
  -- (an arena: nothing given back, the free blocks stay as they are)
  let before ← Mem.load64 (Rt.largeFree + 8 * 7)
  let _ ← Rt.arena (64 * 1048576)
  let g ← Alloc.giveBack 0
  IO.println s!"in an arena: {g.unmappedBlocks + g.advisedBlocks} blocks given back, the free list of 256 KiB as it was: {before == (← Mem.load64 (Rt.largeFree + 8 * 7)) && before != 0}"
