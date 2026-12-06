import Sys
import Solana.Table

/-!
# The node directory

The gossip tile publishes snapshots into two alternating banks. At offset zero,
the sequence divided by two identifies the last completed publication. Its
low bit is set while the writer fills the other bank. Readers can copy the
published bank even if the writer is paused, then check its generation.

Each bank holds a row count at +8, keys at +4096, and the fields after the keys.
-/

namespace Directory

def capacity : Nat := 32768
def keysAt : UInt64 := 4096
/-- Bytes of one row of fields. -/
def row : Nat := Nodes.fields * 8
def infoAt : UInt64 := 4096 + 32768 * 32
def bankBytes : UInt64 := infoAt + 32768 * row.toUInt64
def bytes : UInt64 := 2 * bankBytes

def bank (base generation : UInt64) : UInt64 := base + (generation % 2) * bankBytes

def create : IO UInt64 := Sys.mmapShared bytes

/-- Publishes the table. Called by the gossip tile only. -/
def write (base : UInt64) (nodes : Nodes) : IO Unit := do
  let keys := nodes.keys
  let info := nodes.info
  let n := if nodes.count < capacity then nodes.count.toUInt64 else capacity.toUInt64
  let generation := (← Mem.load64 base) / 2
  let dest := bank base (generation + 1)
  Mem.store64 base (2 * generation + 1)
  let kp := Unsafe.addr keys
  let ip := Unsafe.arrayAddr info
  Mem.copy (dest + keysAt) (kp + 24) (n * 32)
  Mem.copy (dest + infoAt) (ip + 24) (n * row.toUInt64)
  Mem.store64 (dest + 8) n
  Mem.store64 base (2 * (generation + 1))

/-- A private, consistent copy of the directory. -/
structure Snapshot where
  count : Nat
  keys : ByteArray
  info : ByteArray
  /-- True for a completed publication, including one with zero rows. -/
  published : Bool

def unavailable : Snapshot := ⟨0, ByteArray.empty, ByteArray.empty, false⟩

/-- Copies a completed publication. Four lost races leave this read unavailable. -/
def read (base : UInt64) : IO Snapshot := do
  for _ in [0:4] do
    let generation := (← Mem.load64 base) / 2
    let src := bank base generation
    let n ← Mem.load64 (src + 8)
    if n > capacity.toUInt64 then
      continue
    let keys := Sys.scratch (n.toNat * 32)
    let kp := Unsafe.addr keys
    Mem.copy (kp + 24) (src + keysAt) (n * 32)
    let keys ← Sys.setSize keys (n * 32)
    let info := Sys.scratch (n * row.toUInt64).toNat
    let ip := Unsafe.addr info
    Mem.copy (ip + 24) (src + infoAt) (n * row.toUInt64)
    let info ← Sys.setSize info (n * row.toUInt64)
    if generation == (← Mem.load64 base) / 2 then
      return ⟨n.toNat, keys, info, true⟩
  return unavailable

/-- Pollers retain their last consistent copy until a newer copy succeeds. -/
def refresh (base : UInt64) (previous : Snapshot) : IO Snapshot := do
  let next ← read base
  return if next.published then next else previous

/-- One field of one row of a snapshot. -/
def Snapshot.field (s : Snapshot) (row field : Nat) : UInt64 :=
  Wire.u64 s.info ((row * Nodes.fields + field) * 8)

end Directory
