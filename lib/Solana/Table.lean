import Solana.Wire

/-!
# Hash tables for the CRDS store

Open-addressing tables over flat arrays. They are plain immutable Lean
values; every operation takes the table and returns the new one. Because
the callers hold the only reference, destructuring the old table hands its
arrays over and `set!`/`push` update them in place: functional code, no
copying.
-/

/-- A set of non-zero 64-bit keys. -/
structure Set64 where
  slots : Array UInt64
  count : Nat

namespace Set64

/-- An empty set with `cap` slots (a power of two). -/
def create (cap : Nat) : Set64 := ⟨Array.replicate cap 0, 0⟩

def contains (s : Set64) (k : UInt64) : Bool := Id.run do
  let mut i := k.toNat
  for h : _j in [0:s.slots.size] do
    i := i &&& (s.slots.size - 1)
    let e := s.slots[i]'(Wire.masked h.upper)
    if e == k then
      return true
    if e == 0 then
      return false
    i := i + 1
  return false

/-- Adds `k`. The caller keeps the set at most half full. -/
def insert (s : Set64) (k : UInt64) : Set64 := Id.run do
  let ⟨slots, count⟩ := s
  let mut i := k.toNat
  for h : _j in [0:slots.size] do
    i := i &&& (slots.size - 1)
    let e := slots[i]'(Wire.masked h.upper)
    if e == k then
      return ⟨slots, count⟩
    if e == 0 then
      return ⟨slots.set i k (Wire.masked h.upper), (count.toUInt64 + 1).toNat⟩
    i := i + 1
  return ⟨slots, count⟩

end Set64

/-- The node table: one row per validator identity seen in gossip.

`index` maps the first 8 bytes of a public key to a row number (plus one);
`keys` holds the 32-byte keys back to back; `info` holds `fields` words per row. -/
structure Nodes where
  index : Array UInt64
  keys : ByteArray
  info : Array UInt64
  count : Nat

namespace Nodes

def fields : Nat := 20
def fWallclock : Nat := 0
def fVersion : Nat := 1
def fClient : Nat := 2
def fAddr : Nat := 3
def fShred : Nat := 4
def fSnapshot : Nat := 5
/-- where the node serves repair requests, packed as `ip <<< 16 ||| port` (0 = not known) -/
def fRepair : Nat := 6
/-- where the node receives shreds, packed the same way -/
def fTvu : Nat := 7
/-- The node's RPC port, as `ip <<< 16 ||| port`; 0 if it advertises none. -/
def fRpc : Nat := 8
/-- The newest full snapshot the node announces: its slot, and its hash in the four words that follow. -/
def fFullSlot : Nat := 9
def fFullHash : Nat := 10
/-- where the node takes other validators' votes, packed like the other addresses -/
def fVotes : Nat := 14
/-- The newest incremental snapshot the node announces, built on its full snapshot (`fFullSlot`): its slot
(0 if none), and its hash in the four words that follow. -/
def fIncrSlot : Nat := 15
def fIncrHash : Nat := 16

def notFound : Nat := 0xFFFFFFFF

def create (cap : Nat) : Nodes :=
  ⟨Array.replicate (cap * 2) 0, ByteArray.emptyWithCapacity (cap * 32), Array.emptyWithCapacity (cap * fields), 0⟩

def capacity (n : Nodes) : Nat := n.index.size / 2

/-- Row of the node whose key is `b[o .. o + 32)`, or `notFound`. -/
def find (n : Nodes) (b : ByteArray) (o : Nat) : Nat := Id.run do
  let mut i := (Wire.u64 b o).toNat
  for h : _j in [0:n.index.size] do
    i := i &&& (n.index.size - 1)
    let e := n.index[i]'(Wire.masked h.upper)
    if e == 0 then
      return notFound
    if Wire.eqAt n.keys ((e - 1) * 32).toNat b o 32 then
      return (e - 1).toNat
    i := i + 1
  return notFound

/-- Where a row's field lies in `info`: past its end if there is no such row. -/
def cell (info : Array UInt64) (row field : Nat) : Nat :=
  if row < info.size && field < info.size then row * fields + field else info.size

/-- A field of a row; zero if there is no such row. -/
def get (n : Nodes) (row field : Nat) : UInt64 :=
  let i := cell n.info row field
  if h : i < n.info.size then n.info[i] else 0

def set (n : Nodes) (row field : Nat) (v : UInt64) : Nodes :=
  let ⟨index, keys, info, count⟩ := n
  let i := cell info row field
  ⟨index, keys, if h : i < info.size then info.set i v else info, count⟩

/-- Appends a row for a key that is not present. A full table is left as it is. -/
def append (n : Nodes) (b : ByteArray) (o : Nat) : Nodes := Id.run do
  let ⟨index, keys, info, count⟩ := n
  let mut i := (Wire.u64 b o).toNat
  for h : _j in [0:index.size] do
    i := i &&& (index.size - 1)
    if index[i]'(Wire.masked h.upper) == 0 then
      let mut info := info
      for _ in [0:fields] do
        info := info.push 0
      let key := if o < b.size then b.extract o (o + 32) else ByteArray.empty
      let next := count.toUInt64 + 1
      return ⟨index.set i next (Wire.masked h.upper), keys ++ key, info, next.toNat⟩
    i := i + 1
  return ⟨index, keys, info, count⟩

/-- Whether the key `b[o .. o + 32)` has a row. -/
def has (n : Nodes) (b : ByteArray) (o : Nat) : Bool := n.find b o != notFound

/-- The table with a row for the key `b[o .. o + 32)`, added if it had none (and if there is room). -/
def insert (n : Nodes) (b : ByteArray) (o : Nat) : Nodes :=
  if n.has b o then n else n.append b o

/-- Whether a node with the key `b[o .. o + 32)` and no row yet may take one. Once stakes are known (`staked`
is not empty), the last quarter of the table is kept for staked validators: made-up nodes cost nothing, and
however many of them there are, a validator with stake still finds a row (as Agave lets its unstaked records
go first). -/
def admits (n : Nodes) (staked : Nodes) (b : ByteArray) (o : Nat) : Bool :=
  n.count < n.capacity && (staked.count == 0 || n.count < n.capacity - n.capacity / 4 || staked.has b o)

/-- The table with only the rows of keys in `staked` and the rows whose wallclock lies in `[from_, to]`, in
a new index of the same capacity (rows are numbered afresh: a row's number holds only within one copy of the
table). A row is otherwise kept for good, and a full table takes no new node: rows nobody has refreshed
lately, or that claim a time still to come, give way, unless they are a staked validator's. -/
def prune (n : Nodes) (staked : Nodes) (from_ to : UInt64) : Nodes := Id.run do
  -- (an empty table as large as this one)
  let mut out : Nodes := ⟨Array.replicate n.index.size 0, ByteArray.emptyWithCapacity n.keys.size, Array.emptyWithCapacity n.info.size, 0⟩
  -- (a table has far fewer than 2^24 rows: the gossip tile's has 32,768)
  for row in [0:min n.count 0x1000000] do
    if row < 0x1000000 && 32 * row + 32 <= n.keys.size
        && (staked.has n.keys (32 * row) || (n.get row fWallclock >= from_ && n.get row fWallclock <= to)) then
      let at_ := out.count
      out := out.append n.keys (32 * row)
      if out.count > at_ then
        for f in [0:fields] do
          out := out.set at_ f (n.get row f)
  return out

end Nodes
