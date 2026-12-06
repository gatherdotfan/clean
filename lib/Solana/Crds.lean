import Solana.Wire

/-!
# CRDS: the records Solana nodes gossip

The cluster's shared state is a "cluster replicated data store": a set of
signed records (`CrdsValue = signature ++ CrdsData`), each owned by the node
whose key signed it. This file knows the wire layout of every record type
well enough to find where each record ends and who signed it, and decodes
the two types the client actually uses: `ContactInfo` and `SnapshotHashes`.

Record boundaries matter because the format is not self-delimiting: a
packet carries several records back to back, and each one's signature
covers exactly its own bytes. Layouts follow agave's `gossip/src/crds_data.rs`.
-/

namespace Crds

open Wire

/-- CrdsData variant numbers. -/
def kindLegacyContactInfo : Nat := 0
def kindVote : Nat := 1
def kindLowestSlot : Nat := 2
def kindEpochSlots : Nat := 5
def kindDuplicateShred : Nat := 9
def kindSnapshotHashes : Nat := 10
def kindContactInfo : Nat := 11
def kindCount : Nat := 14

def kindName (k : Nat) : String :=
  if k == 0 then "LegacyContactInfo"
  else if k == 1 then "Vote"
  else if k == 2 then "LowestSlot"
  else if k == 3 then "LegacySnapshotHashes"
  else if k == 4 then "AccountsHashes"
  else if k == 5 then "EpochSlots"
  else if k == 6 then "LegacyVersion"
  else if k == 7 then "Version"
  else if k == 8 then "NodeInstance"
  else if k == 9 then "DuplicateShred"
  else if k == 10 then "SnapshotHashes"
  else if k == 11 then "ContactInfo"
  else if k == 12 then "RestartLastVotedForkSlots"
  else if k == 13 then "RestartHeaviestFork"
  else "Unknown"

/-- bincode `SocketAddr`: u32 tag, then 4 + 2 bytes (IPv4) or 16 + 2 bytes (IPv6). -/
def skipSockAddr (b : ByteArray) (o : Nat) : Nat :=
  let tag := u32 b o
  if tag == 0 then adv b o 10
  else if tag == 1 then adv b o 22
  else bad

/-- `BitVec<u8>`: optional byte buffer, then the bit length. -/
def skipBitVec (b : ByteArray) (o : Nat) : Nat :=
  let tag := u8 b o
  let o := adv b o 1
  let o := if tag == 1 then skipVec b o 1 else o
  adv b o 8

/-- A legacy transaction (votes are the only transactions gossip carries). -/
def skipTransaction (b : ByteArray) (o : Nat) : Nat := Id.run do
  let o := skipShortVec b o 64
  let o := adv b o 3
  let o := skipShortVec b o 32
  let o := adv b o 32
  let n := varint b o
  let mut q := skipVarint b o
  if n > 64 then
    return bad
  for _ in [0:n.toNat] do
    q := adv b q 1
    q := skipShortVec b q 1
    q := skipShortVec b q 1
  return q

/- Bits for walkable records rejected by Agave's decoder or contact sanitizer.
The metrics page assigns one counter to each entry of labels. -/
namespace Reject

def retired (kind : Nat) : UInt64 :=
  if kind == 0 || kind == 3 || kind == 4 || kind == 6 || kind == 7 || kind == 8 then
    (1 : UInt64) <<< kind.toUInt64
  else 0

def wallclock : UInt64 := (1 : UInt64) <<< 9
def version : UInt64 := (1 : UInt64) <<< 10
def socketOffset : UInt64 := (1 : UInt64) <<< 11
def ipv6 : UInt64 := (1 : UInt64) <<< 12
def duplicateAddress : UInt64 := (1 : UInt64) <<< 13
def duplicateKey : UInt64 := (1 : UInt64) <<< 14
def missingAddress : UInt64 := (1 : UInt64) <<< 15
def unusedAddress : UInt64 := (1 : UInt64) <<< 16
def portOverflow : UInt64 := (1 : UInt64) <<< 17

def labels : Array (UInt64 × String) :=
  #[(retired 0, "retired_tag_0"), (retired 3, "retired_tag_3"), (retired 4, "retired_tag_4"),
    (retired 6, "retired_tag_6"), (retired 7, "retired_tag_7"), (retired 8, "retired_tag_8"),
    (wallclock, "noncanonical_wallclock"), (version, "noncanonical_version"),
    (socketOffset, "noncanonical_socket_offset"), (ipv6, "ipv6_address"),
    (duplicateAddress, "duplicate_address"), (duplicateKey, "duplicate_socket_key"),
    (missingAddress, "address_index_out_of_range"), (unusedAddress, "unreferenced_address"),
    (portOverflow, "port_offset_overflow")]

end Reject

/-- A decoded `ContactInfo`: who a node is, what it runs, where its gossip port is. -/
structure Contact where
  stop : Nat
  wallclock : UInt64
  shredVersion : UInt64
  major : UInt64
  minor : UInt64
  patch : UInt64
  client : UInt64
  gossipIp : UInt32
  gossipPort : UInt16
  /-- where it answers requests for shreds it has (`ip <<< 16 ||| port`, or 0) -/
  repair : UInt64
  /-- where it receives shreds (`ip <<< 16 ||| port`, or 0) -/
  tvu : UInt64
  /-- its JSON-RPC port, which also serves its snapshots over HTTP (`ip <<< 16 ||| port`, or 0) -/
  rpc : UInt64
  /-- where it takes other validators' votes, over QUIC (`ip <<< 16 ||| port`, or 0) -/
  votes : UInt64
  /-- Field validation failures, independently of whether the record can be walked. -/
  rejection : UInt64
  deriving Inhabited

/-- A ContactInfo vector uses a canonical compact-u16 length. Each element
occupies at least `minBytes` bytes in the remaining input. -/
private def contactLength (b : ByteArray) (o minBytes : Nat) : UInt16 × Nat :=
  let width := varintLen b o
  if width == 0 || width > 3 then (0, bad)
  else
    let start := o + width
    let last := u8 b (start - 1)
    let count := (varint b o).toUInt16
    if (width > 1 && last == 0) || (width == 3 && last > 3) ||
        count.toNat > (b.size - start) / minBytes then (0, bad)
    else (count, start)

/-- Decode one ContactInfo integer, retaining its end even if it is not canonical.
The last group must fit the declared type and a multibyte value must need its last group. -/
private def contactInt (b : ByteArray) (o maxWidth : Nat) (lastMax : UInt64) : UInt64 × Nat × Bool :=
  let width := varintLen b o
  if width == 0 then (0, bad, false)
  else
    let finish := adv b o width
    let last := u8 b (finish - 1)
    let valid := (width < maxWidth || (width == maxWidth && last <= lastMax)) && (width == 1 || last != 0)
    (varint b o, finish, valid)

/-- Decodes the `ContactInfo` whose public key starts at `p`. `stop` is
`Wire.bad` when the record is malformed. -/
def parseContact (b : ByteArray) (p : Nat) : Contact := Id.run do
  let o := adv b p 32
  let (wallclock, o, wallOk) := contactInt b o 10 1
  let o := adv b o 8
  let shred := u16 b o
  let o := adv b o 2
  let (major, o, majorOk) := contactInt b o 3 3
  -- the top two bits of packedMinor carry the prerelease tag
  let (packedMinor, o, minorOk) := contactInt b o 3 3
  let (patch, o, patchOk) := contactInt b o 3 3
  let o := adv b o 8
  let (client, o, clientOk) := contactInt b o 3 3
  let mut rejection := if wallOk then 0 else Reject.wallclock
  if !(majorOk && minorOk && patchOk && clientOk) then rejection := rejection ||| Reject.version
  -- addresses
  let (naddrs, start) := contactLength b o 8
  -- Only 256 addresses are reachable by the one-byte socket index.
  if naddrs.toNat > 256 then rejection := rejection ||| Reject.unusedAddress
  let mut q := start
  let mut ips : Array UInt64 := Array.emptyWithCapacity naddrs.toNat
  for _ in [0:naddrs.toNat] do
    let tag := u32 b q
    if q >= b.size then
      q := bad
    else if tag == 0 then
      let ip := ((u8 b (q + 4) <<< 24) ||| (u8 b (q + 5) <<< 16) ||| (u8 b (q + 6) <<< 8) ||| u8 b (q + 7))
      if ips.size < 256 then
        for other in ips do
          if ip == other then rejection := rejection ||| Reject.duplicateAddress
      ips := ips.push ip
      q := adv b q 8
    else if tag == 1 then
      rejection := rejection ||| Reject.ipv6
      -- Keep the index occupied without aliasing the valid IPv4 address 0.0.0.0.
      ips := ips.push 0x100000000
      q := adv b q 20
    else
      q := bad
  -- sockets: (key, address index, port offset from the previous entry)
  let (nsock, socketsStart) := contactLength b q 3
  q := socketsStart
  let mut usedKeys : Array UInt64 := Array.replicate 4 0
  let mut usedAddresses : Array Bool := Array.replicate ips.size false
  let mut port : UInt64 := 0
  let mut gossipIp : UInt32 := 0
  let mut gossipPort : UInt16 := 0
  let mut repair : UInt64 := 0
  let mut tvu : UInt64 := 0
  let mut rpc : UInt64 := 0
  let mut votes : UInt64 := 0
  for _ in [0:nsock.toNat] do
    -- two bytes: the key, then the address index
    let key := u8 b q
    let idx := (u16 b q >>> 8).toNat
    q := adv b q 2
    let (offset, endOffset, offsetOk) := contactInt b q 3 3
    q := endOffset
    if !offsetOk then rejection := rejection ||| Reject.socketOffset
    if offsetOk && (port > 65535 || offset > 65535 - port) then rejection := rejection ||| Reject.portOverflow
    if idx >= ips.size then rejection := rejection ||| Reject.missingAddress
    if offsetOk then port := port + offset
    let word := (key / 64).toNat
    if h : word < usedKeys.size then
      let bit := (1 : UInt64) <<< (key % 64)
      if usedKeys[word] &&& bit != 0 then rejection := rejection ||| Reject.duplicateKey
      usedKeys := usedKeys.set word (usedKeys[word] ||| bit)
    if h : idx < usedAddresses.size then usedAddresses := usedAddresses.set idx true
    if h : idx < ips.size then
      let addr := (ips[idx] <<< 16) ||| port
      if key == 0 && ok q then
        gossipIp := ips[idx].toUInt32
        gossipPort := port.toUInt16
      -- socket 4 serves repair requests, socket 10 receives shreds (both UDP)
      if key == 4 && ok q then
        repair := addr
      if key == 10 && ok q then
        tvu := addr
      -- socket 2 is the RPC port (TCP)
      if key == 2 && ok q then
        rpc := addr
      -- socket 13 is where votes are exchanged (QUIC)
      if key == 13 && ok q then
        votes := addr
  for used in usedAddresses do
    if !used then rejection := rejection ||| Reject.unusedAddress
  -- extensions: (type, length, bytes)
  let (extensions, extensionsStart) := contactLength b q 2
  q := extensionsStart
  for _ in [0:extensions.toNat] do
    let (length, valueStart) := contactLength b (adv b q 1) 1
    q := adv b valueStart length.toNat
  return ⟨q, wallclock, shred, major, packedMinor &&& 0x3fff, patch, client, gossipIp, gossipPort, repair, tvu, rpc, votes, rejection⟩

/-- Offset one past the record of the given kind whose body starts at `p`. -/
def stopOf (b : ByteArray) (kind p : Nat) : Nat := Id.run do
  if kind == 0 then
    -- LegacyContactInfo: key, ten socket addresses, wallclock, shred version
    let mut o := adv b p 32
    for _ in [0:10] do
      o := skipSockAddr b o
    return adv b o 10
  if kind == 1 then
    -- Vote: index, from, transaction, wallclock
    return adv b (skipTransaction b (adv b p 33)) 8
  if kind == 2 then
    -- LowestSlot: index, from, root, lowest, slots, stash, wallclock
    let o := skipVec b (adv b p 49) 8
    let n := u64 b o
    let mut q := adv b o 8
    if n > 16 then
      return bad
    for _ in [0:n.toNat] do
      q := skipVec b (adv b q 12) 1
    return adv b q 8
  if kind == 3 || kind == 4 then
    -- (Legacy)SnapshotHashes / AccountsHashes: from, [(slot, hash)], wallclock
    return adv b (skipVec b (adv b p 32) 40) 8
  if kind == 5 then
    -- EpochSlots: index, from, [compressed slots], wallclock
    let o := adv b p 33
    let n := u64 b o
    let mut q := adv b o 8
    if n > 64 then
      return bad
    for _ in [0:n.toNat] do
      let tag := u32 b q
      q := adv b q 20
      if tag == 0 then
        q := skipVec b q 1
      else if tag == 1 then
        q := skipBitVec b q
      else
        return bad
    return adv b q 8
  if kind == 6 || kind == 7 then
    -- (Legacy)Version: from, wallclock, 3 x u16, Option<u32> commit [, feature set]
    let o := adv b p 46
    let o := if u8 b o == 1 then adv b o 5 else adv b o 1
    return (if kind == 7 then adv b o 4 else o)
  if kind == 8 then
    -- NodeInstance: from, wallclock, timestamp, token
    return adv b p 56
  if kind == 9 then
    -- DuplicateShred: index, from, wallclock, slot, 4 + 3 bytes of header, chunk
    return skipVec b (adv b p 57) 1
  if kind == 10 then
    -- SnapshotHashes: from, full (slot, hash), [incremental (slot, hash)], wallclock
    return adv b (skipVec b (adv b p 72) 40) 8
  if kind == 11 then
    return (parseContact b p).stop
  if kind == 12 then
    -- RestartLastVotedForkSlots: from, wallclock, offsets, last slot, hash, shred version
    let o := adv b p 40
    let tag := u32 b o
    let o := adv b o 4
    if tag == 1 then
      return adv b (skipBitVec b o) 42
    if tag != 0 then
      return bad
    let n := u64 b o
    let mut q := adv b o 8
    if n > 65536 then
      return bad
    for _ in [0:n.toNat] do
      q := skipVarint b q
    return adv b q 42
  if kind == 13 then
    -- RestartHeaviestFork: from, wallclock, slot, hash, stake, shred version
    return adv b p 90
  return bad

/-- Where a record is and who owns it. -/
structure Info where
  kind : Nat
  origin : Nat
  body : Nat
  stop : Nat
  rejection : UInt64

/-- Locates the record whose `CrdsData` starts at `o` (just after its signature).
`origin` is the offset of the 32-byte key that must have signed `[o, stop)`. -/
def scan (b : ByteArray) (o : Nat) : Info :=
  let kind := (u32 b o).toNat
  let p := adv b o 4
  if p > b.size || kind >= kindCount then ⟨kind, 0, 0, bad, 0⟩
  else if kind == kindContactInfo then
    let contact := parseContact b p
    ⟨kind, p, p, contact.stop, contact.rejection⟩
  else
    let stop := stopOf b kind p
    -- Vote, LowestSlot and EpochSlots put a one-byte index before the key,
    -- DuplicateShred a two-byte one
    let origin := if kind == 1 || kind == 2 || kind == 5 then p + 1 else if kind == 9 then p + 2 else p
    ⟨kind, origin, p, stop, Reject.retired kind⟩

/-- The newest slot a `SnapshotHashes` record (body at `p`) vouches for. -/
def snapshotSlot (b : ByteArray) (p : Nat) : UInt64 := Id.run do
  if p >= b.size then
    return 0
  let mut best := u64 b (p + 32)
  let n := u64 b (p + 72)
  if n > 64 then
    return best
  for i in [0:n.toNat] do
    let s := u64 b (p + 80 + 40 * i)
    if s > best then
      best := s
  return best

/-- The full snapshot a `SnapshotHashes` record (body at `p`) announces: its slot. Its hash is the 32 bytes at `p + 40`. -/
def fullSnapshotSlot (b : ByteArray) (p : Nat) : UInt64 :=
  if p < b.size && p + 72 <= b.size then u64 b (p + 32) else 0

/-- The newest incremental snapshot a `SnapshotHashes` record (body at `p`) announces, built on its full
snapshot: its slot, and where its 32-byte hash is; slot 0 if it announces none. (Agave announces at most
one: the newest it made on the full snapshot it announces, `SnapshotGossipManager`.) -/
def incrementalSnapshot (b : ByteArray) (p : Nat) : UInt64 × Nat := Id.run do
  if p >= b.size || p + 80 > b.size then
    return (0, 0)
  let full := u64 b (p + 32)
  let n := u64 b (p + 72)
  if n > 64 || p + 80 + 40 * n.toNat > b.size then
    return (0, 0)
  let mut best : UInt64 := 0
  let mut at_ := 0
  for i in [0:n.toNat] do
    let s := u64 b (p + 80 + 40 * i)
    if s > full && s > best then
      best := s
      at_ := p + 88 + 40 * i
  return (best, at_)

/-- Human-readable name for the client id in a node's version. -/
def clientName (id : UInt64) : String :=
  if id == 0 then "SolanaLabs"
  else if id == 1 then "Jito"
  else if id == 2 then "Frankendancer"
  else if id == 3 then "Agave"
  else if id == 4 then "AgavePaladin"
  else if id == 5 then "Firedancer"
  else if id == 6 then "AgaveBam"
  else if id == 7 then "Sig"
  else if id == 8 then "Rakurai"
  else if id == 9 then "HarmonicFiredancer"
  else if id == 10 then "HarmonicAgave"
  else if id == 11 then "HarmonicFrankendancer"
  else if id == 12 then "FireBAM"
  else if id == 13 then "Raiku"
  else "other"

end Crds
