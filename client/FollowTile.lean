import Solana.LeaderSchedule
import Layout
import Directory
import Solana.Block
import RunBlock
import Solana.Turbine
import Solana.Spool
import Solana.Tip

/-!
# Following the chain

With a shred port open, shreds arrive on their own (see `TurbineTile`). This
is what turns them into verified blocks:

* each shred must be on a Merkle path to a root signed by the slot's leader;
* shreds are filed by slot and by set of 32;
* when a set is missing data shreds but 32 of its 64 shreds are here, the
  missing ones are rebuilt from the coding shreds;
* when every data shred of a slot is here, the block is checked
  (`Solana.Block`) against its parent, if the parent was seen too.
-/

namespace Follow

/-- One set of 32 data and 32 coding shreds. -/
structure Group where
  /-- the verified Merkle root and leader signature of this set -/
  signedRoot : ByteArray
  code : Vector ByteArray 32
  codeCount : UInt64
  rebuilt : Bool
  deriving Inhabited

structure Slot where
  slot : UInt64
  leader : ByteArray
  data : Array ByteArray
  count : UInt64
  /-- index of the last data shred, or `Shred.maxData` (which is none) while unknown -/
  last : Nat
  groups : Array Group
  done : Bool
  /-- no known key signed this slot's shreds: do not search again for each of them -/
  unknown : Bool
  /-- repair is done with it: it is whole, or was asked for until it was no longer recent -/
  asked : Bool
  /-- some of its shreds came by repair and have not been checked one by one yet -/
  unchecked : Bool
  /-- the leader is the one the schedule names for the slot, not whoever turned out to have signed it -/
  scheduled : Bool
  /-- when its first shred arrived (ms) -/
  began : UInt64
  /-- the bytes of shreds it holds (none once it is done) -/
  bytes : UInt64
  /-- its entries checked so far, as its shreds came (`Block.entriesFrom`): at the last shred only the rest is -/
  pre : Block.Progress
  /-- the shreds from `pre.shreds` up to this one are here and complete no batch (`Block.readyFrom`) -/
  scan : Nat
  /-- the time spent checking its entries as its shreds came (µs), for the time its check is reported to take -/
  checkUs : UInt64
  deriving Inhabited

-- The shared table of verified blocks: 256 entries of 256 bytes, indexed by slot.
--   +0 slot (written last)   +8 generation + link result (0 pending, 1 holds, 2 differs)   +16 parent slot   +24 hash count of the first entry
--   +32 blockhash   +64 last Merkle root   +96 root named by the first set   +128 first entry's hash
--   +160 what the first entry's transactions mix in   +192 whether they mix anything in (1), and whether the
--   block has an `UpdateParent` marker (2: its first set ties it to no parent, `Block.followsUpdated`)

/-- The row index already identifies the low eight slot bits. Keep the others in the
same atomic word as the link result so a check can claim only its own slot. -/
def linkGeneration (slot : UInt64) : UInt64 := slot - slot % 256

/-- Records a verified block: what its child needs to link to it, and what it needs to link to its parent. -/
def remember (base : UInt64) (r : Block.Report) (lastRoot : ByteArray) : IO Unit := do
  let at_ := base + (r.slot % 256) * 256
  let mixin := if r.firstMixin.size == 32 then r.firstMixin else r.blockhash
  let body := r.blockhash ++ lastRoot ++ r.firstChained ++ r.firstHash ++ mixin
  Mem.store64 at_ 0
  Mem.store64 (at_ + 8) (linkGeneration r.slot)
  Mem.store64 (at_ + 16) r.parentSlot
  Mem.store64 (at_ + 24) r.firstCount
  Mem.copy (at_ + 32) (Unsafe.addr body + 24) 160
  Mem.store64 (at_ + 192) ((if r.firstMixin.size == 32 then 1 else 0) ||| (if r.update != 0 then 2 else 0))
  Mem.store64 at_ r.slot

/-- If the block of `slot` and its parent are both in the table and the link
between them has not been checked yet, checks it. Returns 1 if it holds, 2
if the block does not follow that parent, 0 if there was nothing to do.
Safe to call from several tiles at once: only one of them counts the link. -/
def link (base slot : UInt64) : IO UInt64 := do
  let at_ := base + (slot % 256) * 256
  let pending := linkGeneration slot
  if slot == 0 || (← Mem.load64 at_) != slot || (← Mem.load64 (at_ + 8)) != pending then
    return 0
  let parent ← Mem.load64 (at_ + 16)
  let from_ := base + (parent % 256) * 256
  if (← Mem.load64 from_) != parent then
    return 0
  let buf := Sys.scratch 320
  Mem.copy (Unsafe.addr buf + 24) (at_ + 32) 160
  Mem.copy (Unsafe.addr buf + 184) (from_ + 32) 64
  let both ← Sys.setSize buf 224
  let count ← Mem.load64 (at_ + 24)
  let mixes ← Mem.load64 (at_ + 192)
  -- (either entry may have been replaced while it was being read)
  if (← Mem.load64 at_) != slot || (← Mem.load64 from_) != parent then
    return 0
  let mixin := if mixes &&& 1 == 1 then both.extract 128 160 else ByteArray.empty
  let ok := if mixes &&& 2 == 2 then Block.followsUpdated (both.extract 160 192) count mixin (both.extract 96 128)
    else Block.follows (both.extract 160 192) (both.extract 192 224) (both.extract 64 96) count mixin (both.extract 96 128)
  let outcome : UInt64 := if ok then 1 else 2
  if (← Mem.cas64 (at_ + 8) pending (pending + outcome)) != pending then
    return 0
  return outcome

/-- Whether the shred filed at `k` is here. -/
def arrived (shreds : Array ByteArray) (k : Nat) : Bool := if h : k < shreds.size then shreds[k].size != 0 else false

def emptyGroup : Group := ⟨ByteArray.empty, Vector.replicate 32 ByteArray.empty, 0, false⟩

/-- The most a follow tile holds of slots not yet whole: its memory is fixed (`Tile.arena`), so what
arrives must fit, however much of it a leader sends. -/
def shredBudget : UInt64 := 160 * 1048576

/-- Room for `need` more bytes within `shredBudget`, the slot at `keep` (which holds `own`) aside: the
oldest slots not yet whole are given up first. The slots, how many were given up, and whether it fits. -/
def makeRoom (slots : Array Slot) (keep : Nat) (own need : UInt64) : Array Slot × UInt64 × Bool := Id.run do
  let mut out := slots
  let mut total := own
  for h : i in [0:out.size] do
    if i != keep then
      total := total + (out[i]'h.upper).bytes
  let mut dropped : UInt64 := 0
  while total + need > shredBudget do
    let mut oldest := out.size
    for h : i in [0:out.size] do
      let x := out[i]'h.upper
      if i != keep && !x.done && x.bytes != 0 && (if ho : oldest < out.size then x.slot < (out[oldest]'ho).slot else true) then
        oldest := i
    if ho : oldest < out.size then
      let x := out[oldest]
      total := total - x.bytes
      out := out.set oldest { x with done := true, data := Array.emptyWithCapacity 0, groups := Array.emptyWithCapacity 0, bytes := 0 } ho
      dropped := dropped + 1
    else
      return (out, dropped, false)
  return (out, dropped, true)

/-- A slot with nothing received yet. If the schedule covers it, its leader is known before any shred arrives,
and only that key's signature will do. -/
def newSlot (schedule : ByteArray) (slot now : UInt64) : Slot :=
  let leader := LeaderSchedule.leaderAt schedule slot
  ⟨slot, leader, Array.replicate 1024 ByteArray.empty, 0, Shred.maxData, Array.emptyWithCapacity 32, false, false, false, false, leader.size == 32, now, 0, Block.Progress.none, 0, 0⟩

/-- The data shreds `[32 g, 32 g + 32)` of a slot. -/
def groupData (s : Slot) (g : Nat) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 32
  for i in [32 * g:32 * g + 32] do
    out := out.push (if h : i < s.data.size then s.data[i] else ByteArray.empty)
  return out

/-- Files a data shred. -/
def put (s : Slot) (index : Nat) (p : ByteArray) (flags : UInt64) : Slot := Id.run do
  if index >= Shred.maxData then
    return s
  let last := if flags &&& Shred.flagLastInSlot == Shred.flagLastInSlot then index else s.last
  if h : index < s.data.size then
    if s.data[index].size != 0 then
      return s
    return { s with data := s.data.set index p, count := s.count + 1, last := last }
  -- (past the shreds held so far: room is made)
  let mut data := s.data
  while data.size < index do
    data := data.push ByteArray.empty
  return { s with data := data.push p, count := s.count + 1, last := last }

/-- Checks the entries of the shreds that have come in order since those checked, up to the last of them
that completes a batch: signatures and proof of history as the block arrives, so that at its last shred
only what is left is. Only for shreds that each came checked against the leader's key (by turbine). Each
shred is looked at once for where the batches end (`scan`), not again with every shred that follows it. -/
def advance (s : Slot) : Slot := Id.run do
  if s.unchecked || s.done || s.pre.error != "" then
    return s
  let (scan, upTo) := Block.readyFrom s.data s.pre.shreds s.scan
  if upTo == s.pre.shreds then
    return { s with scan := scan }
  let first := if h : 0 < s.data.size then Shred.parse (s.data[0]'h) else Shred.parse ByteArray.empty
  return { s with scan := scan, pre := Block.entriesFrom s.data upTo s.pre first }

/-- Rebuilds, from coding shreds, whatever data shreds of group `g` are
missing, if enough of the set is here. Returns the slot and how many shreds
were rebuilt. -/
def rebuild (s : Slot) (g : Nat) : Slot × UInt64 := Id.run do
  if hg : g < s.groups.size then
    let group := s.groups[g]
    if group.rebuilt || group.codeCount == 0 then
      return (s, 0)
    let present := groupData s g
    let mut have_ : UInt64 := 0
    for d in present do
      if d.size != 0 then
        have_ := have_ + 1
    if have_ == 32 || have_ + group.codeCount < 32 then
      return (s, 0)
    let mut out := { s with groups := s.groups.set g { group with rebuilt := true } }
    let full := Shred.recoverSet present group.code.toArray
    let mut rebuilt : UInt64 := 0
    if h : full.size = 32 ∧ present.size = 32 then
      for h2 : i in [0:32] do
        have : i < 32 := h2.upper
        let p := full[i]'(by omega)
        if (present[i]'(by omega)).size == 0 then
          let h := Shred.parse p
          if h.ok && h.isData && h.slot == s.slot && h.index.toNat == 32 * g + i then
            out := put out (32 * g + i) p h.flags
            rebuilt := rebuilt + 1
    return (out, rebuilt)
  else
    return (s, 0)

/-- `rebuild` for every group of a slot. Returns the slot, the shreds rebuilt and the sets they were in. -/
def settle (s : Slot) : Slot × UInt64 × UInt64 := Id.run do
  let mut out := s
  let mut shreds : UInt64 := 0
  let mut sets : UInt64 := 0
  for g in [0:s.groups.size] do
    let (next, n) := rebuild out g
    out := next
    if n != 0 then
      shreds := shreds + n
      sets := sets + 1
  return (out, shreds, sets)

/-- If every data shred of the slot is here, or its entries checked so far have failed, checks the block and
reports it. The block is checked on its own at once; its link to its parent is
checked through the shared table, now if the parent has been verified
already, or when the parent is (by whichever tile verifies it). -/
def finish (m : Ipc.Metrics) (seenBase : UInt64) (spool : String) (minFree : UInt64) (s : Slot) (candidates : ByteArray)
    (trace : Bool) : IO Slot := do
  if s.done then
    return s
  if !s.unchecked && s.pre.error != "" then
    -- its entries, checked as its shreds came (each against the leader's key), have failed already: what
    -- is still to come cannot mend it, so it is not kept, waited for or checked again
    m.add M.blocksBad 1
    IO.eprintln s!"leansol: slot {s.slot} failed verification: {s.pre.error}"
    return { s with done := true, data := Array.emptyWithCapacity 0, groups := Array.emptyWithCapacity 0, bytes := 0 }
  -- (the slot's last shred is here once its index is known)
  if s.last >= s.data.size || s.count != (s.last + 1).toUInt64 then
    return s
  let mut shreds : Array ByteArray := Array.emptyWithCapacity (s.last + 1)
  for h : i in [0:min (s.last + 1) s.data.size] do
    have : i < min (s.last + 1) s.data.size := h.upper
    shreds := shreds.push (s.data[i]'(by omega))
  let t0 ← Sys.nowUs
  -- shreds that arrived by turbine were checked one by one against the leader's key; a slot filled in
  -- by repair is checked whole, and its leader looked for if it was not known
  let r := if s.unchecked then Block.verifyWith shreds (if s.leader.size == 32 then s.leader else candidates) 0 ByteArray.empty ByteArray.empty false
    else Block.verifyFrom shreds s.leader 0 ByteArray.empty ByteArray.empty true s.pre
  let t1 ← Sys.nowUs
  -- its shreds are no longer needed
  let closed := { s with done := true, data := Array.emptyWithCapacity 0, groups := Array.emptyWithCapacity 0, bytes := 0 }
  if r.error != "" then
    -- A block whose signer is not among the nodes known so far (the first moments after starting,
    -- before gossip has named everyone) has not been shown to be wrong: it could not be checked.
    let reason := r.error.toUTF8
    let unknown := "any known node".toUTF8
    if s.leader.size != 32 && reason.size >= unknown.size && Wire.eqAt reason (reason.size - unknown.size) unknown 0 unknown.size then
      m.add M.blocksMissed 1
      IO.eprintln s!"leansol: slot {s.slot} could not be checked: its leader is not yet known from gossip"
    else
      m.add M.blocksBad 1
      IO.eprintln s!"leansol: slot {s.slot} failed verification: {r.error}"
    return closed
  remember seenBase r (Block.rootOf (if h : shreds.size ≠ 0 then shreds[shreds.size - 1] else ByteArray.empty))
  -- (saved for the process that executes blocks, unless the disk is nearly full: it fetches what it lacks,
  -- and the node says so once when saving stops and once when it starts again)
  if spool != "" then
    let free ← Sys.freeSpace spool
    let state ← m.get M.spoolFull
    let (save, change) := Spool.step state free minFree
    match change with
    | some now =>
      if (← m.cas M.spoolFull state now) == state then
        IO.eprintln (Spool.says spool (now == 0) free minFree)
    | none => pure ()
    if save then
      let unknown := Sbpf.zeros ByteArray.empty 32
      let path := s!"{spool}/{s.slot}.block"
      if !(← Sys.writeFileMode path (RunBlock.pack r unknown unknown shreds) 0x1a4) then
        -- (counted, and said at most once a minute: a spool that cannot be written fails every block)
        m.add M.spoolFailed 1
        let said ← m.get M.spoolFailedSaid
        let now ← Sys.monoMs
        if said == 0 || now - said >= 60000 then
          if (← m.cas M.spoolFailedSaid said now) == said then
            IO.eprintln s!"leansol: cannot write slot {s.slot}'s block to {path} (blocks the spool could not take so far: {← m.get M.spoolFailed}; said at most once a minute)"
      -- (with --trace-blocks: when its first shred came, when it was whole, verified and saved, in µs of
      -- `Sys.nowUs`, the clock the executor and the vote service say their times by)
      if trace then
        IO.eprintln s!"trace: slot {s.slot}: first shred {if s.began >= 0x100000000 then (s.began - 0x100000000) * 1000 else 0}, whole {t0}, verified {t1}, saved {← Sys.nowUs}, {s.last + 1} data shreds{if s.unchecked then ", some by repair" else ""}"
    else
      m.add M.spoolSkipped 1
  m.add M.blocksOk 1
  m.add M.blocksFollowed 1
  if s.scheduled then
    m.add M.blocksScheduled 1
  -- A resident child can be more than eight slots ahead if slots were skipped.
  for row in [0:256] do
    let at_ := seenBase + row.toUInt64 * 256
    let child ← Mem.load64 at_
    if child == s.slot || (child != 0 && (← Mem.load64 (at_ + 16)) == s.slot) then
      let outcome ← link seenBase child
      if outcome == 1 then
        m.add M.blocksLinked 1
      else if outcome == 2 then
        m.add M.blocksUnlinked 1
  if s.slot > (← m.get M.blockSlot) then
    m.set M.blockSlot s.slot
    m.set M.blockTxs r.transactions.toUInt64
    m.set M.blockShreds r.shreds.toUInt64
    -- (all the time its check took: as its shreds came, and at the end)
    m.set M.blockVerifyMs ((s.checkUs + (t1 - t0)) / 1000)
    for i in [0:4] do
      m.set (M.blockLeader + i) (Wire.u64 r.leader (8 * i))
      m.set (M.blockHash + i) (Wire.u64 r.blockhash (8 * i))
  m.add M.blockTxTotal r.transactions.toUInt64
  m.add M.blockSigTotal r.signatures.toUInt64
  m.add M.blockShredTotal r.shreds.toUInt64
  m.add M.blockEntryTotal r.entries.toUInt64
  return closed

/-- A repair-directory pass spreads its first picks while still visiting every row. -/
def repairStride (count : Nat) : UInt64 :=
  -- A directory cannot hold 61 × 67 × 71 rows, so one of these primes is coprime to its size.
  if count % 61 != 0 then 61 else if count % 67 != 0 then 67 else 71

end Follow

/-- The nodes without stake that take shreds, by identity, in the order of Agave's retransmit list: the
directory's with this shred version and an address for shreds, by key from the greatest, each address and
each machine (IP) once, the staked taking theirs first (Agave's `dedup_tvu_addrs`). -/
def unstakedPeers (snap : Directory.Snapshot) (nodes : Array Snapshot.Voter) (version : UInt64) : Array ByteArray := Id.run do
  let mut ips : Array UInt32 := Array.emptyWithCapacity 8192
  let mut staked : Vector Bool snap.count := Vector.replicate snap.count false
  -- the staked first, in their order: their addresses are taken whatever follows
  for v in nodes do
    for hr : row in [0:snap.count] do
      if snap.keys.extract (32 * row) (32 * row + 32) == v.vote then
        staked := staked.set row true hr.upper
        let tvu := snap.field row Nodes.fTvu
        if tvu != 0 then
          ips := ips.push (addrIp tvu)
  -- the rest, by key from the greatest (all weigh nothing: the order of the stake order's ties)
  let mut rest : Array Snapshot.Voter := Array.emptyWithCapacity snap.count
  for hr : row in [0:snap.count] do
    let tvu := snap.field row Nodes.fTvu
    if !staked[row]'hr.upper && snap.field row Nodes.fShred == version && tvu != 0 then
      rest := rest.push ⟨snap.keys.extract (32 * row) (32 * row + 32), Wire.putU64 ByteArray.empty tvu, 0,
        ByteArray.empty, ByteArray.empty, 0⟩
  let mut out : Array ByteArray := Array.emptyWithCapacity rest.size
  for v in LeaderSchedule.sorted rest do
    let ip := addrIp (Wire.u64 v.node 0)
    let mut seen := false
    for x in ips do
      seen := seen || x == ip
    if !seen then
      ips := ips.push ip
      out := out.push v.vote
  return out

/-- Where the directory says a node takes shreds (packed address), or 0. -/
def tvuOf (snap : Directory.Snapshot) (key : ByteArray) : UInt64 := Id.run do
  for row in [0:snap.count] do
    if snap.keys.extract (32 * row) (32 * row + 32) == key then
      return snap.field row Nodes.fTvu
  return 0

open Follow in
/-- Receives shreds from the turbine tile and turns them into verified blocks. -/
def followTile (sh : Shared) (cfg : Config) (ring : Ipc.Ring) (which : Nat) : IO Unit := do
  Sys.dieWithParent
  -- (the shreds it holds, up to `shredBudget`, and the work of checking and rebuilding them)
  Tile.arena "follow" 256
  let m := sh.metrics
  let mut slots : Array Slot := Array.emptyWithCapacity 64
  let mut checkedWaiting : UInt64 := 0
  -- a socket of its own, to ask validators for the shreds turbine did not bring
  let sock ← Sys.udpSocket
  let _ ← Sys.bind sock 0 0
  Sys.setRecvBuffer sock 4194304
  let port ← Udp.over sock 20 64 Xdp.Port.off sh.ring
  Tile.lock "follow"
  let mut snap ← Directory.read sh.directory
  let mut turn := which.toUInt64
  -- keys that led recently, newest first, then every key known from gossip
  let mut leaders := ByteArray.emptyWithCapacity (32 * 256)
  let mut known := snap.keys
  let mut refreshed : UInt64 := 0
  -- the newest slot to go by, for dropping late shreds: the second leader's newest (`Tip.Leaders`)
  let mut seenLeaders := Tip.Leaders.none
  let mut newest : UInt64 := 0
  -- the schedule, extended as the executor works out the stakes of each epoch to come
  let mut schedule := cfg.schedule
  let mut covered := (LeaderSchedule.covers schedule).2
  let mut extended : UInt64 := 0
  -- (what last stopped the schedule from being extended, as reported: said once, not every ten seconds)
  let mut extendWrong := ""
  -- whom repair asks first: those that answered it last time
  let mut repairPeers : Array RunBlock.Peer := Array.emptyWithCapacity 16
  -- when the signer of a slot's shreds was last looked for among every key known (no schedule)
  let mut searched : UInt64 := 0
  -- for passing shreds on (`Turbine.children`): the epoch's staked nodes in turbine order, and this node's place
  let mut treeEpoch : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut treeNodes : Array Snapshot.Voter := Array.emptyWithCapacity 0
  let mut mine := 0
  -- Epochs reported missing and the time of their last failed read.
  let mut treeUnknown : Array (UInt64 × UInt64) := Array.emptyWithCapacity 4
  repeat
    let now ← Sys.monoMs
    if now - refreshed > 3000 then
      refreshed := now
      snap ← Directory.refresh sh.directory snap
      known := snap.keys
    if now - checkedWaiting >= 30 then
      -- blocks that are complete and waiting for their parent to be verified
      checkedWaiting := now
      -- A slot still not whole half a second after its first shred (its shreds take about that long to come):
      -- turbine brings this node roughly two thirds of each set, now and then too few of one to rebuild it,
      -- so what is missing is asked for.
      let mut late := slots.size
      for h : i in [0:slots.size] do
        have hi : i < slots.size := h.upper
        if !slots[i].done && !slots[i].asked && now - slots[i].began >= 500 then
          late := i
      -- (right after starting, gossip has named nobody to ask yet: the slot waits)
      if h : late < slots.size ∧ snap.count ≠ 0 then
        let s := slots[late]'h.left
        -- those that answered last time are asked first, then others from the directory
        let mut peers := repairPeers
        let mut at_ := turn * 257
        turn := turn + 1
        let stride := repairStride snap.count
        for _ in [0:snap.count] do
          at_ := (at_ + stride) % snap.count.toUInt64
          let row := at_.toNat
          let repair := snap.field row Nodes.fRepair
          if peers.size < 16 && repair != 0 && snap.field row Nodes.fShred == cfg.shredVersion then
            peers := peers.push ⟨snap.keys.extract (32 * row) (32 * row + 32), addrIp repair, addrPort repair, 0⟩
        let (got, asked) ← RunBlock.fetchFrom port cfg.seed cfg.pubkey peers s.slot 0 800 s.data s.last s.leader
        m.add M.blockRequests got.requests
        -- kept for next time: those that answered, unless some of what they were asked for never came
        let mut answered : Array RunBlock.Peer := Array.emptyWithCapacity 16
        for hk : k in [0:asked.size] do
          let q := asked[k]'hk.upper
          if q.state == 1 && (got.complete || k >= repairPeers.size) then
            answered := answered.push q
        repairPeers := answered
        -- what came is filed with the rest (checked whole when the block is), and the sets rebuilt; a slot
        -- still short is asked again while it is recent
        let mut next := { s with asked := now - s.began >= 3000 }
        let mut need : UInt64 := 0
        for hi : i in [0:got.shreds.size] do
          let p := got.shreds[i]'hi.upper
          if p.size != 0 && !(arrived next.data i) then
            need := need + p.size.toUInt64
        -- (within the budget like anything else; a slot it cannot fit waits to be fetched by the executor)
        let (made, given, fits) := makeRoom slots late next.bytes need
        let mut came := 0
        if fits then
          slots := made
          m.add M.slotsIncomplete given
          for hi : i in [0:got.shreds.size] do
            let p := got.shreds[i]'hi.upper
            if p.size != 0 && !(arrived next.data i) then
              next := put next i p (Shred.parse p).flags
              came := came + 1
        if came != 0 then
          next := { next with unchecked := true, unknown := false, bytes := next.bytes + need }
          let (settled0, shreds, sets) := settle next
          let settled := { settled0 with bytes := settled0.bytes + shreds * Shred.dataPayload.toUInt64 }
          m.add M.shredsRecovered shreds
          m.add M.setsRecovered sets
          next ← finish m sh.seenBase cfg.spool cfg.spoolMinFree settled (leaders ++ known) cfg.traceBlocks
          if next.done then
            m.add M.slotsRepaired 1
            next := { next with asked := true }
        slots := if hl : late < slots.size then slots.set late next hl else slots
    match ← ring.recv 50 with
    | none => pure ()
    | some msg =>
      -- a shred, then the Merkle root it leads to, as computed by the tile that received it
      let p := msg.data.extract 0 (msg.data.size - 32)
      let root := msg.data.extract (msg.data.size - 32) msg.data.size
      let h := Shred.parse p
      -- far behind what has already been seen: a late or replayed shred
      -- Nothing is kept for a shred, and the newest slot does not move, until it is shown to be the leader's:
      -- a forged one costs one signature check and leaves no trace.
      if h.ok && h.version == cfg.shredVersion && h.fecSet % 32 == 0 && h.slot + 48 > newest then
        -- the slot's record: the one it has, or a new one
        let mut at_ := slots.size
        for hr : i in [0:slots.size] do
          if (slots[i]'hr.upper).slot == h.slot then
            at_ := i
        let fresh := at_ >= slots.size
        if fresh && h.slot >= covered && cfg.stateDir != "" && now - extended >= 10000 then
          extended := now
          let (more, wrong) ← LeaderSchedule.extend cfg.epochSchedule schedule s!"{cfg.stateDir}/live" 0
          schedule := more
          if wrong != "" && wrong != extendWrong then
            IO.eprintln s!"leansol: {cfg.stateDir}/live {wrong}: the leader schedule is not known past the epoch before it"
          extendWrong := wrong
          covered := (LeaderSchedule.covers schedule).2
        let mut s := if hi : at_ < slots.size then slots[at_] else newSlot schedule h.slot now
        let g := (h.fecSet / 32).toNat
        -- Repair can file data before any Turbine shred has created the group.
        let repeated := if h.isData then arrived s.data h.index.toNat
          else if hg : g < s.groups.size then arrived s.groups[g].code.toArray h.size.toNat else false
        if repeated then
          -- relayed to us by more than one node
          m.add M.shredsDuplicate 1
        else if !s.done && !s.unknown && g < 1024 then
          let mut groups := s.groups
          let mut group := emptyGroup
          if hg : g < groups.size then
            group := groups[g]
          else
            while g >= groups.size do
              groups := groups.push emptyGroup
          let mut accept := root.size == 32
          if accept && group.signedRoot.size == 0 then
            -- the first shred of this set: its root must be signed by the slot's leader
            let signature := p.extract 0 64
            if s.leader.size == 32 then
              accept := Ed25519.verify s.leader signature root
            else if schedule.size == 0 && now - searched >= 250 then
              -- with no schedule at all, the signer is looked for among the keys known, four times a second at most
              searched := now
              let candidates := leaders ++ known
              let who := Block.signer candidates 0 signature root
              accept := who < candidates.size
              if accept then
                let leader := candidates.extract who (who + 32)
                s := { s with leader := leader }
                let mut next := leader
                for i in [0:leaders.size / 32] do
                  if i < 255 && leaders.extract (32 * i) (32 * i + 32) != leader then
                    next := next ++ leaders.extract (32 * i) (32 * i + 32)
                leaders := next
            else
              -- the schedule names no leader for this slot (or the search's turn has not come): not ours to take
              accept := false
            if accept then
              group := { group with signedRoot := root ++ signature }
          else if accept then
            accept := Block.matchesSetRoot group.signedRoot root && Block.matchesSetSignature group.signedRoot p
          -- and room for it, within the tile's budget
          let (made, given, fits) := makeRoom slots at_ s.bytes p.size.toUInt64
          if accept && fits then
            slots := made
            m.add M.slotsIncomplete given
          if !accept || !fits then
            m.add M.shredsRejected 1
          else
            -- passed on down its tree, when this node's place in it gives it nodes to send to (shreds that came
            -- by repair never are: they do not come this way)
            -- (the slot's epoch, as the schedule lays epochs out: the bank's, not 432,000 slots each)
            let epoch := LeaderSchedule.epochAt schedule h.slot
            let slotEpoch := match epoch with
              | some e => e
              | none => treeEpoch
            if cfg.stateDir != "" && slotEpoch != treeEpoch then
              -- A file may appear after the schedule is known. Retry at most once a second per
              -- missing epoch, including when shreds of two epochs arrive interleaved.
              let mut tried := treeUnknown.size
              let mut due := true
              for hk : k in [0:treeUnknown.size] do
                let e := treeUnknown[k]'hk.upper
                if e.1 == slotEpoch then
                  tried := k
                  due := now - e.2 >= 1000
                  break
              if due then
                let (wrong, got) ← LeaderSchedule.readTreeStakes cfg.epochStakes s!"{cfg.stateDir}/live" slotEpoch
                match got with
                | some stakes =>
                  treeEpoch := slotEpoch
                  treeNodes := Turbine.nodes stakes.voters
                  mine := treeNodes.size
                  for hk : k in [0:treeNodes.size] do
                    if treeNodes[k].vote == cfg.pubkey then
                      mine := k
                | none =>
                  if ht : tried < treeUnknown.size then
                    treeUnknown := treeUnknown.set tried (slotEpoch, now) ht
                  else
                    treeUnknown := treeUnknown.push (slotEpoch, now)
                    if wrong != "" then
                      IO.eprintln s!"leansol: {cfg.stateDir}/live {wrong}: not passing shreds on in epoch {slotEpoch}"
                    else
                      IO.eprintln s!"leansol: no stakes of epoch {slotEpoch} in the snapshot or in {cfg.stateDir}/live (stakes-{slotEpoch}.bin): not passing shreds on in it"
            if mine < treeNodes.size && epoch.isSome && slotEpoch == treeEpoch then
              let mut leaderAt := treeNodes.size
              for hk : k in [0:treeNodes.size] do
                if treeNodes[k].vote == s.leader then
                  leaderAt := k
              let r0 := Turbine.rng s.leader h.slot h.isData h.index true
              let (first, _) := Turbine.weighted treeNodes leaderAt r0 201
              let mut placed := false
              for k in first do
                placed := placed || k == mine
              if placed then
                let kids := Turbine.children treeNodes leaderAt mine r0 (unstakedPeers snap treeNodes cfg.shredVersion)
                -- (the last sets carry the signature of whoever passed them on, over the same root)
                let copy := if h.resigned then p.extract 0 (p.size - 64) ++ Ed25519.sign cfg.seed cfg.pubkey root else p
                for kid in kids do
                  let addr := tvuOf snap kid
                  if addr != 0 then
                    port.send (addrIp addr) (addrPort addr) copy
                    m.add M.shredsRetransmitted 1
                port.flush
            -- the chain is at least here, if the slot's scheduled leader signed this shred's root (`Tip`)
            if s.scheduled then
              m.raise M.shredTip h.slot
            if h.isData then
              s := put s h.index.toNat p h.flags
            else if hc : (h.parentOffset == 32 && h.flags == 32) ∧ h.size.toNat < 32 then
              -- a coding shred of a 32 + 32 set, filed by its position
              group := { group with code := group.code.set h.size.toNat p hc.2, codeCount := group.codeCount + 1 }
            s := { s with groups := if hg : g < groups.size then groups.set g group else groups, bytes := s.bytes + p.size.toUInt64 }
            -- the set is rebuilt as soon as 32 of its 64 are here: with a third of each set not coming
            -- by turbine, waiting for the rest would wait for what never comes
            let (next, n) := rebuild s g
            s := { next with bytes := next.bytes + n * Shred.dataPayload.toUInt64 }
            if n != 0 then
              m.add M.shredsRecovered n
              m.add M.setsRecovered 1
            let t0 ← Sys.nowUs
            let ahead := advance s
            if ahead.pre.shreds != s.pre.shreds || ahead.pre.error != s.pre.error then
              let t1 ← Sys.nowUs
              s := { ahead with checkUs := ahead.checkUs + (t1 - t0) }
            else
              s := ahead
            s ← finish m sh.seenBase cfg.spool cfg.spoolMinFree s (leaders ++ known) cfg.traceBlocks
            -- (counted only if the schedule names its signer, when there is a schedule: `Tip.Leaders.take`)
            seenLeaders := seenLeaders.take s.leader h.slot s.scheduled (schedule.size != 0)
            newest := seenLeaders.newest
            -- kept: a new record takes the place of the oldest when there are 48
            if fresh && slots.size >= 48 then
              let mut oldest := 0
              for hr : i in [0:slots.size] do
                have hk : i < slots.size := hr.upper
                if hz : oldest < slots.size then
                  if slots[i].slot < slots[oldest].slot then
                    oldest := i
              if hk : oldest < slots.size then
                if !slots[oldest].done then
                  m.add M.slotsIncomplete 1
                slots := slots.set oldest s hk
            else
              slots := if hi : at_ < slots.size then slots.set at_ s else slots.push s
