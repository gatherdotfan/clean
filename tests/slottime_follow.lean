import Solana.SlotTime
import Solana.Features
import Encoding.Hex

/-! A slot-time feature turned on after the snapshot: the first block of an epoch turns it on as Agave
turns on any feature it knows (its account rewritten to `01` and the slot), and slots shorten from the
first slot of the next epoch, the regimes worked out anew from the same baseline (`SlotTime.restored`,
Agave's `refresh_slot_params`).

Before, the client never rewrote the slot-time features' accounts (they are not among `Features.ids`,
which lists only what mainnet had not turned on), so the account, and so the bank hash, differed from
that block on; and it kept the regimes it started with, so slots stayed 400 ms long for it. A run
resumed past the change compared the regime at its own slot with the snapshot's manifest, and stopped. -/

def account (key owner : ByteArray) (lamports : UInt64) (data : ByteArray) : Sbpf.Account := ⟨key, owner, lamports, data, false⟩

def describe (rs : Array SlotTime.Regime) : String := Id.run do
  let mut out := ""
  for r in rs do
    out := out ++ s!"[from {r.from_}: {r.ns / 1000000} ms] "
  return out

def main : IO Unit := do
  let waiting := (ByteArray.empty.push 0) ++ Sbpf.zeros ByteArray.empty 8
  -- a cluster of 400 ms slots (the defaults), its snapshot at slot 2,000,000 (epoch 4); the 200 ms feature's
  -- account is created in epoch 4, waiting; the others do not exist
  let mut accounts : Array Sbpf.Account := Array.emptyWithCapacity 4
  for hi : i in [0:SlotTime.keys.size] do
    let key := SlotTime.keys[i]'hi.upper
    accounts := accounts.push (if i == 3 then account key Features.program 953520 waiting else account key Sbpf.systemProgram 0 ByteArray.empty)
  let mut on : Array (Option UInt64) := Array.emptyWithCapacity 4
  for a in accounts do
    on := on.push (Features.activatedAt a)
  let before := SlotTime.restored SlotTime.legacy 400000000 0x4192cf346bef9db2 2000000 on 432000 0 0
  IO.println s!"before epoch 5: {describe before}"
  -- the first block of epoch 5 turns it on
  let (_, writes) := Features.activate (Features.slots accounts 2160000) accounts 2160000
  let mut written := "none"
  for w in writes do
    written := Hex.encode w.data
  IO.println s!"the first block of epoch 5 rewrites {writes.size} account(s): {written}"
  let mut after : Array Sbpf.Account := Array.emptyWithCapacity 4
  for a in accounts do
    let mut x := a
    for w in writes do
      if w.key == a.key then
        x := w
    after := after.push x
  on := Array.emptyWithCapacity 4
  for a in after do
    on := on.push (Features.activatedAt a)
  let regimes := SlotTime.restored SlotTime.legacy 400000000 0x4192cf346bef9db2 2000000 on 432000 0 0
  IO.println s!"after: {describe regimes}"
  IO.println s!"the three slots from the end of epoch 5 take {SlotTime.span regimes 2591999 2592001 / 1000000} ms (400 + 200 + 200)"
  -- a second block of the epoch, or a later epoch's first, writes nothing more
  let (_, again) := Features.activate (Features.slots after 2592000) after 2592000
  IO.println s!"the first block of epoch 6 rewrites {again.size}"
  -- resumed later, with the same snapshot's manifest: the same regimes (asked at the snapshot's slot)
  IO.println s!"resumed at slot 3,000,000 from the same snapshot: {describe (SlotTime.restored SlotTime.legacy 400000000 0x4192cf346bef9db2 2000000 on 432000 0 0)}"
  -- from a snapshot taken after the change (its bank says 200 ms): what came before is genesis's, 400 ms
  IO.println s!"from a snapshot at slot 3,000,000: {describe (SlotTime.restored SlotTime.legacy 200000000 0x41a2cf346bef9db2 3000000 on 432000 0 0)}"
  -- a cluster already at 300 ms whose 350 ms feature is turned on: passed over, it would lengthen slots
  let mut on350 : Array (Option UInt64) := #[some 2160000, none, none, none]
  IO.println s!"300 ms genesis, the 350 ms feature on: {describe (SlotTime.restored (SlotTime.ofGenesis 64 4687500) 300000000 0x41991445e53f7cee 2000000 on350 432000 0 0)}"
  on350 := #[none, none, none, none]
  IO.println s!"  and with none on: {describe (SlotTime.restored (SlotTime.ofGenesis 64 4687500) 300000000 0x41991445e53f7cee 2000000 on350 432000 0 0)}"
