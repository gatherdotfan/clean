import RunReplay

/-! What a validator admitted to an epoch pays (`Epoch.admissionFee`, Agave's `vat_to_burn_per_epoch`,
`runtime/src/slot_params.rs`, v4.4.2): by the slot params in force at the epoch's first block. 1.6 SOL in the
regime a run starts in, whatever the genesis's slot length; then 1.4, 1.2, 1.0 and 0.8 SOL at 350, 300, 250 and
200 ms. Then mainnet's table at the first slot of each regime and a slot before it, and the amount the turn of
an epoch past them all charges.

A vote account must hold the amount beside its rent-exempt minimum to be admitted (`RunReplay.admission`): one
holding 0.9 SOL more is admitted at 200 ms and not at 250 ms; one holding 1.0 SOL more is admitted at both. -/

open RunReplay

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A vote account's data (3,762 bytes, today's layout, with a BLS key). -/
def voteData (vote node : ByteArray) : ByteArray := Id.run do
  let mut b := Wire.putU32 (ByteArray.emptyWithCapacity 3762) 3
  b := ((b ++ node) ++ node) ++ vote ++ vote
  b := Wire.putU64 (Wire.putU16 (Wire.putU16 b 500) 10000) 0
  b := (b.push 1 ++ Sha256.hash vote) ++ (Sha256.hash node).extract 0 16
  while b.size < 3762 do
    b := b.push 0
  return b

def admittedWith (extra fee : UInt64) : Nat := Id.run do
  let machine := Sbpf.Machine.create ⟨0, 0, 2, 3, 0⟩ 200000
  let vote := key "vote"
  let vs : Array Sbpf.Account := #[⟨vote, Bank.voteProgram, machine.rentMinimum 3762 + extra, voteData vote (key "node"), false⟩]
  let after : Vector UInt64 vs.size := Vector.replicate vs.size 1000
  let (admitted, _, _) := admission machine (Snapshot.Manifest.failed "") 1 2 fee vs after
  return admitted.size

def main : IO Unit := do
  IO.println s!"baseline (from slot 0), 400 ms: {Epoch.admissionFee ⟨0, 400000000, 0⟩}"
  IO.println s!"baseline (from slot 0), 200 ms genesis: {Epoch.admissionFee ⟨0, 200000000, 0⟩}"
  IO.println s!"350 ms: {Epoch.admissionFee ⟨1000, 350000000, 0⟩}"
  IO.println s!"300 ms: {Epoch.admissionFee ⟨1000, 300000000, 0⟩}"
  IO.println s!"250 ms: {Epoch.admissionFee ⟨1000, 250000000, 0⟩}"
  IO.println s!"200 ms: {Epoch.admissionFee ⟨1000, 200000000, 0⟩}"
  for r in SlotTime.mainnet do
    if r.from_ != 0 then
      IO.println s!"mainnet slot {r.from_ - 1}: {Epoch.admissionFee (SlotTime.at_ SlotTime.mainnet (r.from_ - 1))}, slot {r.from_}: {Epoch.admissionFee (SlotTime.at_ SlotTime.mainnet r.from_)}"
  IO.println s!"mainnet, the turn at slot 479952000: {Epoch.admissionFee (SlotTime.at_ SlotTime.mainnet 479952000)}"
  IO.println s!"0.9 SOL beside rent: at 200 ms {admittedWith 900000000 (Epoch.admissionFee ⟨1000, 200000000, 0⟩)} admitted, at 250 ms {admittedWith 900000000 (Epoch.admissionFee ⟨1000, 250000000, 0⟩)}"
  IO.println s!"1.0 SOL beside rent: at 200 ms {admittedWith 1000000000 (Epoch.admissionFee ⟨1000, 200000000, 0⟩)} admitted, at 250 ms {admittedWith 1000000000 (Epoch.admissionFee ⟨1000, 250000000, 0⟩)}"
