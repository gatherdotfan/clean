import Solana.Bank

/-! `Bank.reserved` looks a key's head (its first eight bytes) up in one slot of `Bank.reservedTable`, and compares
in full (`Bank.reservedFully`) only a key whose head is found there. It can only answer differently from
`reservedFully` for a key `reservedFully` holds for, one of the reserved addresses: so every one of them is asked
(each must be found in its slot), which covers every key. Beside them, as the same answer must come for any key:
keys with a reserved address's head and another byte after it, keys one bit from a reserved address in its head,
and random keys; each also asked of `reserved` as it was (`reservedByHeads`). -/

open Bank

/-- The reserved addresses, as `Bank.reservedHeads` lists them. -/
def addresses : Array ByteArray :=
  #[Sbpf.systemProgram, Sbpf.computeBudgetProgram, Sbpf.nativeLoader, Sbpf.loaderId, Sbpf.sysvarOwner,
    Sbpf.clockSysvar, Sbpf.rentSysvar, Sbpf.epochScheduleSysvar, Sbpf.epochRewardsSysvar, Sbpf.slotHashesSysvar,
    Sbpf.stakeHistorySysvar, Sbpf.lastRestartSlotSysvar, instructionsSysvar, feesSysvar, recentBlockhashesSysvar,
    slotHistorySysvar, ed25519Program, secp256k1Program, secp256r1Program, lookupTableProgram, voteProgram, stakeProgram,
    configProgram, loaderV2, loaderV1, loaderV4, Sbpf.zkProofProgram, zkTokenProgram, featureProgram, stakeConfig,
    rewardsSysvar]

def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-- `key` with byte `i` xored with `x`. -/
def flipAt (key : ByteArray) (i : Nat) (x : UInt8) : ByteArray := key.set! i (key[i]! ^^^ x)

/-- The three answers about `key`: (whether they agree, whether `reservedFully` holds). -/
def ask (key : ByteArray) : Bool × Bool :=
  let full := reservedFully key
  (reserved key == full && reservedByHeads key == full, full)

def main : IO Unit := do
  let (_, clash) := reservedTableOf reservedMultiplier
  IO.println s!"a multiplier found: {reservedMultiplier != 0}, heads in different slots: {!clash}; heads: {reservedHeads.size}, addresses: {addresses.size}"
  -- every reserved address: found in its slot, and reserved
  let mut found := 0
  for a in addresses do
    let k := (reservedSlot reservedMultiplier (Wire.u64 a 0)).toNat
    let inSlot := if h : k < reservedTable.size then reservedTable[k] == Wire.u64 a 0 else false
    if inSlot && reserved a && reservedFully a && reservedByHeads a then
      found := found + 1
  IO.println s!"reserved addresses found in their slots and reserved: {found} of {addresses.size}"
  -- a reserved head, another byte after it (each of the 24, two ways)
  let mut asked := 0
  let mut differ := 0
  let mut held := 0
  for a in addresses do
    for i in [8:32] do
      for x in #[(1 : UInt8), 0x80] do
        let (same, full) := ask (flipAt a i x)
        asked := asked + 1
        if !same then differ := differ + 1
        if full then held := held + 1
  IO.println s!"a reserved head, another tail: {asked} keys, {differ} answers that differ, {held} reserved"
  -- one bit from a reserved address, in its head
  asked := 0
  differ := 0
  held := 0
  for a in addresses do
    for i in [0:8] do
      for b in [0:8] do
        let (same, full) := ask (flipAt a i ((1 : UInt8) <<< b.toUInt8))
        asked := asked + 1
        if !same then differ := differ + 1
        if full then held := held + 1
  IO.println s!"one bit off in the head: {asked} keys, {differ} answers that differ, {held} reserved"
  -- random keys
  asked := 0
  differ := 0
  held := 0
  for n in [0:200000] do
    let s := n.toUInt64 * 4
    let key := Wire.putU64 (Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty (mix s)) (mix (s + 1))) (mix (s + 2)))
      (mix (s + 3))
    let (same, full) := ask key
    asked := asked + 1
    if !same then differ := differ + 1
    if full then held := held + 1
  IO.println s!"random keys: {asked}, {differ} answers that differ, {held} reserved"
  -- short keys (the head read past the end is as `Wire.u64` reads it)
  differ := 0
  for len in [0:33] do
    let (same, _) := ask (Fast.pushZeros ByteArray.empty len)
    if !same then differ := differ + 1
  IO.println s!"keys of 0 to 32 zero bytes: {differ} answers that differ"
