import RunReplay

/-! An epoch's turn (`RunReplay.turn`) on its own, timed, and what it works out written down, to compare builds.

    epoch_turn STATE OUT turn [BALLAST_MB [WORKERS]]
    epoch_turn STATE OUT cached [BALLAST_MB [WORKERS]]
    epoch_turn STATE OUT reads

STATE is a store `ledger stakes` made (deploy/ec2/bench/ledger.lean), only read; OUT a new directory. `turn` lists
the stake accounts as `RunReplay.step` does (`Epoch.distinct` of `World.allStakeKeys`) and works out the turn of
the epoch after the store's, as the first block of that epoch would; it prints how long each took, and writes
everything `turn` returns to OUT/turn.bin: the supply, the accounts written, the stake rewards grouped by block,
where each block's begin, and the stakes of the epoch after. Two builds that work it out alike write the same
file, byte for byte. With BALLAST_MB, the process first holds that much memory of its own, written to, as a node
that has run for a while does (mainnet's held 3.5 GB at epoch 1107): a fork copies its page tables, and its
pages written after a fork are copied once. With WORKERS, that many processes work the turn out
(`RunReplay.turnWith`, as `replay --reward-workers` does), which must write the same file. Either way it says where
the time went (the `timing:` line, as replay's).

`cached` makes a stakes cache first (`RunReplay.buildStakes`, as `replay --stakes-cache` does at its start: the
line it says, with how long it took), then works out the turn from it (`RunReplay.turnCached`), timed the same and
to the same turn.bin. Both say the process's memory as the turn began (VmRSS) and the most it held during it
(VmHWM, set back to VmRSS just before: /proc/self/clear_refs).

`reads` reads only what `turn` reads first, as main's `turn` does: every stake account in turn, and the validator
each is delegated to as it is first met; for where the time goes.

Compile it against a tree's build (`build/leanc -I rt -I lib -I client -o X PATH/epoch_turn.lean`, from that tree):
the same file for both builds compared (deploy/ec2/bench/epoch-reads.sh does). -/

open RunReplay

/-- A line of /proc/self/status (`VmRSS:`, `VmHWM:`), in MB: the number after it, in kB. -/
def statusMb (field : String) : IO UInt64 := do
  let b ← Sys.readFile "/proc/self/status" 65536
  let f := field.toUTF8
  let mut i := 0
  while i + f.size <= b.size do
    if Wire.eqAt b i f 0 f.size then
      let mut n : UInt64 := 0
      let mut j := i + f.size
      while j < b.size && (b.get! j == 32 || b.get! j == 9) do
        j := j + 1
      while j < b.size && b.get! j >= 48 && b.get! j <= 57 do
        n := 10 * n + (b.get! j - 48).toUInt64
        j := j + 1
      return n / 1024
    i := i + 1
  return 0

/-- Sets the most memory this process has held (VmHWM) back to what it holds now. -/
def clearPeak : IO Unit := do
  let fd ← Sys.openFile "/proc/self/clear_refs" 1
  if !Sys.isErr fd then
    let _ ← Sys.write fd "5".toUTF8
    Sys.close fd

def main : IO Unit := do
  let args ← RunProgram.args
  if args.size < 4 then
    IO.println "epoch_turn STATE OUT turn|cached [BALLAST_MB [WORKERS]]  or  epoch_turn STATE OUT reads"
    return
  let stateDir := RunProgram.part args 1
  let out := RunProgram.part args 2
  let mode := RunProgram.part args 3
  let ballastMb := if args.size > 4 then (RunBlock.number (RunProgram.part args 4)).toNat else 0
  let workers := if args.size > 5 then (RunBlock.number (RunProgram.part args 5)).toNat else 0
  Sys.mkdir out
  -- ---- the store, as `leansol replay` opens it from a snapshot (no saved state)
  let state ← Sys.readFile s!"{stateDir}/state.json" 65536
  let shardCount := (RunBlock.number (RunBlock.jsonField state "shards" 0)).toNat
  let seed := Wire.u64 (Hex.decode (RunBlock.jsonField state "seed" 0)) 0
  let mut shards : Array Accounts.Shard := Array.emptyWithCapacity shardCount
  for id in [0:shardCount] do
    shards := shards.push (← Accounts.Shard.openRead stateDir id seed)
  let mfd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
  let mut manifest := Snapshot.parse (← Sys.readAt mfd 0 (← Sys.fileSize mfd).toNat)
  Sys.close mfd
  if manifest.error != "" then
    IO.println s!"{stateDir}/manifest.bin: {manifest.error}"
    return
  Sys.mkdir s!"{out}/log"
  let log ← Accounts.Shard.create s!"{out}/log" 0 seed
  let world := World.over shards #[log] (Held.empty heldSlots)
  let featureSlots := Features.slots (← featureAccounts world) manifest.slot
  manifest := { manifest with regimes := ← slotRegimes SlotTime.legacy world manifest }
  manifest := { manifest with inflationFrom := ← inflationFromIn world manifest }
  manifest := { manifest with inflation := inflationAfter manifest featureSlots manifest.slot }
  let rent ← world.get Sbpf.rentSysvar
  let machine0 := { Sbpf.Machine.create ⟨0, 0, 0, 0, 0⟩ 200000 with features := Features.setOf featureSlots }
  let machine := { machine0 with sysvars := { machine0.sysvars with rent := rent.data } }
  -- (the first block of the epoch after the store's)
  let epoch := manifest.epoch + 1
  let slot := (scheduleOf manifest).firstSlot epoch
  let perBlock := Epoch.rewardsPerBlock (SlotTime.at_ manifest.regimes slot)
  let fee := Epoch.admissionFee (SlotTime.at_ manifest.regimes slot)
  -- (memory of its own, each page written)
  let mut ballast := Sbpf.zeros ByteArray.empty (ballastMb * 1048576)
  let mut p := 0
  while p < ballast.size do
    ballast := ballast.set! p 1
    p := p + 4096
  let start ← Sys.monoMs
  if mode == "reads" then
    let keys := Epoch.distinct (world.allStakeKeys manifest)
    let listed ← Sys.monoMs
    let mut validators : Array Sbpf.Account := Array.emptyWithCapacity 8192
    let mut validatorSlots : Array UInt64 := Array.replicate 262144 0
    let mut delegated := 0
    for k in [0:keys.size / 32] do
      let a ← world.get (keys.extract (32 * k) (32 * k + 32))
      if a.owner == Bank.stakeProgram && a.lamports != 0 && Epoch.delegated a.data then
        delegated := delegated + 1
        let d := Epoch.delegation a.data
        if Sbpf.accountAt validatorSlots validators d.voter == Sbpf.notFound then
          validatorSlots := Sbpf.accountLink validatorSlots validators d.voter validators.size
          validators := validators.push (← world.get d.voter)
    let done ← Sys.monoMs
    IO.println s!"reads: {keys.size / 32} stake accounts listed in {listed - start} ms; {delegated} delegated, to {validators.size} validators, read in {done - listed} ms"
    return
  let sc ← if mode == "cached" then
      (do
        let (h, line) ← buildStakes world manifest
        IO.println line
        pure h)
    else pure 0
  let begun ← Sys.monoMs
  let keys := Epoch.distinct (world.allStakeKeys manifest)
  let listed ← Sys.monoMs
  let rss ← statusMb "VmRSS:"
  clearPeak
  let (writes, supplyNow, rows, starts, nextStakes) ← turnCached sc workers true slot world machine manifest keys epoch manifest.capitalization manifest.blockHeight manifest.blockhash perBlock fee
  let done ← Sys.monoMs
  IO.println s!"turn: epoch {epoch}: {keys.size / 32} stake accounts listed in {listed - begun} ms, the turn worked out in {done - listed} ms: {rows.size / 56} rewards over {starts.size - 1} blocks, {writes.size} accounts written ({workers} processes; ballast {ballast.size / 1048576} MB, {if ballast.size == 0 then 0 else ballast.get! (ballast.size / 2)}){if sc != 0 then "; from the stakes cache" else ""}; memory {rss} MB as it began, {← statusMb "VmHWM:"} MB at most"
  let mut b := Wire.putU64 (ByteArray.emptyWithCapacity (rows.size + 65536)) supplyNow
  b := Wire.putU64 b writes.size.toUInt64
  for a in writes do
    b := Wire.putU64 (Wire.putU64 ((b ++ a.key) ++ a.owner) a.lamports) (if a.executable then 1 else 0)
    b := Wire.putU64 b a.data.size.toUInt64 ++ a.data
  b := Wire.putU64 b starts.size.toUInt64
  for s in starts do
    b := Wire.putU64 b s
  b := Wire.putU64 b rows.size.toUInt64 ++ rows
  b := b ++ Snapshot.EpochStakes.toBytes nextStakes
  if !(← Sys.writeFileMode s!"{out}/turn.bin" b 0x1a4) then
    IO.println s!"cannot write {out}/turn.bin"
