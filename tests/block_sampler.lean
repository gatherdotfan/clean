import BlockTile
import Solana.LeaderSchedule

/-! Observe the slot requests of a real block sampler. All directory rows point to one loopback socket. -/

def samplerLoopback : UInt32 := 0x7f000001

def samplerFixture (port : UInt16) (listedLeader : ByteArray) : IO (Shared × Config) := do
  let waiter ← Ipc.Waiter.create
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 1536 waiter), gossipWaiter := waiter, directory := (← Directory.create),
    httpFd := noFd, tvuSock := noFd, toBlocks := #[], toRepair := (← Ipc.Ring.create 2 256 waiter),
    seenBase := 0, xdp := Xdp.Port.off, ring := false }
  let seed := Sha256.hash "sampler".toUTF8
  let cfg : Config := {
    seed := seed, pubkey := Ed25519.publicKey seed, publicIp := samplerLoopback, port := 8001,
    shredVersion := 1, entrypoints := #[], outsetUs := 1, fanout := 0, cluster := "test",
    httpAddr := 0, blockInterval := 1, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := "", spoolMinFree := 0, tpuPort := 0, transactions := "" }
  let mut nodes := Nodes.create 8
  for i in [0:8] do
    let key := if i == 0 && listedLeader.size == 32 then listedLeader else Sha256.hash (Wire.putU64 ByteArray.empty i.toUInt64)
    nodes := nodes.append key 0
    nodes := (nodes.set i Nodes.fRepair (packAddr samplerLoopback port)).set i Nodes.fShred 1
  Directory.write sh.directory nodes
  return (sh, cfg)

def startSampler (sh : Shared) (cfg : Config) : IO UInt64 := do
  let pid ← Sys.fork
  if pid == 0 then
    blockTile sh cfg
    Sys.exit 0
  return pid

def sawRequest (fd slot waitMs : UInt64) : IO Bool := do
  let start ← Sys.monoMs
  while (← Sys.monoMs) - start < waitMs do
    let d ← Sys.recvFrom fd 2048
    if d.data.size == 160 && Wire.u64 d.data 144 == slot then
      return true
  return false

/-- Offer the bundled block exactly as saved. The sampler's published schedule names its signer. -/
def scheduledSample (file : ByteArray) (inDirectory extendLive : Bool) : IO Unit := do
  let fd ← Sys.udpSocket
  let _ ← Sys.bind fd samplerLoopback 0
  Sys.setTimeout fd 20 50
  let leader := file.extract 8 40
  let slot := (Shred.parse (file.extract 104 (104 + Shred.dataPayload))).slot
  let count := (file.size - 104) / Shred.dataPayload
  let epochs : EpochSchedule.Schedule := ⟨4, 0, 0⟩
  let epoch := epochs.epochOf slot
  let stakes : Snapshot.EpochStakes := ⟨epoch, 1, #[⟨leader, leader, 1, Fast.zeroed 48 48, leader, 0⟩]⟩
  let initialEpoch := if extendLive then epoch - 1 else epoch
  let schedule := LeaderSchedule.entry { stakes with epoch := initialEpoch } (epochs.firstSlot initialEpoch) 4 0
  let processId ← Sys.getpid
  let dir := if extendLive then s!"build/tests/block-sampler-{processId}" else "build/tests"
  let path := s!"{dir}/live/stakes-{epoch}.bin"
  if extendLive then
    Sys.mkdir dir
    Sys.mkdir s!"{dir}/live"
    Sys.unlink path
  let (sh, cfg) ← samplerFixture (← Sys.localPort fd) (if inDirectory then leader else ByteArray.empty)
  sh.metrics.set M.tipSlot (slot + 24)
  let pid ← startSampler sh { cfg with stateDir := dir, schedule := schedule, epochSchedule := epochs }
  if Sys.isErr pid then
    Sys.close fd
    IO.println "could not start scheduled sampler"
    return
  if extendLive then
    let before ← sawRequest fd slot 2200
    IO.println s!"asked for the new epoch before its stake file: {before}"
    let written ← Sys.writeFileAtomic path stakes.toBytes
    if !written then IO.println "could not write live stakes"
  let start ← Sys.monoMs
  while (← Sys.monoMs) - start < 25000 do
    if (← sh.metrics.get M.blocksOk) + (← sh.metrics.get M.blocksBad) > 0 then
      break
    let d ← Sys.recvFrom fd 2048
    if d.data.size == 160 && Wire.u64 d.data 144 == slot then
      let kind := Wire.u32 d.data 0
      if kind == Repair.highestWindowIndex || kind == Repair.windowIndex then
        let index := if kind == Repair.highestWindowIndex then count - 1 else (Wire.u64 d.data 152).toNat
        if index < count then
          let at_ := 104 + index * Shred.dataPayload
          let reply := file.extract at_ (at_ + Shred.dataPayload) ++ d.data.extract 140 144
          let _ ← Sys.sendTo fd d.ip d.port reply
  Sys.kill pid 9
  let _ ← Sys.waitChild
  let accepted ← sh.metrics.get M.blocksOk
  let rejected ← sh.metrics.get M.blocksBad
  Sys.close fd
  if extendLive then
    Sys.unlink path
    IO.println s!"live stake-file signer absent from directory: blocks verified {accepted}, rejected {rejected}"
  else
    IO.println s!"scheduled signer in directory {inDirectory}: blocks verified {accepted}, rejected {rejected}"

def main : IO Unit := do
  let fd ← Sys.udpSocket
  let _ ← Sys.bind fd samplerLoopback 0
  Sys.setTimeout fd 20 50
  let (sh, cfg) ← samplerFixture (← Sys.localPort fd) ByteArray.empty
  sh.metrics.set M.tipSlot 100
  let pid ← startSampler sh cfg
  if Sys.isErr pid then
    IO.println "could not start sampler"
    return
  let first ← sawRequest fd 76 15000
  -- At a stationary tip, another fetch must retain the full 24-slot lag.
  let insideLag ← sawRequest fd 77 9000
  -- Also exercise the earlier control where the tip falls to the current sample.
  sh.metrics.set M.tipSlot 76
  let beyond ← sawRequest fd 77 2000
  sh.metrics.set M.tipSlot 103
  let resumed ← sawRequest fd 79 15000
  Sys.kill pid 9
  let _ ← Sys.waitChild
  IO.println s!"first sample at slot 76: {first}"
  IO.println s!"requested slot 77 while tip held at 100: {insideLag}"
  IO.println s!"requested slot 77 while tip held at 76: {beyond}"
  IO.println s!"sampled slot 79 after tip advanced to 103: {resumed}"
  -- 4,294,968 seconds becomes 704 ms if the milliseconds are narrowed to UInt32.
  sh.metrics.set M.tipSlot 200
  let delayed ← startSampler sh { cfg with blockInterval := 4294968 }
  if Sys.isErr delayed then
    IO.println "could not start delayed sampler"
    return
  let early ← sawRequest fd 176 4000
  Sys.kill delayed 9
  let _ ← Sys.waitChild
  IO.println s!"sampled within four seconds on a 4294968-second interval: {early}"
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  Sys.close fd
  scheduledSample file true false
  scheduledSample file false false
  scheduledSample file false true
