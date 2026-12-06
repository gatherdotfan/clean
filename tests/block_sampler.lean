import BlockTile

/-! Observe the slot requests of a real block sampler. All directory rows point to one loopback socket. -/

def samplerLoopback : UInt32 := 0x7f000001

def samplerFixture (port : UInt16) : IO (Shared × Config) := do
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
    nodes := nodes.append (Sha256.hash (Wire.putU64 ByteArray.empty i.toUInt64)) 0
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

def main : IO Unit := do
  let fd ← Sys.udpSocket
  let _ ← Sys.bind fd samplerLoopback 0
  Sys.setTimeout fd 20 50
  let (sh, cfg) ← samplerFixture (← Sys.localPort fd)
  sh.metrics.set M.tipSlot 100
  let pid ← startSampler sh cfg
  if Sys.isErr pid then
    IO.println "could not start sampler"
    return
  let first ← sawRequest fd 76 15000
  -- Hold the advertised tip at the current sample while the first fetch times out.
  sh.metrics.set M.tipSlot 76
  let beyond ← sawRequest fd 77 9000
  sh.metrics.set M.tipSlot 103
  let resumed ← sawRequest fd 79 15000
  Sys.kill pid 9
  let _ ← Sys.waitChild
  IO.println s!"first sample at slot 76: {first}"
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
  Sys.close fd
  IO.println s!"sampled within four seconds on a 4294968-second interval: {early}"
