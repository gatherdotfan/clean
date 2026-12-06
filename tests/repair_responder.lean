import RepairTile

/-! Exercise the repair worker through its rings. These addresses are queue tags; no socket is open. -/

def saveLargeBlock (dir : String) (seed key : ByteArray) : IO (ByteArray × ByteArray) := do
  let parent := Sha256.hash "parent".toUTF8
  let mut pieces := #[Block.header 1 parent]
  let mut chain := parent
  -- With 310 transaction batches and the header, footer and final tick, the leader makes
  -- 313 sets. Their 10,016 data shreds occupy just over one second of repair credit.
  for i in [0:310] do
    let ix : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨key, true, true⟩, ⟨parent, false, true⟩],
      Wire.putU64 (Wire.putU32 ByteArray.empty 2) (i+1).toUInt64⟩
    let tx := Tx.sign (Tx.compile key #[ix] parent) #[seed]
    let (b, next) := Block.entries chain #[#[tx.serialize]]
    pieces := pieces.push b
    chain := next
  pieces := pieces.push (Block.footer parent 0 ByteArray.empty (Sbpf.zeros ByteArray.empty 3))
  let (all, _) := Block.make seed key 2 1 1 parent chain pieces
  let fd ← Sys.openFile s!"{dir}/2.block" 0x241
  let _ ← Sys.writeFully fd (RunBlock.magic ++ key ++ parent ++ parent)
  let mut data : Array ByteArray := Array.emptyWithCapacity (all.size / 2)
  for s in all do
    if (Shred.parse s).isData then
      data := data.push s
      let _ ← Sys.writeFully fd s
  Sys.close fd
  return (Block.id data 1 parent, data[0]!)

def main : IO Unit := do
  let dir := "build/tests"
  let seed := Sha256.hash "repair node".toUTF8
  let key := Ed25519.publicKey seed
  let (id, first) ← saveLargeBlock dir seed key
  let waiter ← Ipc.Waiter.create
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 8 1536 waiter), gossipWaiter := waiter, directory := 0, httpFd := noFd,
    tvuSock := noFd, toBlocks := #[], toRepair := (← Ipc.Ring.create 8 256 (← Ipc.Waiter.create)),
    seenBase := 0, xdp := Xdp.Port.off, ring := false }
  let cfg : Config := {
    seed := seed, pubkey := key, publicIp := 0x7f000001, port := 8001,
    shredVersion := 1, entrypoints := #[], outsetUs := 1, fanout := 0,
    cluster := "test", httpAddr := 0, blockInterval := 0, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := dir, spoolMinFree := 0, tpuPort := 0, transactions := "" }
  let pid ← Sys.fork
  if pid == 0 then
    repairTile sh cfg
    Sys.exit 0
  if Sys.isErr pid then
    IO.println "could not start repair worker"
    return
  let peer := Sha256.hash "test peer".toUTF8
  let peerKey := Ed25519.publicKey peer
  let addr := packAddr 0xc0000201 8003
  let now ← Sys.nowMs
  let request := Repair.request Repair.windowIndex peer peerKey key now 42 2 0
  let _ ← sh.toRepair.push addr request
  let ping ← sh.toNet.repair.recv 10000
  match ping with
  | none => IO.println "repair worker did not send a challenge"
  | some challenge =>
    let _ ← sh.toRepair.push addr (Repair.pong peer peerKey challenge.data)
    let kind := Wire.putU32 ByteArray.empty 14
    let body := Wire.putU32 (Wire.putU64 (Wire.putU32 (Wire.putU64 (peerKey ++ key) now) 42) 2) 0 ++ id
    let _ ← sh.toRepair.push addr (kind ++ Ed25519.sign peer peerKey (kind ++ body) ++ body)
    -- A second address's ping follows the by-id request, even if it was declined.
    let _ ← sh.toRepair.push (packAddr 0xc0000202 8004) request
    let reply ← sh.toNet.repair.recv 10000
    let served := match reply with
      | some msg => msg.tag == addr && msg.data == (first ++ Wire.putU32 ByteArray.empty 42)
      | none => false
    IO.println s!"saved data shreds: {← savedCount dir 2}, by-id reply matches: {served}"
  Sys.kill pid 9
  let _ ← Sys.waitChild
  Sys.unlink s!"{dir}/2.block"
