import VerifyTile
import Export

/-! Count independent parse outcomes in memory and read the samples a metrics scraper sees. -/

def pullResponseHeader (count : UInt64) : ByteArray :=
  Wire.putU64 (Wire.putU32 ByteArray.empty 1 ++ Fast.zeroed 32 32) count

def showSample (body : ByteArray) (name : String) : IO Unit := do
  let start := RunBlock.findAt body ("\n" ++ name ++ " ").toUTF8 0
  if start == body.size then
    IO.println ("missing " ++ name)
  else
    let stop := RunBlock.findAt body "\n".toUTF8 (start + 1)
    IO.println (String.fromUTF8! (body.extract (start + 1) stop))

def main : IO Unit := do
  let waiter ← Ipc.Waiter.create
  let ring ← Ipc.Ring.create 2 256 waiter
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 256 waiter), gossipWaiter := waiter, directory := (← Directory.create),
    httpFd := noFd, tvuSock := noFd, toBlocks := #[], toRepair := ring, seenBase := 0,
    xdp := Xdp.Port.off, ring := false }
  let cfg : Config := {
    seed := ByteArray.empty, pubkey := Fast.zeroed 32 32, publicIp := 0, port := 0,
    shredVersion := 0, entrypoints := #[], outsetUs := 0, fanout := 0, cluster := "test",
    httpAddr := 0, blockInterval := 0, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := "", spoolMinFree := 0, tpuPort := 0, transactions := "" }

  -- The message type is present in both incomplete headers. Neither has a complete vector length.
  verifyPacket sh.metrics ring 0 ⟨0, Wire.putU32 ByteArray.empty 1⟩
  verifyPacket sh.metrics ring 0 ⟨0, Wire.putU32 ByteArray.empty 2 ++ Fast.zeroed 39 39⟩
  -- The count limit is determined from the header alone. Each remaining call describes one record.
  verifyPacket sh.metrics ring 0 ⟨0, pullResponseHeader 65⟩
  let one := pullResponseHeader 1
  let signedHeader := one ++ Fast.zeroed 64 64
  verifyPacket sh.metrics ring 0 ⟨0, one ++ Fast.zeroed 63 63⟩
  verifyPacket sh.metrics ring 0 ⟨0, signedHeader.push 17⟩
  verifyPacket sh.metrics ring 0 ⟨0, Wire.putU32 signedHeader Crds.kindSnapshotHashes.toUInt64⟩
  let tags : Array UInt64 := #[17, 17, 17, 4294967295]
  for tag in tags do
    verifyPacket sh.metrics ring 0 ⟨0, Wire.putU32 signedHeader tag⟩

  -- These unsigned retired values only exercise classification, without a network or signer.
  let ret8 := Fast.zeroed 64 64 ++ Wire.putU32 ByteArray.empty 8 ++ Fast.zeroed 56 56
  let ret3 := Fast.zeroed 64 64 ++ Wire.putU32 ByteArray.empty 3 ++ Fast.zeroed 48 48
  verifyPacket sh.metrics ring 0 ⟨0, pullResponseHeader 3 ++ ret8 ++ ret8 ++ ret3⟩
  -- A message with a rejected record and a later short one counts once in the total.
  verifyPacket sh.metrics ring 0 ⟨0, pullResponseHeader 2 ++ ret8⟩

  let directory ← Directory.read sh.directory
  let body := (← Export.prometheus sh cfg directory).toUTF8
  showSample body "leansol_records_malformed_total"
  for cause in #["too_many_records", "record_cut_short", "unknown_tag", "retired_tag_8", "retired_tag_3", "duplicate_socket_key", "noncanonical_version"] do
    showSample body ("leansol_records_malformed_by_cause_total{cause=\"" ++ cause ++ "\"}")
  for tag in #["17", "4294967295", "other"] do
    showSample body ("leansol_records_unknown_tag_total{tag=\"" ++ tag ++ "\"}")
