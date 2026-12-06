import CorpusSnapshot
import Encoding.Zstd
import Encoding.Tar
import Encoding.Base58

/-! Every stored version of a vote account, including repeated addresses and
zero-stake votes in the bank and epoch tables. The disposable CorpusSnapshot
module uses the production manifest walker with the old/new check at each row. -/

private def archives : Array String := /- archive paths -/ #[]
private def voteProgram : ByteArray := Base58.decode "Vote111111111111111111111111111111111111111"

/-- Check all AppendVec records within this tar member; its final record need not include alignment padding. -/
private def storedVotes (tar : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut pos := start
  let mut count := 0
  while pos < stop do
    let a := Snapshot.stored tar pos stop
    if !a.ok then
      return panic! s!"invalid stored account at {pos} of {stop}"
    if tar.extract a.owner (a.owner + 32) == voteProgram then
      let key := tar.extract a.pubkey (a.pubkey + 32)
      if !FixtureVoteState.agrees (tar.extract a.data (a.data + a.dataLen)) key then
        return panic! s!"stored vote state differs at {pos}, key {Base58.encode key}"
      count := count + 1
    pos := a.next
  return count

private def checkArchive (path : String) : IO Unit := do
  IO.print s!"{path}: "
  let input ← IO.FS.readBinFile path
  let (tar, why) := Zstd.decompress input
  if why != "" then
    IO.println why
    return
  let mut pos := 0
  let mut stored := 0
  let mut manifests := 0
  let mut bank := 0
  let mut epoch := 0
  while pos < tar.size do
    let h := Tar.header tar pos
    if h.kind == 3 then break
    let body := pos + 512
    if h.kind == 0 || body + h.size > tar.size then
      IO.println s!"bad tar member at {pos}"
      return
    if h.kind == 1 then
      match Snapshot.fileSlot h.name with
      | some _ => stored := stored + storedVotes tar body (body + h.size)
      | none =>
        if h.name != "version" && h.name != "snapshots/status_cache" && h.size >= 1024 then
          let m := CorpusSnapshot.parse (tar.extract body (body + h.size))
          if m.error != "" then
            IO.println s!"{h.name}: {m.error}"
            return
          manifests := manifests + 1
          bank := bank + m.voteAccounts
          for e in m.epochStakes do
            epoch := epoch + e.voters.size
    pos := body + Tar.padded h.size
  IO.println s!"{stored} stored, {manifests} bank manifest, {bank + epoch} bank/epoch rows"

def main : IO Unit := do
  for path in archives do
    checkArchive path
