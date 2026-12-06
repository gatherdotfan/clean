"""Install vote-state checks in the disposable native fixture tree."""

import json
from pathlib import Path
import shutil
import sys


def once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one fixture insertion point for {old!r}")
    return source.replace(old, new)


def check_readers(work):
    src = work / "lib/Solana/Alpenglow.lean"
    source = src.read_text()
    reference = (work / "tests/vote_state_equivalence.lean").read_text()
    start = reference.index("namespace VoteStateEquivalence\n")
    stop = reference.index("end VoteStateEquivalence\n", start) + len("end VoteStateEquivalence\n")
    reference = reference[start:stop].replace("VoteStateEquivalence", "FixtureVoteState")
    # Keep the comparator independent of the two entry points it instruments.
    for name in ("read", "parse"):
        source = once(source, f"def VoteState.{name} (", f"def VoteState.{name}Current (")
        reference = once(reference, f"Alpenglow.VoteState.{name} data", f"Alpenglow.VoteState.{name}Current data")
    source = once(source, "then VoteState.read d ByteArray.empty", "then VoteState.readCurrent d ByteArray.empty")
    wrappers = """
end Alpenglow

""" + reference + """
namespace Alpenglow

def VoteState.read (data key : ByteArray) : VoteState :=
  let now := VoteState.readCurrent data key
  if FixtureVoteState.same (FixtureVoteState.oldRead data key) now then now
  else panic! s!"vote-state read or serialization differs for {Base58.encode key}"

def VoteState.parse (data : ByteArray) : VoteState :=
  if FixtureVoteState.agrees data ByteArray.empty then VoteState.parseCurrent data
  else panic! s!"vote-state parse or serialization differs on {data.size} bytes"

"""
    marker = "/-- The state of a vote account just set up"
    src.write_text("import Encoding.Base58\n" + once(source, marker, wrappers + marker))


def check_account_fixtures(work):
    # Some fixtures construct or update an account without calling either reader.
    bank = work / "lib/Solana/Bank.lean"
    check = '''def checkedVoteAccount (a : Sbpf.Account) : Sbpf.Account :=
  if a.owner == voteProgram && !FixtureVoteState.agrees a.data a.key then
    panic! s!"vote state differs for fixture account {Base58.encode a.key}"
  else a

'''
    marker = "/-- Stores an account, replacing any at the same address."
    source = once(bank.read_text(), marker, check + marker)
    bank.write_text(once(source, "def Bank.set (bank : Bank) (account : Sbpf.Account) : Bank := Id.run do",
                         "def Bank.set (bank : Bank) (a : Sbpf.Account) : Bank := Id.run do\n"
                         "  let account := checkedVoteAccount a"))
    footer = work / "tests/footer_why.lean"
    source = footer.read_text()
    for data in ("", ", data := Sbpf.zeros ByteArray.empty 3731"):
        account = "{ vote with lamports := 2500000" + data + " }"
        source = once(source, "empty.keep " + account, "empty.keep (Bank.checkedVoteAccount " + account + ")")
    footer.write_text(source)
    turn = work / "tests/turn_read_ahead.lean"
    source = once(turn.read_text(), "  for a in accounts do\n    let r := Accounts.recordFrom",
                  "  for input in accounts do\n    let a := Bank.checkedVoteAccount input\n    let r := Accounts.recordFrom")
    turn.write_text(once(source, "    b := put b a\n", "    b := put b (Bank.checkedVoteAccount a)\n"))


def check_snapshots(work):
    # Snapshot.parse normally retains the voter summary and discards account data.
    # This second copy walks exactly the same bank and epoch maps, and checks each
    # row before the stake filter. Alpenglow still imports the original Snapshot.
    source = (work / "lib/Solana/Snapshot.lean").read_text()
    source = once(source, "namespace Snapshot\n", "namespace CorpusSnapshot\n")
    source = once(source, "end Snapshot\n", "end CorpusSnapshot\n")
    marker = "    -- a vote account's data begins"
    check = '''    let key := b.extract o (o + 32)
    if !FixtureVoteState.agrees (b.extract data (data + dataLen)) key then
      return panic! s!"vote state differs in manifest table at {start}, row {o}, key {Base58.encode key}"
'''
    source = once(source, marker, check + marker)
    # Count checked epoch rows even when the ordinary voter summary omits them.
    marker = "    o := data + dataLen + 41"
    source = once(source, marker, "    else if keep then\n      voters := voters.push ⟨key, ByteArray.empty, stake, ByteArray.empty, ByteArray.empty, 0⟩\n" + marker)
    (work / "lib/CorpusSnapshot.lean").write_text("import Solana.Alpenglow\n" + source)
    fixtures = work / "tests/vote_reference"
    paths = sorted(str(p.relative_to(work)) for p in (work / "tests/snapshots").rglob("*.tar.zst"))
    if not paths:
        raise ValueError("no checked-in snapshot fixtures")
    archives = "#[" + ",\n   ".join(map(json.dumps, paths)) + "]"
    source = once((fixtures / "snapshots.lean").read_text(), "/- archive paths -/ #[]", archives)
    (work / "tests/snapshot_vote_states.lean").write_text(source)
    shutil.copyfile(fixtures / "snapshots.txt", work / "tests/expected/snapshot_vote_states.txt")


if __name__ == "__main__":
    tree = Path(sys.argv[1])
    check_readers(tree)
    check_account_fixtures(tree)
    check_snapshots(tree)
