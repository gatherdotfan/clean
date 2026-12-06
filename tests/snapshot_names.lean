import Solana.Snapshot

/-! The slots in the names of snapshots and of their account files are decimal numbers of any length. One past
the largest a `UInt64` holds must not wrap around to a small slot: `snapshot-18446744073709552060-…`, which is
2^64 + 444, was taken for an archive of slot 444, and an account file named so for one of slot 444. Past the
largest, a slot is read as that largest, which no snapshot is at. -/

def display (name : String) : IO Unit := do
  let (slot, hash) := Snapshot.nameParts name
  let (base, incrSlot, incrHash) := Snapshot.incrementalParts name
  IO.println s!"{name}: {slot} \"{hash}\" · as an incremental {base} {incrSlot} \"{incrHash}\""

def file (name : String) : IO Unit := do
  let slot := match Snapshot.fileSlot name with
    | some s => toString s
    | none => "none"
  IO.println s!"{name}: {slot}"

def main : IO Unit := do
  display "snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  display "snapshot-18446744073709551615-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  display "snapshot-18446744073709551616-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  display "snapshot-18446744073709552060-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  display "snapshot-1000000000000000000000444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  display "incremental-snapshot-520-18446744073709552352-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst"
  display "incremental-snapshot-18446744073709552136-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst"
  file "accounts/444.7"
  file "accounts/18446744073709551615.7"
  file "accounts/18446744073709552060.7"
  file "accounts/99999999999999999999999.7"
