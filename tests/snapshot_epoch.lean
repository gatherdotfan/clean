import Encoding.Zstd
import Encoding.Tar
import Solana.Snapshot

/-! The epoch of a snapshot's bank. Agave 4 writes 0 in the manifest's old epoch field and takes the epoch
from the slot and the epoch schedule; so does the reader. These two archives were written by Agave 4.3.2
on a local cluster whose genesis has warm-up epochs (epoch `e` holds 32 · 2^e slots until slot 8160, then
8192 an epoch): slot 444 is in epoch 3 (slots 224–479) and slot 4632 in epoch 7 (slots 4064–8159). Before,
both read as epoch 0. -/

def manifestOf (tar : ByteArray) : Snapshot.Manifest := Id.run do
  let mut o := 0
  let mut going := true
  let mut manifest := Snapshot.Manifest.failed "no manifest"
  while going do
    let h := Tar.header tar o
    if h.kind == 3 || h.kind == 0 then
      going := false
    else
      let body := o + 512
      if h.kind == 1 && (Snapshot.fileSlot h.name).isNone && h.name != "version" &&
          h.name != "snapshots/status_cache" && h.size > 1024 then
        manifest := Snapshot.parse (tar.extract body (body + h.size))
      o := body + Tar.padded h.size
  return manifest

def report (file : String) : IO Unit := do
  let (tar, why) := Zstd.decompress (← IO.FS.readBinFile s!"tests/snapshots/{file}")
  let m := manifestOf tar
  if why != "" || m.error != "" then
    IO.println s!"{file}: ERROR {why}{m.error}"
    return
  IO.println s!"slot {m.slot} · epoch {m.epoch} · epochs of {m.slotsPerEpoch} slots from {m.firstNormalSlot} (epoch {m.firstNormalEpoch}), warm-up {m.warmup}"
  let mut recorded := false
  for e in m.epochStakes do
    if e.epoch == m.epoch then
      recorded := true
  IO.println s!"  stakes recorded for its epoch: {recorded}"

def main : IO Unit := do
  report "snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst"
  report "snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst"
