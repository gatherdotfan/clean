import Encoding.Zstd
import Encoding.Hex
import Crypto.Sha256

/-! Zstandard decompression, against the reference implementation.

The files in `tests/zstd/` were compressed by `zstd` 1.5.5 at settings
chosen to reach every part of the format: stored, repeated and compressed
blocks; literals stored, repeated, Huffman-coded in one stream and in four,
with tables sent as weights or FSE-coded, and reused; sequence tables
default, single-symbol, sent and reused; windows from 1 KiB to 128 MiB;
several frames in one file; a frame to be skipped. The three `periodic`
files (zstd 1.5.7, from `tests/zstd/periodic.py`) hold runs of every short
period and long runs of one byte, at levels 1 and 19 and with a 1 KiB
window: copies that overlap what they write at every offset from 1 to 16,
copies reaching back into earlier blocks, and blocks of one byte repeated.

The hash of each original is written here, so a pass means this decoder
gave back, byte for byte, what the reference compressor was given. Each is
also decoded by libzstd's decoder (`Decoder.createNative`), which must give the
same; where it does not run (the official toolchain), that is the one in Lean
again. `tests/zstd_native.lean` compares the two further. -/

def names : Array String := #["text-1", "text-19", "code-3", "code-22", "binary-9", "skewed-3", "skewed-long", "zeros",
  "random", "empty", "one-byte", "fast", "no-checksum", "two-frames", "skippable", "periodic-1", "periodic-w10", "periodic-19"]

/-- SHA-256 of each original, from `sha256sum`. -/
def originals : Array String := #[
  "5afe9a3d030f170bc0f0538fbda261abd7711d5cc3f56d2d71d4ddb3c2d311b2",
  "5afe9a3d030f170bc0f0538fbda261abd7711d5cc3f56d2d71d4ddb3c2d311b2",
  "84479cc1b1fceecf7236d1cd55701fcb6cb0774332f6406e3738da69b5a46763",
  "84479cc1b1fceecf7236d1cd55701fcb6cb0774332f6406e3738da69b5a46763",
  "352381c9f85c81cba498f2560e55c42e59bcdb6a5e55c409c33968e8277af7f6",
  "15a830bbeea4eab6f25ff4d945f83571ea534c02b9c07aaa3ffde192c0c585ea",
  "15a830bbeea4eab6f25ff4d945f83571ea534c02b9c07aaa3ffde192c0c585ea",
  "886715e4051e827f4fe215df3053af3f85ad0d352db2c829c7487af6d78efe30",
  "0638d17deb73fabede7c2ddea3eed433835713f7522bb4b75f03f1f82181e829",
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  "2d711642b726b04401627ca9fbac32f5c8530fb1903cc4db02258717921a4881",
  "8cda048058eb1b5e1b68b2ea4b4a1950def975309e639ad7d3ed2f86eb2c4a62",
  "84479cc1b1fceecf7236d1cd55701fcb6cb0774332f6406e3738da69b5a46763",
  "8cda048058eb1b5e1b68b2ea4b4a1950def975309e639ad7d3ed2f86eb2c4a62",
  "5afe9a3d030f170bc0f0538fbda261abd7711d5cc3f56d2d71d4ddb3c2d311b2",
  "6588aa507a039b137dd0b76df8b192d39569231b713eae601f671288ccb45ad2",
  "6588aa507a039b137dd0b76df8b192d39569231b713eae601f671288ccb45ad2",
  "6588aa507a039b137dd0b76df8b192d39569231b713eae601f671288ccb45ad2"]

/-- Decompresses `b` fed `piece` bytes at a time, from `fresh`. -/
def inPiecesFrom (fresh : Zstd.Decoder) (b : ByteArray) (piece : Nat) : ByteArray × Bool := Id.run do
  let mut d := fresh
  let mut all := ByteArray.empty
  let mut o := 0
  while o < b.size do
    let stop := if o + piece > b.size then b.size else o + piece
    let (next, out) := d.feed (b.extract o stop)
    d := next
    all := all ++ out
    o := stop
  let complete := d.error == "" && d.atEnd
  -- (libzstd's decoder gives its memory back)
  return (all, complete && d.release.native == 0)

def inPieces (b : ByteArray) (piece : Nat) : ByteArray × Bool := inPiecesFrom Zstd.Decoder.create b piece

/-- What a decoder from `fresh` makes of all of `b` at once: the output, or the reason it is refused. -/
def whole (fresh : Zstd.Decoder) (b : ByteArray) : ByteArray × String :=
  let (d, out) := fresh.feed b
  let seen := if d.error != "" then (ByteArray.empty, d.error)
    else if !d.atEnd then (ByteArray.empty, "the stream ends early")
    else (out, "")
  -- (libzstd's decoder gives its memory back)
  if d.release.native != 0 then (ByteArray.empty, "not released") else seen

def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

def main : IO Unit := do
  let mut wholes := 0
  let mut pieces := 0
  let mut natives := 0
  for i in [0:names.size] do
    let b ← IO.FS.readBinFile s!"tests/zstd/{names[i]!}.zst"
    let (out, why) := Zstd.decompress b
    let same := why == "" && Hex.encode (Sha256.hash out) == originals[i]!
    -- the same stream arriving in pieces of 61 bytes, and one byte at a time for the small ones
    let (again, complete) := inPieces b (if b.size < 2000 then 1 else 61)
    let samePieces := complete && Hex.encode (Sha256.hash again) == originals[i]!
    if same then
      wholes := wholes + 1
    if samePieces then
      pieces := pieces + 1
    -- libzstd's decoder: all at once, and in the same pieces
    let (byNative, whyNative) := whole Zstd.Decoder.createNative b
    let (byNativePieces, nativeComplete) := inPiecesFrom Zstd.Decoder.createNative b (if b.size < 2000 then 1 else 61)
    if whyNative == "" && nativeComplete && Hex.encode (Sha256.hash byNative) == originals[i]!
        && Hex.encode (Sha256.hash byNativePieces) == originals[i]! then
      natives := natives + 1
    IO.println s!"{names[i]!}: {b.size} bytes to {out.size}: {if same then "the original" else s!"WRONG ({why})"}{if samePieces then "" else ", WRONG in pieces"}"
  IO.println s!"{wholes} of {names.size} give back the original; {pieces} also when fed in pieces; {natives} also by libzstd's decoder"

  -- a stream cut short is not mistaken for a whole one
  let text ← IO.FS.readBinFile "tests/zstd/text-19.zst"
  let mut early := 0
  for cut in [0:40] do
    let (_, why) := Zstd.decompress (text.extract 0 (text.size * cut / 40))
    if why != "" then
      early := early + 1
  IO.println s!"cut short at 40 places: {early} refused"
  IO.println s!"not Zstandard at all: {(Zstd.decompress "plain text, not compressed".toUTF8).2}"

  -- damaged streams must be refused or decoded to something, never crash the decoder
  let mut r : UInt64 := 0x9E3779B97F4A7C15
  let mut refused := 0
  let mut decoded := 0
  let mut digest : UInt64 := 0
  let mut agree := 0
  for round in [0:400] do
    let source ← IO.FS.readBinFile s!"tests/zstd/{names[round % 5]!}.zst"
    let mut b := source
    r := xorshift r
    for _ in [0:(r % 3).toNat + 1] do
      r := xorshift r
      let at_ := (r % b.size.toUInt64).toNat
      r := xorshift r
      b := b.set! at_ (r >>> 20).toUInt8
    let (out, why) := Zstd.decompress b
    if why == "" then
      decoded := decoded + 1
      digest := digest * 31 + out.size.toUInt64
    else
      refused := refused + 1
    -- (refused by both, or decoded by both to the same bytes)
    let (byNative, whyNative) := whole Zstd.Decoder.createNative b
    if (why == "") == (whyNative == "") && out == byNative then
      agree := agree + 1
  IO.println s!"400 damaged streams: {refused} refused, {decoded} decoded, digest {digest}; libzstd's decoder agrees on {agree}"
