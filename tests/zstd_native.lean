import Encoding.Zstd
import Encoding.Hex
import Crypto.Sha256

/-! libzstd's decoder (`Zstd.Decoder.createNative`, the machine code in `Encoding.ZstdCode`) against the one in
Lean, on the streams of `tests/zstd/` and the test snapshots, as they are and damaged in seven ways, each fed
whole and in pieces of random sizes (down to one byte). For each, the two must refuse it or not alike, and give
the same output: of the pieces before the one refused, or all of it. Where they refuse it, they may say so in
other words: inside a block, libzstd says only that it is corrupt.

Native only: under the official toolchain there is no libzstd's decoder (`createNative` is the one in Lean). -/

def xorshift (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  x ^^^ (x <<< 17)

structure Seen where
  passed : ByteArray
  why : String
  frames : UInt64
  largest : UInt64

def decode (native : Bool) (b : ByteArray) (pieces : Array Nat) : Seen := Id.run do
  let mut d := if native then Zstd.Decoder.createNative else Zstd.Decoder.create
  let mut passed := ByteArray.empty
  let mut o := 0
  let mut k := 0
  while o < b.size do
    let n := max 1 (if h : k % max 1 pieces.size < pieces.size then pieces[k % max 1 pieces.size] else b.size)
    let stop := min b.size (o + n)
    let (next, out) := d.feed (b.extract o stop)
    d := next
    if d.error != "" then
      break
    passed := passed ++ out
    o := stop
    k := k + 1
  let why := if d.error != "" then d.error else if !d.atEnd then "the stream ends early" else ""
  let seen : Seen := ⟨passed, why, d.frames, d.largest⟩
  return if d.release.native != 0 then { seen with why := "not released" } else seen

/-- A copy of `b` damaged in way `kind` (1-7; 0: as it is), drawing on `r`. -/
def damage (b0 : ByteArray) (kind : Nat) (r0 : UInt64) (files : Array ByteArray) : ByteArray × UInt64 := Id.run do
  let mut b := b0
  let mut r := r0
  if kind == 1 then
    -- a few bytes set at random
    for _ in [0:(r % 3).toNat + 1] do
      r := xorshift r
      let at_ := (r % (max 1 b.size).toUInt64).toNat
      r := xorshift r
      if at_ < b.size then
        b := b.set! at_ (r >>> 20).toUInt8
  else if kind == 2 then
    -- one bit flipped
    let at_ := (r % (max 1 b.size).toUInt64).toNat
    r := xorshift r
    if at_ < b.size then
      b := b.set! at_ (b.get! at_ ^^^ ((1 : UInt8) <<< (r % 8).toUInt8))
  else if kind == 3 then
    -- cut short
    b := b.extract 0 (r % (max 1 b.size).toUInt64).toNat
  else if kind == 4 then
    -- some bytes taken out
    let at_ := (r % (max 1 b.size).toUInt64).toNat
    r := xorshift r
    b := b.extract 0 at_ ++ b.extract (at_ + (r % 64).toNat + 1) b.size
  else if kind == 5 then
    -- some bytes there twice
    let at_ := (r % (max 1 b.size).toUInt64).toNat
    r := xorshift r
    b := b.extract 0 (at_ + (r % 64).toNat + 1) ++ b.extract at_ b.size
  else if kind == 6 then
    -- a byte of the first 64 (a frame's header, a block's) set at random
    let at_ := (r % (min 64 (max 1 b.size)).toUInt64).toNat
    r := xorshift r
    if at_ < b.size then
      b := b.set! at_ (r >>> 20).toUInt8
  else if kind == 7 then
    -- another stream after this one, or something that is not one
    let j := ((r >>> 8) % (max 1 files.size).toUInt64).toNat
    let other := if h : j < files.size then files[j] else ByteArray.empty
    b := if r % 2 == 0 then b ++ other else b ++ "not Zstandard".toUTF8
  return (b, r)

/-- `rounds` streams, from `files` (each as it is first, then damaged), compared. -/
def compare (label : String) (files : Array ByteArray) (rounds : Nat) (seed : UInt64) : IO Unit := do
  let mut r := seed
  let mut decoded := 0
  let mut sameWords := 0
  let mut otherWords := 0
  let mut differ := 0
  for round in [0:rounds] do
    r := xorshift r
    let which := (r % (max 1 files.size).toUInt64).toNat
    let source := if h : which < files.size then files[which] else ByteArray.empty
    r := xorshift r
    let kind := if round < files.size then 0 else (r % 7).toNat + 1
    r := xorshift r
    let (b, r1) := damage (if round < files.size then (if h : round < files.size then files[round] else source) else source)
      kind r files
    r := xorshift r1
    -- whole, or in pieces of random sizes (a quarter of the time, of 1 to 7 bytes)
    let mut pieces : Array Nat := #[]
    if r % 3 != 0 then
      for _ in [0:16] do
        r := xorshift r
        pieces := pieces.push ((r % (if r % 4 == 0 then 7 else 5000)).toNat + 1)
    let lean := decode false b pieces
    let native := decode true b pieces
    -- (after an error, `frames` says nothing: the Lean decoder counts a frame's end past a block that failed)
    let bothOk := lean.why == "" && native.why == ""
    let alike := lean.passed == native.passed && (lean.why == "") == (native.why == "")
      && (!bothOk || (lean.frames == native.frames && lean.largest == native.largest))
    if !alike then
      differ := differ + 1
      IO.println s!"  differ: stream {which}, damaged in way {kind}, {pieces.size} pieces: \"{lean.why}\", libzstd \"{native.why}\""
    else if bothOk then
      decoded := decoded + 1
    else if lean.why == native.why then
      sameWords := sameWords + 1
    else
      otherWords := otherWords + 1
  IO.println s!"{label}: {rounds} streams, {decoded} decoded alike, {sameWords + otherWords} refused alike ({sameWords} in the same words), {differ} not alike"

def names : Array String := #["text-1", "text-19", "code-3", "code-22", "binary-9", "skewed-3", "skewed-long", "zeros",
  "random", "empty", "one-byte", "fast", "no-checksum", "two-frames", "skippable", "periodic-1", "periodic-w10", "periodic-19"]

def snapshots : Array String := #["snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst",
  "snapshot-4632-of6khBic5GiFpTy8eZbpnUncZF4CQGfYsR9B7GUFVxA.tar.zst",
  "snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst"]

def main : IO Unit := do
  IO.println s!"libzstd's decoder runs here: {Zstd.nativeEntry != 0}"
  let mut streams : Array ByteArray := #[]
  for n in names do
    streams := streams.push (← IO.FS.readBinFile s!"tests/zstd/{n}.zst")
  let mut archives : Array ByteArray := #[]
  for n in snapshots do
    archives := archives.push (← IO.FS.readBinFile s!"tests/snapshots/{n}")
  -- the snapshots as they are, in pieces of 1 MiB (as a load reads them): the same bytes
  for h : i in [0:archives.size] do
    let a := archives[i]
    let lean := decode false a #[1048576]
    let native := decode true a #[1048576]
    IO.println s!"{snapshots[i]!}: {native.passed.size} bytes by libzstd's decoder, {if native.passed == lean.passed && native.why == "" && lean.why == "" then "the same as by the one in Lean" else s!"NOT the same (\"{lean.why}\", \"{native.why}\")"}"
  compare "tests/zstd" streams 3000 0x9E3779B97F4A7C15
  compare "the test snapshots" archives 60 0x2545F4914F6CDD1D
