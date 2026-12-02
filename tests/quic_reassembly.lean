import Net.Quic

/-! Handshake bytes put back in order (`Quic.Space.arrived`): pieces that come early wait until the
bytes before them arrive, and are let go once taken; only so many wait, and none from too far ahead. -/

def bytes (from_ n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push (from_ + i).toUInt8
  return b

def show_ (label : String) (s : Quic.Space) : String :=
  s!"{label}: {s.inbound.size} bytes in order (as sent: {s.inbound == bytes 0 s.inbound.size}), {s.ahead.size} waiting"

def main : IO Unit := do
  -- in order, then out of order: 0-99, 300-399, 200-299, 100-199
  let s := Quic.newSpace.arrived 0 (bytes 0 100)
  IO.println (show_ "first piece" s)
  let s := (s.arrived 300 (bytes 300 100)).arrived 200 (bytes 200 100)
  IO.println (show_ "two pieces early" s)
  let s := s.arrived 100 (bytes 100 100)
  IO.println (show_ "the gap filled" s)
  -- pieces that overlap what has arrived, and one that arrives twice
  let s := (s.arrived 350 (bytes 350 100)).arrived 450 (bytes 450 50)
  let s := s.arrived 450 (bytes 450 50)
  IO.println (show_ "overlapping and repeated" s)
  -- a reverse run of many small pieces: all wait, then the first brings in the rest
  let mut r := Quic.newSpace
  for k in [0:31] do
    r := r.arrived (31 - k) (bytes (31 - k) 1)
  IO.println (show_ "31 single bytes, last first" r)
  r := r.arrived 0 (bytes 0 1)
  IO.println (show_ "and then the first" r)
  -- no more than so many wait, and none from beyond the reach
  let mut w := Quic.newSpace
  for k in [0:100] do
    w := w.arrived (10 + 2 * k) (bytes (10 + 2 * k) 1)
  IO.println (show_ s!"100 early pieces (at most {Quic.aheadPieces} kept)" w)
  let far := Quic.newSpace.arrived (Quic.aheadReach + 1) (bytes 0 1)
  let edge := Quic.newSpace.arrived (Quic.aheadReach - 10) (bytes 0 10)
  let huge := Quic.newSpace.arrived 18446744073709551615 (bytes 0 1)
  IO.println s!"a piece past the reach kept: {far.ahead.size}; one ending at it: {edge.ahead.size}; at the largest offset: {huge.ahead.size}"
