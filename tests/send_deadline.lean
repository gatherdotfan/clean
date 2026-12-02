import Sys
import Fast

/-! `Sys.sendAllBy`: sending gives up at its deadline, however the other end takes the bytes. Two ends
of a local socket pair, the second never read from: a few bytes fit in the socket's buffer and are
sent; megabytes do not, and the send gives up at the deadline rather than waiting on. -/

/-- Two connected ends of a local stream socket (socketpair, AF_UNIX, SOCK_STREAM). -/
def pair : IO (UInt64 × UInt64) := do
  let fds := Sys.scratch 8
  let _ ← Sys.syscall 53 1 1 0 (Unsafe.addr fds + 24) 0 0
  let both ← Mem.load64 (Unsafe.addr fds + 24)
  return (both &&& 0xffffffff, both >>> 32)

def main : IO Unit := do
  let (a, b) ← pair
  Sys.setTimeout a 21 100
  let small := "a few bytes".toUTF8
  IO.println s!"a few bytes, the deadline a second away: sent {← Sys.sendAllBy a small ((← Sys.nowUs) + 1000000)}"
  IO.println s!"the deadline already past: sent {← Sys.sendAllBy a small 0}"
  let big := Fast.pushZeros ByteArray.empty 16777216
  let start ← Sys.nowUs
  let sent ← Sys.sendAllBy a big (start + 500000)
  let took := (← Sys.nowUs) - start
  IO.println s!"16 MiB, never read, the deadline half a second away: sent {sent}; given up within a second: {took < 1000000}"
  Sys.close a
  Sys.close b
