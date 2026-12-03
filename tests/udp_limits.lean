import Net.Limits

/-! The kernel's limits on UDP sockets (`Limits`). On the local cluster's VM the kernel capped the node's
32 MB request for a shred buffer at `net.core.rmem_max` (208 KB), and then dropped 241,695 datagrams for
lack of room. A third of the blocks arrived incomplete and had to be repaired, and the node never said
why. Now it says when a buffer is short, and counts what the kernel dropped on its ports, from
`/proc/net/udp`. This parses such files and prints the warning. -/

def udp4 : String :=
  "   sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops\n" ++
  "  278: 00000000:2329 00000000:0000 07 00000000:00000000 00 00000000 00000000  1000        0 123456 2 0000000000000000 241695\n" ++
  "  279: 0100007F:232A 00000000:0000 07 00000000:00000000 00 00000000 00000000  1000        0 123457 2 0000000000000000 12\n" ++
  "  300: 00000000:0035 00000000:0000 07 00000000:00000000 00 00000000 00000000     0        0 9999 2 0000000000000000 0\n" ++
  "  301: 0100007F:2329 0100007F:1F40 01 00000000:00000000 00 00000000 00000000  1000        0 123458 2 0000000000000000 5"

def udp6 : String :=
  "  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops\n" ++
  "   10: 00000000000000000000000000000000:2329 00000000000000000000000000000000:0000 07 00000000:00000000 00 00000000 00000000  1000        0 222 2 0000000000000000 7\n"

def main : IO Unit := do
  -- port 9001 (0x2329): two IPv4 sockets and one IPv6
  IO.println s!"9001: {Limits.drops udp4.toUTF8 9001} + {Limits.drops udp6.toUTF8 9001}"
  IO.println s!"9002: {Limits.drops udp4.toUTF8 9002}"
  IO.println s!"53: {Limits.drops udp4.toUTF8 53}"
  IO.println s!"8000 (only as a remote port): {Limits.drops udp4.toUTF8 8000}"
  IO.println s!"0: {Limits.drops udp4.toUTF8 0}"
  IO.println s!"empty file: {Limits.drops ByteArray.empty 9001}"
  IO.println s!"no trailing newline, no header: {Limits.drops "  1: 0100007F:2329 0:0 07 0:0 00 0 0 0 0 1 2 0 99".toUTF8 9001}"
  IO.println (Limits.warning "shred" 0x2000000 212992 212992)
  IO.println (Limits.warning "gossip" 0x800000 212992 0)
  IO.println s!"rmem_max file: {Limits.decimal "212992\n".toUTF8}"
