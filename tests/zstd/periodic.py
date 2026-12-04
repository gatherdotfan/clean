# Writes the original of periodic-*.zst (1,059,695 bytes, SHA-256 6588aa50...) to ./periodic. Then:
#   zstd -1 periodic -o periodic-1.zst
#   zstd -3 --zstd=wlog=10 periodic -o periodic-w10.zst
#   zstd -19 periodic -o periodic-19.zst
import random, hashlib
r = random.Random(20261204)
out = bytearray()
# runs of short repeating patterns (periods 1 to 16), of lengths from 1 to 300, between random bytes:
# copies that overlap what they write, at every small offset
for i in range(2500):
    period = r.randint(1, 16)
    pat = bytes(r.getrandbits(8) for _ in range(period))
    n = r.randint(1, 300)
    out += (pat * (n // period + 1))[:n]
    out += bytes(r.getrandbits(8) for _ in range(r.randint(0, 12)))
# long runs of one byte, zero and not: repeated blocks and repeated literals
for b in (0xAB, 0x00, 0x01, 0xFF):
    out += bytes([b]) * r.randint(132000, 150000)
    out += bytes(r.getrandbits(8) for _ in range(r.randint(1, 40)))
# text with matches far back
words = [bytes(r.choice(b"abcdefghijklmnopqrstuvwxyz") for _ in range(r.randint(2, 9))) for _ in range(400)]
for i in range(15000):
    out += r.choice(words) + b" "
open("periodic", "wb").write(out)
print(len(out), hashlib.sha256(out).hexdigest())
