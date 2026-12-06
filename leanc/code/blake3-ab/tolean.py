#!/usr/bin/env python3
"""tolean.py C.bin S.bin > Blake3Blob.lean : the two blobs as hex strings (A/B only)."""
import sys
c, s = (open(p, "rb").read().hex() for p in sys.argv[1:3])
print("/-! The official BLAKE3 hasher with its AVX-512 kernel, as machine code (A/B only: not for main). -/")
print("namespace Blake3Blob")
for name, h in (("hexC", c), ("hexS", s)):
    print("def %s : String :=" % name)
    parts = [h[i:i + 8000] for i in range(0, len(h), 8000)]
    print("  " + " ++\n  ".join('"%s"' % p for p in parts))
print("\nend Blake3Blob")
