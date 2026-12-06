import struct, sys, collections
d = open(sys.argv[1], "rb").read()
o = 0; lens = []
while o + 4 <= len(d):
    n = struct.unpack_from("<I", d, o)[0]; o += 4
    if n == 0xFFFFFFFF: continue
    lens.append(n); o += n
b = collections.Counter()
for n in lens:
    k = "<=64" if n <= 64 else "<=1024" if n <= 1024 else "<=16K" if n <= 16384 else "<=256K" if n <= 262144 else ">256K"
    b[k] += 1
print(len(lens), "inputs", sum(lens), "bytes")
for k in ["<=64", "<=1024", "<=16K", "<=256K", ">256K"]:
    s = sum(n for n in lens if (k == "<=64" and n <= 64) or (k == "<=1024" and 64 < n <= 1024) or (k == "<=16K" and 1024 < n <= 16384) or (k == "<=256K" and 16384 < n <= 262144) or (k == ">256K" and n > 262144))
    print(k, b[k], "inputs", s, "bytes")
small = [n for n in lens if n <= 1024]
print("median", sorted(lens)[len(lens)//2], "small mean", sum(small)/max(1,len(small)))
