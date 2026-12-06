#!/bin/sh
# mkblob.sh CLANG LLD SRC HDR OUT KERNEL(c|s) : the blob (flat machine code, entry at 0) of the official BLAKE3
#   hasher (blake3.c) with AVX-512 always, the kernel from blake3_avx512.c (c) or upstream's .S (s)
set -e
CC=$1; LD=$2; S=$3; I=$4; O=$5; K=$6; H=$(cd $(dirname $0) && pwd); SH=$H/../shim
F="-target x86_64-unknown-linux-gnu -O3 -ffreestanding -fPIE -fvisibility=hidden -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -ffunction-sections -fdata-sections -mavx512f -mavx512vl -nostdinc -isystem $SH -isystem $I -I $S"
mkdir -p $O
$CC $F -c $S/blake3.c -o $O/blake3.o
$CC $F -c $H/disp.c -o $O/disp.o
$CC $F -c $H/driver.c -o $O/driver.o
$CC -target x86_64-unknown-linux-gnu -c $H/entry.S -o $O/entry.o
if [ $K = c ]; then $CC $F -c $S/blake3_avx512.c -o $O/kernel.o
else $CC -target x86_64-unknown-linux-gnu -c $S/blake3_avx512_x86-64_unix.S -o $O/kernel.o; fi
$LD --gc-sections -e b3_entry -T $H/b3.ld -o $O/b3.elf $O/entry.o $O/driver.o $O/blake3.o $O/disp.o $O/kernel.o
$LD --gc-sections -e b3_entry -T $H/b3.ld --oformat binary -o $O/b3.bin $O/entry.o $O/driver.o $O/blake3.o $O/disp.o $O/kernel.o
python3 $H/elf.py $O/*.o $O/b3.elf
ls -l $O/b3.bin; sha256sum $O/b3.bin 2>/dev/null || shasum -a 256 $O/b3.bin
