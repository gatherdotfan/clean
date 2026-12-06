#!/bin/sh
# b3rep.sh BENCH : the A/B binary on LR or LC: Fast's path (workers 0 writes every lattice input), the C kernel
#   (1) and upstream's assembly (2), workers 0 and 2; hashes and stores against Fast's; main's instructions
F=/home/ubuntu/scratch/f-lr; R=$F/runs; BIN=/home/ubuntu/w/f-b3ab/build/leansol; D=/home/ubuntu/scratch/f-b3/dump
b=$1; P=${P:-b3}; mkdir -p $D
case $b in
  lr) ST=/home/ubuntu/scratch/rt/base-store; BL=/home/ubuntu/scratch/rt/blocks300; N=299;;
  lc) ST=/home/ubuntu/scratch/pipe/lc/jreplay-c1/state; BL=/home/ubuntu/scratch/pipe/lc/jreplay-c1/blocks; N=205;;
esac
for w in 0 2; do for v in ${V:-fast k1 k2 k3}; do
  case $v in fast) X=""; [ $w = 0 ] && X="--b3-dump $D/$P-$b.bin";; k1) X="--b3-kernel 1";; k2) X="--b3-kernel 2";; k3) X="--b3-kernel 3";; k4) X="--b3-kernel 4";; esac
  t=$P-$b-w$w-$v; [ -e $R/$t.store ] && { echo "$t exists"; exit 1; }; cp -a $ST $R/$t.store
  nice -n 10 taskset -c ${CPUS:-1-4} perf stat -x, -e instructions:u --no-inherit -o $R/$t.stat $BIN replay $X --state $R/$t.store --blocks $BL --count $N --signatures 0 --workers $w > $R/$t.log 2>&1
  grep -E 'bank hash|MATCH|differs' $R/$t.log | sed 's/ · .*//' > $R/$t.hashes
  echo "$t: $(grep 'b3 kernel' $R/$t.log) MATCH $(grep -c MATCH $R/$t.log), hashes $(cmp -s $R/$P-$b-w$w-fast.hashes $R/$t.hashes && echo same || echo DIFFER), stores $(diff -r -x 'programs-*.bin' $R/$P-$b-w$w-fast.store $R/$t.store > /dev/null && echo same || echo DIFFER), main instructions $(cut -d, -f1 $R/$t.stat | grep -E '^[0-9]+$')"
done; done
