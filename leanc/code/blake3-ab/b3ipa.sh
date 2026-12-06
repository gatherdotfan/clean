#!/bin/sh
# b3ipa.sh BENCH : the dumped lattice inputs, block by block, each mode under perf stat (instructions:u)
D=/home/ubuntu/scratch/f-b3/dump; B=/home/ubuntu/w/f-b3ab/build/b3ab; O=/home/ubuntu/scratch/f-b3/ipa
mkdir -p $O
for m in ${M:-0 1 2 3 5 6 4}; do
  nice -n 10 taskset -c ${CPUS:-1-4} perf stat -x, -e instructions:u -o $O/$1-$m.stat $B $D/$1.bin $m > $O/$1-$m.out 2>&1
  echo "$1 mode $m: $(tr '\n' ' ' < $O/$1-$m.out) instructions $(cut -d, -f1 $O/$1-$m.stat | grep -E '^[0-9]+$')"
done
