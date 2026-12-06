#!/bin/sh
# b3bench.sh : rebuild build/b3ab in ~/w/f-b3ab and run its arguments (under off.sh, CPUs 1-4)
cd /home/ubuntu/w/f-b3ab && nice -n 10 taskset -c ${CPUS:-1-4} build/leanc -I rt -I lib -I client -o build/b3ab tests/b3ab.lean 2>&1 | grep -v "^leanc: prover" | tail -5
[ $# -gt 0 ] && nice -n 10 taskset -c ${CPUS:-1-4} build/b3ab "$@"
