#!/bin/sh
# Full 5x5 run: 320 jobs, about 33 minutes on 2 cores. Usage: sh run.sh [cores]
set -e
cd "$(dirname "$0")"
gcc -O3 -march=native -o sweep_exit sweep_exit.c
gcc -O3 -march=native -o slowest slowest.c
mkdir -p out && rm -f out/*
for c in 0 1 2 3 4; do for p in $(seq 0 63); do echo $c $p; done; done |
  xargs -P "${1:-2}" -L1 sh -c './sweep_exit 5 $0 6 $1 150000 > out/$0_$1.txt'
awk '/^R/{split($7,w,"=");n++;s+=w[2]} END{printf "%d jobs, %d of %d colourings\n",n,s,5*2^25; exit !(n==320&&s==5*2^25)}' out/*.txt
./slowest 5 stay
cat out/*.txt | grep '^C' | ./slowest 5 | tee slowest.txt
