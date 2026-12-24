#!/bin/sh
# Usage: sh run.sh SQUARES RADIUS JOBS [cores]
#   sh run.sh 3 20 240 2     about 40 minutes on 2 cores
#   sh run.sh 4 10 800 2     about 1 hour 40 minutes on 2 cores
# Finished jobs are kept, so an interrupted run can be started again.
set -e
cd "$(dirname "$0")"
gcc -O3 -march=native -o near near.c
d=out-$1-$2; mkdir -p "$d"
seq 0 $(($3 - 1)) | xargs -P "${4:-2}" -I{} sh -c "[ -s $d/{}.txt ] || { ./near $1 $2 $3 {} > $d/{}.tmp && mv $d/{}.tmp $d/{}.txt; }"
python3 check.py - "$d"/*.txt
