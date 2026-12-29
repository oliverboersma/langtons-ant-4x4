#!/bin/sh
# Proves every family in families.txt again with ./far, four parts at a time (JOBS=n for another number). At the end the two numbers must be the same.
out=${1:-families.out}
mkdir -p "$out"
awk '{c[$1]++} END{for(k in c){p=int((c[k]+149)/150); for(i=0;i<p;i++) print k,i,p}}' families.txt | sort -k1,1n -k2,2n |
  xargs -P "${JOBS:-4}" -L 1 sh -c 'FAMILIES=families.txt LIST=1 ./far "$1" "$2" "$3" > "$0/$1.$2"' "$out"
echo "families in the list: $(wc -l < families.txt)"
echo "families proved:      $(cat "$out"/* | grep '^[FB] ' | cut -d' ' -f2- | sort -u | wc -l)"
