"""Writes every set of K squares of a known start, each set once.  Written with Claude (Anthropic).  MIT licence.
    python3 sets.py 6 six        for the seven starts with nine black squares: six/0.txt, six/1.txt, ..., 505 sets
    python3 sets.py 7 seven      232 sets
    python3 sets.py 9 cai9 Cai   for Peiyuan Cai's start with twelve: 220 sets
    python3 sets.py 10 cai10 Cai 66 sets
    python3 sets.py 6 ten6 tens  for the 21 starts with ten: 3,234 sets
    python3 sets.py 8 ten8 tens  831 sets
    python3 sets.py 8 new8 new   for the new starts with ten: 1,273 sets"""
import os
import sys
from itertools import combinations


def known(file):
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), file)):
        name, *n = line.split()
        n = list(map(int, n))
        yield name, frozenset(zip(n[::2], n[1::2]))


if __name__ == '__main__':
    k, folder = int(sys.argv[1]), sys.argv[2]
    which = sys.argv[3] if len(sys.argv) > 3 else 'nines'
    starts = [s for n, s in known('twelves.txt' if which == 'Cai' else which + '.txt') if which in (n, 'nines', 'tens') or which == 'new' and len(s) == 10]
    sets = sorted({c for s in starts for c in combinations(sorted(s), k)})
    os.makedirs(folder, exist_ok=True)
    for i, c in enumerate(sets):
        with open(f'{folder}/{i}.txt', 'w') as f:
            f.writelines(f'{x} {y}\n' for x, y in c)
    print(len(sets), 'sets of', k)
