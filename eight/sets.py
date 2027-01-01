"""Writes every set of K squares of a known start with nine black squares, each set once.  Written with Claude (Anthropic).  MIT licence.
    python3 sets.py 6 six        writes six/0.txt, six/1.txt, ...: 505 sets
    python3 sets.py 7 seven      232 sets"""
import os
import sys
from itertools import combinations


def nines():
    for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nines.txt')):
        name, *n = line.split()
        n = list(map(int, n))
        yield name, frozenset(zip(n[::2], n[1::2]))


if __name__ == '__main__':
    k, folder = int(sys.argv[1]), sys.argv[2]
    sets = sorted({c for _, s in nines() for c in combinations(sorted(s), k)})
    os.makedirs(folder, exist_ok=True)
    for i, c in enumerate(sets):
        with open(f'{folder}/{i}.txt', 'w') as f:
            f.writelines(f'{x} {y}\n' for x, y in c)
    print(len(sets), 'sets of', k)
