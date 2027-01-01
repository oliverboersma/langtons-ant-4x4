"""Adds up the outputs of a search and names the starts without a highway.  Written with Claude (Anthropic).  MIT licence.
    python3 total.py six         reads six/N.txt and six/N.out; an output that is missing or not finished is an error"""
import glob
import re
import sys
from collections import Counter
from sets import known

folder, found = sys.argv[1], Counter()
names = {s: n for file in ('nines.txt', 'tens.txt', 'new.txt', 'twelves.txt') for n, s in known(file)}
cases = families = sets = 0
for name in glob.glob(folder + '/*.txt'):
    fixed = {tuple(map(int, line.split())) for line in open(name)}
    text = open(name[:-3] + 'out').read()
    # a start with fewer squares is printed too, and then not continued
    starts = re.findall(r'^OPEN: fixed squares and (.*)(?:, \d+ moves|: no highway, further squares not tried)$', text, re.M)
    assert int(re.search(r'^open (\d+)$', text, re.M)[1]) == len(starts) == text.count('OPEN'), name
    for s in starts:
        found[frozenset(fixed | {tuple(map(int, p)) for p in re.findall(r'\((-?\d+),(-?\d+)\)', s)})] += 1
    m = re.search(r'^last square: single (\d+),.* families (\d+),', text, re.M)
    sets, cases, families = sets + 1, cases + int(m[1]), families + int(m[2])
print(f'{sets} sets; last square: {cases} single cases, {families} families; starts without a highway: {len(found)}')
for s, n in sorted(found.items(), key=lambda e: names.get(e[0], '')):
    smaller = [n for k, n in names.items() if k < s]
    print(names.get(s, 'contains ' + ' '.join(smaller) if smaller else 'NEW'), f'({len(s)} squares), found from {n} sets, a part of', sum(fixed <= s for fixed in
          ({tuple(map(int, line.split())) for line in open(f)} for f in glob.glob(folder + '/*.txt'))), 'sets:', *sorted(s))
