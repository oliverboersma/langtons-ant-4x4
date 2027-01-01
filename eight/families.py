"""Writes all 73 combinations of the two families in README.md: 7 starts with nine black squares, 34 with ten and 32 with eleven.
Written with Claude (Anthropic).  MIT licence.
    python3 families.py > all.txt"""
from itertools import product

I = ([[(-2, 1), (3, 4), (4, 4), (5, 5), (4, 7), (5, 8)]],
     [[(2, 7)], [(3, 8), (4, 8)], [(0, 6), (0, 7)]],
     [[(4, 11), (3, 14)], [(7, 11), (6, 11)], [(5, 10), (5, 14)], [(5, 10), (5, 9), (6, 9)], [(5, 10), (5, 11), (6, 11)],
      [(5, 10), (4, 12), (5, 12)], [(5, 12), (5, 14), (7, 13)], [(2, 11), (2, 14), (3, 14)], [(2, 11), (2, 12), (3, 14)],
      [(3, 14), (6, 19), (9, 15)], [(5, 12), (6, 15), (7, 16)]])
II = ([[(-1, 1), (-2, -2), (-1, 3), (6, 0), (9, 2)]],
      [[(-2, -4)], [(-2, -6)]],
      [[(5, -8)], [(5, -10), (6, -10)]],
      [[(-7, -1), (-11, -1)], [(-8, -2), (-11, -3)], [(-11, -1), (-10, 1), (-9, -1)], [(-9, 0), (-8, -2), (-8, 0)],
       [(-11, -4), (-11, -3), (-8, -4)], [(-11, -3), (-9, -4), (-8, -4)], [(-12, -5), (-11, -3), (-8, -4)],
       [(-9, -1), (-8, 0), (-7, -1)], [(-9, -2), (-9, -1), (-7, -1)], [(-13, 1), (-12, 0), (-9, -1)]])

for name, family in ('I', I), ('II', II):
    for choice in product(*(enumerate(groups, 1) for groups in family)):
        start = sorted(p for _, group in choice for p in group)
        print('_'.join([name] + [str(i) for i, _ in choice[1:]]), *(v for p in start for v in p))
