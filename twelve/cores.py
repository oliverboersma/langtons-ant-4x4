"""Write all sets of K squares of the start A or M to DIR/0.txt, DIR/1.txt, ...   python3 cores.py A|M K DIR"""
import os
import sys
from itertools import combinations

NINE = [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6)]
START = {"A": NINE + [(-3, 9), (9, -2), (-1, 14), (-1, 15)],  # Aussiemini
         "M": NINE + [(4, 1), (-4, 8), (2, 9), (-2, 8)]}  # Payden Miller
name, k, folder = sys.argv[1], int(sys.argv[2]), sys.argv[3]
os.makedirs(folder, exist_ok=True)
for i, squares in enumerate(combinations(START[name], k)):
    with open(f"{folder}/{i}.txt", "w") as f:
        f.writelines(f"{x} {y}\n" for x, y in squares)
print(i + 1, "sets")
