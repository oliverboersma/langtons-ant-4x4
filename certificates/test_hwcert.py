#!/usr/bin/env python3
"""Tests for hwcert.py: examples pass, damaged certificates are refused."""
import glob
import json
import os
import random

import hwcert

here = os.path.dirname(os.path.abspath(__file__))


def refused(d):
    try:
        hwcert.check(d)
    except hwcert.Bad:
        return True
    return False


files = sorted(glob.glob(os.path.join(here, "examples", "*.json")))
assert files
for name in files:
    with open(name, encoding="utf-8") as f:
        good = json.load(f)
    n = good["T"]
    assert hwcert.check(good) == n, name
    for later in (n + 1, n + 57, n + 1000):          # any later T works too
        assert hwcert.check({**good, "T": later}) == n
    flip = [[-good["shift"][0], good["shift"][1]], [0, 0], [4, 4], [2], None]
    for change in [{"T": n - 1}, {"T": n - 104}, {"T": -1}, {"T": True}, {"T": None},
                   {"heading": 4}, {"ant": [0]}, {"black": good["black"] + [[9, 9], [9, 9]]}]:
        assert refused({**good, **change}), (name, change)
    for v in flip:
        assert refused({**good, "shift": v}), (name, v)
    # a black square on the road ahead must be noticed
    path = [(*good["ant"], good["heading"])]
    hwcert.walk({tuple(p) for p in good["black"]}, path[0], n + 104 * 40, path)
    assert refused({**good, "black": good["black"] + [list(path[-1][:2])]}), name

rng = random.Random(1)
for _ in range(40):
    k = rng.randint(3, 8)
    start = {"ant": [rng.randrange(k), rng.randrange(k)], "heading": rng.randrange(4),
             "black": [[x, y] for x in range(k) for y in range(k) if rng.random() < .5]}
    hwcert.check(hwcert.make(start))
# This start never builds a highway (Peiyuan Cai, 24 December 2026).
cai = {"ant": [0, 0], "heading": 0, "black": [[-2, 1], [1, 9], [1, 11], [2, -11], [2, -3], [2, 0],
       [2, 11], [3, -10], [4, 10], [9, -2], [9, 4], [11, -1]]}
try:
    hwcert.make(cai, limit=300_000)
    raise SystemExit("a spiral got a certificate")
except hwcert.Bad:
    pass
print("all tests passed")
