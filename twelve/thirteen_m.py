"""Two more starts with 13 black squares near Payden Miller's start M from which the ant visits every square of the plane.

The argument is the one of thirteen.py, with M in the place of A. What it uses about M is published by others:
Payden Miller proved that the ant of M visits every square
(https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen), and Aussiemini's Check.py
(https://github.com/Aussiemini/langton-spirals/tree/12c34c30c9c9baa342ccd21c76f43b71ae10e900/Cover13-17) that the visits of
double lap m at z are those of the first double lap at F(F(...F(z))), m times, with the same F as for A. So after double lap 12
the ant of M never comes back to a square with both coordinates between -46 and 46.
Written with Claude (Anthropic). MIT licence. Runs in a few seconds:  python3 thirteen_m.py
"""
from collections import Counter

STAY = [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6), (-4, 8), (2, 9), (-2, 8)]
M = STAY + [(4, 1)]
LAP0, LAP, GROWTH, LAPS, NEAR = 23381, 5224, 512, 13, 46  # double laps 0 to 12 of M
START = [LAP0 + sum(LAP + GROWTH * k for k in range(m)) for m in range(LAPS + 1)]


def walk(black, moves):
    """positions with headings before each move, and the set of black squares after the last one"""
    b, x, y, dx, dy, path = set(black), 0, 0, 0, 1, []
    for _ in range(moves):
        path.append((x, y, dx, dy))
        dx, dy = (-dy, dx) if (x, y) in b else (dy, -dx)
        b ^= {(x, y)}
        x, y = x + dx, y + dy
    return path, b


def near(p):
    return max(abs(p[0]), abs(p[1])) <= NEAR


box = [(x, y) for x in range(-NEAR, NEAR + 1) for y in range(-NEAR, NEAR + 1)]
pm, _ = walk(M, START[LAPS])
assert all(pm[START[m]] == (33 + 4 * m, 6, 1, 0) for m in range(LAPS))
assert not any(-20 <= p[0] < 18 and -16 <= p[1] < 16 for p in pm[START[0]:START[1]])  # nothing in the fixed rectangle
visits = Counter(p[:2] for p in pm)
print("M: visits near the start", min(visits[p] for p in box), "to", max(visits[p] for p in box))
for other in [(7, -6)], [(9, -2)]:
    new = STAY + other
    assert len(set(new)) == 13 and set(new) != set(M)
    pn, _ = walk(new, START[LAPS] + 2000)
    # the meeting: go back from a common stretch far along
    shift = next(s for s in range(-2000, 2000) if pn[60000 + s:60200 + s] == pm[60000:60200])
    m = 60000
    while pm[m - 1] == pn[m - 1 + shift]:
        m -= 1
    n = m + shift
    assert pm[m] == pn[n]
    before_m, before_n = Counter(p[:2] for p in pm[:m]), Counter(p[:2] for p in pn[:n])
    after = Counter(p[:2] for p in pm[m:])
    differ = walk(M, m)[1] ^ walk(new, n)[1]
    assert all(near(p) and p not in after for p in differ)  # so both ants make the same moves for ever
    assert all(near(p) for p in before_m) and all(near(p) for p in before_n)
    assert all(p in before_n for p in before_m if p not in after)  # so the new ant visits all that the ant of M visits
    total = {p: before_n[p] + after[p] for p in box}
    assert min(total.values()) > 0
    print("with", other, f"in the place of (4,1): move {n} here is move {m} of M; boards differ in {len(differ)} squares;",
          f"visits near the start {min(total.values())} to {max(total.values())}, at the origin {total[0, 0]}")
print("all checks passed")
