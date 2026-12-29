"""Three more starts with 13 black squares from which the ant visits every square of the plane.

Each of them joins the walk of Aussiemini's start A for good. The proof uses Aussiemini's theorem about A
(https://github.com/Aussiemini/langton-spirals/tree/12c34c30c9c9baa342ccd21c76f43b71ae10e900/Cover13-17):
A visits every square, and the visits of double lap m at z are those of the first double lap at F(F(...F(z))), m times, where F
moves each coordinate by four towards the rectangle [-20,18) x [-16,16), and the first double lap has no visit in the fixed
rectangle. So after double lap 12 the ant of A never comes back to a square with both coordinates between -46 and 46.

What this file checks for a start N, with finite runs only:
1. At move a of A and move n of N the ant is on the same square with the same heading.
2. The squares where the two boards differ at that moment (D) are all within 46, and A doesn't visit them from move a until
   the end of double lap 12, so never again. Hence both ants make the same moves for ever, from there on.
3. Every square that A visits before move a and not afterwards is visited by N before move n. These squares are within 46 too.
   So N visits every square, because A does.
4. The largest number of visits: later visits are the same, so only the squares visited before the meeting can differ.
Written with Claude (Anthropic). MIT licence. Runs in a few seconds:  python3 thirteen.py
"""
from collections import Counter

CORE = [(-3, -2), (-4, -2), (-5, -1), (-3, 1), (-9, -6), (-8, -7), (-7, -8), (-6, -7), (-6, -6), (-3, 9), (9, -2)]
A = CORE + [(-1, 14), (-1, 15)]
NEW = [CORE + e for e in ([(2, 14), (1, 15)], [(1, 14), (-3, 14)], [(-1, 10), (-2, 10)])]
LAP0, LAP, GROWTH, LAPS, NEAR = 24409, 5224, 512, 13, 46  # double laps 0 to 12 of A, as in the proof of A
END = LAP0 + sum(LAP + GROWTH * m for m in range(LAPS))


def walk(black, moves):
    """positions with headings before each move, the board (set of black squares) before chosen moves on demand"""
    b, x, y, dx, dy, path = set(black), 0, 0, 0, 1, []
    for _ in range(moves):
        path.append((x, y, dx, dy))
        p = (x, y)
        if p in b:
            b.remove(p)
            dx, dy = -dy, dx
        else:
            b.add(p)
            dx, dy = dy, -dx
        x, y = x + dx, y + dy
    return path, b


def near(p):
    return max(abs(p[0]), abs(p[1])) <= NEAR


assert len(set(A)) == 13
pa, _ = walk(A, END)
for m in range(LAPS):  # the double laps begin where the proof of A says
    assert pa[LAP0 + sum(LAP + GROWTH * k for k in range(m))] == (33 + 4 * m, 6, 1, 0)
assert not any(-20 <= p[0] < 18 and -16 <= p[1] < 16 for p in pa[LAP0:LAP0 + LAP])  # nothing in the fixed rectangle
for N in NEW:
    assert len(set(N)) == 13
    pn, _ = walk(N, END + 2000)
    # the meeting: go back from a common stretch far along
    shift = next(s for s in range(-2000, 2000) if pn[60000 + s:60200 + s] == pa[60000:60200])
    a = 60000
    while pa[a - 1] == pn[a - 1 + shift]:
        a -= 1
    n = a + shift
    assert pa[a] == pn[n]
    before_a, before_n = Counter(p[:2] for p in pa[:a]), Counter(p[:2] for p in pn[:n])
    after = Counter(p[:2] for p in pa[a:])
    D = walk(A, a)[1] ^ walk(N, n)[1]
    assert all(near(p) for p in D) and not any(p in after for p in D)
    only = [p for p in before_a if p not in after]
    assert all(near(p) for p in before_a) and all(near(p) for p in before_n)
    assert all(p in before_n for p in only)
    # visits: near squares are finished after double lap 12, all others have the same number as in A
    total = Counter(before_n)
    total.update({p: k for p, k in after.items() if near(p)})
    allnear = [(x, y) for x in range(-NEAR, NEAR + 1) for y in range(-NEAR, NEAR + 1)]
    assert all(total[p] > 0 for p in allnear)
    top = max(total[p] for p in allnear)
    print("extra", N[11:], f"joins A: move {n} here is move {a} there; boards differ in {len(D)} squares; "
          f"visits near the start: 1 to {top}, {top} at {sorted(p for p in allnear if total[p] == top)}")
total = Counter(p[:2] for p in pa)
print("for comparison A:", max(total[p] for p in allnear), sorted(p for p in allnear if total[p] == 17))
print("all checks passed")
