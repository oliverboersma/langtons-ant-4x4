"""Proves that the ant never reaches a highway, by a finite check: from some move on it walks a growing spiral.
Written with Claude (Anthropic).  MIT licence.  The argument is in README.md, section "Why the new starts never reach the highway".
    python3 spiral.py new.txt        every start in the file; prints PROVED or NOT PROVED for each
Method: Benjamin Gundersen's folding induction in offroad-ant's form with double laps, see README.md.  No code is shared with their programs."""
import sys
from sets import known

DX, DY = (0, 1, 0, -1), (1, 0, -1, 0)


class No(Exception):
    pass


def need(c, why):
    if not c:
        raise No(why)


def walk(b, x, y, h, moves):
    """Moves the ant on the set b of black squares, which it changes.  Returns the turns (1: black, left) and the squares it reads."""
    turns, read = bytearray(), []
    for _ in range(moves):
        p = x, y
        c = p in b
        if c:
            b.remove(p)
            h = (h + 3) % 4
        else:
            b.add(p)
            h = (h + 1) % 4
        turns.append(c)
        read.append(p)
        x, y = x + DX[h], y + DY[h]
    return bytes(turns), read, (x, y, h)


def trace(word, x, y, h):
    """The squares of a walk with the given turns, and where it ends."""
    read = []
    for c in word:
        read.append((x, y))
        h = (h + (3 if c else 1)) % 4
        x, y = x + DX[h], y + DY[h]
    return read, (x, y, h)


def propose(turns, after):
    """Splits the turns after move `after` into long runs of a word of 32 turns and the words between them, and finds how many runs make
    up a double lap.  Only a proposal: prove() checks everything."""
    runs, i = [], after
    while i < len(turns):
        if turns[i] != turns[i - 32]:
            i += 1
            continue
        j = i
        while j < len(turns) and turns[j] == turns[j - 32]:
            j += 1
        if j - i >= 64 and j < len(turns):
            runs.append((i - 32, j))         # turns[i - 32:j] repeats every 32
        i = j + 1
    runs = runs[1:]
    for n in range(1, 41):
        for first in range(n):
            r = runs[first:first + 2 * n + 1]
            if len(r) < 2 * n + 1:
                break
            parts = []
            for k in range(n):
                (s, e), (s2, e2) = r[k], r[k + n]
                grow = (e2 - s2) - (e - s)
                word, word2 = turns[e:r[k + 1][0]], turns[e2:r[k + n + 1][0]]
                if grow < 0 or grow % 32 or word != word2 or turns[s:s + 32] != turns[s2:s2 + 32] or r[k + 1][0] < e or r[k + n + 1][0] < e2:
                    break
                c, rest = divmod(e - s, 32)
                parts.append((turns[s:s + 32], c, grow // 32, turns[e - rest:e] + word))
            else:
                if parts[0][2]:
                    yield r[0][0], parts
    return


def labels(parts, m, x, y, h):
    """Each letter of the pattern of lap m with the squares where it is read, as a box (x from, x to, y from, y to) in steps of 4."""
    out = []
    for v, a, k, w in parts:
        n = a + k * m
        read, (x2, y2, h2) = trace(v, x, y, h)
        dx, dy = x2 - x, y2 - y
        need(h2 == h and sorted((abs(dx), abs(dy))) == [0, 4], 'a repeated word does not carry the ant 4 squares straight on')
        need(n >= 1, 'an empty run')
        for p, q in read:
            p2, q2 = p + dx * (n - 1), q + dy * (n - 1)
            out.append((min(p, p2), max(p, p2), min(q, q2), max(q, q2)))
        read, (x, y, h) = trace(w, x + dx * n, y + dy * n, h)
        out.extend((p, p, q, q) for p, q in read)
    return out, (x, y, h)


def fold(v, band):
    """Squares with lo <= v <= hi stay, all others move 4 towards them."""
    lo, hi = band
    return v + 4 if v < lo else v - 4 if v > hi else v


def unfold(a, b, band):
    """The numbers that fold to one of a, a+4, ..., b.  They are again in steps of 4; returns the first and the last."""
    hit = [v for u in {a, b} for v in (u - 4, u, u + 4) if fold(v, band) == u]
    return min(hit), max(hit)


def find_band(before, after):
    """The central band in one coordinate: every letter of the second lap is read exactly where its squares fold to those of the first."""
    pairs = {(b, a) for b, a in zip(before, after)}
    marks = sorted({v for b, _ in pairs for v in b})
    for lo in range(marks[0] - 4, marks[-1] + 5):
        for hi in range(lo + 3, lo + 60):
            if all(unfold(*b, (lo, hi)) == a for b, a in pairs):
                return lo, hi
    raise No('no band')


def prove(start, moves, after):
    turns, _, _ = walk(set(start), 0, 0, 0, moves)
    for t0, parts in propose(turns, after):
        q = [b''.join(v * (a + k * m) + w for v, a, k, w in parts) for m in (0, 1)]
        # 1. the ant walks laps 0 and 1 as the pattern says
        b0 = set(start)
        _, _, pose0 = walk(b0, 0, 0, 0, t0)
        b1 = set(b0)
        got, read0, pose1 = walk(b1, *pose0, len(q[0]))
        need(got == q[0], 'lap 0')
        b2 = set(b1)
        got, _, pose2 = walk(b2, *pose1, len(q[1]))
        need(got == q[1], 'lap 1')
        # 2. lap 2 would start as far from lap 1 as that did from lap 0, and in the same direction
        need(pose0[2] == pose1[2] == pose2[2] and all(pose2[i] - pose1[i] == pose1[i] - pose0[i] for i in (0, 1)), 'the laps do not move on evenly')
        # 3. each letter is read in lap 1 exactly at the squares that fold to those where it is read in lap 0
        l0, end0 = labels(parts, 0, *pose0)
        l1, end1 = labels(parts, 1, *pose1)
        need(end0 == pose1 and end1 == pose2, 'the pattern ends elsewhere')
        bx = find_band([p[:2] for p in l0], [p[:2] for p in l1])
        by = find_band([p[2:] for p in l0], [p[2:] for p in l1])
        # 4. the board before lap 1 is the unfolded board before lap 0, but for squares that are never read
        unfolded = {(x + i, y + j) for x, y in b0 for i in (-4, 0, 4) for j in (-4, 0, 4) if (fold(x + i, bx), fold(y + j, by)) == (x, y)}
        other, new = set(), b1 ^ unfolded
        differ = len(new)
        while new:
            new = {(fold(x, bx), fold(y, by)) for x, y in new} - other
            other |= new
        need(not other & set(read0), 'a square that differs is read')
        # 5. the first run grows and is followed by a turn that breaks it
        v, a, k, w = parts[0]
        need(k >= 1 and any(c != v[i % 32] for i, c in enumerate(w)), 'the first run does not end')
        return f'PROVED: spiral from move {t0}, double lap of {len(q[0])} moves, then {len(q[1]) - len(q[0])} more each time, {len(parts)} runs, {differ} squares differ'
    raise No('no spiral found')


if __name__ == '__main__':
    bad = 0
    for name, s in known(sys.argv[1]):
        for after in (4000, 20000, 100000):
            try:
                result = prove(s, 20 * after, after)
                break
            except No as e:
                result = f'NOT PROVED: {e}'
        bad += result.startswith('NOT')
        print(name, f'({len(s)} squares)', result, flush=True)
    sys.exit(bad > 0)
