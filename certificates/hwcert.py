#!/usr/bin/env python3
"""Make and check highway certificates for Langton's ant (see FORMAT.md).

  python3 hwcert.py check FILE...        check certificates
  python3 hwcert.py make  BOARD.json     print a certificate for a board

Standard library only.
"""
import json
import sys

PERIOD = 104
STEP = ((0, 1), (1, 0), (0, -1), (-1, 0))        # north, east, south, west


class Bad(Exception):
    pass


def need(ok, why):
    if not ok:
        raise Bad(why)


def is_int(v):
    return isinstance(v, int) and not isinstance(v, bool)


def is_point(p):
    return isinstance(p, list) and len(p) == 2 and all(map(is_int, p))


def read_start(d):
    need(isinstance(d, dict), "not a JSON object")
    need(is_point(d.get("ant")), "ant must be [x, y]")
    need(is_int(d.get("heading")) and 0 <= d["heading"] <= 3, "heading must be 0, 1, 2 or 3")
    black = d.get("black")
    need(isinstance(black, list) and all(map(is_point, black)), "black must be a list of [x, y]")
    cells = {tuple(p) for p in black}
    need(len(cells) == len(black), "black lists a square twice")
    return tuple(d["ant"]), d["heading"], cells


def walk(board, state, steps, path):
    """Take steps, changing board in place; append each new state to path."""
    x, y, h = state
    for _ in range(steps):
        if (x, y) in board:
            board.remove((x, y))
            h = (h + 3) & 3
        else:
            board.add((x, y))
            h = (h + 1) & 3
        x += STEP[h][0]
        y += STEP[h][1]
        path.append((x, y, h))
    return x, y, h


def repeats(before, after, states, v):
    """The test of FORMAT.md. states: the ant's states S_T ... S_(T+104)."""
    if states[0][2] != states[-1][2]:
        return False
    dx, dy = v
    read = {(x, y) for x, y, _ in states[:-1]}
    low = min(x * dx + y * dy for x, y in read)

    def read_later(x, y):                        # in read, or read moved by v, 2v, 3v ...
        while x * dx + y * dy >= low:
            if (x, y) in read:
                return True
            x, y = x - dx, y - dy
        return False

    differ = before ^ {(x - dx, y - dy) for x, y in after}
    return not any(read_later(x, y) for x, y in differ)


def onset(path, t, v):
    """The least n from which every 104 moves repeat the last 104, moved by v."""
    n = t
    while n > 0:
        a, b = path[n - 1], path[n - 1 + PERIOD]
        if (a[0] + v[0], a[1] + v[1], a[2]) != b:
            break
        n -= 1
    return n


def is_shift(v):
    return is_point(v) and abs(v[0]) == 2 and abs(v[1]) == 2


def check(d):
    """Return the exact onset, or raise Bad."""
    ant, h, board = read_start(d)
    t, v = d.get("T"), d.get("shift")
    need(is_int(t) and t >= 0, "T must be a whole number")
    need(is_shift(v), "shift must be [2 or -2, 2 or -2]")
    path = [(*ant, h)]
    state = walk(board, path[0], t, path)
    before = set(board)
    end = walk(board, state, PERIOD, path)
    need([end[0] - state[0], end[1] - state[1]] == v, "the ant does not move by shift in 104 moves")
    need(repeats(before, board, path[t:], v), "the ant is not yet on the highway at T")
    return onset(path, t, v)


def make(d, limit=5_000_000):
    """The certificate with the least possible T."""
    ant, h, board = read_start(d)
    path = [(*ant, h)]
    state = path[0]
    for t in range(0, limit, PERIOD):
        end = walk(board, state, PERIOD, path)
        v = [end[0] - state[0], end[1] - state[1]]
        if end[2] == state[2] and is_shift(v):
            before = set(board)                  # undo the last 104 moves
            for x, y, _ in path[t:t + PERIOD]:
                before ^= {(x, y)}
            if repeats(before, board, path[t:], v):
                return {"ant": list(ant), "heading": h, "black": sorted(map(list, d["black"])),
                        "T": onset(path, t, v), "shift": v}
        state = end
    raise Bad(f"no certificate within {limit} steps")


def dump(c):
    return json.dumps(c, separators=(", ", ": "))


def main(args):
    if len(args) < 2 or args[0] not in ("check", "make"):
        sys.exit(__doc__)
    failed = False
    for name in args[1:]:
        try:
            with open(name, encoding="utf-8") as f:
                d = json.load(f)
            if args[0] == "make":
                print(dump(make(d)))
            else:
                print(f"{name}: OK, on the highway after {check(d):,} moves")
        except (Bad, OSError, ValueError) as e:
            print(f"{name}: FAILED: {e}", file=sys.stderr)
            failed = True
    sys.exit(failed)


if __name__ == "__main__":
    main(sys.argv[1:])
