#!/usr/bin/env python3
"""
Computer-assisted proof that Langton's ant, started on an all-white grid,
builds the highway forever, plus the exact step at which the highway starts.

Conventions (same as the original ant.py):
  * x grows to the right, y grows DOWNWARD; the ant starts at (0, 0) facing up.
  * Headings: 0 = up, 1 = right, 2 = down, 3 = left.
  * On a white cell turn right (d+1), on a black cell turn left (d-1);
    flip the cell; move one cell forward.
  * S_n = (x, y, d) is the state after n moves (S_0 = (0, 0, up)); d is the
    direction of the last move.

The certificate (see PROOF.md for the full argument)
-----------------------------------------------------
Take a time T, a period P, and let B_T be the (finite) set of black cells at time T.
Run P more steps and let
    v   = displacement of the ant over those P steps,
    f   = the linear functional f(c) = <c, v>   (so f(v) = |v|^2 > 0),
    L   = min f over the cells the ant stands on during those P steps,
    H_k = the half-plane { c : f(c) >= L + k*f(v) }   (H_1 = H_0 + v).
The certificate holds if
    (C1) the heading after the P steps equals the heading at T, and v != 0;
    (C2) B_{T+P} ∩ H_1  ==  (B_T ∩ H_0) + v.
((C0) "the ant stays in H_0 during the period" holds by the choice of L.)
If it holds, then for every k >= 0 the ant's moves during [T+kP, T+(k+1)P) are
the moves during [T, T+P) translated by k*v.  In particular S_{n+P} = S_n + v
for every n >= T, forever.  This is a proof, not a test: the induction only
ever needs the finitely many facts checked by certify().
"""

import sys

DX = (0, 1, 0, -1)
DY = (-1, 0, 1, 0)
HEADING = ("up", "right", "down", "left")


def step(x, y, d, black):
    """Apply one move to (x, y, d), mutating the black-cell set. Returns the new state."""
    c = (x, y)
    if c in black:
        d = (d - 1) % 4
        black.remove(c)
    else:
        d = (d + 1) % 4
        black.add(c)
    return x + DX[d], y + DY[d], d


def certify(state, black, P):
    """Check the period-P certificate at `state` with black-cell set `black`
    (not modified). Returns a dict describing the certificate, or None."""
    x0, y0, d0 = state
    b = set(black)
    x, y, d = state
    visited = []
    for _ in range(P):
        visited.append((x, y))
        x, y, d = step(x, y, d, b)
    v = (x - x0, y - y0)
    if d != d0 or v == (0, 0):                          # (C1)
        return None
    f = lambda c: c[0] * v[0] + c[1] * v[1]
    fv = f(v)
    L = min(f(c) for c in visited)                      # makes (C0) true
    before = {(cx + v[0], cy + v[1]) for (cx, cy) in black if f((cx, cy)) >= L}
    after = {c for c in b if f(c) >= L + fv}
    if before != after:                                 # (C2)
        return None
    return {
        "P": P, "v": v, "L": L, "f_of_ant": f((x0, y0)), "fv": fv,
        "black_in_H0": len(before), "black_total": len(black),
        "visited_cells": len(set(visited)),
    }


def minimal_period(word):
    """Smallest p dividing len(word) such that the cyclic word is p-periodic."""
    n = len(word)
    for p in range(1, n + 1):
        if n % p == 0 and all(word[i] == word[(i + p) % n] for i in range(n)):
            return p
    return n


def main():
    P = 104
    N = 12_000                      # simulate this far (well past the onset)

    # ---- pass 1: record S_0 .. S_N -------------------------------------------
    black = set()
    S = [(0, 0, 0)]
    for _ in range(N):
        S.append(step(*S[-1], black))

    # ---- pass 2: earliest T at which the certificate holds --------------------
    black = set()
    T_cert, cert, black_at_T = None, None, None
    for n in range(N - P):
        xn, yn, dn = S[n]
        xm, ym, dm = S[n + P]
        if dn == dm and (xm, ym) != (xn, yn):           # cheap pre-filter for (C1)
            c = certify(S[n], black, P)
            if c is not None:
                T_cert, cert, black_at_T = n, c, set(black)
                break
        step(*S[n], black)
    if T_cert is None:
        sys.exit("no certificate found up to N; increase N")

    v = cert["v"]
    print(f"Certificate found at T = {T_cert} (state after {T_cert} moves):")
    print(f"  ant at {S[T_cert][:2]}, heading {HEADING[S[T_cert][2]]}")
    print(f"  period P = {P}, displacement v = {v} per period")
    print(f"  half-plane H0 = {{ c : <c,v> >= {cert['L']} }}; the ant itself has <c,v> = "
          f"{cert['f_of_ant']}, <v,v> = {cert['fv']}")
    print(f"  black cells: {cert['black_total']} in total, {cert['black_in_H0']} inside H0 "
          f"(the highway's own trail); the ant touches {cert['visited_cells']} distinct cells per period")
    assert all(certify(S[T_cert], black_at_T, p) is None for p in range(1, P)), \
        "a shorter period also certifies?"

    # Sanity: the certificate's prediction agrees with the raw simulation up to N.
    for n in range(T_cert, N - P + 1):
        assert S[n + P] == (S[n][0] + v[0], S[n][1] + v[1], S[n][2])

    # ---- the exact onset of periodic motion -----------------------------------
    # By the certificate, S_{n+P} = S_n + v for all n >= T_cert. Walk backwards.
    def periodic_at(n):
        return S[n + P] == (S[n][0] + v[0], S[n][1] + v[1], S[n][2])
    n0 = T_cert
    while n0 > 0 and periodic_at(n0 - 1):
        n0 -= 1
    print()
    a, b = S[n0 - 1], S[n0 - 1 + P]
    what = "heading" if a[2] != b[2] else "position"
    print(f"Onset of the highway (proved): S_(n+{P}) = S_n + {v} for EVERY n >= {n0},")
    print(f"  and this fails at n = {n0 - 1} (the {what} differs: S_{n0-1} = {a}, S_{n0-1+P} = {b}).")
    print(f"  So the ant is on the highway after n moves exactly when n >= {n0}.")
    print(f"  Move directions: move m goes the same way as move m+{P} for all m >= {n0}, "
          f"but move {n0-1} goes {HEADING[a[2]]} while move {n0-1+P} goes {HEADING[b[2]]}.")
    print(f"  Turns (L/R) are periodic from move {n0 + 1} on, because the turn of move m "
          f"depends on the directions of moves m-1 and m.")
    print(f"  In ant.py's indexing (hist[t] = S_(t+1)) the onset is hist index {n0 - 1}.")

    moves = [S[n][2] for n in range(n0, n0 + P)]           # directions of moves n0 .. n0+P-1
    print(f"  minimal period of the move sequence: {minimal_period(moves)}")

    # ---- facts about the chaotic phase -----------------------------------------
    black = set()
    for n in range(n0):
        step(*S[n], black)
    xs = [s[0] for s in S[: n0 + 1]]
    ys = [s[1] for s in S[: n0 + 1]]
    print()
    print(f"At the onset (after {n0} moves): ant at {S[n0][:2]} heading {HEADING[S[n0][2]]}, "
          f"{len(black)} black cells")
    print(f"  ant positions S_0..S_{n0}: x in [{min(xs)}, {max(xs)}], y in [{min(ys)}, {max(ys)}]")

    turns = "".join("R" if (S[n + 1][2] - S[n][2]) % 4 == 1 else "L" for n in range(n0, n0 + P))
    print(f"  turn sequence of one highway period (moves {n0+1}..{n0+P}):")
    print(f"  {turns}")


if __name__ == "__main__":
    main()
