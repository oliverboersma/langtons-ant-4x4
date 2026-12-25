# A shared format for highway certificates

A small JSON file that proves one start of Langton's ant builds the standard highway and stays on it forever. The checker recomputes everything, so nobody has to trust the program that wrote the file.

```json
{"ant": [0, 0], "heading": 0,
 "black": [[-2, 0], [-2, 3], [-1, 2], [0, 1], [0, 2], [0, 3], [1, 2]],
 "T": 152597, "shift": [-2, -2]}
```

`ant`, `heading` and `black` are the board format of the [atlas](https://nasqret.github.io/langton/), whose reader skips the other keys. So a certificate can be pasted into "Check a start" as it is. The choice of `T` and `shift` as the only additions is Baris Ari's, from the [open thread](https://github.com/nasqret/langton/issues/1).

| Field | Meaning |
|---|---|
| `T` | The number of moves already made when the certificate starts. Any T from the onset on is valid. |
| `shift` | How far the ant moves in the next 104 moves: [±2, ±2]. |

The onset is the least `T` from which the square, the direction on arrival and the colour all repeat. "Repeat" means every 104 moves, with the square moved by `shift`. The wording is Bartosz Naskręcki's. The checker compares only the square and the direction, because the colour then repeats too: it decides the next direction.

The exact onset is not stored. The checker works it out.

## Conventions

- x grows to the east, y to the **north**. Headings 0, 1, 2, 3 are north, east, south, west.
- White: turn right. Black: turn left. Then flip the square and step forward.
- Every square not listed in `black` is white.

[`PROOF.md`](../PROOF.md) and `highway_proof.py` use y growing **downward**. To convert, change the sign of every y, including the one in `shift`. Headings keep their names.

## The test

Let B be the black squares after T moves and B' those after T + 104 moves. Let F be the squares the ant reads during those 104 moves, and v the shift. The certificate is valid when

1. after the 104 moves the heading is the same as before and the ant has moved by v;
2. B and B' moved back by v agree on every square of F, F + v, F + 2v, and so on.

These are all the squares the ant will ever read again. Both boards are finite, so only finitely many squares need comparing.

**Why this is enough.** By (2), the second period finds the same colours as the first, moved by v. So it makes the same moves, and the argument repeats. A full proof is in Baris Ari's [`Proof.md`](https://github.com/barislabs/langtons-ant-highway-certificates/blob/main/Proof.md), which also shows that the condition is necessary. So the test passes at every T from the onset on, and at no earlier T.

**Difference from `PROOF.md`.** The test there compares a whole half-plane. It is also sound, but old debris next to the road can make it fail for a while after the onset. For Baris's example with onset 117,053, it still fails at T = 117053. This one passes.

## Use

```sh
python3 hwcert.py check examples/*.json     # check certificates, print the exact onset
python3 hwcert.py make board.json           # make one from a board, with the least T
python3 test_hwcert.py                      # tests
```

This format covers single starts. Families with a proof by induction, and starts that avoid the highway, need more than this.

`examples/baris-117053.json` is the start from [Baris Ari's repository](https://github.com/barislabs/langtons-ant-highway-certificates).
