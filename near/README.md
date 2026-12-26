# Up to four black squares near the ant

**Result.** Take any start with at most four black squares, all within 10 squares of the ant in each direction (a 21×21 box with the ant in the centre). The ant builds the period-104 highway and stays on it forever. That is 1,568,894,692 starts, with the ant facing north. The slowest is on the highway after exactly **353,829** moves.

**Check of an earlier result.** The same program ran every start with at most three black squares within 20 of the ant, 791,685,442 in all. Qunxing has [proved by computer](https://github.com/Mutsu-Saki-841/Langton-Highway) that three black squares at any distance lead to the highway, and publishes the exact slowest time for each radius. All 20 maxima from radius 1 to 20 agree with [that table](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/triples/peaks/entry.txt).

Both results come from an exhaustive C program with a certificate for every run. The four-square result, with its exact maximum of 353,829 moves, is now also [proved in Lean](../lean/README.md#up-to-four-black-squares-near-the-ant). The three-square run and the maxima for the smaller radii in the table below are not. The three-square run does not replace Qunxing's proof, which covers squares at any distance.

## Slowest starts with up to four squares

Ant at (0, 0) facing north, x to the east, y to the north. Only radii where the maximum grows are listed.

| Radius | Moves until the highway | Black squares |
|---:|---:|---|
| 1 | 41,983 | (0,0), (-1,1), (-1,-1), (0,1) |
| 2 | 105,903 | (-1,-2), (0,-2), (2,1), (-1,2) |
| 3 | 147,338 | (-1,1), (-3,-1), (-2,-3), (0,1) |
| 4 | 149,266 | (2,2), (-3,1), (-3,0), (-2,-4) |
| 5 | 215,129 | (-2,-3), (-1,-5), (1,-5), (3,4) |
| 6 | 234,881 | (0,3), (-2,2), (1,-4), (6,-6) |
| 7 | 285,906 | (-3,-4), (-1,-5), (-5,-7), (-6,-1) |
| 9 | 346,567 | (3,6), (6,7), (9,-8), (7,-8) |
| 10 | 353,829 | (-7,7), (8,-3), (9,-10), (-10,-10) |

## How it works

- **Tree of first contacts.** A square of the box stays undecided until the ant reads it. Then the run splits: the square is white, or it is black and uses up one of the allowed black squares. After the last one, everything unread is white.
- **Coverage.** Each run stands for a known number of starts, namely all ways to add the remaining black squares on squares the ant never reads. These numbers must add up to the number of subsets of the box with at most 3 or 4 squares, and they do, exactly.
- **Certificate.** As in [`box5/`](../box5/README.md): a run ends when the state agrees, on every square the ant will still read, with the blank-grid highway proved in [`PROOF.md`](../PROOF.md).

## Checks

- The slowest four-square start at each radius from 1 to 10 gets the same exact time from [`hwcert.py`](../certificates/hwcert.py), a separate Python program.
- For four squares within 5 of the ant, Kenichi Osaki's [census of the 11×11 box](https://github.com/To-marigi/langtons-ant-highway) has the same slowest time. It reports 215,130 where this table has 215,129, because it counts one move more throughout.
- For four squares within 6 of the ant, his later [census of the 13×13 box](https://github.com/To-marigi/langtons-ant-highway/tree/ba4ad42/box13_k6) has the same slowest time, 234,881. For three squares it has 173,538, the same as our three-square run.
- All 39 of Qunxing's record starts with three squares, up to radius 1,088, give the published time in this program's exact simulation. To repeat this, from the top folder:

  ```sh
  python3 make_extra_checks.py       # writes near/one.c: near.c with larger tables, for single starts
  gcc -O3 -march=native -w -o near/one near/one.c
  curl -O https://raw.githubusercontent.com/Mutsu-Saki-841/Langton-Highway/main/volume-ii/triples/peaks/entry.txt
  awk 'NF>7{print 3,$3,$4,$5,$6,$7,$8}' entry.txt | near/one > times.txt
  awk 'NF>7{print $2}' entry.txt | diff - times.txt && echo all agree
  ```

## Prior work

Osaki's censuses cover every start with at most six black squares in the [11×11 box](https://github.com/To-marigi/langtons-ant-highway) and, since 25 December 2026, in the [13×13 box](https://github.com/To-marigi/langtons-ant-highway/tree/ba4ad42/box13_k6): 30,697,042,546 starts, the slowest on the highway after 422,491 moves. The 13×13 census came after the run here, but it goes further inside its box. So the four-square result now adds only the starts with a black square 7 to 10 squares from the ant. Osaki has also run every start with at most [seven](https://github.com/To-marigi/langtons-ant-highway/tree/ad51637/box11_k7) in the 11×11 box (67,191,221,230 starts, at most 440,236 moves), and with at most [nine](https://github.com/To-marigi/langtons-ant-highway/tree/ad51637/box9_k9) in the 9×9 box (296,881,218,694 starts, at most 455,518 moves). All of them reach the highway. For three squares, Qunxing's theorem is much stronger than the run here. We know of no earlier search of four squares in the 21×21 box.

The programs here were written with Claude (Anthropic).
