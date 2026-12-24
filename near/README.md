# Up to four black squares near the ant

**Result.** Take any start with at most four black squares, all within 10 squares of the ant in each direction (a 21×21 box with the ant in the centre). The ant builds the period-104 highway and stays on it forever. That is 1,568,894,692 starts, with the ant facing north. The slowest is on the highway after exactly **353,829** moves.

**Check of an earlier result.** The same program ran every start with at most three black squares within 20 of the ant, 791,685,442 in all. Qunxing has [proved by computer](https://github.com/Mutsu-Saki-841/Langton-Highway) that three black squares at any distance lead to the highway, and publishes the exact slowest time for each radius. All 20 maxima from radius 1 to 20 agree with [that table](https://github.com/Mutsu-Saki-841/Langton-Highway/blob/main/volume-ii/triples/peaks/entry.txt).

These are computer-assisted results: an exhaustive C program with a certificate for every run. They are not checked in Lean. The three-square run does not replace Qunxing's proof, which covers squares at any distance.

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
- All 39 of Qunxing's record starts with three squares, up to radius 1,088, give the published time in this program's exact simulation.

## Prior work

Osaki's census covers every start with at most six black squares in the 11×11 box, so the four-square result is new only outside that box. For three squares, Qunxing's theorem is much stronger than the run here. We know of no earlier search of four squares in the 21×21 box.

The programs here were written with Claude (Anthropic).
