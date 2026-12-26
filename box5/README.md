# Every 5×5 start, with the ant anywhere

**Result.** Take any start in which the ant and all black cells fit in one 5×5 square, with any position and heading of the ant. The ant builds the period-104 highway and stays on it forever. That is 25 positions × 4 headings × 2^25 colourings = 3,355,443,200 starts up to translation. The slowest one is on the highway after exactly **351,374** moves.

This is a computer-assisted result: an exhaustive C program with a certificate for every case.

**What is proved in Lean.** The result above, including the exact maximum of 351,374 moves, is also a Lean theorem, checked by a separate program that is proved correct (see [`lean/`](../lean/README.md)). The rest of this page, including the slowest start for each ant position, is **not** proved in Lean. It rests on the C search.

## Why it takes minutes and not hours

- **Only first exits matter.** While the ant is still inside the square, each move turns one start of the family into another start of the same family. The ant's path is unbounded, so it leaves the square at some point. At its first exit all black cells are still inside. After a rotation, the ant stands just above one of the 5 columns, facing north. So 5 × 2^25 = 167,772,160 states cover all 3,355,443,200 starts.
- **Colours are chosen late.** A cell stays undecided until the ant first reads it. Starts that differ only in unread cells are handled together. This leaves 140,661,919 runs.

## The certificate

The blank-grid highway is proved in [`PROOF.md`](../PROOF.md). For each of its 104 phases, the program lists every cell the ant will ever read again, with the colour it will find there. If a state agrees with that list, up to translation and rotation, its future is the highway's future. Cells never touched are white, so only the part of the list near the touched region has to be looked up.

## Slowest start for each ant position

Ant facing north, x to the right, y up. The number at a position is the largest exact onset over all 2^25 colourings.

| y \ x | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| **4** | 231,811 | 218,568 | 273,821 | 231,824 | 233,236 |
| **3** | 273,820 | 233,230 | 233,231 | 231,817 | 233,223 |
| **2** | 219,673 | 273,822 | 233,232 | 233,233 | 231,823 |
| **1** | 273,824 | 233,234 | 231,822 | 273,823 | 233,235 |
| **0** | **351,374** | 218,071 | 234,449 | 233,237 | 273,825 |

Many entries differ by a few moves because they lie on the same path. The slowest start, with the ant (A) in the corner on a black cell and 16 black cells in total:

```
. # . # .
. . # # #
# . # # #
# . # # #
A # . . #
```

Its certificate is [`box5-slowest.json`](../certificates/examples/box5-slowest.json).

## Checks

- The colourings covered by all runs add up to exactly 5 × 2^25, with none unresolved.
- On the 4×4 square, the same programs give 152,597, the exact worst case proved in Lean, at the same ant position.
- The centre entry, 233,232, is the maximum found in earlier 5×5 searches (see below).
- `sweep/sweep.c`, with only its box size and input changed, gives the same exact onset for all 25 starts in the table. It also certified 1,000,000 random 5×5 starts, 40,000 for each position. To repeat the 25 starts, from the top folder:

  ```sh
  python3 make_extra_checks.py       # writes box5/sweep_box5.c
  gcc -O2 -w -o box5/sweep_box5 box5/sweep_box5.c
  grep '^P' box5/slowest.txt | awk '{print $2,$3,$5}' | box5/sweep_box5 | awk '{print $1,$2,$5,$3}' > onsets.txt
  grep '^P' box5/slowest.txt | cut -d' ' -f2- | diff - onsets.txt && echo all agree
  ```
- Kenichi Osaki's [GPU checker](https://github.com/To-marigi/langton-exit-checker), a separate program that uses the same reduction to first exits, gives the same slowest time for all 25 positions.

## Prior work

- [evanmack45](https://github.com/evanmack45/langtons-ant-highway) (September 2026), [Mira's Ant](https://github.com/prestonericson7-lang/miras-ant) (November 2026) and [To-marigi](https://github.com/To-marigi/langtons-ant-highway) (December 2026) each ran every 5×5 colouring with the ant at the centre.
- [Mira's Ant](https://github.com/prestonericson7-lang/miras-ant) and [whosedreams](https://github.com/elder-plinius/V3R1T4S/pull/613) (October 2026) each ran every colouring of a 6×6 square for one ant position near its centre. Those two squares contain the 5×5 squares for 6 of the 25 positions: (2,2) and its neighbours (1,1), (1,2), (2,1), (3,1), (3,2).
- We know of no earlier search for the other 19 positions.
- Mira's README also suggests choosing colours only when the ant reads them.

**Later:** Kenichi Osaki has [run every start in a 6×6 square](https://github.com/To-marigi/langtons-ant-highway/tree/f3af007/box6_all) (26 December 2026), with the same reduction to first exits. All of them reach the highway, the slowest after 500,148 moves.

## Run it

```sh
sh run.sh 2        # 2 = number of cores; about 33 minutes
```

The programs here and in [`certificates/`](../certificates) were written with Claude (Anthropic).
