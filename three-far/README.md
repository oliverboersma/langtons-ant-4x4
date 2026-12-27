# At most three black squares, at any distance: an independent check

**Result.** If at most three squares are black at the start, at any distance from the ant and from each other, the ant ends up on the period-104 highway. The highway starts after at most

> 730 R + 631,910 moves,

where the ant starts at (0, 0) and R is the largest coordinate of a black square, ignoring signs (0 for the empty board). The bound is reached: with black squares at (−149, −130), (−151, −141) and (−178, −119) the highway starts after exactly 761,850 moves, and R is 178.

Qunxing [published both parts first](https://github.com/Mutsu-Saki-841/Langton-Highway), with a computer proof. This folder confirms them with a separate program and no shared code. It is an exhaustive C++ computation, not a Lean proof. **It does not check Qunxing's exact formula for the longest delay at each R**, only this bound for all R.

The program and this text were written with Claude (Anthropic).

## The full run

All 1,200 jobs finished on 27 December 2026. Every job reported success, with the same bound.

| Kind of case, three squares | Settled |
|---|---|
| Single sets | 2,962,681,575 |
| Families with one free distance | 144,751,940 |
| Families with two free distances | 2,341,758 |
| Families with three free distances | 13,759 |

The delay was checked for each of these sets and families, and for those with fewer squares. That makes 2,967,183,190 checks of single sets and 147,198,896 of families, exactly as many as there were settled cases. (Every job repeats the few cases with at most one square.) The families overlap, so these are not counts of different starts. The jobs split 1,556,016 pairs and families of pairs between them, and `total.py` checks that each one was handled exactly once, and that no settled case skipped the delay check. The numbers for each job are in [`results.tsv`](results.tsv).

## How it works

**Only first contacts matter.** Run the ant with some squares black. A further black square makes no difference until the ant reads it. So the program starts with an empty board and lists every square the ant reads for the first time. Each of those is a possible first black square. For each choice it runs again and lists the squares read for the first time after that contact, and so on up to three. A black square that is never read can be left out.

**A highway makes these lists endless, but regular.** Once on the highway, the ant reads 22 new squares every 104 moves, forever. So the squares along it come in 22 lanes, each with a free distance n.

**One run can settle a whole family.** Take two parallel diagonal lines with no black square between them. Suppose the ant crosses both in exactly the same way: at the same places, in the same directions, in the same order. Then the strip between them can be taken out, or repeated any number of times, and the rest of the run stays the same. If the final highway stays on one side of the strip, the ant reaches the highway at all those distances too. The program looks for such a strip and runs the finitely many smaller distances one by one.

* The strip can be long. In the hardest cases the ant works its way out along its own old trail, and the pattern repeats only after many steps of the distance. The distances then have to be split by remainder, into up to 60 classes, and each class gets its own strip.
* With two or three free distances the strips are repeated one after the other. The program checks that they don't interfere.

**The delay.** Every strip that is put in adds the same number of moves, so in a family the latest possible start of the highway grows by a fixed amount per step of each distance. R grows too. The program checks that the bound holds for the smallest member and that it grows at least as fast as the delay in every direction, which settles the whole family. For R it uses one coordinate, or an average of two or three, since R is at least as large as any of these. For a single set it compares the bound with the move at which the highway was certified, and works out the exact start only if that isn't enough. That was needed once in the whole run, for the three squares above.

**Certificates.** Each run ends when the ant is in a known phase of the highway and every square the highway will still read, until it is clear of everything visited, has the right colour.

If the program can't settle something, it stops with a message. It never skips a case silently.

## How it was checked

* **Against brute force.** `brute.cpp` lists, with its own simulation, every set of three squares that can be read in turn within a small radius. The program covered all of them:

| First black square | Radius | Sets by brute force | Missing |
|---|---|---|---|
| Four squares near the start (numbers 40, 300, 900, 1300) | 26 | 868,287 | 0 |
| One lane of the highway (lane 0) | 56 | 1,361,014 | 0 |
| The lane where the ant turns back along its own trail (lane 19) | 56 | 33,867,120 | 0 |

* **Far away.** `far.cpp` simulated 8,000 random sets of three squares with a plain simulator. In 7,912 of them a square was more than 200 away. All reached the highway.
* **Far away, coverage.** `test_far.h` walks random pairs of far-apart black squares with a plain simulation, and looks up every possible third square among the cases the program settled. Of 1,714,348 sets, 1,413,335 of them with a square more than 200 away, none was missing. As a control, the test was repeated with about one in 50 families left out on purpose, and then 27,283 of 1,218,975 sets were missing. This covers 55 families of pairs, a small sample.
* **The delay, against simulation.** `test_delay.h` simulates random members of the families and compares the exact start with the prediction. An earlier version of this test simulated about 7,300 members, and this one 1,172. None started later than predicted, and over 90% started exactly as predicted.
* **The delay, with a wrong bound.** With 631,909 in place of 631,910, the job that holds the three squares above stops at exactly those squares. The program also gives the same start as Qunxing for all 39 published record starts.
* **Two squares.** The same method gives 506 families of pairs with two free distances. Qunxing's table also has 506.

## What it rests on

* Crossings of two lines are compared by 64-bit hashes, not move by move. A false match is extremely unlikely, but it is not excluded by proof.
* The brute-force test covers small radii only, and the tests far away are samples. Beyond that, the argument above and the program have to be right.
* Nobody else has reviewed this program yet.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o three_far three_far.cpp
mkdir -p out
seq 0 1199 | xargs -P 4 -I{} sh -c './three_far 3 1200 {} 1 16 > out/{}.txt'   # about 41 core-hours
python3 total.py out 1200                                                     # adds up and checks the jobs
```

The jobs were run twice. The first run, on 26 December, checked only that every start reaches the highway. The second run also checked the delay, and settled exactly the same number of sets and families in every job. `results.tsv` is from the second run.

In the second run, job 612 first stopped at a family that the delay check couldn't settle: its three squares move in three different directions, and the check only used averages of two coordinates. The family is far below the bound. Averages of three were added, job 612 was run again, and so were all jobs not yet started: 397 jobs in total. The other 803 had already passed without the addition, or were running and passed. The program here is the later version with more comments, options and the two tests; it gave the same output on two small jobs and on the full computation for two squares.

The two random tests:

```bash
g++ -O3 -march=native -std=c++17 -w -DTEST_FAR -o test_far three_far.cpp
LIM=80 DD=1 ./test_far 3 300 5 1 16      # DD: number of free distances of the pair; DROP=50 is the control
g++ -O3 -march=native -std=c++17 -w -DTEST_DELAY -o test_delay three_far.cpp
SEED=5 ./test_delay 3 20000 77 1 16
```

The brute-force test for one first square:

```bash
g++ -O3 -march=native -std=c++17 -w -o brute brute.cpp
RM=26 L1=300 OUT=sets.bin ./three_far 3 1 0 1 16 && ./brute 26 300 0 sets.bin
```
