# At most three black squares, at any distance: an independent check

**Result.** If at most three squares are black at the start, at any distance from the ant and from each other, the ant ends up on the period-104 highway. Let the ant start at (0, 0), and let R be the largest coordinate of a black square, ignoring signs. Write J(R) for the longest possible delay when all black squares are within R. It is known exactly for every R:

* From R = 1,089 on, J(R) = 504,386 + 33,580 · ⌊(R − 399) / 46⌋ moves.
* Below that, J(R) goes up in 39 steps, listed [at the end](#the-steps-below-r--1089).

Here the delay is the first move from which the turns repeat every 104 moves for ever. A simpler bound that follows for all R is 730 R + 631,910 moves. It is reached once, at R = 178.

Qunxing [published all of this first](https://github.com/Mutsu-Saki-841/Langton-Highway), with a computer proof. This folder confirms it with a separate program and no shared code. It is an exhaustive C++ computation, not a Lean proof.

The program and this text were written with Claude (Anthropic).

## The full run

All 1,200 jobs finished on 28 December 2026, and every job reported success. No start took longer than the formula allows. All 39 steps were reached, and so was the endless part.

| Kind of case, three squares | Settled |
|---|---|
| Single sets | 2,962,681,575 |
| Families with one free distance | 144,751,940 |
| Families with two free distances | 2,341,758 |
| Families with three free distances | 13,759 |

The delay was compared with the formula for each of these sets and families, and for those with fewer squares: 2,967,183,538 checks of single sets and 147,198,896 of families. (Every job repeats the few cases with at most one square. A family that couldn't be compared as a whole was split, which happened 348 times.) The families overlap, so these are not counts of different starts. The jobs split 1,556,016 pairs and families of pairs between them, and `total.py` checks that each one was handled exactly once, and that no settled case skipped the delay check. The numbers for each job are in [`results.tsv`](results.tsv).

## How it works

**Only first contacts matter.** Run the ant with some squares black. A further black square makes no difference until the ant reads it. So the program starts with an empty board and lists every square the ant reads for the first time. Each of those is a possible first black square. For each choice it runs again and lists the squares read for the first time after that contact, and so on up to three. A black square that is never read can be left out.

**A highway makes these lists endless, but regular.** Once on the highway, the ant reads 22 new squares every 104 moves, forever. So the squares along it come in 22 lanes, each with a free distance n.

**One run can settle a whole family.** Take two parallel diagonal lines with no black square between them. Suppose the ant crosses both in exactly the same way: at the same places, in the same directions, in the same order. Then the strip between them can be taken out, or repeated any number of times, and the rest of the run stays the same. If the final highway stays on one side of the strip, the ant reaches the highway at all those distances too. The program looks for such a strip and runs the finitely many smaller distances one by one.

* The strip can be long. In the hardest cases the ant works its way out along its own old trail, and the pattern repeats only after many steps of the distance. The distances then have to be split by remainder, into up to 60 classes, and each class gets its own strip.
* With two or three free distances the strips are repeated one after the other. The program checks that they don't interfere.

**The delay.** Every strip that is put in adds the same number of moves, so in a family the latest possible start of the highway grows by a fixed amount per step of each distance. R grows too. The formula J(R) is a staircase, so the program looks for a straight line that stays below the staircase and above the delays of the whole family. For R it uses one coordinate, or an average of two or three, since R is at least as large as any of these. From R = 1,089 on, the staircase itself repeats: 46 further out it is 33,580 higher. There a family that moves along with one coordinate can be compared exactly, with finitely many cases. If neither works, the smallest members are split off and looked at one by one.

For a single set the program compares J(R) with the move at which the highway was certified. If that isn't smaller, it works out the exact start.

**The formula is reached.** That no start is later than J(R) only makes J(R) a bound. So the program also notes every step at which some set, with exactly that R, starts at exactly J(R) moves. Below R = 1,089 these are single sets. From there on it is one endless family: black squares at (−1089 − 46n, −1070 − 46n), (−1068 − 46n, −1079 − 46n) and (−21, 38). For every n ≥ 0 its delay is exactly the formula at R = 1,089 + 46n, which is where each new step begins.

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
* **The delay, against simulation.** `test_delay.h` simulates random members of the families and compares the exact start with the prediction. An earlier version of this test simulated about 7,300 members, and this one 1,172. With the program as it is now, one such test simulated 760 members, of which 729 started exactly as predicted. None of all these started later than predicted.
* **The delay, with a wrong formula.** `LOWER=k` lowers step number k of the formula by a single move, counting from 0 at R = 0. With the step at R = 178 lowered (`LOWER=22`, job 1079), the program stops at black squares (−149, −130), (−151, −141) and (−178, −119), which start after exactly 761,850 moves. `LOWER=40` lowers the whole endless part, and with that job 109 stops at the first member of the endless family.
* **The steps, by a plain simulator.** `starts.cpp` shares no code with the program. It runs one set for each of the 39 steps, and nine members of the endless family up to R = 3,159. All 48 start exactly where the formula says.
* **The comparison with the staircase.** In 20,000 random lines the program's lowest distance to the staircase was right each time. Of 53,020 random families that it accepted, none had a member above the formula when their members were tried one by one. (This test isn't in the folder.)
* **Two squares.** The same method gives 506 families of pairs with two free distances. Qunxing's table also has 506.

## What it rests on

* Crossings of two lines are compared by 64-bit hashes, not move by move. A false match is extremely unlikely, but it is not excluded by proof.
* The brute-force test covers small radii only, and the tests far away are samples. Beyond that, the argument above and the program have to be right.
* Nobody else has reviewed this program yet.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o three_far three_far.cpp
mkdir -p out
seq 0 1199 | xargs -P 4 -I{} sh -c './three_far 3 1200 {} 1 16 > out/{}.txt'   # about 45 core-hours
python3 total.py out 1200                                                     # adds up and checks the jobs
```

The jobs were run three times, and all three settled exactly the same number of sets and families in every job. The first run, on 26 December, checked only that every start reaches the highway. The second, on 27 December, also checked the bound 730 R + 631,910. The third checked the exact formula. `results.tsv` is from the third run.

The program here is slightly newer than the one that did the third run. When it reports the endless family it now asks for more: that no other coordinate can overtake the one that gives R. The family passes this too, and nothing else in the computation changed. It gave the same output on the full computation for two squares and on three of the 1,200 jobs, among them the one with the endless family.

The record sets with the plain simulator:

```bash
g++ -O2 -std=c++17 -o starts starts.cpp && ./starts
```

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

## The steps below R = 1,089

The longest delay for each R is the entry of the last step not beyond R.

| R | Delay | R | Delay | R | Delay |
|---|---|---|---|---|---|
| 0 | 9,978 | 20 | 357,650 | 1,043 | 974,506 |
| 1 | 41,982 | 29 | 370,138 | 1,068 | 975,178 |
| 2 | 49,695 | 34 | 388,532 | 1,070 | 976,010 |
| 3 | 85,742 | 35 | 394,580 | 1,072 | 976,842 |
| 4 | 117,521 | 39 | 408,838 | 1,074 | 977,674 |
| 5 | 161,285 | 40 | 452,471 | 1,076 | 978,506 |
| 6 | 173,538 | 85 | 513,453 | 1,078 | 979,338 |
| 7 | 185,768 | 117 | 522,474 | 1,080 | 980,170 |
| 8 | 191,561 | 178 | 761,850 | 1,082 | 981,002 |
| 9 | 219,366 | 366 | 766,069 | 1,084 | 981,834 |
| 10 | 237,885 | 374 | 852,059 | 1,086 | 982,666 |
| 12 | 271,003 | 426 | 866,067 | 1,088 | 983,498 |
| 16 | 284,829 | 474 | 903,435 |  |  |
| 17 | 313,588 | 476 | 970,254 |  |  |

R = 0 is the case with at most the ant's own square black. The empty board gives 9,977, and a black square under the ant gives 9,978.
