# At most three black squares, at any distance: an independent check

**Result.** If at most three squares are black at the start, at any distance from the ant and from each other, the ant ends up on the period-104 highway.

Qunxing [published this theorem first](https://github.com/Mutsu-Saki-841/Langton-Highway), with a computer proof and with an exact formula for the longest delay. This folder confirms the first part, that every such start reaches the highway, with a separate program and no shared code. **It does not check the delay formula.** It is an exhaustive C++ computation, not a Lean proof.

The program and this text were written with Claude (Anthropic).

## The full run

All 1,200 jobs finished without an error, on 26 December 2026.

| Kind of case, three squares | Settled |
|---|---|
| Single sets | 2,962,681,575 |
| Families with one free distance | 144,751,940 |
| Families with two free distances | 2,341,758 |
| Families with three free distances | 13,759 |

The families overlap, so these are not counts of different starts. The jobs split 1,556,016 pairs and families of pairs between them, and `total.py` checks that each one was handled exactly once. The numbers for each job are in [`results.tsv`](results.tsv).

## How it works

**Only first contacts matter.** Run the ant with some squares black. A further black square makes no difference until the ant reads it. So the program starts with an empty board and lists every square the ant reads for the first time. Each of those is a possible first black square. For each choice it runs again and lists the squares read for the first time after that contact, and so on up to three. A black square that is never read can be left out.

**A highway makes these lists endless, but regular.** Once on the highway, the ant reads 22 new squares every 104 moves, forever. So the squares along it come in 22 lanes, each with a free distance n.

**One run can settle a whole family.** Take two parallel diagonal lines with no black square between them. Suppose the ant crosses both in exactly the same way: at the same places, in the same directions, in the same order. Then the strip between them can be taken out, or repeated any number of times, and the rest of the run stays the same. If the final highway stays on one side of the strip, the ant reaches the highway at all those distances too. The program looks for such a strip and runs the finitely many smaller distances one by one.

* The strip can be long. In the hardest cases the ant works its way out along its own old trail, and the pattern repeats only after many steps of the distance. The distances then have to be split by remainder, into up to 60 classes, and each class gets its own strip.
* With two or three free distances the strips are repeated one after the other. The program checks that they don't interfere.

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
* **Two squares.** The same method gives 506 families of pairs with two free distances. Qunxing's table also has 506.

## What it rests on

* Crossings of two lines are compared by 64-bit hashes, not move by move. A false match is extremely unlikely, but it is not excluded by proof.
* The brute-force test covers small radii only. Beyond that, the argument above and the program have to be right.
* Nobody else has reviewed this program yet.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o three_far three_far.cpp
mkdir -p out
seq 0 1199 | xargs -P 4 -I{} sh -c './three_far 3 1200 {} 1 16 > out/{}.txt'   # about 32 core-hours
python3 total.py out 1200                                                     # adds up and checks the jobs
```

`three_far.cpp` is a reformatted copy, with a reading guide, of the program that did the run. It gave the same output on the four jobs compared (5, 10, 100 and 500), and passed the four small brute-force tests again. The two lane tests were done with the version that did the run. While the run was going, one check was removed that wrongly stopped 11 jobs: it demanded that all three squares are read, which the argument doesn't need. Those 11 jobs were run again.

The brute-force test for one first square:

```bash
g++ -O3 -march=native -std=c++17 -w -o brute brute.cpp
RM=26 L1=300 OUT=sets.bin ./three_far 3 1 0 1 16 && ./brute 26 300 0 sets.bin
```
