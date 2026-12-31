# Ten black squares of a known start, and two more anywhere

Is there a start with only 12 black squares from which Langton's ant visits every square of the plane? Payden Miller found [one with 13](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/main/Thirteen), and Aussiemini [another one](https://github.com/Aussiemini/langton-spirals/tree/12c34c30c9c9baa342ccd21c76f43b71ae10e900/Cover13-17). Aussiemini also searched for 12 near both. This folder checks a part of that search that nobody had repeated, and goes further.

The ant starts at (0, 0) and faces north, x grows to the east and y to the north. White: turn right, black: turn left. Aussiemini's 13 squares are

    A = (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7) (-7,-8) (-6,-7) (-6,-6) (-3,9) (9,-2) (-1,14) (-1,15)

and Payden Miller's are

    M = (-3,-2) (-4,-2) (-5,-1) (-3,1) (-9,-6) (-8,-7) (-7,-8) (-6,-7) (-6,-6) (4,1) (-4,8) (2,9) (-2,8)

## Results

1. **Aussiemini's 53,746 families are right.** Keep the first ten squares of A (the file `core.txt`) and add two. Aussiemini settled this if one of the two is among 2,443 squares near the start. The other one may be anywhere, which gives 2,443 × 22 families in which it moves out without end. We get the same 2,443 squares and the same 53,746 families, and all of them end on the highway.
2. **The two squares may both be anywhere.** With these ten squares and any two more on the whole plane, the ant always ends on the highway. This was open.
3. **Any ten squares of A and any two more, anywhere:** the ant always ends on the highway, with one exception that Aussiemini had already found: the first nine squares with (9,-2), (4,1) and (0,6). It misses the squares (-3,3) and (-2,9). So **a start with 12 black squares from which the ant visits every square shares at most nine squares with A**, wherever its other squares are. Aussiemini had shown this for squares within 13 of the ant.
4. **Any eleven squares of A and any two more, anywhere:** the only starts without a highway are A itself and three others. In all three, (9,-2) and the first ten squares stay, and two squares take the place of (-1,14) and (-1,15):

   | Two other squares | Most visits to one square |
   |---|---|
   | (2,14) (1,15) | 17 |
   | (1,14) (-3,14) | 17 |
   | (-1,10) (-2,10) | 12 |

   **From each of these three the ant visits every square of the plane.** `thirteen.py` proves this from Aussiemini's theorem about A.
5. **Any ten squares of M and any two more, anywhere:** the only starts without a highway contain Payden Miller's start S with 11 black squares, which is the first nine squares with (4,1) and (0,6). [Its ant](https://github.com/nasqret/langton/issues/1#issuecomment-8112482108) never reaches the highway, but it misses (-3,3) and (-2,9). So **a start with 12 black squares from which the ant visits every square shares at most nine squares with M, or it is S with one more square.** Result 6 rules out the second case.
6. **S with one more square never visits every square**, wherever the extra square is. The ant of S walks on for ever in a spiral, and the extra square may be anywhere on its way.
   * `settle.cpp` takes the 2,683,030 squares that it reads before lap 201 of the spiral, up to 824 away from the start. With 2,681,406 of them the ant ends on the highway. With 1,623 it makes a detour, comes back to the walk of S and stays on it for ever. With (-5,-8) it makes a similar spiral of its own.
   * All squares further out belong to 22,354 families, in which the extra square moves outwards together with the spiral (`far.cpp`, `families.txt`). In every family the ant ends on the highway or comes back to S. `cover.cpp` checks that the families leave no square out.

   So we know every extra square on the way of S that doesn't lead to the highway. Bartosz Naskręcki's agent [found the pattern](https://github.com/nasqret/langton/issues/1#issuecomment-8176135712) among the squares within 552 of the ant and asked whether it goes on for ever. It does. There are six single squares, (-7,-9) (-5,-8) (-4,10) (1,12) (3,1) (5,-4), and eight rays, for k = 0, 1, 2, …:

       (-15-4k, -9-4k)   (-9-4k, 6+4k)   (4k, -9-4k)    (10+4k, 8+4k)
       (-8, -15-4k)      (10+4k, -2)     (-8, -14-4k)   (9+4k, -2)

   The second ray also has (-5,2) at its beginning. Our 1,624 exceptions up to lap 200 are the same squares, one by one, and further out the families that come back to S are exactly these eight rays.

   If the ant comes back to S or makes its own spiral, it misses (-3,3) or (-2,9). Together with result 5: **a start with 12 black squares from which the ant visits every square shares at most nine squares with M**, wherever its other squares are. Aussiemini had [searched a box](https://github.com/Aussiemini/langton-spirals/tree/12c34c30c9c9baa342ccd21c76f43b71ae10e900/Cover12) near the start before. Within 10 of the ant, both searches find the same 11 extra squares that the ant reads and that lead to no highway.
7. **Any eleven squares of M and any two more, anywhere:** the only starts without a highway are M itself and two others, with (7,-6) or (9,-2) in the place of (4,1). **From both the ant visits every square of the plane**, at most 12 times. `thirteen_m.py` proves this from what is known about M.

8. *(Draft: the last parts of this search are still running.)* **The nine squares that A and M share, and any three more, anywhere:** the only starts without a highway contain S. Result 6 covers these. So **a start with 12 black squares from which the ant visits every square doesn't contain these nine**, wherever its other three squares are. A and M show that four more squares can be enough.

   The search meets S itself, whose third extra square is settled by result 6, and six starts in which the ant reads the extra square before it has read both (4,1) and (0,6). The extra squares are (-7,-9), (-5,-8), (3,1), (5,-4), (-5,2) and (0,-9), all in the list of result 6.

   Aussiemini had [shown this](https://github.com/nasqret/langton/issues/1#issuecomment-8257113935) for the starts that also contain (7,-6), with a different argument, and Bartosz's agent [confirmed it](https://github.com/nasqret/langton/issues/1#issuecomment-8259379944). Our program agrees: with these ten squares and any two more, the ant always ends on the highway.

Results 1 to 8 are exhaustive computations in C++ and not Lean proofs. The theorem about A is Aussiemini's, proved with a program and confirmed by a [separate program of Bartosz Naskręcki's agent](https://github.com/nasqret/langton/issues/1#issuecomment-8153221388). That the ant of M visits every square is Payden Miller's theorem, proved in Lean. Bartosz's agent has [checked results 2 to 7 with programs of its own](https://github.com/nasqret/langton/issues/1#issuecomment-8176135712), result 6 for extra squares within 552 of the ant. Payden Miller has [checked result 6 at every distance](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/05a7fb8/Ant-Boersma-Crosscheck), see [below](#how-it-was-checked). For squares very far out, the other results rest on the programs here, which nobody has repeated yet. The five starts were new to them too. Result 8 is newer, and nobody else has checked it in full.

The programs and this text were written with Claude (Anthropic).

## How it works

`two_more.cpp` is the program of [`three-far/`](../three-far/README.md), with fixed black squares added and the check of the delay taken out. In short: a further black square makes no difference until the ant reads it. So the program follows the ant from the fixed squares, tries every square that it reads for the first time as the first extra square, and does the same again for the second one, and for result 8 for a third. On the highway these lists are endless, but regular: 22 lanes of squares. If the ant crosses two parallel diagonal lines in exactly the same way, the strip between them can be repeated any number of times, and that settles all distances in a lane at once. This is a different method from Aussiemini's, who follow how the difference between two boards moves on.

If a start doesn't reach the highway within 40 million moves or leaves the board of 4,160 × 4,160 squares, it is printed as `OPEN`. Anything else that the program can't settle stops it.

## The five starts that visit every square

From about move 7,500 on, the ant makes exactly the same moves as from A, on the same squares. `thirteen.py` goes back to the moment where the two walks meet. There the boards still differ, in 12, 12 and 222 squares. All of these are near the start, and Aussiemini's theorem says when the ant of A leaves that area for the last time. The program checks that it doesn't come to any of these squares between the meeting and that moment. So both ants go on in the same way for ever. It also checks that every square that A only visits before the meeting is visited by the other ant too.

`thirteen_m.py` does the same for the two starts near M. They meet the walk of M at its move 3,722, with 36 and 30 squares that differ. Here we also need to know when the ant of M leaves the area near the start for the last time. That follows from Aussiemini's `Check.py`, which treats M in the same way as A. We read that program but didn't run it. In a run of 60 million moves of our own, the ant of M was near the start for the last time at move 51,256, long before the end of double lap 12 at move 131,229.

## S with one more square

`settle.cpp` first shows that the walk of S goes on in the same way for ever. The board at the beginning of lap 61 is the board of lap 60 with one more strip of four rows or columns on each side, except near the diagonals, where the ant doesn't come at the strips. The ant crosses the two sides of each strip in exactly the same way. So the strip can be repeated, and every later lap is the one before with one more strip on each side. After that, each extra square is one finite computation: it ends when the ant is on a certain highway, or when it stands where the ant of S stands and the boards differ only in squares that the ant of S never visits again. The comments in the program give the argument in full.

### Squares further out

If the extra square lies far out, the ant leaves the spiral there and may run along the sides, the diagonals and the axes, or on highways through the empty regions in between. Some ants even fill a whole triangle with trips there and back. Seen from far away, these walks look the same from lap to lap, only larger. `far.cpp` proves this, one family of extra squares at a time.

It looks for **cuts**. Wherever the ant follows a long straight band, there is a block of lines that can be repeated: the ant crosses its first line and the first line after it in the same rows, in the same order and direction, every time that it walks along the band. The cuts split the walk into pieces, and in a later member of the family each piece has moved as a whole. The program checks that the pieces fit together at the cuts, that each piece finds the same colours at its new place, that no two different squares ever meet, for any number of repetitions, and that the final highway still leaves everything else behind.

Two things make it harder. In a triangle that is filled with trips there and back, each trip is a bit shorter than the one before, so a whole block of trips is repeated, with one more strip across the trips in each copy. And in a few families a highway later runs across such a triangle. Then the walk is split at the end of the triangle, and the board at that moment is described first. The comment at the top of the program gives the argument step by step.

`cover.cpp` then only counts squares: every square of laps 200 to 247 belongs to a family, and from there on the families repeat, so every later lap is covered too.

## How it was checked

* **The same program without fixed squares** gives exactly the numbers of `three-far/` for two squares: 1,923,258 single cases, 41,888 families in the last step and 23,741 settled at once.
* **It finds what is known.** For each of the 78 sets of eleven squares of A it finds A again. For the first nine squares with (9,-2) it finds Aussiemini's exception. For each of the 78 sets of eleven squares of M it finds M again, and it finds S.
* **A plain simulator.** `check.cpp` shares no code with the program and tests result 2. It ran all 344,865 pairs of extra squares within 14 of the ant. All end on the highway, and in the 202,042 cases where the ant reads both squares, `two_more` had settled exactly this pair. For 40 random first squares, many of them far out on the highway, it looked up 15,999 pairs, 14,128 of them with a square more than 200 away. None was missing. The same test with another set of ten squares of A looked up 16,000 more pairs, and none was missing either.
* **Nine squares and three more.** There are 1,034,476 choices, single or in families, for the first two extra squares, split into 2,000 parts. The third square was then tried in @@SINGLE@@ single cases and @@FAM@@ families.
  * `test_far.h` tests that no third square is left out. For a sample of the first two squares, near and far, a plain simulation lists the squares that the ant reads next, and each must be among those that the program settled. It looked up 7,285,368 sets of three, 3,970,792 of them with a square more than 200 away. None was missing. With one in 50 families left out on purpose, 25,986 of 1,302,973 were missing.
  * `plain3.cpp` shares no code with the program. It ran 344,800 random sets of three, 75,961 of them with a square more than 200 away. All end on the highway.
  * From result 6 a plain simulation predicts which starts the search has to print: S and the six above. It printed exactly these.
* **S with one more square.** `spiral.cpp` is a plain simulation without the argument about the spiral. For the 73,274 squares that the ant of S reads in its first 300,000 moves it finds 257 that don't reach the highway in 40 million moves. These are the same number as in `settle.cpp`: 256 that come back to S, and (-5,-8). With a rule for coming back that is too strict, or a wrong highway speed, `settle.cpp` leaves cases open, and with a strip in the wrong place it stops.
* **S with a square far out.** The program for the list (`far.cpp`) and its result were tested in three ways.
  * `predict.cpp` is a plain simulation. For 251 families of all types and steps, among them the 18 that need two stages, `far` predicted on which lane the final highway of the next two members lies. All 501 predictions that fit on the board were right. With the steps halved on purpose, 163 of 460 were wrong.
  * We put nine mistakes into `far.cpp`, one at a time: another start, a wrong shift, a wrong number of copies, a block that is one line too narrow, a wrong move of the extra square, a strip in the wrong place, and three mistakes between the two stages. In each case the program stopped or refused every family that it was given.
  * With 1,000 random families left out, `cover.cpp` finds 18,214 squares that are missing. It also notices when only the family of (25,-827) is left out.
* **Payden Miller's check of result 6.** Miller and OpenAI Codex [compared it](https://github.com/LiftoffLumberjack/langtons-ant-verification/tree/05a7fb8/Ant-Boersma-Crosscheck) with their own study of S and found no disagreement. With their own programs they confirmed all 2,681,406 highways up to lap 200, proved in a different way that the families leave no square out, and tested the predictions for the families on about 100,000 squares. All 46,413 progressions of squares that were still open in their study are in our families. For the argument that a family goes on for ever they ran `far.cpp` again, so that part still rests on this program. They also found that `far.cpp` printed some numbers that were never set, for directions that aren't used. That didn't affect the results and is repaired.
* **Control.** With about one in 50 families left out on purpose, 232 of 15,999 pairs were missing.

## What it rests on

* Crossings of two lines are compared by 64-bit hashes, not move by move. A false match is extremely unlikely, but it is not excluded by proof.
* The tests with the plain simulator are samples, except for the pairs near the start.
* Result 8 needs result 6 for the starts that contain S.
* The first three starts depend on Aussiemini's theorem, the two near M on Payden Miller's theorem and on Aussiemini's description of the double laps of M.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o two_more two_more.cpp
BOX=20 BEFORE=18824 ./two_more core.txt 2 1 0      # result 1, about 3 minutes
./two_more core.txt 2 1 0                          # result 2, about 4 minutes
python3 cores.py A 10 cores                        # writes the 286 sets for result 3; A 11, M 10 and M 11 for the others
                                                   # results 3 and 5 take hours on four cores
seq 0 285 | xargs -P 4 -I{} sh -c './two_more cores/{}.txt 2 1 0 > cores/{}.out'
cat cores/*.out | grep OPEN
seq 0 1999 | xargs -P 4 -I{} sh -c './two_more nine.txt 3 2000 {} > nine.{}.out'
cat nine.*.out | grep OPEN                         # result 8, @@HOURS@@ hours on four cores
python3 thirteen.py                                # the three starts near A, a second
python3 thirteen_m.py                              # the two starts near M, a second
g++ -O3 -march=native -std=c++17 -o settle settle.cpp
seq 0 4095 | xargs -P 4 -I{} ./settle 200 {} 4096  # result 6 up to lap 200, about 25 minutes on four cores
g++ -DWW=3600 -O3 -march=native -std=c++17 -o far far.cpp
sh families.sh                                     # result 6 further out: proves families.txt again, about 14 minutes on four cores
g++ -O2 -std=c++17 -o cover cover.cpp
./cover 200 200 < families.txt                     # the families leave no square out, a few seconds
g++ -O3 -march=native -std=c++17 -o predict predict.cpp
grep '^202 ' families.txt > some.txt               # the plain test of a few families
PREDICT=1 FAMILIES=some.txt ./far 202 0 1 | grep '^P ' | ./predict 0 1
g++ -O3 -march=native -std=c++17 -o spiral spiral.cpp
seq 0 5 | xargs -P 4 -I{} ./spiral 300000 {} 6     # the plain check near the start, about 3 minutes in total
```

The test with the plain simulator:

```bash
g++ -O3 -std=c++17 -o check check.cpp
COVER=cover.bin ./two_more core.txt 2 1 0
./check core.txt cover.bin box 9 0 1               # every pair within 9 of the ant
./check core.txt cover.bin far 40 1 0              # random pairs, most of them far away
```

The tests of result 8, each for a minute or two:

```bash
g++ -O3 -march=native -std=c++17 -w -DTEST_FAR -o test_far two_more.cpp
DD=1 LIM=55 ./test_far nine.txt 3 300 5            # one of the first two squares far out; DD=0 neither or DD=2 both
DD=1 LIM=55 DROP=50 ./test_far nine.txt 3 300 5    # the control, with one in 50 families left out
g++ -O3 -march=native -std=c++17 -o plain3 plain3.cpp
./plain3 nine.txt 60 1                             # random sets of three
```
