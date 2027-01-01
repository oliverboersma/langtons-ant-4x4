# Eight black squares near the known starts with nine and ten, and eleven near Cai's twelve

How few black squares are enough to keep Langton's ant off the highway? The smallest known starts have nine, and up to four are never enough. So [the answer is between 5 and 9](https://nasqret.github.io/langton/). This folder looks for a start with eight black squares near the seven known starts with nine and [the 21 published starts with ten](#the-21-starts-with-ten-squares). It also settles the open question about Peiyuan Cai's start with twelve: [what happens if three of its squares are taken away and two are added?](#peiyuan-cais-twelve-squares)

The ant starts at (0, 0) and faces north, x grows to the east and y to the north. White: turn right, black: turn left. The known starts with nine (`nines.txt`) are

| Name | Black squares | Found by |
|---|---|---|
| 9 | (-2,1) (3,4) (4,4) (5,5) (4,7) (5,8) (2,7) (4,11) (3,14) | Bartosz Naskręcki |
| 9b | (-2,1) (3,4) (4,4) (5,5) (4,7) (7,11) (6,11) (5,8) (2,7) | Henrique Balieiro |
| 9c | (-2,1) (3,4) (4,4) (5,5) (4,7) (5,10) (5,8) (2,7) (5,14) | Henrique Balieiro |
| 9d | (-1,1) (-2,-2) (-1,3) (6,0) (9,2) (5,-8) (-2,-4) (-7,-1) (-11,-1) | Bartosz Naskręcki |
| 9e | (-1,1) (-2,-2) (-1,3) (6,0) (9,2) (5,-8) (-2,-6) (-7,-1) (-11,-1) | Bartosz Naskręcki |
| 9f | (-1,1) (-2,-2) (-1,3) (6,0) (9,2) (5,-8) (-2,-4) (-8,-2) (-11,-3) | Bartosz Naskręcki |
| 9g | (-1,1) (-2,-2) (-1,3) (6,0) (9,2) (5,-8) (-2,-6) (-8,-2) (-11,-3) | Bartosz Naskręcki |

## Results

1. **Keep any six squares of one of these starts and add up to two more, anywhere on the plane:** the ant always ends on the highway. So **a start with at most eight black squares that avoids the highway shares at most five squares with each of the seven.**
2. **Keep any seven squares and add up to two more, anywhere:** the only starts without a highway are the seven themselves. So **any other start with nine black squares that avoids the highway shares at most six squares with each of the seven.**

Here the ant always starts at (0, 0) and faces north. If a start is moved or turned together with its ant, move and turn it back before you count the shared squares.

This doesn't show that eight squares aren't enough. It only shows that such a start, if there is one, isn't close to one that we know.

Results 1 to 5 are exhaustive computations in C++ and not Lean proofs. Nobody else has checked them yet.

### What was known

* Aussiemini [showed](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285) that a start with eight squares that avoids the highway shares at most **six** squares with each of 9, 9b and 9c. Baris Ari [checked this](https://github.com/barislabs/langtons-ant-highway-certificates/tree/main/nines), and Bartosz Naskręcki's agent repeated a large part. Result 1 lowers six to five, and holds for all seven starts.
* cyj-hashtag [tried](https://github.com/nasqret/langton/issues/1#issuecomment-8111445930) the first four squares of 9d to 9g with every four others that the ant reads by step 5,100, within a square of 64 × 64. All of these starts reach the highway. That search has fewer fixed squares, but the other four are limited. Here the other two aren't.
* Henrique Balieiro [searched](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/0f800d63a9d4305bd7c0290d707642234ae13b97/searches/README.md) in the same way from the first four squares of many known starts.
* Kenichi Osaki ran all starts with up to nine squares in small boxes around the ant.

## Peiyuan Cai's twelve squares

[Cai's start](https://github.com/Peiyuan-Cai/langton-ant-spiral-12) was the first with twelve black squares that avoids the highway:

    (-2,1) (1,9) (1,11) (2,-11) (2,-3) (2,0) (2,11) (3,-10) (4,10) (9,-2) (9,4) (11,-1)

3. **Take away any three of these squares and add up to two others, anywhere on the plane:** the ant always ends on the highway. So **a start with at most eleven black squares that avoids the highway shares at most eight squares with Cai's.** This was open.
4. **Take away any two and add up to two others, anywhere:** the only starts without a highway are Cai's and seven others, all published by [offroad-ant](https://github.com/gtjmpaamgdgtpdj/langton-ant-97/blob/29acc9d28a57d60777e49ed20ca3408441240432/README.md#notes-that-may-help) (`twelves.txt`). So any other start with twelve that avoids the highway shares at most nine squares with Cai's.

   | Without | With |
   |---|---|
   | (2,-11) | (2,7) |
   | (11,-1) | (16,-3) |
   | (1,11) (2,11) | (1,21) (2,16) |
   | (1,11) (2,11) | (2,16) (6,22) |
   | (1,11) (2,11) | (2,16) (10,20) |
   | (2,-11) (3,-10) | (4,-12) (5,-12) |
   | (2,11) (4,10) | (3,12) (4,11) |

Again the ant starts at (0, 0) and faces north. It was known that taking two away and adding one, or three and one, always leads to the highway. For three away and two added, Baris Ari had proved it for [two](https://github.com/barislabs/langtons-ant-highway-certificates/tree/main/window) [large groups](https://github.com/barislabs/langtons-ant-highway-certificates/blob/main/pairs/README.md) of starts, in which both new squares lie far out on the highway.

## The 21 starts with ten squares

Bartosz Naskręcki's page [lists](https://github.com/nasqret/langton/blob/a46a528/data/ten.json) 21 starts with ten black squares that avoid the highway: 17 by Henrique Balieiro, two by offroad-ant and two by blueprint202609 (`tens.txt`, in the order of that list). None of them contains one of the seven starts with nine.

5. **Keep any six squares of one of these starts and add up to two more, anywhere on the plane:** the ant always ends on the highway. So **a start with at most eight black squares that avoids the highway shares at most five squares with each of the 21 too.**

### New starts with ten squares

The search with eight squares of a known start and two others also found starts with ten squares that are not in the list (`new.txt`). The search isn't finished yet.

| Name | Black squares |
|---|---|
| new10_1 | (-2,1) (3,4) (3,8) (4,4) (4,7) (4,8) (5,5) (5,8) (6,11) (7,11) |
| new10_2 | (-2,1) (3,4) (3,8) (3,14) (4,4) (4,7) (4,8) (4,11) (5,5) (5,8) |
| new10_3 | (-2,1) (2,7) (3,4) (4,4) (4,7) (5,5) (5,8) (5,10) (5,11) (6,11) |
| new10_4 | (-2,1) (2,7) (3,4) (4,4) (4,7) (4,12) (5,5) (5,8) (5,10) (5,12) |

None of them contains one of the seven starts with nine, and all ten squares are needed: without any one of them, the ant reaches the highway.

## Why the new starts never reach the highway

`spiral.py` proves it with a finite check, the same way as for the known starts. From some move on, the ant walks around in a growing square spiral. It goes around twice before the pattern repeats (a double lap). Each side is a word of 32 turns that carries the ant 4 squares straight on, repeated again and again, and the corners are fixed words. In each double lap some sides have one or more repetitions more than in the one before.

Let f be the map that leaves a central band of columns and of rows in place and moves everything outside 4 squares towards it. The program checks that

1. the ant walks double laps 0 and 1 as the pattern says,
2. the double laps start in the same direction and at equal distances from each other,
3. each turn of the pattern happens in double lap 1 exactly on the squares that f takes to its squares in double lap 0,
4. a square z has the same colour before double lap 1 as f(z) had before double lap 0, except for finitely many squares; and no matter how often f is applied to these, they never land on a square that is read in double lap 0,
5. the first side gets longer every time, and a turn that breaks its pattern follows.

Then the same holds for every later double lap. By 1 to 3, the squares of each turn in double lap m+1 are those that f takes to its squares in double lap m. So z is read as often as f(z) was, by the same turns in the same order. It starts with the same colour, so the turns are the same too. The exceptions from 4 stay the same squares, and they are never read. By 5, the turns never become periodic: if they did, a side longer than the period and 32 more turns would go on for ever. So the ant never reaches a highway of any period.

This is Benjamin Gundersen's folding induction in [offroad-ant's](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) form with double laps, which Peiyuan Cai and [Bartosz Naskręcki](https://github.com/nasqret/langton/blob/a46a528/tools/fold.py) explain. The program is new and shares no code with theirs. It proves all 7 + 21 + 8 known starts in this folder as well. It refuses the 40 starts that are left when one square is taken away from a new one (they reach the highway), and 32 starts with an extra square far out that the spiral only meets later.

## How it works

The seven starts with nine have 505 different sets of six squares and 232 different sets of seven. Cai's start has 220 sets of nine squares and 66 of ten. The 21 starts with ten have 3,234 different sets of six and 831 of eight. For each of them [`two_more.cpp`](../twelve/two_more.cpp) from `twelve/` tries every two further squares. A square makes no difference until the ant reads it, so the program only has to try the squares that the ant reads. On the highway these go on for ever, but regularly, and it settles all distances in a lane at once. See [there](../twelve/README.md#how-it-works) for the method, its checks and [what it rests on](../twelve/README.md#what-it-rests-on).

| | Sets | Last square: single cases | Last square: families | Time on one core |
|---|---|---|---|---|
| Six squares and two more | 505 | 550,245,794 | 12,077,648 | 4.1 hours |
| Seven squares and two more | 232 | 241,462,938 | 5,354,096 | 1.8 hours |
| Nine squares of Cai's start and two more | 220 | 290,495,827 | 6,197,730 | 2.2 hours |
| Ten squares of Cai's start and two more | 66 | 93,718,297 | 2,005,366 | 0.8 hours |
| Six squares of a start with ten and two more | 3,234 | 4,036,101,395 | 84,472,454 | 30 hours |

## How it was checked

* **It finds what is known.** Each of the seven starts contains 36 sets of seven squares. The search found each start from all 36, and nothing else. Of the published starts with twelve, eight share ten or more squares with Cai's, counting Cai's own. The search found each of them from every set of ten that it contains (66, 11 or 1), and nothing else.
* **A plain simulator with random squares.** `plain2.cpp` shares no code with the search. For each of the 505 sets of six it ran 3,000 random pairs of extra squares, 1,515,000 in total, 107,662 of them with a square more than 200 away. All end on the highway. So do 278,400 random pairs for the sets of seven, 660,000 for the 220 sets of nine, and 396,000 for the 66 sets of ten.
* **Is a pair left out?** For seven of the 505 sets, [`check.cpp`](../twelve/check.cpp) from `twelve/` compared the pairs that the search settled with a plain simulator.
  * It ran all 442,332 pairs within 9 of the ant. All end on the highway, and in the 282,601 cases where the ant reads both squares, the search had settled exactly this pair.
  * It looked up 111,999 pairs with random first squares, 100,607 of them with a square more than 200 away. None was missing.
  * As a control, about one in 50 families was left out on purpose for one of the sets. Then 217 of 16,000 pairs were missing.
  * The same comparison for two of the 220 sets of nine: 126,381 pairs within 9 of the ant, 93,140 of them with both squares read, and 32,000 random pairs. None was missing.
  * The same comparison for six of the sets from starts with ten: 381,278 pairs within 9 of the ant, 236,846 of them with both squares read, and 111,600 random pairs. None was missing. In the control, 359 of 16,000 were.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o two_more ../twelve/two_more.cpp
python3 sets.py 6 six                              # six/0.txt to six/504.txt
python3 sets.py 7 seven                            # seven/0.txt to seven/231.txt
python3 sets.py 9 cai9 Cai                         # cai9/0.txt to cai9/219.txt
python3 sets.py 10 cai10 Cai                       # cai10/0.txt to cai10/65.txt
ls six/*.txt seven/*.txt cai*/*.txt | sed 's/.txt$//' | xargs -P 4 -I{} sh -c './two_more {}.txt 2 1 0 > {}.out'
                                                   # about 2.5 hours on four cores
python3 total.py six                               # result 1
python3 total.py seven                             # result 2
python3 total.py cai9                              # result 3
python3 total.py cai10                             # result 4

python3 sets.py 6 ten6 tens                        # ten6/0.txt to ten6/3233.txt
ls ten6/*.txt | sed 's/.txt$//' | xargs -P 4 -I{} sh -c './two_more {}.txt 2 1 0 > {}.out'
                                                   # about 7.5 hours on four cores
python3 total.py ten6                              # result 5

g++ -O3 -march=native -std=c++17 -o plain2 plain2.cpp
./plain2 100 30 1 six 0 505 1                      # the random pairs, a few minutes; cai9 0 220 1 for the others
g++ -O3 -std=c++17 -o check ../twelve/check.cpp
COVER=cover.bin ./two_more six/77.txt 2 1 0        # one of the sets that were compared; the others were 3, 140, 200, 260, 390 and 480,
                                                   # and cai9/7.txt and cai9/150.txt
./check six/77.txt cover.bin box 9 0 1
./check six/77.txt cover.bin far 40 1 0            # 50 instead of the last 0 is the control
```

The programs and this text were written with Claude (Anthropic).
