# Eight black squares near the known starts with nine and ten, and eleven near Cai's twelve

How few black squares are enough to keep Langton's ant off the highway? The smallest known starts have nine, and up to four are never enough. So [the answer is between 5 and 9](https://nasqret.github.io/langton/). This folder looks for a start with eight black squares near the seven known starts with nine and [the 21 published starts with ten](#the-21-starts-with-ten-squares). It also gives [61 new starts](#new-starts-with-ten-and-eleven-squares) with ten or eleven squares that avoid the highway, and it settles the open question about Peiyuan Cai's start with twelve: [what happens if three of its squares are taken away and two are added?](#peiyuan-cais-twelve-squares)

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

Results 1 to 6 are exhaustive computations in C++, and result 7 is a finite check in Python. None of them is a Lean proof. Nobody else has checked them yet.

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
6. **Keep any eight squares of one of the seven starts with nine or of one of the 21, and add up to two others, anywhere:** every start with ten squares that avoids the highway and contains none of the seven is one of the 21 or one of the 32 new ones below. The same holds for any eight squares of one of the new ones. So **any further one shares at most seven squares with each of these 60 starts.**

## New starts with ten and eleven squares

The search for result 6 found starts with ten squares that are not on that list and that we haven't found anywhere else. They look like the known ones with one group of squares exchanged for another. So we tried every combination of these groups.

**Family I:** (-2,1) (3,4) (4,4) (5,5) (4,7) (5,8), with one group from each column:

| | First group | | Second group |
|---|---|---|---|
| 1 | (2,7) | 1 | (4,11) (3,14) |
| 2 | (3,8) (4,8) | 2 | (7,11) (6,11) |
| 3 | (0,6) (0,7) | 3 | (5,10) (5,14) |
| | | 4 | (5,10) (5,9) (6,9) |
| | | 5 | (5,10) (5,11) (6,11) |
| | | 6 | (5,10) (4,12) (5,12) |
| | | 7 | (5,12) (5,14) (7,13) |
| | | 8 | (2,11) (2,14) (3,14) |
| | | 9 | (2,11) (2,12) (3,14) |
| | | 10 | (3,14) (6,19) (9,15), only with (2,7) |
| | | 11 | (5,12) (6,15) (7,16) |

**Family II:** (-1,1) (-2,-2) (-1,3) (6,0) (9,2), with one group from each column:

| | First group | | Second group | | Third group |
|---|---|---|---|---|---|
| 1 | (-2,-4) | 1 | (5,-8) | 1 | (-7,-1) (-11,-1) |
| 2 | (-2,-6) | 2 | (5,-10) (6,-10) | 2 | (-8,-2) (-11,-3) |
| | | | | 3 | (-11,-1) (-10,1) (-9,-1) |
| | | | | 4 | (-9,0) (-8,-2) (-8,0) |
| | | | | 5 | (-11,-4) (-11,-3) (-8,-4) |
| | | | | 6 | (-11,-3) (-9,-4) (-8,-4) |
| | | | | 7 | (-12,-5) (-11,-3) (-8,-4) |
| | | | | 8 | (-9,-1) (-8,0) (-7,-1) |
| | | | | 9 | (-9,-2) (-9,-1) (-7,-1) |
| | | | | 10 | (-13,1) (-12,0) (-9,-1) |

7. **All these combinations avoid the highway, except for two:** family I with second group 10 and first group 2 or 3.

That makes 71 starts:

* seven with nine squares, which are the known ones: 9 is I_1_1, 9b is I_1_2, 9c is I_1_3, and 9d, 9e, 9f and 9g are II_1_1_1, II_2_1_1, II_1_1_2 and II_2_1_2,
* 34 with ten squares, of which two are known (blueprint202609's I_1_4 and I_2_3) and **32 are new**,
* 30 with eleven squares, of which one is known (blueprint202609's I_2_4) and **29 are new**.

`new.txt` has the 61 new ones under these names. All squares are needed: without any one of them, the ant reaches the highway. `spiral.py` proves that it never does with all of them, see [below](#why-the-new-starts-never-reach-the-highway).

The idea of exchanging groups isn't new: blueprint202609 [exchanged](https://github.com/blueprint202609/langton-ant-19/blob/d39cefe23044b4fd1dea6c28c22032ba35b67b46/seven-disturbances/README.md) (2,7) for (3,8) (4,8), and (5,14) for (5,9) (6,9), and Henrique Balieiro's and Bartosz Naskręcki's starts with nine differ from each other in this way too. "New" means that the starts are neither on Bartosz Naskręcki's page nor in the 14 public repositories whose text files we searched on 1 January 2027, in any orientation. By result 6, a further start with ten squares can't be close to any of these. We haven't searched in the same way around the starts with eleven.

## Why the new starts never reach the highway

`spiral.py` proves it with a finite check, the same way as for the known starts. From some move on, the ant walks around in a growing square spiral. It goes around twice before the pattern repeats (a double lap). Each side is a word of 32 turns that carries the ant 4 squares straight on, repeated again and again, and the corners are fixed words. In each double lap some sides have one or more repetitions more than in the one before.

Let f be the map that leaves a central band of columns and of rows in place and moves everything outside 4 squares towards it. The program checks that

1. the ant walks double laps 0 and 1 as the pattern says,
2. the double laps start in the same direction and at equal distances from each other,
3. each turn of the pattern happens in double lap 1 exactly on the squares that f takes to its squares in double lap 0,
4. a square z has the same colour before double lap 1 as f(z) had before double lap 0, except for finitely many squares; and no matter how often f is applied to these, they never land on a square that is read in double lap 0,
5. the first side gets longer every time, and a turn that breaks its pattern follows.

Then the same holds for every later double lap. By 1 to 3, the squares of each turn in double lap m+1 are those that f takes to its squares in double lap m. So z is read as often as f(z) was, by the same turns in the same order. It starts with the same colour, so the turns are the same too. The exceptions from 4 stay the same squares, and they are never read. By 5, the turns never become periodic: if they did, a side longer than the period and 32 more turns would go on for ever. So the ant never reaches a highway of any period.

This is Benjamin Gundersen's folding induction in [offroad-ant's](https://github.com/gtjmpaamgdgtpdj/langton-ant-97) form with double laps, which Peiyuan Cai and [Bartosz Naskręcki](https://github.com/nasqret/langton/blob/a46a528/tools/fold.py) explain. The program is new and shares no code with theirs. It proves all 7 + 21 + 8 known starts in this folder as well. As a test it also got starts that it has to refuse, and it refused all of them: 40 that are left when one square is taken away from one of four new starts (they reach the highway), and 32 with an extra square far out that the spiral only meets later. A plain simulation finds no highway within 100 million moves from any of the 61 new starts.

## How it works

The seven starts with nine have 505 different sets of six squares and 232 different sets of seven. Cai's start has 220 sets of nine squares and 66 of ten. The seven starts with nine have 61 different sets of eight. The 21 starts with ten have 3,234 different sets of six and 831 of eight. The 32 new ones have 1,273 of eight, and some of these are sets of the known starts too. For each of them [`two_more.cpp`](../twelve/two_more.cpp) from `twelve/` tries every two further squares. A square makes no difference until the ant reads it, so the program only has to try the squares that the ant reads. On the highway these go on for ever, but regularly, and it settles all distances in a lane at once. See [there](../twelve/README.md#how-it-works) for the method, its checks and [what it rests on](../twelve/README.md#what-it-rests-on).

| | Sets | Last square: single cases | Last square: families | Time on one core |
|---|---|---|---|---|
| Six squares and two more | 505 | 550,245,794 | 12,077,648 | 4.1 hours |
| Seven squares and two more | 232 | 241,462,938 | 5,354,096 | 1.8 hours |
| Nine squares of Cai's start and two more | 220 | 290,495,827 | 6,197,730 | 2.2 hours |
| Ten squares of Cai's start and two more | 66 | 93,718,297 | 2,005,366 | 0.8 hours |
| Six squares of a start with ten and two more | 3,234 | 4,036,101,395 | 84,472,454 | 30 hours |
| Eight squares of a start with nine and two more | 61 | 82,534,050 | 1,747,328 | about 0.6 hours |
| Eight squares of a start with ten and two more | 831 | 1,116,547,029 | 23,489,224 | about 8 hours |
| Eight squares of a new start with ten and two more | 1,273 | 1,426,781,526 | 30,878,320 | about 12.5 hours |

## How it was checked

* **It finds what is known.** Each of the seven starts contains 36 sets of seven squares. The search found each start from all 36, and nothing else. Of the published starts with twelve, eight share ten or more squares with Cai's, counting Cai's own. The search found each of them from every set of ten that it contains (66, 11 or 1), and nothing else.
* **It finds the starts with ten too.** Each of the 21 contains 45 sets of eight squares. The search found each of the 21 from all 45. It found each of the 32 new starts from all 45 sets as well.
* **A plain simulator with random squares.** `plain2.cpp` shares no code with the search. For each of the 505 sets of six it ran 3,000 random pairs of extra squares, 1,515,000 in total, 107,662 of them with a square more than 200 away. All end on the highway. So do 278,400 random pairs for the sets of seven, 660,000 for the 220 sets of nine, and 396,000 for the 66 sets of ten. For the 3,234 sets of six from starts with ten it ran 1,940,400 random pairs, 136,693 of them with a square more than 200 away, and 166,200 for their 831 sets of eight. For the 1,312 sets of eight from the starts with nine and the new ones that aren't among these, it ran 262,400. All end on the highway.
* **Is a pair left out?** For seven of the 505 sets, [`check.cpp`](../twelve/check.cpp) from `twelve/` compared the pairs that the search settled with a plain simulator.
  * It ran all 442,332 pairs within 9 of the ant. All end on the highway, and in the 282,601 cases where the ant reads both squares, the search had settled exactly this pair.
  * It looked up 111,999 pairs with random first squares, 100,607 of them with a square more than 200 away. None was missing.
  * As a control, about one in 50 families was left out on purpose for one of the sets. Then 217 of 16,000 pairs were missing.
  * The same comparison for two of the 220 sets of nine: 126,381 pairs within 9 of the ant, 93,140 of them with both squares read, and 32,000 random pairs. None was missing.
  * The same comparison for six of the sets from starts with ten: 381,278 pairs within 9 of the ant, 236,846 of them with both squares read, and 111,600 random pairs. None was missing. In the control, 359 of 16,000 were.
  * And for four sets of eight: 250,986 pairs within 9 of the ant and 64,000 random pairs. None was missing except 233 pairs with (-1,3) in one set. With this square the set is the start 9g, and the search stops there on purpose.
  * For three sets of eight from new starts: 188,151 pairs within 9 of the ant and 48,000 random pairs. None was missing.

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

python3 sets.py 8 nine8                            # nine8/0.txt to nine8/60.txt
python3 sets.py 8 ten8 tens                        # ten8/0.txt to ten8/830.txt
python3 sets.py 8 new8 new                         # new8/0.txt to new8/1272.txt
ls nine8/*.txt ten8/*.txt new8/*.txt | sed 's/.txt$//' | xargs -P 4 -I{} sh -c './two_more {}.txt 2 1 0 > {}.out'
                                                   # about 5.5 hours on four cores
python3 total.py nine8                             # result 6: NEW or a name from new.txt, or "contains 9" and so on
python3 total.py ten8                              # result 6
python3 total.py new8                              # result 6

python3 families.py > all.txt                      # result 7
python3 spiral.py all.txt                          # a few seconds: 71 PROVED, 2 NOT PROVED

g++ -O3 -march=native -std=c++17 -o plain2 plain2.cpp
./plain2 100 30 1 six 0 505 1                      # the random pairs, a few minutes; cai9 0 220 1 for the others
g++ -O3 -std=c++17 -o check ../twelve/check.cpp
COVER=cover.bin ./two_more six/77.txt 2 1 0        # one of the sets that were compared; the others were 3, 140, 200, 260, 390 and 480,
                                                   # and cai9/7.txt and cai9/150.txt
./check six/77.txt cover.bin box 9 0 1
./check six/77.txt cover.bin far 40 1 0            # 50 instead of the last 0 is the control
```

The programs and this text were written with Claude (Anthropic).
