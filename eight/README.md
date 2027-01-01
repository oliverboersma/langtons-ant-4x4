# Eight black squares near the known starts with nine

How few black squares are enough to keep Langton's ant off the highway? The smallest known starts have nine, and up to four are never enough. So [the answer is between 5 and 9](https://nasqret.github.io/langton/). This folder looks for a start with eight black squares near the seven known starts with nine.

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

Results 1 and 2 are exhaustive computations in C++ and not Lean proofs. Nobody else has checked them yet.

### What was known

* Aussiemini [showed](https://github.com/nasqret/langton/issues/1#issuecomment-8094254285) that a start with eight squares that avoids the highway shares at most **six** squares with each of 9, 9b and 9c. Baris Ari [checked this](https://github.com/barislabs/langtons-ant-highway-certificates/tree/main/nines), and Bartosz Naskręcki's agent repeated a large part. Result 1 lowers six to five, and holds for all seven starts.
* cyj-hashtag [tried](https://github.com/nasqret/langton/issues/1#issuecomment-8111445930) the first four squares of 9d to 9g with every four others that the ant reads by step 5,100, within a square of 64 × 64. All of these starts reach the highway. That search has fewer fixed squares, but the other four are limited. Here the other two aren't.
* Henrique Balieiro [searched](https://github.com/henriquebalieiro/langton-ant-10-squares/blob/0f800d63a9d4305bd7c0290d707642234ae13b97/searches/README.md) in the same way from the first four squares of many known starts.
* Kenichi Osaki ran all starts with up to nine squares in small boxes around the ant.

## How it works

The seven starts have 505 different sets of six squares and 232 different sets of seven. For each of them [`two_more.cpp`](../twelve/two_more.cpp) from `twelve/` tries every two further squares. A square makes no difference until the ant reads it, so the program only has to try the squares that the ant reads. On the highway these go on for ever, but regularly, and it settles all distances in a lane at once. See [there](../twelve/README.md#how-it-works) for the method, its checks and [what it rests on](../twelve/README.md#what-it-rests-on).

| | Sets | Last square: single cases | Last square: families | Time on one core |
|---|---|---|---|---|
| Six squares and two more | 505 | 550,245,794 | 12,077,648 | 4.1 hours |
| Seven squares and two more | 232 | 241,462,938 | 5,354,096 | 1.8 hours |

## How it was checked

* **It finds what is known.** Each of the seven starts contains 36 sets of seven squares. The search found each start from all 36, and nothing else.
* **A plain simulator with random squares.** `plain2.cpp` shares no code with the search. For each of the 505 sets of six it ran 3,000 random pairs of extra squares, 1,515,000 in total, 107,662 of them with a square more than 200 away. All end on the highway. So do 278,400 random pairs for the sets of seven.
* **Is a pair left out?** For seven of the 505 sets, [`check.cpp`](../twelve/check.cpp) from `twelve/` compared the pairs that the search settled with a plain simulator.
  * It ran all 442,332 pairs within 9 of the ant. All end on the highway, and in the 282,601 cases where the ant reads both squares, the search had settled exactly this pair.
  * It looked up 111,999 pairs with random first squares, 100,607 of them with a square more than 200 away. None was missing.
  * As a control, about one in 50 families was left out on purpose for one of the sets. Then 217 of 16,000 pairs were missing.

## Run it again

```bash
g++ -O3 -march=native -std=c++17 -w -o two_more ../twelve/two_more.cpp
python3 sets.py 6 six                              # six/0.txt to six/504.txt
python3 sets.py 7 seven                            # seven/0.txt to seven/231.txt
ls six/*.txt seven/*.txt | sed 's/.txt$//' | xargs -P 4 -I{} sh -c './two_more {}.txt 2 1 0 > {}.out'
                                                   # about 1.5 hours on four cores
python3 total.py six                               # result 1
python3 total.py seven                             # result 2

g++ -O3 -march=native -std=c++17 -o plain2 plain2.cpp
./plain2 100 30 1 six 0 505 1                      # the random pairs, a few minutes
g++ -O3 -std=c++17 -o check ../twelve/check.cpp
COVER=cover.bin ./two_more six/77.txt 2 1 0        # one of the sets that were compared; the others were 3, 140, 200, 260, 390 and 480
./check six/77.txt cover.bin box 9 0 1
./check six/77.txt cover.bin far 40 1 0            # 50 instead of the last 0 is the control
```

The programs and this text were written with Claude (Anthropic).
