# Three black squares at any distance: an independent check (work in progress)

**Nothing is confirmed here yet.** The full run has not finished, and one coverage test is still open.

The aim is to check, with a separate program, Qunxing's theorem that at most three black squares, at any
distance, always lead to the period-104 highway. The program shares no code with Qunxing's.

- `three_far.cpp`: the program. One job: `./three_far 3 1200 JOB 1 16`, JOB from 0 to 1199.
- `brute.cpp`: lists all sets within a small radius by brute force and compares them with the program's list.

Compile with `g++ -O3 -march=native -std=c++17 -w`. Written with Claude.
