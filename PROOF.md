# Langton's ant on a blank grid builds the highway forever: a computer-assisted proof

Files in this folder:

| File | What it is |
|---|---|
| `highway_proof.py` | The proof checker. It simulates, finds the certificate, checks it, and derives the exact onset. It runs in under a second. |
| `crosscheck.c` | A separately written C implementation that uses an array grid. It reproduces every number below. |
| `PROOF.md` | This document. |

Conventions: x grows to the right and y grows **downward**. The ant starts at (0,0) facing up. On a white cell it turns right; on a black cell it turns left. Then it flips the cell and moves forward. **S_n** = (x, y, heading) is the state after *n* moves, where the heading is the direction of move *n*.

## 0. Prior work: §1–§5 are not new mathematics

* **The onset, 9,977:** already known. OEIS [A126978](https://oeis.org/A126978) lists "9977th iteration" as the start of the highway, credited to J. Propp. Some FAQs say "the 9,978th step", which is the turn-counting convention in §1.
* **"Once the highway forms, it lasts forever":** described as proven in the folklore. The certificate in §2 is the standard way to make that rigorous, written out explicitly here.
* **"The conjecture implies decidability for finite starts" (§4):** stated by Gajardo–Moreira–Goles themselves.
* **The highway conjecture is false.** On 16 December 2026, after the first version of this document, Benjamin Gundersen published a finite start with 741 black cells from which the ant never builds a highway ([code and Lean proof](https://github.com/404RubberDuck/langton-ant)). Much smaller ones followed: Peiyuan Cai found one with [12](https://github.com/Peiyuan-Cai/langton-ant-spiral-12), and on 25 December 2026 offroad-ant published two with [10](https://github.com/gtjmpaamgdgtpdj/langton-ant-97#ten-black-squares), with Lean proofs. The same day Henrique Balieiro published [17 more with 10](https://github.com/henriquebalieiro/langton-ant-10-squares), most of them found independently. On 26 December Bartosz Naskręcki found one with [9](https://nasqret.github.io/langton/#9), and Henrique Balieiro two more, with [Lean proofs](https://github.com/henriquebalieiro/langton-ant-10-squares). Nine is the smallest number known on that day. §4 has been updated to match. The theorems in §1, §5 and §6 are not affected.
* **Unboundedness (§5):** Bunimovich–Troubetzkoy (1992). §5 is a reconstruction of the known proof. It had also been proved in Lean before this project did so (see the end of §5).

A machine-checked version exists too. [Aether-254/langtonsant](https://github.com/Aether-254/langtonsant) (Lean 4 v4.36, no Mathlib, kernel-checked with `decide +kernel`) contains the following:
* `blank_highway : HighwayFrom blank 12080 104 (-2, -2)`, the blank-grid highway forever, proved from step 12,080 rather than the sharp 9,977.
* `escapes_finite_set`, the unboundedness theorem for *any* board, proved by the same corner argument as §5.
* A single-black-cell theorem for every ant position, heading and black cell.

Its notes also report that Gajardo–Moreira–Goles explicitly separate the finite-support P-hardness from universality and undecidability, which use infinite (finitely describable) backgrounds. I read that repository's source but did not build it.

## 1. Results

**Theorem (blank grid).** Start the ant on an all-white grid. For every n ≥ 9,977, S_{n+104} = S_n + (−2, +2), with the same heading. This fails at n = 9,976. So the ant is on the highway after *n* moves exactly when n ≥ 9,977, and it stays there forever.

**The off-by-one, settled.** Different sources quote 9,976, 9,977 or 9,978 for the onset. There are three equivalent ways to say it:

* The ant is on the highway after 9,977 moves, but not after 9,976. At n = 9,976 the position already matches; the heading doesn't. Move 9,976 goes *up* and move 10,080 goes *down*.
* Move directions repeat with period 104 from move 9,977 on.
* The L/R turn sequence repeats from move 9,978 on. A turn depends on two consecutive directions, so it starts one move later.

So the quoted onset (9,976, 9,977 or 9,978) depends on the convention. The convention-free statement is the theorem.

Other facts, all reproduced by both implementations:

| Fact | Value |
|---|---|
| Ant after 9,976 moves | (−14, −10), facing up, 716 black cells |
| Ant after 9,977 moves (onset) | (−15, −10), facing left, 715 black cells |
| Ant positions before the onset | x ∈ [−19, 29], y ∈ [−22, 22] |
| Displacement per period | (−2, +2): down-left in these coordinates |
| Minimal period of the move sequence | 104 (not 52, 26, 13, …) |
| Earliest time at which the certificate holds | T = 10,414 (see §3) |

One period of turns (moves 9,978–10,081):
`LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR`

## 2. The certificate and why it is a proof

Checking the ant's motion for, say, 12,000 steps is evidence, not a proof. What makes it a proof is showing that the *colors* the ant reads in each period are a translated copy of the colors it read in the previous period. Here is a finite check that implies this forever.

**Data at a time T.** B_T is the finite set of black cells at time T. Run P more steps and record:

* **v**: the ant's displacement over those P steps,
* **f(c) = ⟨c, v⟩**: a linear "progress" function, with f(v) = |v|² > 0,
* **L**: the minimum of f over the cells the ant stands on during those P steps,
* **H_k = { c : f(c) ≥ L + k·f(v) }**: a half-plane, with H_1 = H_0 + v ⊂ H_0.

**Certificate.**
* **(C1)** The heading at T+P equals the heading at T, and v ≠ 0.
* **(C2)** B_{T+P} ∩ H_1 = (B_T ∩ H_0) + v.

Condition (C0), that the ant stays inside H_0 during [T, T+P), holds by the choice of L. Both sets in (C2) are finite, so (C1) and (C2) are a finite computation.

**Lemma.** If the certificate holds at T, then for every k ≥ 0 the moves during [T+kP, T+(k+1)P) are the moves during [T, T+P), translated by kv. In particular S_{n+P} = S_n + v for all n ≥ T.

*Proof.* Write C_k for the coloring at time t_k = T + kP. We prove by induction on k that:

> (I_k): the ant at t_k is at S_T + kv with S_T's heading, and C_k(c) = C_0(c − kv) for all c ∈ H_k.

(I_0) is trivial. Assume (I_k). During one period the ant's moves depend only on the ant's state and on the colors of the cells it reads. Within the period it changes those colors itself, but the same way in both cases. By an inner induction on the steps of the period, the period starting at t_k is period 0 translated by kv: whenever the ant stands on a cell, it is a cell of (period-0 cells) + kv ⊆ H_0 + kv = H_k, and the color there matches. So the ant arrives at S_T + (k+1)v with the right heading. Every cell c ∈ H_k then satisfies C_{k+1}(c) = C_1(c − kv): cells the ant visited were flipped the same number of times, and cells it didn't visit kept their (I_k) value. Now take c ∈ H_{k+1} ⊆ H_k. Then c − kv ∈ H_1, so by (C2), C_1(c − kv) = C_0(c − (k+1)v). That is (I_{k+1}). ∎

(C2) covers two conditions that are often stated separately: "the window around the ant repeats" and "the highway moves into fresh white cells". H_0 contains everything at or ahead of the ant's backward reach. That includes the untouched white region ahead and the highway's own trail behind. (C2) checks all of it at once.

**Blank-grid instance:** T = 10,414, ant at (−23, −1) facing down, P = 104, v = (−2, 2), L = 44 (the ant's own f value), f(v) = 8. Of the 766 black cells, 21 lie in H_0, all of them highway trail. (C1) and (C2) hold. The C program checks (C2) cell by cell over its whole 400×400 array and finds 0 mismatches.

**Getting from T = 10,414 back to 9,977:** the lemma gives S_{n+104} = S_n + v for all n ≥ 10,414. For 9,977 ≤ n < 10,414 the script checks the equality directly by exact simulation, and it fails at n = 9,976. A finite simulation is exact, so the theorem is fully proved, conditional only on the correctness of these roughly 100 lines of code. The independent C implementation is there to reduce that risk. A Lean formalization would remove it (see §7).

## 3. Why the certificate first holds at 10,414, not 9,977

The motion is periodic from 9,977 on. But until 10,414 the half-plane H_0 behind the ant still contains debris from the chaotic phase, which is not a translated copy of anything. I counted the mismatching cells in (C2) at a few times:

| T | Mismatches |
|---|---|
| 9,977 | 129 |
| 10,100 | 81 |
| 10,300 | 20 |
| 10,413 | 3 |

All of them are cells the chaotic phase had touched (except 1 of the 129 at T = 9,977). Once the half-plane clears the debris, the certificate holds.

## 4. The certificate works for any finite start

The checker is not specific to the blank grid. A test on 12 random patterns in 3×3 to 6×6 boxes certified the highway every time, at T between about 500 and 5,000, in all four diagonal directions.

It also never misses a highway. Suppose a finite start eventually moves periodically with period P and displacement v. The initial black cells and the chaotic phase occupy a bounded region. H_0 moves away from that region at a linear rate. Once H_0 no longer meets it, every cell in H_0 started white and has been touched only by the periodic motion. Then (C2) holds automatically.

So "simulate, and test the certificate every so often" is a procedure that halts *exactly* when the ant builds a highway. Two consequences:

1. **The highway conjecture was equivalent to this procedure halting on every finite starting pattern.** That was the precise sense in which it was "Collatz-like": it said a search halts on every input. The conjecture is now known to be false (see §0), so there are finite starts on which the procedure runs forever.
2. **For starts that do reach the highway, "does the ant ever visit cell c?" can be settled by a finite computation.** Run the procedure until the certificate holds. After that, the future is an explicit translate of one period, so it's a finite check whether c ever appears. Had the conjecture been true, this would have made the question decidable for every finite start, as Gajardo–Moreira–Goles point out. Now that it is false, this argument no longer rules out undecidability for finite starts. In their paper ([arXiv nlin/0306022](https://arxiv.org/abs/nlin/0306022)), the P-hardness result uses finite starts, while the universality and undecidability results use infinite, finitely described ones. They leave decidability for finite starts as an open question. It doesn't show undecidability either: the known counterexamples are growing spirals whose behaviour is also fully described.

## 5. The unboundedness theorem: a short proof, and its scope

**Theorem.** For *every* initial coloring, finite or infinite, the ant's trajectory is unbounded.

This proof is my reconstruction. It is self-contained, and I checked it step by step.

1. **Parity.** Each move changes x+y by ±1, and each move turns 90°, so moves alternate between horizontal and vertical. So the parity of x+y of the cell the ant enters at move n, and the orientation of move n, both alternate in lockstep. **Every cell is always entered with the same orientation:** always horizontally, or always vertically.
2. **Alternation.** Only the ant changes colors. So consecutive visits to a cell see alternating colors, and the ant turns R, L, R, L, … on them.
3. Suppose the trajectory were bounded. Let S be the nonempty finite set of cells visited infinitely often, and take a time t₀ after which the ant stays in S. Let c be the topmost cell of S in its rightmost column. The cell to the right of c and the cell directly above c are not in S. So after t₀ the ant never leaves c rightward or upward, and it enters c only moving right (from the left) or moving up (from below).
   * If c is entered horizontally, the ant always enters it moving right. A white visit sends it down, which is allowed. A black visit sends it up, which is forbidden. By alternation a black visit happens, a contradiction.
   * If c is entered vertically, the ant always enters it moving up, from below. A black visit sends it left, which is allowed. A white visit sends it right, which is forbidden. By alternation a white visit happens, a contradiction. ∎

The proof never uses finiteness of the initial configuration, so the theorem covers infinite configurations too. It does not imply the highway.

**Attribution.** Wikipedia calls it the Cohen–Kong theorem (MathWorld spells it "Cohen–Kung") and cites Bunimovich & Troubetzkoy, "Recurrence properties of Lorentz lattice gas cellular automata", *J. Stat. Phys.* 67 (1992) 289–302. Gale–Propp–Sutherland–Troubetzkoy, "Further travels with my ant" ([arXiv math/9501233](https://arxiv.org/abs/math/9501233)), supports this: it says the attribution in Gale's "The Industrious Ant" (*Math. Intelligencer* 15(2), 1993, 54–58) is incorrect, and that the proof first appeared in the Bunimovich–Troubetzkoy paper.

**In Lean.** `Ant.escapes` in [`lean/Ant/Escape.lean`](lean/Ant/Escape.lean) proves that the ant leaves every finite set of cells, from any state on any board. It uses the same corner argument, written as an induction on the number of cells, and only Lean's three standard axioms. It is not the first Lean proof of the theorem. These came earlier, and none of their code is used here:
* [Aether-254](https://github.com/Aether-254/langtonsant), `escapes_finite_set` (21 November 2026);
* [imfinn](https://github.com/imfinn/langton-two-black), `escapeRadius_unbounded` (11 December 2026), with a bound on the time, after Hao Ke's [*An Ant on the Clock*](https://doi.org/10.5281/zenodo.23675963);
* [Un-Abel-Ian-One](https://github.com/Un-Abel-Ian-One/langtons-ant-lean), `unbounded` (12 December 2026);
* [Baris Ari](https://github.com/barislabs/langtons-ant-unbounded), `trajectory_unbounded` (24 December 2026).

## 6. New: a machine-checked 4×4 theorem (`lean/`)

**Theorem (Lean 4, `Ant.langton_4x4`).** Take any configuration in which the ant and all black cells fit in one 4×4 square, with any position and heading. From some time on, the ant runs the standard period-104 highway with drift (±2, ±2). That is 4,194,304 configurations up to translation.

The proof combines three parts:
* the §2 certificate, formalized for arbitrary boards;
* a hash-set checker, proved sound against a plain infinite-grid spec;
* translation and rotation symmetry.

**Exact worst case (`Ant.langton_4x4_bound`, `Ant.langton_4x4_sharp`).** Every such configuration is on the highway after 152,597 moves, and one configuration is not on a periodic highway of any period after 152,596 moves. So 152,597 is the exact maximum onset over the whole family, about 15 times the blank grid's 9,977.

The 16 exhaustive computations (about 4.4 billion moves) run under `native_decide`, so the trusted base includes Lean's compiler. Everything else uses only Lean's standard axioms. An independent C sweep (`sweep/sweep.c`) agrees on all 1,048,576 computed cases. The longest certificate time is 152,984 moves and the mean is 4,206. See `lean/README.md`.

**Related work.** Several exhaustive small-box searches came before this result. I had not found them when I wrote the first version.
* [evanmack45](https://github.com/evanmack45/langtons-ant-highway) (September 2026), [Mira's Ant](https://github.com/prestonericson7-lang/miras-ant) (November 2026) and [To-marigi](https://github.com/To-marigi/langtons-ant-highway) (9 December 2026) ran every colouring of the boxes up to 5×5, or some of them, with the ant at or next to the centre. To-marigi also covered every colouring with at most 6 black cells in the 11×11 box.
* [whosedreams](https://github.com/elder-plinius/V3R1T4S/pull/613) (October 2026) and Mira's Ant each ran every colouring of a 6×6 box for one ant position near its centre. Together, those two boxes contain the 4×4 squares for 12 of the 16 ant positions, including the one with the slowest start.

So as a search, this result (10 December 2026) added the remaining 4 positions, along with a Lean proof and the exact worst case for the whole family.

**A later, broader theorem.** On 14 December 2026, [Qunxing](https://github.com/Mutsu-Saki-841/Langton-Highway) published a Lean proof that every black set that fits in a 4×4 square leads to the highway, however far the square is from the ant. Like this one, it uses native evaluation. It includes the statement of `Ant.langton_4x4` as the case where the ant is inside the square. Qunxing cites this result for the exact worst case with the ant inside the square, and reports an independent computation with the same value, 152,597.

## 7. Still open

* **Related papers not yet compared with this work:** a 2026 MFCS paper on the ant's "escaping time", and "Sideways on the highways" (arXiv 2505.05426). For small-box searches, see §6.
* **A Lean formalization of the blank grid alone** already exists (see §0).
* **Larger boxes.** 5×5 with the ant anywhere is done in C (see [`box5/`](box5/README.md)): every start reaches the highway, after at most 351,374 moves, and that bound is exact. Both statements are now also proved in Lean (`Ant.langton_5x5_bound` and `Ant.langton_5x5_sharp` in [`lean/Box5.lean`](lean/Box5.lean)), by native evaluation of all 5 × 2^25 = 167,772,160 exit states. The reduction to first exits is proved for squares of every size (`Ant.highway_of_exits` in [`lean/Ant/Escape.lean`](lean/Ant/Escape.lean)).
* **6×6 with the ant anywhere** is settled by a search: on 26 December 2026 Kenichi Osaki [published](https://github.com/To-marigi/langtons-ant-highway/tree/f3af007/box6_all) a GPU run of all six exit columns, 6 × 2^36 = 412,316,860,416 states, using the same reduction to first exits. Every start reaches the highway, the slowest after exactly 500,148 moves. It isn't proved in Lean. [`lean/Box6.lean`](lean/Box6.lean) derives that theorem, with the exact bound, from 1,536 computations of 2^28 states each, but those take about 2,000 core-hours and haven't been run. As far as I know, 7×7 is the smallest open square.

## How to run

```bash
python3 highway_proof.py                     # the proof: certificate, onset, facts
gcc -O2 -o crosscheck crosscheck.c && ./crosscheck   # independent re-check
```
