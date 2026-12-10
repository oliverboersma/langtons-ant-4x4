# Langton's ant on a blank grid builds the highway forever: a computer-assisted proof

Files in this folder:

| File | What it is |
|---|---|
| `highway_proof.py` | The proof checker. It simulates, finds the certificate, checks it, and derives the exact onset. It runs in under a second. |
| `crosscheck.c` | A separately written C implementation that uses an array grid. It reproduces every number below. |
| `PROOF.md` | This document. |

Conventions are the same as the original `ant.py`. x grows to the right and y grows **downward**. The ant starts at (0,0) facing up. On a white cell it turns right; on a black cell it turns left. Then it flips the cell and moves forward. **S_n** = (x, y, heading) is the state after *n* moves, where the heading is the direction of move *n*.

## 0. Prior work: §1–§5 are not new mathematics

* **The onset, 9,977:** already known. OEIS [A126978](https://oeis.org/A126978) lists "9977th iteration" as the start of the highway, credited to J. Propp. Some FAQs say "the 9,978th step", which is the turn-counting convention in §1.
* **"Once the highway forms, it lasts forever":** described as proven in the folklore. The certificate in §2 is the standard way to make that rigorous, written out explicitly here.
* **"The conjecture implies decidability for finite starts" (§4):** stated by Gajardo–Moreira–Goles themselves.
* **Unboundedness (§5):** Bunimovich–Troubetzkoy (1992). §5 is a reconstruction of the known proof.

A machine-checked version exists too. [Aether-254/langtonsant](https://github.com/Aether-254/langtonsant) (Lean 4 v4.36, no Mathlib, kernel-checked with `decide +kernel`) contains the following:
* `blank_highway : HighwayFrom blank 12080 104 (-2, -2)`, the blank-grid highway forever, proved from step 12,080 rather than the sharp 9,977.
* `escapes_finite_set`, the unboundedness theorem for *any* board, proved by the same corner argument as §5.
* A single-black-cell theorem for every ant position, heading and black cell.

Its notes also report that Gajardo–Moreira–Goles explicitly separate the finite-support P-hardness from universality and undecidability, which use infinite (finitely describable) backgrounds. I read that repository's source but did not build it.

## 1. Results

**Theorem (blank grid).** Start the ant on an all-white grid. For every n ≥ 9,977, S_{n+104} = S_n + (−2, +2), with the same heading. This fails at n = 9,976. So the ant is on the highway after *n* moves exactly when n ≥ 9,977, and it stays there forever.

**The off-by-one, settled.** `ant.py` reported index 9976, which is S_9977, because `hist[t]` = S_{t+1}. The handoff was right and the chat's "exactly step 9,976" was off by one. There are three equivalent ways to say it:

* The ant is on the highway after 9,977 moves, but not after 9,976. At n = 9,976 the position already matches; the heading doesn't. Move 9,976 goes *up* and move 10,080 goes *down*.
* Move directions repeat with period 104 from move 9,977 on.
* The L/R turn sequence repeats from move 9,978 on. A turn depends on two consecutive directions, so it starts one move later.

So the quoted onset (9,976, 9,977 or 9,978) depends on the convention. The convention-free statement is the theorem.

Other facts, all reproduced by both implementations:

| Fact | Value |
|---|---|
| Ant after 9,976 moves | (−14, −10), facing up, 716 black cells *(matches the handoff)* |
| Ant after 9,977 moves (onset) | (−15, −10), facing left, 715 black cells |
| Ant positions before the onset | x ∈ [−19, 29], y ∈ [−22, 22] *(matches the handoff)* |
| Displacement per period | (−2, +2): down-left in these coordinates |
| Minimal period of the move sequence | 104 (not 52, 26, 13, …) |
| Earliest time at which the certificate holds | T = 10,414 (see §3) |

One period of turns (moves 9,978–10,081):
`LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR`

## 2. The certificate and why it is a proof

The old script checked the ant's motion for 12,000 steps. That is evidence, not a proof. What makes it a proof is showing that the *colors* the ant reads in each period are a translated copy of the colors it read in the previous period. Here is a finite check that implies this forever.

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

(C2) does the job of the handoff's two separate conditions, "the window around the ant repeats" and "the highway moves into fresh white cells". H_0 contains everything at or ahead of the ant's backward reach. That includes the untouched white region ahead and the highway's own trail behind. (C2) checks all of it at once.

**Blank-grid instance:** T = 10,414, ant at (−23, −1) facing down, P = 104, v = (−2, 2), L = 44 (the ant's own f value), f(v) = 8. Of the 766 black cells, 21 lie in H_0, all of them highway trail. (C1) and (C2) hold. The C program checks (C2) cell by cell over its whole 400×400 array and finds 0 mismatches.

**Getting from T = 10,414 back to 9,977:** the lemma gives S_{n+104} = S_n + v for all n ≥ 10,414. For 9,977 ≤ n < 10,414 the script checks the equality directly by exact simulation, and it fails at n = 9,976. A finite simulation is exact, so the theorem is fully proved, conditional only on the correctness of these roughly 100 lines of code. The independent C implementation is there to reduce that risk. A Lean formalization would remove it (see §6).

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

The checker is not specific to the blank grid. A scratch run on 12 random patterns in 3×3 to 6×6 boxes certified the highway every time, at T between about 500 and 5,000, in all four diagonal directions.

It also never misses a highway. Suppose a finite start eventually moves periodically with period P and displacement v. The initial black cells and the chaotic phase occupy a bounded region. H_0 moves away from that region at a linear rate. Once H_0 no longer meets it, every cell in H_0 started white and has been touched only by the periodic motion. Then (C2) holds automatically.

So "simulate, and test the certificate every so often" is a procedure that halts *exactly* when the ant builds a highway. Two consequences:

1. **The highway conjecture is equivalent to this procedure halting on every finite starting pattern.** That is the precise sense in which the conjecture is "Collatz-like": it says a search halts on every input.
2. **If the conjecture is true, then "does the ant ever visit cell c?" is decidable for finite configurations.** Run the procedure until the certificate holds. After that, the future is an explicit translate of one period, so it's a finite check whether c ever appears. So any *undecidability* or Turing-universality result for Langton's ant must use **infinite** configurations, or else it would refute the conjecture. Gajardo–Moreira–Goles say this themselves: under the conjecture, any problem whose input is a finite-support configuration is decidable. Their circuit construction and its P-hardness don't conflict with decidability, so those may well use finite configurations. I couldn't open the paper to confirm which (see §6).

## 5. The unboundedness theorem: a short proof, and its scope

**Theorem.** For *every* initial coloring, finite or infinite, the ant's trajectory is unbounded.

This proof is my reconstruction. It is self-contained, and I checked it step by step.

1. **Parity.** Each move changes x+y by ±1, and each move turns 90°, so moves alternate between horizontal and vertical. So the parity of x+y of the cell the ant enters at move n, and the orientation of move n, both alternate in lockstep. **Every cell is always entered with the same orientation:** always horizontally, or always vertically.
2. **Alternation.** Only the ant changes colors. So consecutive visits to a cell see alternating colors, and the ant turns R, L, R, L, … on them.
3. Suppose the trajectory were bounded. Let S be the nonempty finite set of cells visited infinitely often, and take a time t₀ after which the ant stays in S. Let c be the topmost cell of S in its rightmost column. The cell to the right of c and the cell directly above c are not in S. So after t₀ the ant never leaves c rightward or upward, and it enters c only moving right (from the left) or moving up (from below).
   * If c is entered horizontally, the ant always enters it moving right. A white visit sends it down, which is allowed. A black visit sends it up, which is forbidden. By alternation a black visit happens, a contradiction.
   * If c is entered vertically, the ant always enters it moving up, from below. A black visit sends it left, which is allowed. A white visit sends it right, which is forbidden. By alternation a white visit happens, a contradiction. ∎

The proof never uses finiteness of the initial configuration, so the theorem covers infinite configurations too. As the handoff says, it does not imply the highway.

**Attribution (only partly verified).** The search snippets I could see agree on the statement. Wikipedia calls it the Cohen–Kong theorem (MathWorld spells it "Cohen–Kung") and cites Bunimovich & Troubetzkoy, "Recurrence properties of Lorentz lattice gas cellular automata", *J. Stat. Phys.* 67 (1992) 289–302. Gale–Propp–Sutherland–Troubetzkoy, "Further travels with my ant" (arXiv math/9501233), contains the sentence "Note that the attribution given there is incorrect; the proof actually first appeared in [3]." I couldn't see what [1] and [3] refer to, because arxiv.org is blocked by this session's network policy.

## 6. New: a machine-checked 4×4 theorem (`lean/`)

**Theorem (Lean 4, `Ant.langton_4x4`).** Take any configuration in which the ant and all black cells fit in one 4×4 square, with any position and heading. From some time on, the ant runs the standard period-104 highway with drift (±2, ±2). That is 4,194,304 configurations up to translation.

The proof combines three parts:
* the §2 certificate, formalized for arbitrary boards;
* a hash-set checker, proved sound against a plain infinite-grid spec;
* translation and rotation symmetry.

**Exact worst case (`Ant.langton_4x4_bound`, `Ant.langton_4x4_sharp`).** Every such configuration is on the highway after 152,597 moves, and one configuration is not on a periodic highway of any period after 152,596 moves. So 152,597 is the exact maximum onset over the whole family, about 15 times the blank grid's 9,977.

The 16 exhaustive computations (about 4.4 billion moves) run under `native_decide`, so the trusted base includes Lean's compiler. Everything else uses only Lean's standard axioms. An independent C sweep (`sweep/sweep.c`) agrees on all 1,048,576 computed cases. The longest certificate time is 152,984 moves and the mean is 4,206. See `lean/README.md`. I found no published exhaustive small-box result, but my search was limited and arXiv was blocked.

## 7. Still open from the handoff

* **Literature checks** need arxiv.org access. They are: refs [1] and [3] in Gale et al.; finite vs. infinite configurations in Gajardo–Moreira–Goles (Discrete Applied Math. 117 (2002) 41–50, arXiv nlin/0306022); and whether small-box searches already exist. The closest leads from search results are a 2026 MFCS paper on the ant's "escaping time" and "Sideways on the highways" (arXiv 2505.05426). Searching turned up no published exhaustive small-box check of the highway conjecture.
* **A Lean formalization of the blank grid alone** already exists (see §0).
* **Larger boxes.** 5×5 with the ant at the centre is 2^25 ≈ 33.5M cases. That takes about 25 minutes in C on 4 cores, but roughly 10+ hours under Lean's `native_decide` at the current checker speed.

## How to run

```bash
python3 highway_proof.py                     # the proof: certificate, onset, facts
gcc -O2 -o crosscheck crosscheck.c && ./crosscheck   # independent re-check
```
