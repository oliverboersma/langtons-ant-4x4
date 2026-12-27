# Langton's ant: every configuration that fits in a 4×4 square builds the highway, within exactly 152,597 moves

Lean 4 (v4.36.0, core only, no Mathlib). Main theorems, in `Box4.lean`:

```lean
theorem Ant.langton_4x4 (s : State) (x0 y0 : Int) (hant : InSquare x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InSquare x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v

theorem Ant.langton_4x4_bound (s : State) (x0 y0 : Int) (hant : InSquare x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InSquare x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 152597 104 v

theorem Ant.langton_4x4_sharp :
    ∃ s : State, (∃ x0 y0, InSquare x0 y0 s.pos ∧ ∀ q, s.board q = true → InSquare x0 y0 q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 152596 P v
```

**In words.** Take any configuration in which the ant and all black cells lie inside one 4×4 square, with any position and heading for the ant. Then from some time T on, the ant runs the standard highway forever. Its heading repeats every 104 moves, it moves by (±2, ±2) each period, and the colours it reads are exactly the blank-grid highway word. Up to translation, that is 16 ant cells × 4 headings × 2^16 colourings = 4,194,304 starting configurations.

**The exact worst case (a "busy beaver" for the 4×4 square).** Every one of these configurations is already on the highway after **152,597** moves: from then on, the state after n + 104 moves is the state after n moves shifted by a diagonal v. This bound is sharp. For one configuration (`Sweep/Worst.lean`, pictured below), the ant is not on a periodic highway of *any* period after 152,596 moves. For comparison, the blank grid needs 9,977 moves. Earlier exhaustive searches overlap with this result; see [`PROOF.md`](../PROOF.md) §6.

## What you have to trust

* **The statement: `Ant/Spec.lean`, about 100 lines with no proofs.** It defines the rule on a genuinely infinite grid (`Point → Bool`), `run`, `HighwayFrom`, `StandardHighwayFrom` and `InSquare`. Read this file to decide whether the theorem says what you think.
* **The computation.** The 16 modules `Sweep/A00`–`A15` prove `checkAnt a = true` by `native_decide`: about 4.4 billion simulated moves in total, which is far beyond what Lean's kernel can evaluate. `Sweep/Worst.lean` runs one more simulation of 152,700 moves for the sharpness witness. `#print axioms` lists `propext`, `Classical.choice`, `Quot.sound` and the `native_decide` axioms: 16 for `langton_4x4` and `langton_4x4_bound`, 17 for `langton_4x4_sharp`. So the trusted base includes the Lean compiler and runtime, including `Std.HashSet`. It does **not** include the checker's logic: that is proved.
* Everything else is kernel-checked using only the three standard axioms:
  * the certificate theorem (`Ant/Certificate.lean`);
  * the checker's soundness (`Ant/Checker.lean`, `searchT_sound` and `certAt_sound`: if `searchT` returns a time, the spec-level ant builds the standard highway);
  * the reduction from arbitrary positions and headings to the 16 computed cases, using translation and rotation symmetry (`Ant/Square.lean`).

## How the proof works

1. **Certificate (`Certificate.lean`).** Suppose that after one period of P moves from state s₀:
   * the heading is back and the ant has moved by v;
   * every cell visited lies in a region H closed under +v;
   * the board on H+v equals the board on H shifted by v.

   Then every later period is the first one translated. This holds for arbitrary, even infinite, boards. It is the induction from `../PROOF.md` §2.
2. **Checker (`Checker.lean`).** This simulates the ant with a hash set of black cells and tests the certificate every 104 moves. H is the half-plane {p : ⟨p,v⟩ ≥ L}. The checker also checks that the 104 colours read are a cyclic shift of `stdWord`. `checkAnt a` runs this for all 2^16 colourings with the ant on cell `a` of the square, at the origin, facing north. The search allows up to 208,000 moves per case.
3. **Reduction (`Square.lean`).** Translate the ant to the origin and rotate its heading to north. These symmetries are proved, not assumed.
4. **Sharpness (`Box4.lean`).** Suppose the worst configuration were on a highway of period P from 152,596. Together with period 104 from 152,597, that would force the heading after 152,700 moves to equal the heading after 152,596 moves. The `Worst.lean` computation shows they differ.

## Towards larger squares: only first exits matter

`Ant/Escape.lean` is a separate result. The 4×4 theorem doesn't use it.

```lean
theorem Ant.escapes (s : State) (S : List Point) : ∃ n, (run s n).pos ∉ S

theorem Ant.highway_of_exits (N : Nat) (hexit : ∀ e, ExitState N e → BuildsHighway e)
    (s : State) (x0 y0 : Int) (hant : InBox N x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox N x0 y0 q) : BuildsHighway s
```

The first says that the ant leaves every finite set of cells, whatever the board. The theorem is old and was proved in Lean before; see [`PROOF.md`](../PROOF.md) §5. The second says that to settle an N×N square, with the ant anywhere in it and facing any way, it is enough to check the states in which the ant has just left through the top: N columns with 2^(N²) colourings each. This is the reduction used by the C search in [`box5/`](../box5/README.md).

Both use only the three standard axioms.

## The 5×5 theorem

`Box5.lean` does this for N = 5:

```lean
theorem Ant.langton_5x5 (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v

theorem Ant.langton_5x5_bound (s : State) (x0 y0 : Int) (hant : InBox 5 x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox 5 x0 y0 q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 351374 104 v

theorem Ant.langton_5x5_sharp :
    ∃ s : State, (∃ x0 y0, InBox 5 x0 y0 s.pos ∧ ∀ q, s.board q = true → InBox 5 x0 y0 q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 351373 P v
```

Every configuration in which the ant and all black cells lie inside one 5×5 square builds the standard highway, and is on it after 351,374 moves. One configuration is on no highway of any period after 351,373 moves, so the bound is exact. That covers 25 ant cells × 4 headings × 2^25 colourings = 3,355,443,200 configurations up to translation. The C search in [`box5/`](../box5/README.md) found the same number first.

* **What is computed.** All 5 × 2^25 = 167,772,160 exit states, one at a time, in the 40 modules of `Sweep5/`, by `native_decide`.
* **The fast checker (`Ant/FastDef.lean`).** It simulates the ant on a flat 256×256 array instead of a hash set. The highway test uses the fact that, at one fixed phase of the period, a highway ant only ever reads the cells of 22 diagonal lanes. So it compares those lanes with the blank-grid highway.
* **The slower checker still helps.** In very few starts (11 were met among roughly 18 million in one trial) the ant wanders too far for that array. For those, the hash-set checker of the 4×4 proof decides.
* **Why the bound is exact (`Ant/Exact.lean`).** Whatever the colours, the ant leaves the square after at most 85 moves. All exit states except one are on the highway at most 340,080 moves after the exit, well below the maximum. The one exception needs 351,373 moves after the exit. The ant's moves can be undone in only one way, and two moves before that exit the ant was outside the square. So a start in the square takes at most one move to get there: 1 + 351,373 = 351,374.
* **What you have to trust.** As for 4×4: `Ant/Spec.lean`, the definition of `InBox` in `Ant/Escape.lean`, and the Lean compiler and runtime, here including `ByteArray` and `UInt64` as well as `Std.HashSet`. The checker's logic is proved, in `Ant/Fast.lean`. `#print axioms` lists the three standard axioms and the `native_decide` axioms: 43 for `langton_5x5` and `langton_5x5_bound` (the 40 modules, the reference highway, the 85 moves, and the slowest exit), and 44 for `langton_5x5_sharp`.

It isn't part of the default build:

```bash
lake build Box5       # about 15 minutes on 4 cores
```

`lake build fastbench && .lake/build/bin/fastbench 5 2 0 100000` times the fast checker on a range of states (square size, column, first colouring, number of colourings). It is not part of the proof.

`Ant/Escape.lean`, `Ant/FastDef.lean`, `Ant/Fast.lean`, `Ant/Exact.lean` and `Box5.lean` were written with Claude (Anthropic).

## 6×6: the proof is written, the computation is not done

**`langton_6x6` is not a theorem yet.** `Box6.lean` states it, with the exact bound of 500,148 moves, and derives it from 1,536 computations that nobody has run in full. **You can help: [HELP-6x6.md](HELP-6x6.md).** Kenichi Osaki found the result and the slowest start by a [GPU search](https://github.com/To-marigi/langtons-ant-highway/tree/f3af007/box6_all).

* **What is left.** 6 × 2^36 = 412,316,860,416 exit states, in 1,536 parts of 2^28. At the measured speed that is about 2,000 core-hours. The parts don't depend on each other, so they can be built on different machines.
* **What Lean already proves.** If all 1,536 parts hold, every start in a 6×6 square is on the highway after 500,148 moves (`langton_6x6_of_parts` in `Of6.lean`). And that number can't be lowered (`langton_6x6_sharp`), which doesn't depend on the parts.
* **What it checks for that.** That the ant leaves a 6×6 square after at most 164 moves (`Stay6.lean`), that the slowest exit state is on the highway after 500,146 moves, and that the slowest start isn't on a highway after 500,147.
* **How the exact bound follows.** Each part shows that its exit states, except the slowest one, are on the highway 449,280 moves after the exit. The slowest needs 500,146, and three moves before that exit the ant was outside the square. So a start in the square takes at most two moves to get there: 2 + 500,146 = 500,148.

```bash
python3 make_sweep6.py            # writes the parts, which are not in the repository
lake build Of6                    # everything except the parts, about half a minute
lake build Sweep6.C2P181          # one part: column 2, part 181
lake build Box6                   # everything
```

`Box6.lean`, `Of6.lean`, `Stay6.lean`, `Ant/Box6Def.lean`, `make_sweep6.py` and `six.py` were written with Claude (Anthropic).

## Up to four black squares near the ant

`Near4.lean` proves the four-square result of [`near/`](../near/README.md):

```lean
theorem Ant.near4_highway (s : State) (S : List Point) (hS : S.length ≤ 4)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v

theorem Ant.near4_bound (s : State) (S : List Point) (hS : S.length ≤ 4)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) :
    ∃ v, Diagonal v ∧ HighwayFrom s 353829 104 v

theorem Ant.near4_sharp :
    ∃ (s : State) (S : List Point), S.length ≤ 4 ∧
      (∀ q, s.board q = true → q ∈ S ∧ Within 10 s.pos q) ∧
      ∀ P v, 0 < P → ¬ HighwayFrom s 353828 P v
```

Take any start with at most four black squares, each within 10 of the ant in both directions, with any position and heading of the ant. The ant builds the standard highway and is on it after 353,829 moves. One such start is on no highway of any period after 353,828 moves, so the bound is exact. With the ant facing north there are 1,568,894,692 starts. The C search found the same number first.

This says nothing about black squares farther than 10 from the ant.

* **What is computed.** Every start is run on its own, in the 140 modules of `SweepNear4/`, by `native_decide`. The C search is much faster because it groups starts that the ant can't tell apart. The Lean proof doesn't do that.
* **Why none is missed (`Ant/Near.lean`).** The squares of the 21×21 box are numbered. The program takes them from the last to the first, and each is white or, while fewer than four are used, black. `near_sound` proves that this reaches every start, and handles other positions and headings by symmetry.
* **How each start is checked.** By the fast checker of the 5×5 proof. If that doesn't settle a start, a hash-set simulation checks directly that it is on the highway after 353,829 moves.
* **What you have to trust.** `Ant/Spec.lean`, the definition of `Within` in `Ant/Near.lean`, and the Lean compiler and runtime, as for 5×5. `#print axioms` lists the three standard axioms and the `native_decide` axioms: 142 for `near4_highway` and `near4_bound` (the 140 modules, the blank grid, and the reference highway), and 143 for `near4_sharp`.

It isn't part of the default build:

```bash
lake build Near4      # about 2.5 hours on 4 cores
```

`lake build nearbench && .lake/build/bin/nearbench 3 4 147338 0 49` runs the same checker for other radii (radius, number of black squares, bound, first square number, how many). It is not part of the proof.

`Ant/Near.lean` and `Near4.lean` were written with Claude (Anthropic).

## Steady speed forces a highway, for every turning rule

`Steady.lean` proves that no ant with a word of right and left turns can get away at a steady speed without a highway, if only finitely many squares are coloured at the start:

```lean
theorem Steady.ant_steady (n : Nat) (right : Fin (n + 1) → Bool) (c : Config 2 4 (n + 1)) (hc : FinitelyMany c 0) :
    Highway (ant n right) c ∨
      ∀ C : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, C * ((run (ant n right) c t).pos i).natAbs ≤ t
```

So either the ant ends on a highway, or its distance from the start is o(t). `Steady.steady` says the same for any single head with finitely many states and colours, on a grid of any dimension. `Steady.velocity` adds that every such run has a velocity with rational coordinates, which is zero exactly if there is no highway.

The theorem and the idea of the proof are T. S. McNamara's: [*Linear escape forces a highway*](https://github.com/timClicks/turmite-autoresearch/blob/de818dd1d193580089bdfe5ceeb354ad03c3d71e/experiments/active/2026-12-record-speed/PROOF.md), sections 1 and 2. For Langton's ant itself, imfinn had [proved it in Lean](https://imfinn.github.io/langton-ant/positive-speed/) before.

How it works: look at the first times the ant gets to each new row. If two of these records have the same recent history, and the ant doesn't go back beyond that history in between, everything repeats and there is a highway. Otherwise most records need either a slow stretch before them or a deep retreat after them. A retreat to depth d costs at least 2d steps, and it can only pay at a few scales of depth. Adding up over K scales, N records take more than about K·N/2 steps, for every K.

There is no computation in this proof: it depends only on `propext`, `Classical.choice` and `Quot.sound`. `lake build Steady` takes a few seconds. The separately written checker nanoda also accepts the proof. The other sections of McNamara's text (bounds in a strip, lists of fast highways, the ant RLRLLL) are not covered.

## Data (from the independent C sweep in `../sweep/sweep.c`, which agrees with Lean on every case)

Over the 1,048,576 computed cases (heading north):

| Certificate holds within | Cases |
|---|---|
| < 1,000 moves | 298,871 |
| 1,000–5,000 | 494,249 |
| 5,000–10,000 | 144,905 |
| 10,000–20,000 | 80,563 |
| 20,000–50,000 | 28,397 |
| 50,000–100,000 | 1,560 |
| ≥ 100,000 | 31 |

The mean is 4,206 moves. The longest is 152,984 moves (certificate times are multiples of 104). The exact onsets (the least n after which the motion is periodic) are slightly earlier. The maximum is **152,597**, and the runner-up is 152,596 (ant on cell 15, mask 12073). The slowest start is shown below, with y up, `#` black, `.` white, and the ant `A` on a white cell, facing north:

```
# . # .
. # # #
. . # .
# . A .
```

Every case ends on the standard highway. All four diagonal directions occur.

## Build

```bash
lake build            # about 3 min on 4 cores; the 16 Sweep modules run in parallel
lake env lean -e 'import Box4
#print axioms Ant.langton_4x4'
```

`lake build bench && .lake/build/bin/bench 5 12` times the checker on a subset. It is not part of the proof.
