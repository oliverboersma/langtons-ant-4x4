# Langton's ant: every configuration that fits in a 4×4 square builds the highway

Lean 4 (v4.36.0, core only, no Mathlib). Main theorem, in `Box4.lean`:

```lean
theorem Ant.langton_4x4 (s : State) (x0 y0 : Int) (hant : InSquare x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InSquare x0 y0 q) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v
```

**In words.** Take any configuration in which the ant and all black cells lie inside one 4×4 square, with any position and heading for the ant. Then from some time T on, the ant runs the standard highway forever. Its heading repeats every 104 moves, it moves by (±2, ±2) each period, and the colours it reads are exactly the blank-grid highway word. Up to translation, that is 16 ant cells × 4 headings × 2^16 colourings = 4,194,304 starting configurations. As far as I could find, no exhaustive result like this has been published. The search was limited, and arXiv was not reachable from this session.

## What you have to trust

* **The statement: `Ant/Spec.lean`, about 100 lines with no proofs.** It defines the rule on a genuinely infinite grid (`Point → Bool`), `run`, `HighwayFrom`, `StandardHighwayFrom` and `InSquare`. Read this file to decide whether the theorem says what you think.
* **The computation.** The 16 modules in `Sweep/` prove `checkAnt a = true` by `native_decide`: about 4.4 billion simulated moves in total, which is far beyond what Lean's kernel can evaluate. `#print axioms Ant.langton_4x4` lists `propext`, `Classical.choice`, `Quot.sound` and 16 `Ant.checkAnt_*._native.native_decide` axioms. So the trusted base includes the Lean compiler and runtime, including `Std.HashSet`. It does **not** include the checker's logic: that is proved.
* Everything else is kernel-checked using only the three standard axioms:
  * the certificate theorem (`Ant/Certificate.lean`);
  * the checker's soundness (`Ant/Checker.lean`, `search_sound`: if `search` returns `true`, the spec-level ant builds the standard highway);
  * the reduction from arbitrary positions and headings to the 16 computed cases, using translation and rotation symmetry (`Ant/Square.lean`).

## How the proof works

1. **Certificate (`Certificate.lean`).** Suppose that after one period of P moves from state s₀:
   * the heading is back and the ant has moved by v;
   * every cell visited lies in a region H closed under +v;
   * the board on H+v equals the board on H shifted by v.

   Then every later period is the first one translated. This holds for arbitrary, even infinite, boards. It is the induction from `../PROOF.md` §2.
2. **Checker (`Checker.lean`).** This simulates the ant with a hash set of black cells and tests the certificate every 104 moves. H is the half-plane {p : ⟨p,v⟩ ≥ L}. The checker also checks that the 104 colours read are a cyclic shift of `stdWord`. `checkAnt a` runs this for all 2^16 colourings with the ant on cell `a` of the square, at the origin, facing north. The search allows up to 208,000 moves per case.
3. **Reduction (`Square.lean`).** Translate the ant to the origin and rotate its heading to north. These symmetries are proved, not assumed.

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

The mean is 4,206 moves. The longest is 152,984 moves (certificate times are multiples of 104). One of the two slowest starts is shown below, with y up, `#` black, `.` white, and the ant `A` on a white cell, facing north:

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
