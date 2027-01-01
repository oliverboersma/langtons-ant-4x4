# Langton's ant: highway proofs and a 4×4 exhaustive theorem

| Path | What it is |
|---|---|
| [`lean/`](lean/README.md) | **Lean 4 proof:** every configuration in which the ant and all black cells fit in a 4×4 square eventually builds the standard period-104 highway (`Ant.langton_4x4`). That is 4,194,304 configurations up to translation. It also proves that all of them are on the highway within **152,597 moves**, and that this bound is exact (`langton_4x4_bound`, `langton_4x4_sharp`). The checker logic and the symmetries are kernel-checked, and the 16 exhaustive computations use `native_decide`. **The same for a 5×5 square**, 3,355,443,200 configurations: all are on the highway within **351,374 moves**, and that bound is exact (`langton_5x5`, `langton_5x5_bound`, `langton_5x5_sharp`). |
| [`lean/Steady.lean`](lean/README.md#steady-speed-forces-a-highway-for-every-turning-rule) | **Steady speed forces a highway, for every ant with a word of right and left turns:** from every start with finitely many coloured squares, the ant ends on a highway or its distance is o(t). A full Lean proof, without any computation, of a theorem by T. S. McNamara. |
| [`box5/`](box5/README.md) | **5×5, ant anywhere:** all 3,355,443,200 starts reach the highway, after at most **351,374** moves (exact). Exhaustive C search with certificates. This result is also proved in Lean, in `lean/`. The table of the slowest start for each ant position rests on the C search. |
| [`near/`](near/README.md) | **Up to four black squares within 10 of the ant:** all 1,568,894,692 starts reach the highway, after at most **353,829** moves (exact). Also an exhaustive check of three squares within 20, matching Qunxing's published maxima. The four-square result is also proved in Lean, in `lean/`. The three-square check and the table of the slowest start for each radius rest on the C search. |
| [`three-far/`](three-far/README.md) | **At most three black squares, at any distance:** an independent check, by a separate C++ program, of Qunxing's theorem that all of these starts reach the highway, and of the exact formula for the longest delay when all black squares are within R of the ant. From R = 1,089 on that is **504,386 + 33,580 · ⌊(R − 399) / 46⌋** moves. It isn't a Lean proof. |
| [`twelve/`](twelve/README.md) | **Twelve black squares near a known start:** can the ant visit every square of the plane from only 12 black squares? Not if ten of them come from Aussiemini's start with 13, wherever the other two are. The same holds for ten squares of Payden Miller's start with 13, and for the nine squares that both starts share. The search also found five more starts with 13 black squares from which the ant visits every square. An exhaustive C++ search, not a Lean proof. |
| [`eight/`](eight/README.md) | **Eight black squares near the known starts with nine and ten, and 61 new starts with ten or eleven:** the smallest known starts without a highway have nine black squares. A start with eight shares at most five squares with each of the seven known ones and of the 21 published ones with ten, wherever its other squares are. Nearby there are 32 new starts with ten squares and 29 with eleven that never reach the highway, with a proof by a finite check. Any other start with nine shares at most six. It also settles an open question about Peiyuan Cai's start with twelve: without any three of its squares and with any two others, the ant always reaches the highway. An exhaustive C++ search, not a Lean proof. |
| [`certificates/`](certificates/FORMAT.md) | A small JSON format for highway certificates, with a checker, tests and examples. |
| [`PROOF.md`](PROOF.md) | Write-up covering the blank-grid highway certificate and its exact onset (the ant is on the highway after n moves iff n ≥ 9,977), a short proof of unboundedness for arbitrary boards, prior work, and what is new. |
| `highway_proof.py`, `crosscheck.c` | Python checker for the blank-grid certificate, and an independent C re-check. |
| `make_extra_checks.py` | Writes the two small check programs described in `box5/` and `near/`. |
| `sweep/sweep.c` | Fast C sweep over all 1,048,576 computed 4×4 cases (heading north): certificate time and exact onset for each case. It agrees with the Lean computation. |

## Quick start

```bash
python3 highway_proof.py                       # blank grid: certificate + onset
gcc -O2 -o sweep_bin sweep/sweep.c && ./sweep_bin 5 | head   # one ant cell of the 4×4 sweep
cd lean && lake build                          # Lean proof of 4×4, about 3 min on 4 cores
lake build Box5                                # Lean proof of 5×5, about 15 minutes on 4 cores
lake build Steady                              # Lean proof that steady speed forces a highway, a few seconds
lake build Near4                               # Lean proof for four squares near the ant, about 2.5 hours on 4 cores
```

Requires Lean 4 v4.36.0 (via `elan`); the Lean project has no Mathlib dependency.

## License

MIT. See [LICENSE](LICENSE).
