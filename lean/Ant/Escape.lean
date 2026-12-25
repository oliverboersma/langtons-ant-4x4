import Ant.Square

/-!
# The ant leaves every square, and only first exits matter

1. **`escapes`**: from any state, on any board (finite or infinite), the ant
   leaves any finite list of cells.
2. **`first_exit`**: if the ant and all black cells start in an N×N square, then
   when the ant first leaves it, all black cells are still inside.
3. **`highway_of_exits`**: so if every `ExitState N` builds the standard highway,
   then every start in an N×N square does. In an `ExitState N` the ant stands just
   above one of the N columns, facing north, and all black cells are in the square.
   That is N × 2^(N²) states, instead of 4 × N² × 2^(N²) starts.

No computation happens here, and `native_decide` is not used.

Part 1 is the known theorem that the ant's path is unbounded (Bunimovich and
Troubetzkoy 1992), with the corner argument of PROOF.md §5. Here it is an induction:
take a cell `c` of the list with the largest `x + y`. Without `c` the list is
shorter, so the ant keeps coming back to `c`. It always arrives there the same way
and must turn the same way, but the colour has flipped in between.
-/

namespace Ant

/-! ## Parity: a cell is always entered along the same axis -/

def Dir.vertical : Dir → Bool
  | .N | .S => true
  | .E | .W => false

/-- The parity of `x + y`, plus one if the ant faces north or south. -/
def phase (s : State) : Int :=
  (s.pos.1 + s.pos.2 + if s.dir.vertical then 1 else 0) % 2

theorem phase_step (s : State) : phase (step s) = phase s := by
  obtain ⟨b, ⟨x, y⟩, d⟩ := s
  simp only [phase, step]
  cases b (x, y) <;> cases d <;>
    simp [Dir.left, Dir.right, Dir.vertical, Dir.delta, add] <;> omega

theorem phase_run (s : State) (n : Nat) : phase (run s n) = phase s := by
  induction n with
  | zero => rfl
  | succ n ih => show phase (step (run s n)) = _; rw [phase_step, ih]

theorem vertical_eq {a b : State} (hp : phase a = phase b) (hpos : a.pos = b.pos) :
    a.dir.vertical = b.dir.vertical := by
  simp only [phase, hpos] at hp
  cases ha : a.dir.vertical <;> cases hb : b.dir.vertical <;> simp [ha, hb] at hp ⊢ <;> omega

/-! ## One visit to the corner -/

/-- If the ant arrives at a cell and leaves it again without ever standing on a cell with a
larger `x + y`, then the colour it finds there depends only on the axis of its arrival. -/
theorem corner_colour (s : State)
    (hin : (sub s.pos s.dir.delta).1 + (sub s.pos s.dir.delta).2 ≤ s.pos.1 + s.pos.2)
    (hout : (step s).pos.1 + (step s).pos.2 ≤ s.pos.1 + s.pos.2) :
    s.board s.pos = s.dir.vertical := by
  obtain ⟨b, ⟨x, y⟩, d⟩ := s
  simp only [step] at hin hout ⊢
  cases hb : b (x, y) <;> cases d <;>
    simp [hb, Dir.left, Dir.right, Dir.vertical, Dir.delta, add, sub] at hin hout ⊢ <;> omega

/-- A cell keeps its colour while the ant is elsewhere. -/
theorem board_unvisited (s : State) (c : Point) (n : Nat)
    (h : ∀ i, i < n → (run s i).pos ≠ c) : (run s n).board c = s.board c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih fun i hi => h i (by omega)]
    show (if c = (run s n).pos then _ else _) = _
    exact ite_eq_right fun e => h n (by omega) e.symm

/-! ## The ant leaves every finite list of cells -/

theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ i, i < n → ¬ p i := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hi : ∃ i, i < n ∧ p i
    · obtain ⟨i, hin, hpi⟩ := hi; exact ih i hin hpi
    · exact ⟨n, hn, fun i hin hpi => hi ⟨i, hin, hpi⟩⟩

theorem exists_corner (S : List Point) (hS : S ≠ []) :
    ∃ c, c ∈ S ∧ ∀ q, q ∈ S → q.1 + q.2 ≤ c.1 + c.2 := by
  induction S with
  | nil => exact absurd rfl hS
  | cons a S ih =>
    by_cases hn : S = []
    · subst hn; exact ⟨a, by simp, fun q hq => by simp at hq; subst hq; exact Int.le_refl _⟩
    · obtain ⟨c, hc, hmax⟩ := ih hn
      by_cases hac : a.1 + a.2 ≤ c.1 + c.2
      · refine ⟨c, List.mem_cons_of_mem _ hc, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hac
        · exact hmax q hq
      · refine ⟨a, List.mem_cons_self, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Int.le_refl _
        · have := hmax q hq; omega

theorem escapes_aux (k : Nat) : ∀ S : List Point, S.length = k → ∀ s, ∃ n, (run s n).pos ∉ S := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro S hk s
    apply Classical.byContradiction
    intro hno
    have stay : ∀ n, (run s n).pos ∈ S := fun n =>
      Classical.byContradiction fun h => hno ⟨n, h⟩
    obtain ⟨c, hc, hmax⟩ := exists_corner S (List.ne_nil_of_mem (stay 0))
    -- the ant comes back to `c` after any time `m`
    have back : ∀ m, ∃ i, (run s (m + i)).pos = c := by
      intro m
      have hlt : (S.filter (· ≠ c)).length < k := by
        rw [← hk]
        exact List.length_filter_lt_length_iff_exists.mpr ⟨c, hc, by simp⟩
      obtain ⟨i, hi⟩ := ih _ hlt _ rfl (run s m)
      rw [← run_add] at hi
      refine ⟨i, Classical.byContradiction fun hne => hi ?_⟩
      exact List.mem_filter.mpr ⟨stay _, by simpa using hne⟩
    -- the colour at any visit after time 0
    have colour : ∀ n, (run s (n + 1)).pos = c →
        (run s (n + 1)).board c = (run s (n + 1)).dir.vertical := by
      intro n hn
      have h := corner_colour (run s (n + 1)) ?_ ?_
      · rwa [hn] at h
      · have e : sub (run s (n + 1)).pos (run s (n + 1)).dir.delta = (run s n).pos :=
          sub_add_cancel' _ _
        rw [e, hn]; exact hmax _ (stay n)
      · rw [hn]; exact hmax _ (stay (n + 2))
    -- two visits in a row, the second one `j + 1` moves after the first
    obtain ⟨i, hi⟩ := back 1
    rw [Nat.add_comm] at hi
    obtain ⟨j, hj, hbetween⟩ := exists_least (back (i + 1 + 1))
    have h1 := colour i hi
    have h2 := colour (i + 1 + j) (by rw [← hj]; congr 2; omega)
    have hsame := vertical_eq (a := run s (i + 1 + j + 1)) (b := run s (i + 1))
      (by rw [phase_run, phase_run]) (by rw [hi, ← hj]; congr 2; omega)
    have hkeep := board_unvisited (run s (i + 1 + 1)) c j
      (fun l hl => by rw [← run_add]; exact hbetween l hl)
    rw [← run_add, show i + 1 + 1 + j = i + 1 + j + 1 by omega] at hkeep
    have hflip : (run s (i + 1 + 1)).board c = !(run s (i + 1)).board c := by
      show (if c = (run s (i + 1)).pos then _ else _) = _
      rw [ite_eq_left hi.symm, hi]
    rw [h2, hsame, hflip, h1] at hkeep
    cases hv : (run s (i + 1)).dir.vertical <;> rw [hv] at hkeep <;> exact absurd hkeep (by decide)

/-- **The ant leaves every finite set of cells**, from any state on any board. -/
theorem escapes (s : State) (S : List Point) : ∃ n, (run s n).pos ∉ S :=
  escapes_aux _ S rfl s

/-! ## Squares -/

/-- `q` lies in the N×N square with lower-left cell `(x0, y0)`. -/
def InBox (N : Nat) (x0 y0 : Int) (q : Point) : Prop :=
  x0 ≤ q.1 ∧ q.1 < x0 + N ∧ y0 ≤ q.2 ∧ q.2 < y0 + N

/-- `InSquare`, used in the 4×4 theorem, is the case N = 4. -/
theorem inBox_four (x0 y0 : Int) (q : Point) : InBox 4 x0 y0 q ↔ InSquare x0 y0 q := Iff.rfl

def boxCells (N : Nat) (x0 y0 : Int) : List Point :=
  (List.range N).flatMap fun (i : Nat) => (List.range N).map fun (j : Nat) => (x0 + (i : Int), y0 + (j : Int))

theorem mem_boxCells {N : Nat} {x0 y0 : Int} {q : Point} (h : InBox N x0 y0 q) :
    q ∈ boxCells N x0 y0 := by
  obtain ⟨x, y⟩ := q
  simp only [InBox] at h
  simp only [boxCells, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨(x - x0).toNat, by omega, (y - y0).toNat, by omega, by omega, by omega⟩

/-- The ant leaves every square. -/
theorem escapes_box (s : State) (N : Nat) (x0 y0 : Int) : ∃ n, ¬ InBox N x0 y0 (run s n).pos :=
  let ⟨n, hn⟩ := escapes s (boxCells N x0 y0)
  ⟨n, fun h => hn (mem_boxCells h)⟩

/-! ## The first exit -/

/-- The ant's last move took it out of the square, and all black cells are inside. -/
structure JustLeft (N : Nat) (x0 y0 : Int) (e : State) : Prop where
  before : InBox N x0 y0 (sub e.pos e.dir.delta)
  outside : ¬ InBox N x0 y0 e.pos
  black : ∀ q, e.board q = true → InBox N x0 y0 q

theorem black_run {s : State} {N : Nat} {x0 y0 : Int}
    (hblack : ∀ q, s.board q = true → InBox N x0 y0 q) (n : Nat)
    (hin : ∀ i, i < n → InBox N x0 y0 (run s i).pos) :
    ∀ q, (run s n).board q = true → InBox N x0 y0 q := by
  intro q hq
  apply Classical.byContradiction
  intro hout
  rw [board_unvisited s q n fun i hi e => hout (e ▸ hin i hi)] at hq
  exact hout (hblack q hq)

/-- If the ant and all black cells start in the square, then all black cells are still inside
when the ant first leaves it. -/
theorem first_exit (s : State) (N : Nat) (x0 y0 : Int) (hant : InBox N x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox N x0 y0 q) :
    ∃ n, (∀ i, i < n → InBox N x0 y0 (run s i).pos) ∧ JustLeft N x0 y0 (run s n) := by
  obtain ⟨n, hn, hleast⟩ := exists_least (escapes_box s N x0 y0)
  have hin : ∀ i, i < n → InBox N x0 y0 (run s i).pos := fun i hi =>
    Classical.byContradiction (hleast i hi)
  refine ⟨n, hin, ?_, hn, black_run hblack n hin⟩
  cases n with
  | zero => exact absurd hant hn
  | succ n =>
    have e : sub (run s (n + 1)).pos (run s (n + 1)).dir.delta = (run s n).pos :=
      sub_add_cancel' _ _
    rw [e]; exact hin n (by omega)

/-! ## Turning and moving the exit to a standard place -/

/-- The ant is just above the square `[0, N) × [0, N)`, facing north, and all black cells are
in the square. -/
structure ExitState (N : Nat) (e : State) : Prop where
  dir : e.dir = .N
  column : 0 ≤ e.pos.1 ∧ e.pos.1 < N
  above : e.pos.2 = N
  black : ∀ q, e.board q = true → InBox N 0 0 q

def BuildsHighway (s : State) : Prop := ∃ T v, Diagonal v ∧ StandardHighwayFrom s T v

theorem BuildsHighway.of_run {s : State} {n : Nat} (h : BuildsHighway (run s n)) :
    BuildsHighway s :=
  let ⟨_, v, hv, hst⟩ := h; ⟨_, v, hv, hst.of_run⟩

theorem BuildsHighway.of_shift {s : State} {w : Point} (h : BuildsHighway (shift w s)) :
    BuildsHighway s :=
  let ⟨T, v, hv, hst⟩ := h; ⟨T, v, hv, hst.of_shift⟩

theorem BuildsHighway.of_rotS {s : State} (h : BuildsHighway (rotS s)) : BuildsHighway s :=
  let ⟨T, v, hv, hst⟩ := h; ⟨T, rotInv v, hv.rotInv, hst.of_rotS⟩

/-- The start builds the standard highway, and is on a highway of period 104 after at most `T`
moves. -/
structure HighwayBy (T : Nat) (s : State) : Prop where
  builds : BuildsHighway s
  bound : ∃ v, Diagonal v ∧ HighwayFrom s T 104 v

theorem HighwayBy.of_run {s : State} {n T : Nat} (h : HighwayBy T (run s n)) :
    HighwayBy (n + T) s :=
  let ⟨v, hv, hw⟩ := h.bound; ⟨h.builds.of_run, v, hv, hw.of_run⟩

theorem HighwayBy.mono {s : State} {T T' : Nat} (h : HighwayBy T s) (hT : T ≤ T') :
    HighwayBy T' s :=
  let ⟨v, hv, hw⟩ := h.bound; ⟨h.builds, v, hv, hw.mono hT⟩

theorem HighwayBy.of_shift {s : State} {w : Point} {T : Nat} (h : HighwayBy T (shift w s)) :
    HighwayBy T s :=
  let ⟨v, hv, hw⟩ := h.bound; ⟨h.builds.of_shift, v, hv, hw.of_shift⟩

theorem HighwayBy.of_rotS {s : State} {T : Nat} (h : HighwayBy T (rotS s)) : HighwayBy T s :=
  let ⟨v, hv, hw⟩ := h.bound; ⟨h.builds.of_rotS, rotInv v, hv.rotInv, hw.of_rotS⟩

theorem JustLeft.exitState {N : Nat} {x0 y0 : Int} {e : State} (h : JustLeft N x0 y0 e)
    (hd : e.dir = .N) : ExitState N (shift (-x0, -y0) e) := by
  obtain ⟨hb, ho, hk⟩ := h
  simp only [InBox, sub, hd, Dir.delta] at hb ho
  refine ⟨hd, ?_, ?_, ?_⟩
  · simp only [shift, add]; omega
  · simp only [shift, add]; omega
  · intro q hq
    have := hk _ hq
    simp only [InBox, sub] at this ⊢
    omega

theorem JustLeft.rotS {N : Nat} {x0 y0 : Int} {e : State} (h : JustLeft N x0 y0 e) :
    JustLeft N (-(y0 + N - 1)) x0 (rotS e) := by
  obtain ⟨hb, ho, hk⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have he : sub (Ant.rotS e).pos (Ant.rotS e).dir.delta = rot (sub e.pos e.dir.delta) := by
      rw [rotS_pos, rotS_dir, ← rot_delta]
      apply Prod.ext <;> simp only [rot, sub] <;> omega
    rw [he]; simp only [InBox, rot] at hb ⊢; omega
  · simp only [InBox, rotS_pos, rot] at ho ⊢; omega
  · intro q hq
    have h' : InBox N x0 y0 (rotInv q) := hk _ hq
    simp only [InBox, rotInv] at h' ⊢
    omega

/-- **Only first exits matter.** If every state in which the ant has just left the square
`[0, N) × [0, N)` through the top builds the standard highway, then so does every start in which
the ant and all black cells lie in one N×N square, for any position and heading of the ant. -/
theorem highway_of_exits (N : Nat) (hexit : ∀ e, ExitState N e → BuildsHighway e)
    (s : State) (x0 y0 : Int) (hant : InBox N x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox N x0 y0 q) : BuildsHighway s := by
  have north : ∀ e x0 y0, JustLeft N x0 y0 e → e.dir = .N → BuildsHighway e :=
    fun e _ _ h hd => (hexit _ (h.exitState hd)).of_shift
  obtain ⟨n, -, h⟩ := first_exit s N x0 y0 hant hblack
  apply BuildsHighway.of_run (n := n)
  generalize run s n = e at h
  cases hd : e.dir with
  | N => exact north _ _ _ h hd
  | E => exact (north _ _ _ h.rotS (by simp [rotS_dir, hd, Dir.left])).of_rotS
  | S => exact (north _ _ _ h.rotS.rotS (by simp [rotS_dir, hd, Dir.left])).of_rotS.of_rotS
  | W => exact (north _ _ _ h.rotS.rotS.rotS
      (by simp [rotS_dir, hd, Dir.left])).of_rotS.of_rotS.of_rotS

end Ant
