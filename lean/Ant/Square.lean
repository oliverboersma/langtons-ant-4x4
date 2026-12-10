import Ant.Checker

/-!
# From the 16 computations to every configuration that fits in a 4×4 square

`checkAnt a` covers the ant on cell `a` of the square, at the origin, facing
north. Translation moves any ant to the origin, and rotation turns any heading
to north. This file proves both symmetries and assembles the reduction. It
takes the computations as a hypothesis, so it can be checked without running them.
-/

open Std

namespace Ant

/-! ## Translation invariance -/

theorem shift_pos (w : Point) (s : State) : (shift w s).pos = add s.pos w := rfl
theorem shift_dir (w : Point) (s : State) : (shift w s).dir = s.dir := rfl
theorem shift_board (w : Point) (s : State) (q : Point) :
    (shift w s).board q = s.board (sub q w) := rfl

theorem readColor_shift (w : Point) (s : State) (n : Nat) :
    readColor (shift w s) n = readColor s n := by
  unfold readColor
  rw [run_shift, shift_board, shift_pos, sub_add_cancel']

theorem HighwayFrom.of_shift {s : State} {w : Point} {T P : Nat} {v : Point}
    (h : HighwayFrom (shift w s) T P v) : HighwayFrom s T P v := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  rw [run_shift, run_shift, shift_pos, shift_pos] at h1
  rw [run_shift, run_shift, shift_dir, shift_dir] at h2
  refine ⟨add_left_cancel' (v := w) ?_, h2⟩
  rw [h1, add_right_comm']

theorem StandardHighwayFrom.of_shift {s : State} {w : Point} {T : Nat} {v : Point}
    (h : StandardHighwayFrom (shift w s) T v) : StandardHighwayFrom s T v :=
  ⟨h.1.of_shift, fun k => by rw [← readColor_shift w]; exact h.2 k⟩

/-! ## Rotation by 90° (counterclockwise) -/

def rot (p : Point) : Point := (-p.2, p.1)
def rotInv (p : Point) : Point := (p.2, -p.1)

theorem rotInv_rot (p : Point) : rotInv (rot p) = p := by
  cases p; simp only [rot, rotInv, Int.neg_neg]

theorem rot_rotInv (p : Point) : rot (rotInv p) = p := by
  cases p; simp only [rot, rotInv, Int.neg_neg]

theorem rot_add (p q : Point) : rot (add p q) = add (rot p) (rot q) := by
  simp only [rot, add, Int.neg_add]

theorem rotInv_add (p q : Point) : rotInv (add p q) = add (rotInv p) (rotInv q) := by
  simp only [rotInv, add, Int.neg_add]

theorem rot_delta (d : Dir) : rot d.delta = d.left.delta := by
  cases d <;> rfl

def rotS (s : State) : State :=
  { board := fun q => s.board (rotInv q), pos := rot s.pos, dir := s.dir.left }

theorem step_rotS (s : State) : step (rotS s) = rotS (step s) := by
  apply State.ext'
  · funext q
    simp only [step, rotS, rotInv_rot]
    by_cases h : rotInv q = s.pos
    · have hq : q = rot s.pos := by rw [← h, rot_rotInv]
      simp only [hq, rotInv_rot, ↓reduceIte]
    · have hq : q ≠ rot s.pos := fun e => h (by rw [e, rotInv_rot])
      simp only [hq, h, ↓reduceIte]
  · simp only [step, rotS, rotInv_rot, rot_add, rot_delta]
    congr 2
    cases s.board s.pos <;> cases s.dir <;> rfl
  · simp only [step, rotS, rotInv_rot]
    cases s.board s.pos <;> cases s.dir <;> rfl

theorem run_rotS (s : State) (n : Nat) : run (rotS s) n = rotS (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => show step (run (rotS s) n) = _; rw [ih, step_rotS]; rfl

theorem rotS_pos (s : State) : (rotS s).pos = rot s.pos := rfl
theorem rotS_dir (s : State) : (rotS s).dir = s.dir.left := rfl
theorem rotS_board (s : State) (q : Point) : (rotS s).board q = s.board (rotInv q) := rfl

theorem readColor_rotS (s : State) (n : Nat) : readColor (rotS s) n = readColor s n := by
  unfold readColor
  rw [run_rotS, rotS_board, rotS_pos, rotInv_rot]

theorem Dir.left_inj {a b : Dir} (h : a.left = b.left) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem HighwayFrom.of_rotS {s : State} {T P : Nat} {v : Point}
    (h : HighwayFrom (rotS s) T P v) : HighwayFrom s T P (rotInv v) := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  rw [run_rotS, run_rotS, rotS_pos, rotS_pos] at h1
  rw [run_rotS, run_rotS, rotS_dir, rotS_dir] at h2
  refine ⟨?_, Dir.left_inj h2⟩
  rw [← rotInv_rot (run s (n + P)).pos, h1, rotInv_add, rotInv_rot]

theorem StandardHighwayFrom.of_rotS {s : State} {T : Nat} {v : Point}
    (h : StandardHighwayFrom (rotS s) T v) : StandardHighwayFrom s T (rotInv v) :=
  ⟨h.1.of_rotS, fun k => by rw [← readColor_rotS]; exact h.2 k⟩

theorem Diagonal.rotInv {v : Point} (h : Diagonal v) : Diagonal (rotInv v) := by
  obtain ⟨h1, h2⟩ := h
  simp only [Diagonal, Ant.rotInv]
  omega

theorem CaseResult.of_shift {s : State} {w : Point} (h : CaseResult (shift w s)) : CaseResult s :=
  let ⟨T, v, hv, hst⟩ := h.std
  let ⟨u, hu, hb⟩ := h.bound
  ⟨⟨T, v, hv, hst.of_shift⟩, ⟨u, hu, hb.of_shift⟩⟩

theorem CaseResult.of_rotS {s : State} (h : CaseResult (rotS s)) : CaseResult s :=
  let ⟨T, v, hv, hst⟩ := h.std
  let ⟨u, hu, hb⟩ := h.bound
  ⟨⟨T, rotInv v, hv.rotInv, hst.of_rotS⟩, ⟨rotInv u, hu.rotInv, hb.of_rotS⟩⟩

/-! ## Cells of the square -/

theorem inSquare_boxCell (a k : Nat) (hk : k < 16) :
    InSquare (-((a % 4 : Nat) : Int)) (-((a / 4 : Nat) : Int)) (boxCell a k) := by
  simp only [InSquare, boxCell]; omega

theorem boxCell_of_inSquare (a : Nat) (q : Point)
    (h : InSquare (-((a % 4 : Nat) : Int)) (-((a / 4 : Nat) : Int)) q) :
    ∃ k, k < 16 ∧ boxCell a k = q := by
  obtain ⟨x, y⟩ := q
  simp only [InSquare] at h
  refine ⟨(x + (a % 4 : Nat)).toNat + 4 * (y + (a / 4 : Nat)).toNat, by omega, ?_⟩
  simp only [boxCell, Prod.mk.injEq]
  omega

/-! ## The reduction -/

/-- The statement, for one state. -/
def Fits4 (s : State) : Prop :=
  ∀ x0 y0, InSquare x0 y0 s.pos → (∀ q, s.board q = true → InSquare x0 y0 q) → CaseResult s

/-- Ant at the origin facing north: this is exactly what `checkAnt` enumerates. -/
theorem fits4_origin (hall : ∀ a, a < 16 → checkAnt a = true) (s : State)
    (hpos : s.pos = (0, 0)) (hdir : s.dir = .N) : Fits4 s := by
  intro x0 y0 hsq hblack
  rw [hpos] at hsq
  simp only [InSquare] at hsq
  obtain ⟨a, ha, hax, hay⟩ : ∃ a, a < 16 ∧ ((a % 4 : Nat) : Int) = -x0 ∧
      ((a / 4 : Nat) : Int) = -y0 :=
    ⟨(-x0).toNat + 4 * (-y0).toNat, by omega, by omega, by omega⟩
  have hsq' : ∀ q, InSquare x0 y0 q ↔
      InSquare (-((a % 4 : Nat) : Int)) (-((a / 4 : Nat) : Int)) q := by
    intro q; simp only [InSquare]; omega
  let bs := (List.range 16).map fun k => s.board (boxCell a k)
  have hs := allLists_sound 16 _ (hall a ha) bs (by simp [bs])
  have hres := checkCase_sound _ hs
  have heq : (initI a bs).toState = s := by
    apply State.ext'
    · funext q
      show (blackOf a 0 bs ∅).contains q = s.board q
      apply Bool.eq_iff_iff.mpr
      rw [blackOf_contains]
      simp only [HashSet.contains_empty, Bool.false_eq_true, false_or, Nat.zero_add]
      constructor
      · rintro ⟨i, hi, hb, hc⟩
        simp only [bs, List.getElem_map, List.getElem_range] at hb
        rwa [← hc]
      · intro hq
        obtain ⟨k, hk, hc⟩ := boxCell_of_inSquare a q ((hsq' q).mp (hblack q hq))
        refine ⟨k, by simp [bs, hk], ?_, hc⟩
        simp only [bs, List.getElem_map, List.getElem_range, hc]
        exact hq
    · simp only [initI, IState.toState, hpos]
    · simp only [initI, IState.toState, hdir]
  rw [heq] at hres
  exact hres

theorem fits4_north (hall : ∀ a, a < 16 → checkAnt a = true) (s : State)
    (hdir : s.dir = .N) : Fits4 s := by
  intro x0 y0 hpos hblack
  let w := sub (0, 0) s.pos
  have h := fits4_origin hall (shift w s) (add_sub_self _ _) hdir
    (x0 + w.1) (y0 + w.2) ?_ ?_
  · exact h.of_shift
  · simp only [InSquare, shift, add] at hpos ⊢; omega
  · intro q hq
    have := hblack _ hq
    simp only [InSquare, sub] at this ⊢
    omega

theorem fits4_of_rotS {s : State} (h : Fits4 (rotS s)) : Fits4 s := by
  intro x0 y0 hpos hblack
  have := h (-(y0 + 3)) x0
    (by simp only [InSquare, rotS, rot] at hpos ⊢; omega)
    (by
      intro q hq
      have := hblack _ hq
      rw [← rot_rotInv q]
      simp only [InSquare, rot] at this ⊢
      omega)
  exact this.of_rotS

/-- Every configuration in which the ant and all black cells fit in a 4×4 square,
given the 16 computations. -/
theorem fits4_all (hall : ∀ a, a < 16 → checkAnt a = true) (s : State) : Fits4 s := by
  have hN := fits4_north hall
  cases hd : s.dir with
  | N => exact hN s hd
  | E => exact fits4_of_rotS (hN _ (by simp [rotS, hd, Dir.left]))
  | S => exact fits4_of_rotS (fits4_of_rotS (hN _ (by simp [rotS, hd, Dir.left])))
  | W => exact fits4_of_rotS (fits4_of_rotS (fits4_of_rotS
      (hN _ (by simp [rotS, hd, Dir.left]))))

end Ant
