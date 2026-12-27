import Ant.Fast

/-!
# Tools for the exact 5×5 and 6×6 bounds

* `exit_within`: an ant inside a 5×5 square has left it after at most 85 moves, whatever the board.
  `exit_within_of` does this for other squares.
* `two_back`: where the ant was two moves ago, read off from the present state. `back` goes back any
  number of moves.
* `checkBy`: is one given state on the highway after `B` moves?
-/

open Std

namespace Ant

/-! ## The ant can't stay in the square for long -/

/-- `K` lists cells whose colour is known, newest first. Unknown colours are tried both ways.
Returns `true` if in every case the ant is outside `[0, N) × [0, N)` after at most `n` moves. -/
def leaves (N : Nat) : Nat → List (Point × Bool) → Point → Dir → Bool
  | n, K, p, d =>
    if !(decide (0 ≤ p.1) && decide (p.1 < N) && decide (0 ≤ p.2) && decide (p.2 < N)) then true
    else match n with
      | 0 => false
      | n + 1 =>
        let next := fun b : Bool =>
          let d' := if b then d.left else d.right
          leaves N n ((p, !b) :: K) (add p d'.delta) d'
        match K.lookup p with
        | some b => next b
        | none => next true && next false

theorem leaves_sound (N n : Nat) (K : List (Point × Bool)) (s : State)
    (hK : ∀ q b, K.lookup q = some b → s.board q = b) (h : leaves N n K s.pos s.dir = true) :
    ∃ k, k ≤ n ∧ ¬ InBox N 0 0 (run s k).pos := by
  induction n generalizing K s with
  | zero =>
    unfold leaves at h
    split at h
    · rename_i hout
      refine ⟨0, Nat.le_refl _, fun hin => ?_⟩
      simp only [InBox, run] at hin
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hout
      omega
    · exact absurd h Bool.false_ne_true
  | succ n ih =>
    unfold leaves at h
    split at h
    · rename_i hout
      refine ⟨0, Nat.zero_le _, fun hin => ?_⟩
      simp only [InBox, run] at hin
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hout
      omega
    · have next : ∀ b, s.board s.pos = b →
          leaves N n ((s.pos, !b) :: K) (add s.pos (if b then s.dir.left else s.dir.right).delta)
            (if b then s.dir.left else s.dir.right) = true →
          ∃ k, k ≤ n + 1 ∧ ¬ InBox N 0 0 (run s k).pos := by
        intro b hb hl
        subst hb
        have hK' : ∀ q b, ((s.pos, !s.board s.pos) :: K).lookup q = some b →
            (step s).board q = b := by
          intro q b hq
          show (if q = s.pos then !s.board s.pos else s.board q) = b
          by_cases e : q = s.pos
          · subst e
            rw [ite_eq_left rfl]
            simpa [List.lookup] using hq
          · have e' : (q == s.pos) = false := beq_eq_false_iff_ne.mpr e
            rw [ite_eq_right e]
            simp only [List.lookup, e'] at hq
            exact hK q b hq
        obtain ⟨k, hk, ho⟩ := ih _ (step s) hK' hl
        exact ⟨k + 1, by omega, by rw [run_succ']; exact ho⟩
      simp only at h
      split at h
      · rename_i b hb
        exact next b (hK _ _ hb) h
      · rw [Bool.and_eq_true] at h
        cases hb : s.board s.pos with
        | true => exact next true hb h.1
        | false => exact next false hb h.2

/-- `leaves` for the ant at any height of column `x` and any heading. -/
def columnLeaves (N n x : Nat) : Bool :=
  (List.range N).all fun y =>
    [Dir.N, Dir.E, Dir.S, Dir.W].all fun d => leaves N n [] ((x : Int), (y : Int)) d

/-- An ant inside an N×N square has left it after at most `n` moves, whatever the board. -/
theorem exit_within_of {N n : Nat} (ha : ∀ x, x < N → columnLeaves N n x = true) (s : State)
    (h : InBox N 0 0 s.pos) : ∃ k, k ≤ n ∧ ¬ InBox N 0 0 (run s k).pos := by
  simp only [columnLeaves, List.all_eq_true, List.mem_range] at ha
  simp only [InBox] at h
  have h1 := ha s.pos.1.toNat (by omega) s.pos.2.toNat (by omega) s.dir (by cases s.dir <;> simp)
  have e : ((s.pos.1.toNat : Int), (s.pos.2.toNat : Int)) = s.pos := by
    apply Prod.ext <;> simp only <;> omega
  rw [e] at h1
  exact leaves_sound N n [] s (fun q b hq => by simp at hq) h1

def allLeave : Bool := (List.range 5).all (columnLeaves 5 85)

theorem allLeave_ok : allLeave = true := by native_decide

/-- An ant inside a 5×5 square has left it after at most 85 moves, whatever the board. -/
theorem exit_within (s : State) (h : InBox 5 0 0 s.pos) :
    ∃ k, k ≤ 85 ∧ ¬ InBox 5 0 0 (run s k).pos :=
  exit_within_of (fun x hx => List.all_eq_true.mp allLeave_ok x (List.mem_range.mpr hx)) s h

/-! ## One and two moves back -/

theorem one_back (s : State) : s.pos = sub (step s).pos (step s).dir.delta ∧
    s.dir = if (step s).board s.pos then (step s).dir.left else (step s).dir.right := by
  refine ⟨(sub_add_cancel' _ _).symm, ?_⟩
  simp only [step, ite_true]
  cases s.board s.pos <;> cases s.dir <;> rfl

theorem two_back (s : State) {e : State} (h : run s 2 = e) :
    let p := sub e.pos e.dir.delta
    s.pos = sub p (if e.board p then e.dir.left else e.dir.right).delta := by
  subst h
  have h1 := one_back (step s)
  have h2 := one_back s
  show s.pos = sub (sub (step (step s)).pos (step (step s)).dir.delta)
    (if (step (step s)).board (sub (step (step s)).pos (step (step s)).dir.delta)
      then (step (step s)).dir.left else (step (step s)).dir.right).delta
  rw [← h1.1, h2.1, h1.2]

/-- One move back. -/
def prev (s : State) : State :=
  let p := sub s.pos s.dir.delta
  { board := fun q => if q = p then !s.board p else s.board q
    pos := p
    dir := if s.board p then s.dir.left else s.dir.right }

theorem prev_step (s : State) : prev (step s) = s := by
  have h := one_back s
  apply State.ext'
  · funext q
    simp only [prev, ← h.1]
    by_cases hq : q = s.pos
    · subst hq; simp [step]
    · simp [step, hq]
  · exact h.1.symm
  · simp only [prev, ← h.1]; exact h.2.symm

/-- `k` moves back. -/
def back : Nat → State → State
  | 0, s => s
  | k + 1, s => back k (prev s)

theorem back_run (k : Nat) (s : State) : back k (run s k) = s := by
  induction k with
  | zero => rfl
  | succ k ih => show back k (prev (step (run s k))) = s; rw [prev_step]; exact ih

def iprev (c : IState) : IState :=
  let p := sub c.pos c.dir.delta
  let b := c.black.contains p
  { black := if b then c.black.erase p else c.black.insert p
    pos := p
    dir := if b then c.dir.left else c.dir.right }

theorem iprev_toState (c : IState) : (iprev c).toState = prev c.toState := by
  apply State.ext'
  · funext q
    simp only [IState.toState, iprev, prev]
    cases hb : c.black.contains (sub c.pos c.dir.delta)
    · simp only [Bool.false_eq_true, ↓reduceIte, HashSet.contains_insert]
      by_cases hq : q = sub c.pos c.dir.delta
      · subst hq; simp [hb]
      · simp [hq, Ne.symm hq]
    · simp only [↓reduceIte, HashSet.contains_erase]
      by_cases hq : q = sub c.pos c.dir.delta
      · subst hq; simp
      · simp [hq, Ne.symm hq]
  · rfl
  · rfl

def iback : Nat → IState → IState
  | 0, c => c
  | k + 1, c => iback k (iprev c)

theorem iback_toState (k : Nat) (c : IState) : (iback k c).toState = back k c.toState := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => show (iback k (iprev c)).toState = _; rw [ih, iprev_toState]; rfl

/-! ## The onset of one state -/

/-- Find a certificate at some time `T`; if `T > B`, also check the period directly from `B`
to `T`. -/
def checkBy (B fuel : Nat) (c : IState) : Bool :=
  match searchT fuel 0 c with
  | none => false
  | some T =>
    decide (T ≤ B) ||
      (let cT := irun T c
       periodicUpTo (T - B) (sub (irun 104 cT).pos cT.pos) (traceSD (T - B + 105) (irun B c)))

theorem checkBy_sound (B fuel : Nat) (c : IState) (h : checkBy B fuel c = true) :
    HighwayBy B c.toState := by
  unfold checkBy at h
  split at h
  · exact absurd h Bool.false_ne_true
  · rename_i T hT
    obtain ⟨m, hTm, hcert⟩ := searchT_sound _ _ _ _ hT
    subst hTm
    simp only [Nat.zero_add] at h
    obtain ⟨hv, hw, T', hstd⟩ := certAt_sound _ hcert
    rw [irun_toState] at hw hstd
    have hw' := hw.of_run
    rw [Nat.add_zero] at hw'
    refine ⟨⟨m + T', _, hv, hstd.of_run⟩, _, hv, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hle | hper
    · exact hw'.mono hle
    · intro n hn
      by_cases hnm : m ≤ n
      · exact hw' n hnm
      · have hpm := periodicUpTo_sound _ _ _ hper (n - B) (by omega)
        rw [irun_toState, ← run_add, ← run_add] at hpm
        have e1 : B + (n - B + 104) = n + 104 := by omega
        have e2 : B + (n - B) = n := by omega
        rw [e1, e2] at hpm
        exact hpm

/-- If the motion has period 104 from `B` on, but the headings after `A` and `A + 104` moves differ,
then it has no period at all from `A` on. -/
theorem not_highway_of_dirs {s : State} {A B : Nat} {u : Point} (hb : HighwayFrom s B 104 u)
    (hAB : B ≤ A + 104) (hd : (run s (A + 104)).dir ≠ (run s A).dir) (P : Nat) (v : Point)
    (hP : 0 < P) : ¬ HighwayFrom s A P v := by
  intro h
  have hP' : ∀ j, (run s (A + j * P)).dir = (run s A).dir := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (h (A + j * P) (by omega)).2
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, this, ih]
  have h104 : ∀ j, (run s (A + 104 + j * 104)).dir = (run s (A + 104)).dir := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hb (A + 104 + j * 104) (by omega)).2
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, this, ih]
  apply hd
  have e : A + 104 + (P - 1) * 104 = A + 104 * P := by omega
  rw [← h104 (P - 1), e, hP' 104]

theorem dirs_toState {c : IState} {m n : Nat} (h : (irun m c).dir ≠ (irun n c).dir) :
    (run c.toState m).dir ≠ (run c.toState n).dir := by
  rw [← irun_toState, ← irun_toState]; exact h

/-! ## From a start to its first exit through the top -/

/-- The start's first exit from the square with corner `(x0, y0)` comes after `n` moves. -/
def ExitsAt (N : Nat) (x0 y0 : Int) (s : State) (n : Nat) : Prop :=
  (∀ i, i < n → InBox N x0 y0 (run s i).pos) ∧ JustLeft N x0 y0 (run s n)

theorem ExitsAt.rotS {N x0 y0 s n} (h : ExitsAt N x0 y0 s n) :
    ExitsAt N (-(y0 + N - 1)) x0 (rotS s) n := by
  refine ⟨fun i hi => ?_, by rw [run_rotS]; exact h.2.rotS⟩
  have := h.1 i hi
  rw [run_rotS, rotS_pos]
  simp only [InBox, rot] at this ⊢; omega

/-- To bound all starts in a square, it is enough to bound those whose first exit is through the
top of `[0, N) × [0, N)`. -/
theorem highwayBy_of_exits (N B : Nat)
    (H : ∀ s n, (∀ i, i < n → InBox N 0 0 (run s i).pos) → ExitState N (run s n) → HighwayBy B s)
    (s : State) (x0 y0 : Int) (hant : InBox N x0 y0 s.pos)
    (hblack : ∀ q, s.board q = true → InBox N x0 y0 q) : HighwayBy B s := by
  have north : ∀ s x0 y0 n, ExitsAt N x0 y0 s n → (run s n).dir = .N → HighwayBy B s := by
    intro s x0 y0 n h hd
    refine HighwayBy.of_shift (w := (-x0, -y0)) (H _ n (fun i hi => ?_) ?_)
    · have := h.1 i hi
      rw [run_shift, shift_pos]
      simp only [InBox, add] at this ⊢; omega
    · rw [run_shift]; exact h.2.exitState hd
  obtain ⟨n, h⟩ : ∃ n, ExitsAt N x0 y0 s n := first_exit s N x0 y0 hant hblack
  cases hd : (run s n).dir with
  | N => exact north _ _ _ _ h hd
  | E => exact (north _ _ _ _ h.rotS (by simp [run_rotS, rotS_dir, hd, Dir.left])).of_rotS
  | S => exact (north _ _ _ _ h.rotS.rotS
      (by simp [run_rotS, rotS_dir, hd, Dir.left])).of_rotS.of_rotS
  | W => exact (north _ _ _ _ h.rotS.rotS.rotS
      (by simp [run_rotS, rotS_dir, hd, Dir.left])).of_rotS.of_rotS.of_rotS

end Ant
