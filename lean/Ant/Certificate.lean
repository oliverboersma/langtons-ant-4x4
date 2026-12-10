import Ant.Spec

/-!
# The highway certificate

If, after one period of `P` moves starting from `s0`,
* the heading is back and the ant has moved by `v`,
* every cell the ant stood on lies in a region `H` that is closed under `+ v`, and
* the board on `H + v` after the period is the board on `H` before it, shifted by `v`,

then the period repeats forever, translated by `v` each time (`cert_highway`).
This is the induction of PROOF.md §2, for arbitrary (even infinite) boards.
-/

namespace Ant

/-! ## Points -/

theorem sub_add_cancel' (p v : Point) : sub (add p v) v = p := by
  cases p; cases v; simp only [add, sub, Int.add_sub_cancel]

theorem add_sub_cancel' (q v : Point) : add (sub q v) v = q := by
  cases q; cases v; simp only [add, sub, Int.sub_add_cancel]

theorem add_sub_self (p q : Point) : add p (sub q p) = q := by
  cases p; cases q; simp only [add, sub, Prod.mk.injEq]; omega

theorem add_right_comm' (p v w : Point) : add (add p v) w = add (add p w) v := by
  cases p; cases v; cases w; simp only [add, Prod.mk.injEq]; omega

theorem add_left_cancel' {p q v : Point} (h : add p v = add q v) : p = q := by
  rw [← sub_add_cancel' p v, h, sub_add_cancel']

theorem State.ext' {a b : State} (h1 : a.board = b.board) (h2 : a.pos = b.pos)
    (h3 : a.dir = b.dir) : a = b := by
  cases a; cases b; simp_all

/-! ## Running -/

theorem run_add (s : State) (m n : Nat) : run s (m + n) = run (run s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => show step (run s (m + n)) = step (run (run s m) n); rw [ih]

theorem run_succ' (s : State) (n : Nat) : run s (n + 1) = run (step s) n := by
  rw [Nat.add_comm, run_add]; rfl

theorem readColor_run (s : State) (T n : Nat) : readColor (run s T) n = readColor s (T + n) := by
  simp only [readColor, run_add]

/-! ## Agreement on a region, and locality -/

structure Agree (G : Point → Prop) (a b : State) : Prop where
  pos : a.pos = b.pos
  dir : a.dir = b.dir
  board : ∀ q, G q → a.board q = b.board q

theorem Agree.refl (G : Point → Prop) (a : State) : Agree G a a := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Agree.trans {G} {a b c : State} (h1 : Agree G a b) (h2 : Agree G b c) : Agree G a c :=
  ⟨h1.pos.trans h2.pos, h1.dir.trans h2.dir, fun q hq => (h1.board q hq).trans (h2.board q hq)⟩

theorem Agree.mono {G G' : Point → Prop} {a b : State} (h : Agree G a b) (hG : ∀ q, G' q → G q) :
    Agree G' a b :=
  ⟨h.pos, h.dir, fun q hq => h.board q (hG q hq)⟩

/-- A move only reads and writes the cell under the ant. -/
theorem Agree.step' {G} {a b : State} (h : Agree G a b) (hg : G b.pos) :
    Agree G (step a) (step b) := by
  have hb : a.board b.pos = b.board b.pos := h.board _ hg
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, h.pos, h.dir, hb]
  · simp only [step, h.pos, h.dir, hb]
  · intro q hq
    simp only [step, h.pos, hb]
    split
    · rfl
    · exact h.board q hq

theorem Agree.run' {G} {a b : State} (h : Agree G a b) (m : Nat)
    (hv : ∀ i, i < m → G (run b i).pos) : Agree G (run a m) (run b m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact (ih fun i hi => hv i (by omega)).step' (hv m (by omega))

/-! ## Translation -/

def shift (v : Point) (s : State) : State :=
  { board := fun q => s.board (sub q v), pos := add s.pos v, dir := s.dir }

theorem step_shift (v : Point) (s : State) : step (shift v s) = shift v (step s) := by
  apply State.ext'
  · funext q
    simp only [step, shift, sub_add_cancel']
    by_cases h : sub q v = s.pos
    · have hq : q = add s.pos v := by rw [← h, add_sub_cancel']
      simp only [hq, ↓reduceIte, sub_add_cancel']
    · have hq : q ≠ add s.pos v := fun e => h (by rw [e, sub_add_cancel'])
      simp only [hq, h, ↓reduceIte]
  · simp only [step, shift, sub_add_cancel', add_right_comm']
  · simp only [step, shift, sub_add_cancel']

theorem run_shift (v : Point) (s : State) (n : Nat) : run (shift v s) n = shift v (run s n) := by
  induction n with
  | zero => rfl
  | succ n ih => show step (run (shift v s) n) = _; rw [ih, step_shift]; rfl

theorem Agree.shift' {G} {a b : State} (v : Point) (h : Agree G a b) :
    Agree (fun q => G (sub q v)) (shift v a) (shift v b) :=
  ⟨by simp only [shift, h.pos], h.dir, fun q hq => h.board _ hq⟩

def shiftN (v : Point) : Nat → State → State
  | 0, s => s
  | k + 1, s => shift v (shiftN v k s)

def addN (v : Point) : Nat → Point → Point
  | 0, p => p
  | k + 1, p => add (addN v k p) v

theorem run_shiftN (v : Point) (k : Nat) (s : State) (n : Nat) :
    run (shiftN v k s) n = shiftN v k (run s n) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftN, run_shift, ih]

theorem shiftN_pos (v : Point) (k : Nat) (s : State) : (shiftN v k s).pos = addN v k s.pos := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftN, addN, shift, ih]

theorem shiftN_dir (v : Point) (k : Nat) (s : State) : (shiftN v k s).dir = s.dir := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftN, shift, ih]

theorem shiftN_board (v : Point) (k : Nat) (s : State) (p : Point) :
    (shiftN v k s).board (addN v k p) = s.board p := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftN, addN, shift, sub_add_cancel', ih]

theorem shiftN_shift (v : Point) (k : Nat) (s : State) :
    shiftN v k (shift v s) = shiftN v (k + 1) s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [shiftN] at ih ⊢; rw [ih]

/-! ## Regions -/

/-- `region H v k = H + k•v`. -/
def region (H : Point → Prop) (v : Point) : Nat → Point → Prop
  | 0 => H
  | k + 1 => fun q => region H v k (sub q v)

theorem region_mono {H : Point → Prop} {v : Point} (hH : ∀ p, H p → H (add p v)) :
    ∀ k q, region H v (k + 1) q → region H v k q := by
  intro k
  induction k with
  | zero => intro q hq; have := hH _ hq; rwa [add_sub_cancel'] at this
  | succ k ih => intro q hq; exact ih (sub q v) hq

theorem region_addN {H : Point → Prop} {v : Point} {p : Point} (hp : H p) :
    ∀ k, region H v k (addN v k p) := by
  intro k
  induction k with
  | zero => exact hp
  | succ k ih => show region H v k (sub (add (addN v k p) v) v); rwa [sub_add_cancel']

theorem Agree.shiftN' {H : Point → Prop} {v : Point} {a b : State}
    (h : Agree (region H v 1) a b) :
    ∀ k, Agree (region H v (k + 1)) (shiftN v k a) (shiftN v k b) := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact ih.shift' v

/-! ## The certificate -/

structure Certificate (s0 : State) (P : Nat) (v : Point) (H : Point → Prop) : Prop where
  closed : ∀ p, H p → H (add p v)
  visits : ∀ i, i < P → H (run s0 i).pos
  pos : (run s0 P).pos = add s0.pos v
  dir : (run s0 P).dir = s0.dir
  board : ∀ q, H (sub q v) → (run s0 P).board q = s0.board (sub q v)

theorem Certificate.agree {s0 P v H} (c : Certificate s0 P v H) :
    ∀ k, Agree (region H v k) (run s0 (k * P)) (shiftN v k s0) := by
  intro k
  induction k with
  | zero => rw [Nat.zero_mul]; exact Agree.refl _ _
  | succ k ih =>
    have h1 := ih.run' P fun i hi => by
      rw [run_shiftN, shiftN_pos]; exact region_addN (c.visits i hi) k
    rw [run_shiftN, ← run_add, ← Nat.succ_mul] at h1
    have h2 : Agree (region H v 1) (run s0 P) (shift v s0) :=
      ⟨c.pos, c.dir, fun q hq => c.board q hq⟩
    have h3 := h2.shiftN' k
    rw [shiftN_shift] at h3
    exact (h1.mono (region_mono c.closed k)).trans h3

theorem Certificate.at {s0 P v H} (c : Certificate s0 P v H) (k i : Nat) (hi : i < P) :
    (run s0 (k * P + i)).pos = addN v k (run s0 i).pos ∧
    (run s0 (k * P + i)).dir = (run s0 i).dir ∧
    readColor s0 (k * P + i) = readColor s0 i := by
  have h := (c.agree k).run' i fun j hj => by
    rw [run_shiftN, shiftN_pos]; exact region_addN (c.visits j (by omega)) k
  rw [run_shiftN, ← run_add] at h
  refine ⟨by rw [h.pos, shiftN_pos], by rw [h.dir, shiftN_dir], ?_⟩
  have hreg := region_addN (v := v) (c.visits i hi) k
  simp only [readColor]
  rw [h.board _ (by rw [h.pos, shiftN_pos]; exact hreg), h.pos, shiftN_pos, shiftN_board]

theorem Certificate.highway {s0 P v H} (c : Certificate s0 P v H) (hP : 0 < P) :
    HighwayFrom s0 0 P v ∧ ∀ n, readColor s0 (n + P) = readColor s0 n := by
  have key : ∀ n, n + P = (n / P + 1) * P + n % P ∧ n = n / P * P + n % P := by
    intro n
    have := Nat.div_add_mod n P
    rw [Nat.succ_mul, Nat.mul_comm]
    omega
  have hm := fun n => Nat.mod_lt n hP
  refine ⟨fun n _ => ?_, fun n => ?_⟩
  · obtain ⟨h1, h2⟩ := key n
    obtain ⟨a1, a2, -⟩ := c.at (n / P + 1) (n % P) (hm n)
    obtain ⟨b1, b2, -⟩ := c.at (n / P) (n % P) (hm n)
    rw [h1, a1, a2]; rw [← h2] at b1 b2; rw [b1, b2]; exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := key n
    obtain ⟨-, -, a3⟩ := c.at (n / P + 1) (n % P) (hm n)
    obtain ⟨-, -, b3⟩ := c.at (n / P) (n % P) (hm n)
    rw [h1, a3]; rw [← h2] at b3; rw [b3]

/-! ## Moving the start time -/

theorem HighwayFrom.mono {s T T' P v} (h : HighwayFrom s T P v) (hT : T ≤ T') :
    HighwayFrom s T' P v := fun n hn => h n (by omega)

theorem HighwayFrom.of_run {s : State} {T T' P v} (h : HighwayFrom (run s T) T' P v) :
    HighwayFrom s (T + T') P v := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = T + m := ⟨n - T, by omega⟩
  have := h m (by omega)
  rw [← run_add, ← run_add, ← Nat.add_assoc] at this
  exact this

theorem StandardHighwayFrom.of_run {s : State} {T T' v}
    (h : StandardHighwayFrom (run s T) T' v) : StandardHighwayFrom s (T + T') v :=
  ⟨h.1.of_run, fun k => by rw [Nat.add_assoc, ← readColor_run]; exact h.2 k⟩

theorem readColor_mod {s : State} {P : Nat} (h : ∀ n, readColor s (n + P) = readColor s n)
    (k i : Nat) : readColor s (k * P + i) = readColor s i := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_add]
  | succ k ih => rw [Nat.succ_mul, Nat.add_right_comm, h, ih]

theorem readColor_mod' {s : State} {P : Nat} (h : ∀ n, readColor s (n + P) = readColor s n)
    (n : Nat) : readColor s n = readColor s (n % P) := by
  have := readColor_mod h (n / P) (n % P)
  rw [Nat.mul_comm, Nat.div_add_mod] at this
  exact this

end Ant
