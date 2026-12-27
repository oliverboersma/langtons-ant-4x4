/-
# Steady speed forces a highway, for every turning rule

A finite-state head walks on the grid `ℤ^d`. It reads the square it stands on, writes on it, changes its state and moves by
at most one in each coordinate. At the start all squares but finitely many have the same colour.

`steady`: either the head ends on a highway, or its distance from the start is `o(t)`.
`velocity`: so every run has a velocity, with rational coordinates, and it is zero exactly if there is no highway.
`ant_steady`: `steady` for every generalised Langton's ant, with any word of right and left turns.

The theorem and the idea of the proof (repeated recent histories at records, and a budget for the depth of the retreats)
are due to T. S. McNamara, "Linear escape forces a highway", sections 1 and 2:
https://github.com/timClicks/turmite-autoresearch/blob/de818dd1d193580089bdfe5ceeb354ad03c3d71e/experiments/active/2026-12-record-speed/PROOF.md
Written with Claude (Anthropic), from that text and with a simpler count: a retreat is bounded by half the length of the
passage, and whole columns of depths are added up instead of assigning records to passages. No `native_decide`.
-/
namespace Steady

/-! ## Sums and counting -/

/-- `f 0 + … + f (n-1)` -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum f n + f n

open Classical in
/-- 1 if `p` holds, else 0 -/
noncomputable def ind (p : Prop) : Nat := if p then 1 else 0

theorem ind_true {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_false {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]
theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> omega

theorem sum_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → sum f n ≤ sum g n
  | 0, _ => Nat.le_refl _
  | n + 1, h => Nat.add_le_add (sum_le fun i hi => h i (by omega)) (h n (by omega))

theorem sum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) : sum f n = sum g n :=
  Nat.le_antisymm (sum_le fun i hi => Nat.le_of_eq (h i hi)) (sum_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sum_add (f g : Nat → Nat) : ∀ n, sum (fun i => f i + g i) n = sum f n + sum g n
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n]; omega

theorem sum_const (c : Nat) : ∀ n, sum (fun _ => c) n = n * c
  | 0 => by simp [sum]
  | n + 1 => by simp only [sum, sum_const c n, Nat.succ_mul]

theorem sum_mul (c : Nat) (f : Nat → Nat) : ∀ n, sum (fun i => c * f i) n = c * sum f n
  | 0 => by simp [sum]
  | n + 1 => by simp only [sum, sum_mul c f n, Nat.mul_add]

theorem sum_swap (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, sum (fun i => sum (f i) m) n = sum (fun j => sum (fun i => f i j) n) m
  | 0 => by simp [sum, sum_const]
  | n + 1 => by simp only [sum, sum_swap f m n, sum_add]

theorem sum_append (f : Nat → Nat) (m : Nat) : ∀ n, sum f (m + n) = sum f m + sum (fun i => f (m + i)) n
  | 0 => rfl
  | n + 1 => by
    show sum f (m + n) + f (m + n) = sum f m + (sum (fun i => f (m + i)) n + f (m + n))
    rw [sum_append f m n, Nat.add_assoc]

theorem sum_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) : sum f m ≤ sum f n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  rw [sum_append]; omega

/-- a shifted sum is part of a longer one -/
theorem sum_shift_le (f : Nat → Nat) (r n : Nat) : sum (fun i => f (i + r)) n ≤ sum f (n + r) := by
  rw [Nat.add_comm n r, sum_append, sum_congr (g := fun i => f (r + i)) fun i _ => by rw [Nat.add_comm]]
  omega

theorem le_sum (f : Nat → Nat) {i n : Nat} (h : i < n) : f i ≤ sum f n := by
  have := sum_mono f (show i + 1 ≤ n from h)
  simp only [sum] at this; omega

/-- a condition that holds at most once -/
theorem sum_ind_le_one (p : Nat → Prop) : ∀ n, (∀ i j, i < j → j < n → p i → p j → False) → sum (fun i => ind (p i)) n ≤ 1
  | 0, _ => by simp [sum]
  | n + 1, h => by
    simp only [sum]
    by_cases hp : p n
    · have : sum (fun i => ind (p i)) n ≤ sum (fun _ => 0) n :=
        sum_le fun i hi => by rw [ind_false fun q => h i n hi (by omega) q hp]; exact Nat.le_refl _
      rw [sum_const] at this
      have := ind_le (p n); omega
    · rw [ind_false hp]
      exact sum_ind_le_one p n fun i j a b => h i j a (by omega)

/-- pigeonhole: if `p` numbers have different codes below `S`, there are at most `S` of them -/
theorem count_le_codes (p : Nat → Prop) (code : Nat → Nat) (S n : Nat) (hc : ∀ i, p i → code i < S)
    (h : ∀ i j, i < j → j < n → p i → p j → code i = code j → False) : sum (fun i => ind (p i)) n ≤ S := by
  have h1 : sum (fun i => ind (p i)) n ≤ sum (fun i => sum (fun c => ind (p i ∧ code i = c)) S) n :=
    sum_le fun i _ => by
      by_cases hp : p i
      · have := le_sum (fun c => ind (p i ∧ code i = c)) (hc i hp)
        rw [ind_true hp, ← ind_true (show p i ∧ code i = code i from ⟨hp, rfl⟩)]; exact this
      · rw [ind_false hp]; exact Nat.zero_le _
  rw [sum_swap] at h1
  have h2 : sum (fun c => sum (fun i => ind (p i ∧ code i = c)) n) S ≤ sum (fun _ => 1) S :=
    sum_le fun c _ => sum_ind_le_one _ n fun i j hij hj a b => h i j hij hj a.1 b.1 (a.2.trans b.2.symm)
  rw [sum_const] at h2; omega

/-- at most `S` in each window of length `M` -/
theorem count_blocks (f : Nat → Nat) (S M : Nat) (h : ∀ a, sum (fun i => f (a + i)) M ≤ S) : ∀ q, sum f (q * M) ≤ q * S
  | 0 => by simp [sum]
  | q + 1 => by
    rw [Nat.succ_mul, sum_append, Nat.succ_mul]
    exact Nat.add_le_add (count_blocks f S M h q) (h _)

/-- the numbers below `n` that are also below `d` -/
theorem sum_lt (d : Nat) : ∀ n, sum (fun r => ind (r < d)) n = min d n
  | 0 => by simp [sum]
  | n + 1 => by
    simp only [sum, sum_lt d n]
    by_cases h : n < d
    · rw [ind_true h]; omega
    · rw [ind_false h]; omega

/-- windows of `b` terms of an increasing sequence -/
theorem sum_windows (τ : Nat → Nat) (hτ : ∀ i j, i ≤ j → τ i ≤ τ j) (b : Nat) :
    ∀ n, sum (fun i => τ (i + b) - τ i) n + b * τ 0 ≤ b * τ (n + b) := by
  intro n
  have key : sum (fun i => τ (i + b) - τ i) n + sum τ b ≤ sum (fun i => τ (n + i)) b := by
    induction n with
    | zero => simp [sum]
    | succ n ih =>
      have e : sum (fun i => τ (n + i)) (b + 1) = sum (fun i => τ (n + i)) b + τ (n + b) := rfl
      have e' := sum_append (fun i => τ (n + i)) 1 b
      rw [Nat.add_comm 1 b, e] at e'
      have e2 : sum (fun i => τ (n + (1 + i))) b = sum (fun i => τ (n + 1 + i)) b :=
        sum_congr fun i _ => by rw [Nat.add_assoc]
      simp only [e2] at e'
      have e3 : sum (fun i => τ (n + i)) 1 = τ n := by simp [sum]
      have := hτ n (n + b) (by omega)
      simp only [sum]; omega
  have h1 : b * τ 0 ≤ sum τ b := by rw [← sum_const]; exact sum_le fun i _ => hτ 0 i (by omega)
  have h2 : sum (fun i => τ (n + i)) b ≤ b * τ (n + b) := by
    rw [← sum_const]; exact sum_le fun i hi => hτ _ _ (by omega)
  omega

/-! ## Codes for words of colours -/

/-- the first `l` values of `f`, each below `A`, as one number -/
def enc (A : Nat) : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, l + 1 => (f 0 + 1) + (A + 1) * enc A (fun i => f (i + 1)) l

theorem enc_lt (A : Nat) : ∀ (l : Nat) (f : Nat → Nat), (∀ i, f i < A) → enc A f l < (A + 1) ^ l
  | 0, _, _ => by simp [enc]
  | l + 1, f, h => by
    have h1 := enc_lt A l (fun i => f (i + 1)) fun i => h _
    have h2 := Nat.mul_le_mul_left (A + 1) (Nat.succ_le_of_lt h1)
    have h3 := h 0
    simp only [enc, Nat.pow_succ, Nat.mul_comm ((A + 1) ^ l)]
    rw [Nat.mul_succ] at h2; omega

theorem enc_inj (A : Nat) : ∀ (l l' : Nat) (f g : Nat → Nat), (∀ i, f i < A) → (∀ i, g i < A) →
    enc A f l = enc A g l' → l = l' ∧ ∀ i, i < l → f i = g i
  | 0, 0, _, _, _, _, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | 0, _ + 1, _, _, _, _, h => by simp only [enc] at h; omega
  | _ + 1, 0, _, _, _, _, h => by simp only [enc] at h; omega
  | l + 1, l' + 1, f, g, hf, hg, h => by
    simp only [enc] at h
    have m := congrArg (· % (A + 1)) h
    have d := congrArg (· / (A + 1)) h
    have h0 := hf 0
    have h1 := hg 0
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show f 0 + 1 < A + 1 by omega),
      Nat.mod_eq_of_lt (show g 0 + 1 < A + 1 by omega)] at m
    simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos A), Nat.div_eq_of_lt (show f 0 + 1 < A + 1 by omega),
      Nat.div_eq_of_lt (show g 0 + 1 < A + 1 by omega), Nat.zero_add] at d
    obtain ⟨e, r⟩ := enc_inj A l l' _ _ (fun i => hf _) (fun i => hg _) d
    refine ⟨by omega, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => exact r i (by omega)

/-! ## The machine -/

/-- a square of the grid `ℤ^d` -/
abbrev Pos (d : Nat) := Fin d → Int

/-- the square `p`, moved by `v` -/
def shift {d : Nat} (p v : Pos d) : Pos d := fun i => p i + v i

theorem shift_inj {d : Nat} {p q v : Pos d} (h : shift p v = shift q v) : p = q := by
  funext i; have := congrFun h i; simp only [shift] at this; omega

theorem shift_right {d : Nat} (p v w : Pos d) : shift (shift p v) w = shift (shift p w) v := by
  funext i; simp only [shift]; omega

/-- One head with `Q` states on a grid with `A` colours. What it does depends only on its state and on the colour of the square
it stands on. Each move changes every coordinate by at most one; staying is allowed. -/
structure Machine (d Q A : Nat) where
  next : Fin Q → Fin A → Fin Q
  write : Fin Q → Fin A → Fin A
  move : Fin Q → Fin A → Pos d
  unit : ∀ q a i, -1 ≤ move q a i ∧ move q a i ≤ 1

structure Config (d Q A : Nat) where
  pos : Pos d
  state : Fin Q
  board : Pos d → Fin A

variable {d Q A : Nat}

/-- the colour under the head -/
def Config.read (c : Config d Q A) : Fin A := c.board c.pos

open Classical in
noncomputable def step (M : Machine d Q A) (c : Config d Q A) : Config d Q A where
  pos := shift c.pos (M.move c.state c.read)
  state := M.next c.state c.read
  board := fun p => if p = c.pos then M.write c.state c.read else c.board p

/-- the configuration after `t` steps -/
noncomputable def run (M : Machine d Q A) (c : Config d Q A) : Nat → Config d Q A
  | 0 => c
  | t + 1 => step M (run M c t)

/-- all squares have colour `bg`, except some inside a finite box -/
def FinitelyMany (c : Config d Q A) (bg : Fin A) : Prop :=
  ∃ R : Int, ∀ p : Pos d, (∃ i, R < p i ∨ p i < -R) → c.board p = bg

/-- From step `T` on, state, colour read and place repeat every `P` steps, the place moved by the same `v ≠ 0` each time. -/
def Highway (M : Machine d Q A) (c : Config d Q A) : Prop :=
  ∃ (T P : Nat) (v : Pos d), 0 < P ∧ (∃ i, v i ≠ 0) ∧ ∀ t, T ≤ t →
    (run M c (t + P)).state = (run M c t).state ∧ (run M c (t + P)).read = (run M c t).read ∧
    (run M c (t + P)).pos = shift (run M c t).pos v

/-- A direction in which the head moves by at most one per step: a coordinate, or minus a coordinate. -/
structure Height (M : Machine d Q A) where
  h : Pos d → Int
  add : ∀ p v, h (shift p v) = h p + h v
  unit : ∀ q a, -1 ≤ h (M.move q a) ∧ h (M.move q a) ≤ 1

/-! ## Two moments that look the same, moved by `v` -/

/-- `y` is `x` moved by `v`, as far as squares of height at least `L` are concerned -/
structure Same (h : Pos d → Int) (L : Int) (v : Pos d) (x y : Config d Q A) : Prop where
  state : y.state = x.state
  pos : y.pos = shift x.pos v
  board : ∀ p, L ≤ h p → y.board (shift p v) = x.board p

theorem Same.read {h : Pos d → Int} {L : Int} {v : Pos d} {x y : Config d Q A} (s : Same h L v x y) (hL : L ≤ h x.pos) :
    y.read = x.read := by
  unfold Config.read; rw [s.pos]; exact s.board _ hL

theorem Same.step (M : Machine d Q A) {h : Pos d → Int} {L : Int} {v : Pos d} {x y : Config d Q A} (s : Same h L v x y)
    (hr : y.read = x.read) : Same h L v (step M x) (step M y) where
  state := by simp only [Steady.step, s.state, hr]
  pos := by simp only [Steady.step, s.state, s.pos, hr]; exact shift_right _ _ _
  board := fun p hp => by
    simp only [Steady.step, s.state, hr]
    by_cases e : p = x.pos
    · have e' : shift p v = y.pos := by rw [s.pos, e]
      simp only [e, ite_true]; simp only [← e, e', ite_true]
    · have e' : ¬shift p v = y.pos := fun q => e (shift_inj (q.trans s.pos))
      simp only [e, e', ite_false]; exact s.board p hp

/-- The same colours read for `l` steps keep the two runs the same. -/
theorem Same.steps (M : Machine d Q A) (c : Config d Q A) {h : Pos d → Int} {L : Int} {v : Pos d} {s t : Nat}
    (e : Same h L v (run M c s) (run M c t)) :
    ∀ l, (∀ j, j < l → (run M c (t + j)).read = (run M c (s + j)).read) → Same h L v (run M c (s + l)) (run M c (t + l))
  | 0, _ => e
  | l + 1, hr => (Same.steps M c e l fun j hj => hr j (by omega)).step M (hr l (by omega))

/-- **The certificate.** If the run looks the same after `P` steps, moved upwards by `v`, on all squares from height `L` up, and
never went below `L` in between, then it repeats for ever. -/
theorem certificate (M : Machine d Q A) (c : Config d Q A) (H : Height M) {L : Int} {v : Pos d} {s P : Nat}
    (e : Same H.h L v (run M c s) (run M c (s + P))) (hv : 0 < H.h v)
    (hL : ∀ u, s ≤ u → u < s + P → L ≤ H.h (run M c u).pos) : Highway M c := by
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0
      have := congrArg H.h e.pos
      rw [H.add] at this; simp only [Nat.add_zero] at this; omega
    · exact h0
  have key : ∀ k, L ≤ H.h (run M c (s + k)).pos ∧ Same H.h L v (run M c (s + k)) (run M c (s + k + P)) := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      constructor
      · by_cases hk : k < P
        · exact hL _ (by omega) (by omega)
        · obtain ⟨a, b⟩ := ih (k - P) (by omega)
          have := congrArg H.h b.pos
          rw [H.add, show s + (k - P) + P = s + k by omega] at this
          omega
      · cases k with
        | zero => exact e
        | succ k =>
          obtain ⟨a, b⟩ := ih k (by omega)
          have := b.step M (b.read a)
          rw [show s + (k + 1) + P = (s + k + P) + 1 by omega]; exact this
  refine ⟨s, P, v, hP, ?_, fun t ht => ?_⟩
  · apply Classical.byContradiction
    intro hn
    have hz : v = shift v v := by
      funext i
      have : v i = 0 := Classical.byContradiction fun q => hn ⟨i, q⟩
      simp only [shift]; omega
    have := congrArg H.h hz
    rw [H.add] at this; omega
  · obtain ⟨a, b⟩ := key (t - s)
    rw [show s + (t - s) = t by omega] at a b
    exact ⟨b.state, b.read a, b.pos⟩

/-! ## Records -/

section records
variable (M : Machine d Q A) (c : Config d Q A) (H : Height M)

/-- height after `t` steps -/
noncomputable def ht (t : Nat) : Int := H.h (run M c t).pos

theorem ht_succ (t : Nat) : ht M c H t - 1 ≤ ht M c H (t + 1) ∧ ht M c H (t + 1) ≤ ht M c H t + 1 := by
  have := H.unit (run M c t).state (run M c t).read
  have e : ht M c H (t + 1) = ht M c H t + H.h (M.move (run M c t).state (run M c t).read) := H.add _ _
  omega

theorem ht_near (t : Nat) : ∀ k : Nat, ht M c H t - k ≤ ht M c H (t + k) ∧ ht M c H (t + k) ≤ ht M c H t + k
  | 0 => by simp
  | k + 1 => by have := ht_near t k; have := ht_succ M c H (t + k); rw [← Nat.add_assoc]; omega

/-- `t` is the first time at height `B + n` -/
def First (B : Int) (n t : Nat) : Prop := ht M c H t = B + n ∧ ∀ u, u < t → ht M c H u < B + n

theorem first_exists {B : Int} (h0 : ht M c H 0 < B) (n : Nat) : ∀ t, B + n ≤ ht M c H t → ∃ u, u ≤ t ∧ First M c H B n u := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro h
    by_cases hx : ∃ u, u < t ∧ B + n ≤ ht M c H u
    · obtain ⟨u, hu, h'⟩ := hx
      obtain ⟨w, hw, f⟩ := ih u hu h'
      exact ⟨w, by omega, f⟩
    · have hn : ∀ u, u < t → ht M c H u < B + n := fun u hu => by
        have : ¬B + n ≤ ht M c H u := fun q => hx ⟨u, hu, q⟩
        omega
      refine ⟨t, Nat.le_refl t, ?_, hn⟩
      cases t with
      | zero => omega
      | succ t => have := hn t (by omega); have := ht_succ M c H t; omega

variable {M c H} {B : Int} {τ : Nat → Nat} (hτ : ∀ n, First M c H B n (τ n))
include hτ

theorem first_lt {i j : Nat} (h : i < j) : τ i < τ j := by
  apply Classical.byContradiction
  intro hn
  have h1 := (hτ j).1
  have h2 := (hτ i).1
  rcases Nat.lt_or_ge (τ j) (τ i) with q | q
  · have := (hτ i).2 _ q; omega
  · have e : τ i = τ j := by omega
    rw [e] at h2; omega

theorem first_mono (i j : Nat) (h : i ≤ j) : τ i ≤ τ j := by
  rcases Nat.lt_or_eq_of_le h with q | q
  · exact Nat.le_of_lt (first_lt hτ q)
  · rw [q]; exact Nat.le_refl _

omit hτ in
theorem passage {n u : Nat} (h1 : τ n ≤ u) : ∀ k, u < τ (n + k) → ∃ i, n ≤ i ∧ i < n + k ∧ τ i ≤ u ∧ u < τ (i + 1)
  | 0, h => by simp only [Nat.add_zero] at h; omega
  | k + 1, h => by
    by_cases q : u < τ (n + k)
    · obtain ⟨i, a, b, e⟩ := passage h1 k q; exact ⟨i, a, by omega, e⟩
    · exact ⟨n + k, by omega, by omega, by omega, h⟩

/-- Half the length of the passage from record `i` to record `i+1`: the head can't retreat further than this in it. -/
def half (τ : Nat → Nat) (i : Nat) : Nat := (τ (i + 1) - τ i) / 2

theorem depth {i u : Nat} (h1 : τ i ≤ u) (h2 : u < τ (i + 1)) : B + i - half τ i ≤ ht M c H u := by
  have a := (hτ i).1
  have b := (hτ (i + 1)).1
  have p := (ht_near M c H (τ i) (u - τ i)).1
  have q := (ht_near M c H u (τ (i + 1) - u)).2
  rw [show τ i + (u - τ i) = u by omega] at p
  rw [show u + (τ (i + 1) - u) = τ (i + 1) by omega] at q
  unfold half; omega

theorem sum_half : ∀ L, 2 * sum (half τ) L ≤ τ L
  | 0 => by simp [sum]
  | L + 1 => by
    have := sum_half L
    have := first_mono hτ L (L + 1) (by omega)
    have : 2 * half τ L ≤ τ (L + 1) - τ L := by unfold half; omega
    simp only [sum]; omega

/-- squares from height `B + n` up have not been touched before record `n` -/
theorem blank {bg : Fin A} (hB : ∀ p, B ≤ H.h p → c.board p = bg) (n : Nat) :
    ∀ t, t ≤ τ n → ∀ p, B + n ≤ H.h p → (run M c t).board p = bg
  | 0, _, p, hp => hB p (by omega)
  | t + 1, ht', p, hp => by
    have h1 := (hτ n).2 t (by omega)
    have h2 : ¬p = (run M c t).pos := fun e => by
      have h3 : ht M c H t = H.h p := by rw [e]; rfl
      omega
    simp only [run, step, h2, ite_false]
    exact blank hB n t (by omega) p hp

/-- the recent history at record `n + b`: the state at record `n` and the colours read since then, as one number -/
noncomputable def code (M : Machine d Q A) (c : Config d Q A) (τ : Nat → Nat) (b n : Nat) : Nat :=
  (run M c (τ n)).state.val + Q * enc A (fun j => (run M c (τ n + j)).read.val) (τ (n + b) - τ n)

/-- Two records with the same recent history give a highway, unless some passage in between is deep. -/
theorem match_highway {bg : Fin A} (hB : ∀ p, B ≤ H.h p → c.board p = bg) {b n m : Nat} (hnm : n < m)
    (hc : code M c τ b m = code M c τ b n)
    (hd : ∀ i, n + b ≤ i → i < m + b → half τ i ≤ b + (i - (n + b))) : Highway M c := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) (run M c 0).state.isLt
  have m1 := congrArg (· % Q) hc
  have d1 := congrArg (· / Q) hc
  simp only [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.isLt _)] at m1
  simp only [code, Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt (Fin.isLt _), Nat.zero_add] at d1
  obtain ⟨hl, hw⟩ := enc_inj A _ _ _ _ (fun i => Fin.isLt _) (fun i => Fin.isLt _) d1
  -- the displacement between the records n and m
  let v : Pos d := fun i => (run M c (τ m)).pos i - (run M c (τ n)).pos i
  have hv : (run M c (τ m)).pos = shift (run M c (τ n)).pos v := by funext i; simp only [shift, v]; omega
  have hhv : H.h v = m - n := by
    have a := (hτ n).1
    have b := (hτ m).1
    simp only [ht] at a b
    rw [hv, H.add] at b; omega
  have e0 : Same H.h (B + n) v (run M c (τ n)) (run M c (τ m)) :=
    ⟨Fin.ext m1, hv, fun p hp => by
      rw [blank hτ hB n (τ n) (Nat.le_refl _) p hp]
      exact blank hτ hB m (τ m) (Nat.le_refl _) _ (by rw [H.add]; omega)⟩
  have e1 := e0.steps M c (τ (n + b) - τ n) fun j hj => Fin.ext (hw j (by omega))
  have a1 := first_mono hτ n (n + b) (by omega)
  have a2 := first_mono hτ m (m + b) (by omega)
  have a3 := first_mono hτ (n + b) (m + b) (by omega)
  rw [show τ n + (τ (n + b) - τ n) = τ (n + b) by omega,
    show τ m + (τ (n + b) - τ n) = τ (n + b) + (τ (m + b) - τ (n + b)) by omega] at e1
  refine certificate M c H e1 (by omega) fun u h1 h2 => ?_
  obtain ⟨i, i1, i2, i3, i4⟩ := passage h1 (m - n) (by rw [show n + b + (m - n) = m + b by omega]; omega)
  have h3 := depth hτ i3 i4
  have h4 := hd i i1 (by omega)
  simp only [ht] at h3
  omega

/-- the number of recent histories of at most `K * b` steps is below this -/
def codes (Q A K b : Nat) : Nat := Q * (A + 1) ^ (K * b)

omit hτ in
theorem code_lt {K b n : Nat} (h : τ (n + b) - τ n ≤ K * b) : code M c τ b n < codes Q A K b := by
  have h1 := enc_lt A (τ (n + b) - τ n) (fun j => (run M c (τ n + j)).read.val) fun _ => Fin.isLt _
  have h2 : (A + 1) ^ (τ (n + b) - τ n) ≤ (A + 1) ^ (K * b) := Nat.pow_le_pow_right (Nat.succ_pos A) h
  have h3 := Nat.mul_le_mul_left Q (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le h1 h2))
  have h4 := (run M c (τ n)).state.isLt
  rw [Nat.mul_succ] at h3
  unfold code codes; omega

/-- Over the first `L` passages: how many of the depths `0, …, x-1` the retreats may reach, all added up. -/
noncomputable def depths (τ : Nat → Nat) (L x : Nat) : Nat := sum (fun i => sum (fun r => ind (r < half τ i)) x) L

theorem depths_le (L x : Nat) : 2 * depths τ L x ≤ τ L := by
  have : depths τ L x ≤ sum (half τ) L := sum_le fun i _ => by rw [sum_lt]; exact Nat.min_le_left _ _
  have := sum_half hτ L
  omega

/-- **One scale.** Without a highway, most of the first `N` records are paid for: by slow stretches before them, or by
retreats to a depth between `b` and `b + 4 * codes`. -/
theorem one_scale {bg : Fin A} (hB : ∀ p, B ≤ H.h p → c.board p = bg) (hw : ¬Highway M c) (K b N L : Nat) (hb : 0 < b)
    (hL : N + b + 4 * codes Q A K b ≤ L) :
    3 * (K * N) + 4 * (K * depths τ L b) ≤
      4 * (K * codes Q A K b) + 4 * τ L + 4 * (K * depths τ L (b + 4 * codes Q A K b)) := by
  have hQ : 0 < Q := Nat.lt_of_le_of_lt (Nat.zero_le _) (run M c 0).state.isLt
  have hS : 0 < codes Q A K b := Nat.mul_pos hQ (Nat.pow_pos (Nat.succ_pos A))
  generalize hSd : codes Q A K b = S at *
  -- cheap: few steps from record n to record n + b.  alone: no equal history among the next 4 S records
  let cheap : Nat → Prop := fun n => τ (n + b) - τ n ≤ K * b
  let alone : Nat → Prop := fun n => cheap n ∧ ¬∃ m, n < m ∧ m < n + 4 * S ∧ cheap m ∧ code M c τ b m = code M c τ b n
  have each : ∀ n, 1 ≤ ind (alone n) + ind (¬cheap n) + sum (fun r => ind (b + r < half τ (n + b + r))) (4 * S) := by
    intro n
    by_cases h1 : cheap n
    · by_cases h2 : ∃ m, n < m ∧ m < n + 4 * S ∧ cheap m ∧ code M c τ b m = code M c τ b n
      · obtain ⟨m, m1, m2, _, m4⟩ := h2
        have h3 : ∃ r, r < 4 * S ∧ b + r < half τ (n + b + r) := by
          apply Classical.byContradiction
          intro q
          refine hw (match_highway hτ hB m1 m4 fun i i1 i2 => ?_)
          apply Classical.byContradiction
          intro q2
          refine q ⟨i - (n + b), by omega, ?_⟩
          rw [show n + b + (i - (n + b)) = i by omega]; omega
        obtain ⟨r, r1, r2⟩ := h3
        have := le_sum (fun r => ind (b + r < half τ (n + b + r))) r1
        simp only [ind_true r2] at this; omega
      · rw [ind_true (show alone n from ⟨h1, h2⟩)]; omega
    · rw [ind_true h1]; omega
  have total : N ≤ sum (fun n => ind (alone n)) N + sum (fun n => ind (¬cheap n)) N +
      sum (fun n => sum (fun r => ind (b + r < half τ (n + b + r))) (4 * S)) N := by
    have := sum_le (n := N) fun n _ => each n
    rw [sum_const, sum_add, sum_add] at this; omega
  -- records that are alone: at most S among any 4 S in a row
  have h1 : 4 * sum (fun n => ind (alone n)) N ≤ N + 4 * S := by
    have w : ∀ a, sum (fun i => ind (alone (a + i))) (4 * S) ≤ S := fun a =>
      count_le_codes (fun i => alone (a + i)) (fun i => code M c τ b (a + i)) S _
        (fun i hi => hSd ▸ code_lt hi.1)
        fun i j hij hj hi hj' e => hi.2 ⟨a + j, by omega, by omega, hj'.1, e.symm⟩
    have x := count_blocks (fun n => ind (alone n)) S (4 * S) w (N / (4 * S) + 1)
    have y : N ≤ (N / (4 * S) + 1) * (4 * S) := by
      have := Nat.div_add_mod N (4 * S)
      have := Nat.mod_lt N (show 0 < 4 * S by omega)
      rw [Nat.succ_mul, Nat.mul_comm (N / (4 * S))]; omega
    have z := sum_mono (fun n => ind (alone n)) y
    have q : 4 * (N / (4 * S) * S) ≤ N := by
      have := Nat.div_mul_le_self N (4 * S)
      rwa [Nat.mul_left_comm] at this
    have v : (N / (4 * S) + 1) * S = N / (4 * S) * S + S := Nat.succ_mul _ _
    omega
  -- expensive records: each costs more than K b steps, and each step is counted at most b times
  have h2 : K * sum (fun n => ind (¬cheap n)) N ≤ τ L := by
    have x : (K * b) * sum (fun n => ind (¬cheap n)) N ≤ sum (fun n => τ (n + b) - τ n) N := by
      rw [← sum_mul]
      refine sum_le fun n _ => ?_
      by_cases h : cheap n
      · rw [ind_false (not_not_intro h)]; omega
      · rw [ind_true h]; have : ¬τ (n + b) - τ n ≤ K * b := h; omega
    have y := sum_windows τ (first_mono hτ) b N
    have z := Nat.mul_le_mul_left b (first_mono hτ (N + b) L (by omega))
    have w : b * (K * sum (fun n => ind (¬cheap n)) N) ≤ b * τ L := by
      rw [← Nat.mul_assoc, Nat.mul_comm b K]; omega
    exact Nat.le_of_mul_le_mul_left w hb
  -- deep retreats: passage i pays at most once for each depth between b and b + 4 S
  have h3 : depths τ L b + sum (fun n => sum (fun r => ind (b + r < half τ (n + b + r))) (4 * S)) N ≤
      depths τ L (b + 4 * S) := by
    have e : depths τ L (b + 4 * S) = depths τ L b + sum (fun i => sum (fun r => ind (b + r < half τ i)) (4 * S)) L := by
      unfold depths; rw [← sum_add]; exact sum_congr fun i _ => sum_append _ _ _
    rw [e, sum_swap, sum_swap (fun i r => ind (b + r < half τ i))]
    refine Nat.add_le_add_left (sum_le fun r hr => ?_) _
    have x := sum_shift_le (fun i => ind (b + r < half τ i)) (b + r) N
    have y := sum_mono (fun i => ind (b + r < half τ i)) (show N + (b + r) ≤ L by omega)
    simp only [← Nat.add_assoc] at x y ⊢; omega
  have t := Nat.mul_le_mul_left K total
  have u1 := Nat.mul_le_mul_left K h1
  have u3 := Nat.mul_le_mul_left K h3
  simp only [Nat.mul_add, Nat.mul_left_comm K 4] at t u1 u3 ⊢
  omega

/-- **All scales.** Without a highway, record `N` takes more than `K * N / 2` steps, up to constants. -/
theorem slow_records {bg : Fin A} (hB : ∀ p, B ≤ H.h p → c.board p = bg) (hw : ¬Highway M c) (K : Nat) (hK : 0 < K) :
    ∃ W C : Nat, ∀ N, 3 * (K * N) ≤ C + 6 * τ (N + W) := by
  have scales : ∀ j, ∃ b C : Nat, 0 < b ∧ ∀ N L, N + b ≤ L →
      3 * (j * (K * N)) ≤ C + 4 * (j * τ L) + 4 * (K * depths τ L b) := by
    intro j
    induction j with
    | zero => exact ⟨1, 0, by omega, fun N L _ => by simp⟩
    | succ j ih =>
      obtain ⟨b, C, hb, h⟩ := ih
      refine ⟨b + 4 * codes Q A K b, C + 4 * (K * codes Q A K b), by omega, fun N L hL => ?_⟩
      have h1 := h N L (by omega)
      have h2 := one_scale hτ hB hw K b N L hb (by omega)
      have e1 : (j + 1) * (K * N) = j * (K * N) + K * N := Nat.succ_mul _ _
      have e2 : (j + 1) * τ L = j * τ L + τ L := Nat.succ_mul _ _
      omega
  obtain ⟨b, C, _, h⟩ := scales K
  refine ⟨b, C, fun N => ?_⟩
  have h1 := h N (N + b) (Nat.le_refl _)
  have h2 := Nat.mul_le_mul_left K (depths_le hτ (N + b) b)
  have h3 : C ≤ K * C := Nat.le_mul_of_pos_left C hK
  have h4 : K * (3 * (K * N)) ≤ K * (C + 6 * τ (N + b)) := by
    simp only [Nat.mul_add, Nat.mul_left_comm K 2, Nat.mul_left_comm K 3, Nat.mul_left_comm K 6] at h1 h2 ⊢
    omega
  exact Nat.le_of_mul_le_mul_left h4 hK

end records

/-- Without a highway, the height is at most `t / C` in the end, for every `C`. -/
theorem slow_height (M : Machine d Q A) (c : Config d Q A) (H : Height M) {B : Int} {bg : Fin A} (h0 : ht M c H 0 < B)
    (hB : ∀ p, B ≤ H.h p → c.board p = bg) (hw : ¬Highway M c) (C : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → C * ht M c H t ≤ t := by
  by_cases hu : ∀ n : Nat, ∃ t, B + n ≤ ht M c H t
  · have hf : ∀ n : Nat, ∃ t, First M c H B n t := fun n => by
      obtain ⟨t, h⟩ := hu n
      obtain ⟨u, _, f⟩ := first_exists M c H h0 n t h
      exact ⟨u, f⟩
    obtain ⟨τ, hτ⟩ := Classical.axiomOfChoice hf
    obtain ⟨W, D, h⟩ := slow_records hτ hB hw (2 * C + 2) (by omega)
    -- from height B + n0 on, the bound on the records does it; below, any late t does
    let n0 : Nat := W + C * B.natAbs + (2 * C + 2) * W + D
    refine ⟨C * (B.natAbs + n0), fun t ht' => ?_⟩
    by_cases hs : ht M c H t < B + n0
    · have h1 : ht M c H t ≤ ((B.natAbs + n0 : Nat) : Int) := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg C)
      rw [← Int.natCast_mul] at h2; omega
    · obtain ⟨n, hn⟩ : ∃ n : Nat, ht M c H t = B + n := ⟨(ht M c H t - B).toNat, by omega⟩
      have hn0 : n0 ≤ n := by omega
      have h1 : τ n ≤ t := by
        apply Classical.byContradiction
        intro q; have := (hτ n).2 t (by omega); omega
      have h2 := h (n - W)
      rw [show n - W + W = n by omega] at h2
      have h3 : (2 * C + 2) * n = (2 * C + 2) * (n - W) + (2 * C + 2) * W := by rw [← Nat.mul_add]; congr 1; omega
      have h4 : (2 * C + 2) * n = 2 * (C * n) + 2 * n := by rw [Nat.add_mul, Nat.mul_assoc]
      have h5 : C * ht M c H t ≤ ((C * B.natAbs + C * n : Nat) : Int) := by
        rw [hn, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, ← Int.mul_add]
        exact Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg C)
      omega
  · obtain ⟨n, hn⟩ := Classical.not_forall.1 hu
    refine ⟨C * (B.natAbs + n), fun t ht' => ?_⟩
    have h1 : ht M c H t ≤ ((B.natAbs + n : Nat) : Int) := by
      have : ¬B + n ≤ ht M c H t := fun q => hn ⟨t, q⟩
      omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg C)
    rw [← Int.natCast_mul] at h2; omega

/-! ## The theorems -/

/-- coordinate `i` as a height -/
def up (M : Machine d Q A) (i : Fin d) : Height M := ⟨fun p => p i, fun _ _ => rfl, fun q a => M.unit q a i⟩

/-- minus coordinate `i` as a height -/
def down (M : Machine d Q A) (i : Fin d) : Height M :=
  ⟨fun p => -p i, fun p v => by simp only [shift]; omega, fun q a => by have := M.unit q a i; omega⟩

/-- finitely many bounds hold together from some time on -/
theorem all_late {n : Nat} (p : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → p i t) : ∃ T, ∀ t, T ≤ t → ∀ i, p i t := by
  obtain ⟨T, hT⟩ := Classical.axiomOfChoice h
  refine ⟨sum (fun i => if h : i < n then T ⟨i, h⟩ else 0) n, fun t ht' i => hT i t ?_⟩
  have := le_sum (fun i => if h : i < n then T ⟨i, h⟩ else 0) i.isLt
  simp only [i.isLt, dite_true, Fin.eta] at this; omega

/-- **Steady speed forces a highway** (T. S. McNamara). A machine with one head, on a grid of any dimension where all but
finitely many squares have the same colour, ends on a highway, or its distance from the start is `o(t)`:
for every `C`, each coordinate is at most `t / C` in size from some step on. -/
theorem steady (M : Machine d Q A) (c : Config d Q A) (bg : Fin A) (hc : FinitelyMany c bg) :
    Highway M c ∨ ∀ C : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, C * ((run M c t).pos i).natAbs ≤ t := by
  by_cases hw : Highway M c
  · exact Or.inl hw
  · refine Or.inr fun C => all_late _ fun i => ?_
    obtain ⟨R, hR⟩ := hc
    obtain ⟨T1, h1⟩ := slow_height M c (up M i) (B := (c.pos i).natAbs + R.natAbs + 1) (bg := bg)
      (by simp only [ht, up, run]; omega) (fun p hp => hR p ⟨i, by simp only [up] at hp; omega⟩) hw C
    obtain ⟨T2, h2⟩ := slow_height M c (down M i) (B := (c.pos i).natAbs + R.natAbs + 1) (bg := bg)
      (by simp only [ht, down, run]; omega) (fun p hp => hR p ⟨i, by simp only [down] at hp; omega⟩) hw C
    refine ⟨T1 + T2, fun t ht' => ?_⟩
    have a := h1 t (by omega)
    have b := h2 t (by omega)
    simp only [ht, up, down] at a b
    apply Int.ofNat_le.1
    rw [Int.natCast_mul]
    rcases Int.natAbs_eq ((run M c t).pos i) with e | e
    · rw [← e]; exact a
    · rw [show (((run M c t).pos i).natAbs : Int) = -(run M c t).pos i by omega]; exact b

/-- The same, the other way round: if some coordinate reaches `t / C` or more at arbitrarily late times, the head ends on a highway. -/
theorem highway_of_speed (M : Machine d Q A) (c : Config d Q A) (bg : Fin A) (hc : FinitelyMany c bg) (C : Nat)
    (h : ∀ T : Nat, ∃ t, T ≤ t ∧ ∃ i, t < C * ((run M c t).pos i).natAbs) : Highway M c := by
  rcases steady M c bg hc with q | q
  · exact q
  · obtain ⟨T, hT⟩ := q C
    obtain ⟨t, ht', i, hi⟩ := h T
    have := hT t ht' i; omega

/-- On a highway the head has the velocity `v / P`: `P * place - t * v` stays bounded. -/
theorem Highway.velocity {M : Machine d Q A} {c : Config d Q A} (h : Highway M c) :
    ∃ (P : Nat) (v : Pos d), 0 < P ∧ (∃ i, v i ≠ 0) ∧
      ∃ D : Nat, ∀ t i, (P * (run M c t).pos i - t * v i).natAbs ≤ D := by
  obtain ⟨T, P, v, hP, hv, h⟩ := h
  refine ⟨P, v, hP, hv, ?_⟩
  let e : Nat → Fin d → Nat := fun t i => (P * (run M c t).pos i - t * v i).natAbs
  -- the difference repeats, so its values before step T + P are all there are
  let F : Nat → Nat := fun t => sum (fun i => if h : i < d then e t ⟨i, h⟩ else 0) d
  refine ⟨sum F (T + P), fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | _ t ih =>
    intro i
    by_cases ht' : t < T + P
    · have a := le_sum F ht'
      have b := le_sum (fun i => if h : i < d then e t ⟨i, h⟩ else 0) i.isLt
      simp only [i.isLt, dite_true, Fin.eta] at b
      exact Nat.le_trans b a
    · have a := ih (t - P) (by omega) i
      have b := congrFun (h (t - P) (by omega)).2.2 i
      rw [show t - P + P = t by omega] at b
      have g : (P * (run M c t).pos i - t * v i : Int) = P * (run M c (t - P)).pos i - ((t - P : Nat) : Int) * v i := by
        rw [b, show (t : Int) = ((t - P : Nat) : Int) + P by omega]
        simp only [shift, Int.mul_add, Int.add_mul]; omega
      rw [g]; exact a

/-- **Every run has a velocity**, and it is rational: `place / t` tends to `v / P`. It is not zero exactly on a highway. -/
theorem velocity (M : Machine d Q A) (c : Config d Q A) (bg : Fin A) (hc : FinitelyMany c bg) :
    ∃ (P : Nat) (v : Pos d), 0 < P ∧ ((∃ i, v i ≠ 0) ↔ Highway M c) ∧
      ∀ C : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, C * (P * (run M c t).pos i - t * v i).natAbs ≤ t := by
  by_cases hw : Highway M c
  · obtain ⟨P, v, hP, hv, D, h⟩ := hw.velocity
    exact ⟨P, v, hP, ⟨fun _ => hw, fun _ => hv⟩, fun C => ⟨C * D, fun t ht' i =>
      Nat.le_trans (Nat.mul_le_mul_left C (h t i)) ht'⟩⟩
  · refine ⟨1, fun _ => 0, by omega, ⟨fun ⟨_, h⟩ => absurd rfl h, fun h => absurd h hw⟩, fun C => ?_⟩
    obtain ⟨T, hT⟩ := (steady M c bg hc).resolve_left hw C
    refine ⟨T, fun t ht' i => ?_⟩
    have := hT t ht' i
    simpa using this

/-! ## Langton's ant with any turning rule -/

/-- north, east, south, west -/
def dir (h : Fin 4) : Pos 2 := fun i =>
  match h, i with
  | 0, 0 => 0 | 0, 1 => 1
  | 1, 0 => 1 | 1, 1 => 0
  | 2, 0 => 0 | 2, 1 => -1
  | 3, 0 => -1 | 3, 1 => 0

/-- The ant with a word of turns, one for each colour: on colour `a` it turns right if `right a`, else left, raises the colour
by one (the last colour becomes the first), and moves one square ahead. The state is the direction it faces. -/
def ant (n : Nat) (right : Fin (n + 1) → Bool) : Machine 2 4 (n + 1) where
  next h a := if right a then h + 1 else h + 3
  write _ a := a + 1
  move h a := dir (if right a then h + 1 else h + 3)
  unit h a i := by
    generalize (if right a then h + 1 else h + 3) = k
    revert k i; decide

/-- **Every ant with a word of right and left turns**, from every start with finitely many coloured squares: it ends on a
highway, or its distance from the start is `o(t)`. -/
theorem ant_steady (n : Nat) (right : Fin (n + 1) → Bool) (c : Config 2 4 (n + 1)) (hc : FinitelyMany c 0) :
    Highway (ant n right) c ∨
      ∀ C : Nat, ∃ T : Nat, ∀ t : Nat, T ≤ t → ∀ i, C * ((run (ant n right) c t).pos i).natAbs ≤ t :=
  steady _ c 0 hc

/-- Langton's ant: colour 0 (white) turns right, colour 1 (black) turns left -/
def langton : Machine 2 4 2 := ant 1 fun a => a == 0

/-! A check that the definitions mean what they should: on the white grid Langton's ant, facing north at `(0, 0)`, turns right
four times, is back after 4 steps, and then turns left on the square that it has painted black. -/

/-- the square `(x, y)` -/
def sq (x y : Int) : Pos 2 := fun i => match i with | 0 => x | 1 => y

theorem sq_eq (a b x y : Int) : sq a b = sq x y ↔ a = x ∧ b = y :=
  ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h, k⟩ => by rw [h, k]⟩

open Classical in
/-- the board `b` with colour `a` on the square `s` -/
noncomputable def paint (b : Pos 2 → Fin 2) (s : Pos 2) (a : Fin 2) : Pos 2 → Fin 2 := fun p => if p = s then a else b p

theorem step_white {x y : Int} {h : Fin 4} {b : Pos 2 → Fin 2} (e : b (sq x y) = 0) :
    step langton ⟨sq x y, h, b⟩ = ⟨shift (sq x y) (dir (h + 1)), h + 1, paint b (sq x y) 1⟩ := by
  simp [step, langton, ant, Config.read, e]; rfl

theorem step_black {x y : Int} {h : Fin 4} {b : Pos 2 → Fin 2} (e : b (sq x y) = 1) :
    step langton ⟨sq x y, h, b⟩ = ⟨shift (sq x y) (dir (h + 3)), h + 3, paint b (sq x y) 0⟩ := by
  simp [step, langton, ant, Config.read, e]; rfl

theorem shift_dir (x y : Int) : shift (sq x y) (dir 0) = sq x (y + 1) ∧ shift (sq x y) (dir 1) = sq (x + 1) y ∧
    shift (sq x y) (dir 2) = sq x (y - 1) ∧ shift (sq x y) (dir 3) = sq (x - 1) y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext i; revert i; simp [Fin.forall_fin_two, shift, sq, dir]; try omega)

/-- the white grid, the ant at `(0, 0)` facing north -/
def white : Config 2 4 2 := ⟨sq 0 0, 0, fun _ => 0⟩

example : run langton white 5 = ⟨sq (-1) 0, 3, paint (paint (paint (paint (paint (fun _ => 0)
    (sq 0 0) 1) (sq 1 0) 1) (sq 1 (-1)) 1) (sq 0 (-1)) 1) (sq 0 0) 0⟩ := by
  have e : ∀ x y, shift (sq x y) (dir (0 + 1)) = sq (x + 1) y := fun x y => (shift_dir x y).2.1
  have s : ∀ x y, shift (sq x y) (dir (1 + 1)) = sq x (y - 1) := fun x y => (shift_dir x y).2.2.1
  have w : ∀ x y, shift (sq x y) (dir (1 + 1 + 1)) = sq (x - 1) y := fun x y => (shift_dir x y).2.2.2
  have n : ∀ x y, shift (sq x y) (dir (1 + 1 + 1 + 1)) = sq x (y + 1) := fun x y => (shift_dir x y).1
  show step _ (step _ (step _ (step _ (step _ white)))) = _
  unfold white
  rw [step_white rfl, e, step_white (by simp [paint, sq_eq]), show (0 + 1 + 1 : Fin 4) = 1 + 1 from rfl, s,
    step_white (by simp [paint, sq_eq]), w, step_white (by simp [paint, sq_eq]), n,
    show (0 : Int) + 1 - 1 = 0 from rfl, show (0 : Int) - 1 + 1 = 0 from rfl, step_black (by simp [paint, sq_eq]),
    show (1 + 1 + 1 + 1 + 3 : Fin 4) = 1 + 1 + 1 from rfl, w]
  rfl

end Steady

#print axioms Steady.steady
#print axioms Steady.velocity
#print axioms Steady.ant_steady
#print axioms Steady.highway_of_speed
#print axioms Steady.Highway.velocity
