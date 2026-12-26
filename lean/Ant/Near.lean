import Ant.Exact

/-!
# Few black cells near the ant

A checker for all starts with at most `K` black cells, all within `r` cells of the ant in each
direction, and the proof that it is sound (`near_sound`). It uses the fast checker of
`Ant/FastDef.lean`, and `checkBy` (`Ant/Exact.lean`) for the few starts that this doesn't settle.

The cells of the box have numbers `0, 1, …, (2r+1)² - 1`. `walk` goes through all sets of cells: the
cell with the largest number is either white or black, and so on down.
-/

open Std

namespace Ant
namespace Near

open Fast

/-! ## The program -/

/-- Cell number `i` of the box, relative to the ant. -/
def cellAt (r i : Nat) : Point :=
  (((i % (2 * r + 1) : Nat) : Int) - r, ((i / (2 * r + 1) : Nat) : Int) - r)

/-- The ant at the origin, facing north; the black cells are those with numbers in `l`. -/
def setState (r : Nat) (l : List Nat) : State :=
  { board := fun q => decide (q ∈ l.map (cellAt r)), pos := (0, 0), dir := .N }

def setI (r : Nat) (l : List Nat) : IState :=
  { black := HashSet.ofList (l.map (cellAt r)), pos := (0, 0), dir := .N }

/-- A board without black cells, and the next stamp. -/
structure Bd where
  g : UInt8
  a : ByteArray
  ha : a.size = 65536
  hg : g ≠ 0
  clean : Clean g a

def freshBd : Bd := ⟨1, fresh.1, fresh.2, by decide, fresh_clean⟩

def byteOf (r i : Nat) : Nat := 256 * (128 - r + i / (2 * r + 1)) + (128 - r + i % (2 * r + 1))

def mark (r : Nat) (g : UInt8) : List Nat → (a : ByteArray) → a.size = 65536 →
    { a : ByteArray // a.size = 65536 }
  | [], a, ha => ⟨a, ha⟩
  | i :: l, a, ha =>
    let q := (byteOf r i).toUInt64
    mark r g l (a.uset (q &&& 0xFFFF).toUSize g (idx_lt ha (mask_lt q))) ((uset_size _ _ _).trans ha)

/-- The start with black cells `l`; the ant is on cell (128, 128) of the board. -/
def startAt (r : Nat) (g : UInt8) (l : List Nat) (a : ByteArray) (ha : a.size = 65536) : R :=
  let b := mark r g l a ha
  { a := b.1, ha := b.2, p := 32896, hp := by decide, t := turns .N
    x0 := (128 - r).toUInt64, x1 := (128 + r).toUInt64
    y0 := (128 - r).toUInt64, y1 := (128 + r).toUInt64 }

theorem mark_spec (r : Nat) (g : UInt8) (l : List Nat) (hl : ∀ i, i ∈ l → byteOf r i < 65536)
    (a : ByteArray) (ha : a.size = 65536) (hle : Le g a) :
    Le g (mark r g l a ha).1 ∧ ∀ j, (mark r g l a ha).1.data[j]? = some g ↔
      a.data[j]? = some g ∨ ∃ i, i ∈ l ∧ byteOf r i = j := by
  induction l generalizing a with
  | nil => exact ⟨hle, fun j => by simp [mark]⟩
  | cons k l ih =>
    simp only [mark]
    have hlt := hl k List.mem_cons_self
    have hidx : ((byteOf r k).toUInt64 &&& 0xFFFF).toNat = byteOf r k := by
      rw [toNat_mask, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have hq := mask_lt (byteOf r k).toUInt64
    obtain ⟨h1, h2⟩ := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) _
      ((uset_size _ _ _).trans ha) (le_uset hle (UInt8.le_refl g) hq (idx_lt ha hq))
    refine ⟨h1, fun j => ?_⟩
    rw [h2, uset_eq hq, hidx]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · split at h
        · rename_i e; exact Or.inr ⟨k, List.mem_cons_self, e⟩
        · exact Or.inl h
      · exact Or.inr ⟨i, List.mem_cons_of_mem _ hi, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · left; split
        · rfl
        · exact h
      · rcases List.mem_cons.mp hi with rfl | hi
        · left; rw [ite_eq_left h]
        · exact Or.inr ⟨i, hi, h⟩

theorem cell_bounds {r i : Nat} (hi : i < (2 * r + 1) * (2 * r + 1)) :
    i / (2 * r + 1) < 2 * r + 1 ∧ i % (2 * r + 1) < 2 * r + 1 :=
  ⟨Nat.div_lt_of_lt_mul hi, Nat.mod_lt _ (by omega)⟩

theorem byteOf_lt {r i : Nat} (hr : r ≤ 100) (hi : i < (2 * r + 1) * (2 * r + 1)) :
    byteOf r i < 65536 := by
  have := cell_bounds hi
  simp only [byteOf]; omega

theorem startAt_le {r g l a} (ha : a.size = 65536) (hr : r ≤ 100)
    (hl : ∀ i, i ∈ l → i < (2 * r + 1) * (2 * r + 1)) (h : Clean g a) :
    Le g (startAt r g l a ha).a :=
  (mark_spec r g l (fun i hi => byteOf_lt hr (hl i hi)) a ha h.le).1

theorem startAt_sim {r g l a} (ha : a.size = 65536) (hr : r ≤ 100)
    (hl : ∀ i, i ∈ l → i < (2 * r + 1) * (2 * r + 1)) (hclean : Clean g a) :
    Sim g 0 (startAt r g l a ha) (shift (128, 128) (setState r l)) := by
  have hmark := (mark_spec r g l (fun i hi => byteOf_lt hr (hl i hi)) a ha hclean.le).2
  have hx0 : ((128 - r).toUInt64).toNat = 128 - r := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hx1 : ((128 + r).toUInt64).toNat = 128 + r := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hblack : ∀ q, (shift (128, 128) (setState r l)).board q = true ↔
      ∃ i, i ∈ l ∧ cellAt r i = sub q (128, 128) := by
    intro q
    show decide (sub q (128, 128) ∈ l.map (cellAt r)) = true ↔ _
    rw [decide_eq_true_eq, List.mem_map]
  have hpos : add (0, 0) (128, 128) = ((((32896 : UInt64).toNat % 256 : Nat) : Int),
      (((32896 : UInt64).toNat / 256 : Nat) : Int)) := by decide
  refine ⟨hpos, rfl, fun q => ?_, ?_, fun q hq => ?_⟩
  · rw [hblack]
    show _ ↔ InWin q ∧ (mark r g l a ha).1.data[idx q]? = some g
    rw [hmark]
    constructor
    · rintro ⟨i, hi, h⟩
      have hb := cell_bounds (hl i hi)
      simp only [cellAt, sub, Prod.mk.injEq] at h
      suffices H : InWin q ∧ byteOf r i = idx q from ⟨H.1, Or.inr ⟨i, hi, H.2⟩⟩
      simp only [byteOf, idx, InWin]
      generalize i / (2 * r + 1) = u at *
      generalize i % (2 * r + 1) = v at *
      omega
    · rintro ⟨hw, h | ⟨i, hi, h⟩⟩
      · exact absurd (hclean _ _ h) (by rw [UInt8.lt_iff_toNat_lt]; omega)
      · have hb := cell_bounds (hl i hi)
        refine ⟨i, hi, ?_⟩
        simp only [byteOf, idx, InWin] at h hw
        simp only [cellAt, sub, Prod.mk.injEq]
        generalize i / (2 * r + 1) = u at *
        generalize i % (2 * r + 1) = v at *
        omega
  · simp only [Fast.Near, startAt, shift, setState, add, hx0, hx1]; omega
  · obtain ⟨i, hi, h⟩ := (hblack q).mp hq
    have hb := cell_bounds (hl i hi)
    simp only [cellAt, sub, Prod.mk.injEq] at h
    simp only [Fast.Near, startAt, hx0, hx1]
    generalize i / (2 * r + 1) = u at *
    generalize i % (2 * r + 1) = v at *
    omega

/-- The board after a start, ready for the next one. -/
def after (g : UInt8) (r : R) (h : Le g r.a) : Bd :=
  if h255 : (g == 255) = true then freshBd
  else ⟨g + 1, r.a, r.ha, by
    intro e
    have h3 := g.toNat_lt
    have h4 : (g + 1).toNat = 0 := by rw [e]; decide
    have h5 : g.toNat ≠ 255 := fun e => h255 (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 by decide] at h4
    omega, h.clean_succ h255⟩

/-- What is fixed during a computation: the radius `r`, the bound `B`, and the numbers of rounds for
the fast and the exact check. -/
structure Par where
  r : Nat
  B : Nat
  n : Nat
  m : Nat
  hr : r ≤ 100
  hn : 104 * n ≤ B

abbrev Par.size (c : Par) : Nat := (2 * c.r + 1) * (2 * c.r + 1)

/-- One start: is it on the highway after `B` moves? -/
def tryOne (c : Par) (l : List Nat) (hl : ∀ i, i ∈ l → i < c.size) : Bd → Bool × Bd
  | ⟨g, a, ha, hg, hcl⟩ =>
    let s := startAt c.r g l a ha
    have hs : Le g s.a := startAt_le ha c.hr hl hcl
    match h : hunt g c.n false s with
    | (ok, r) => (ok || checkBy c.B c.m (setI c.r l),
        after g r (by have := (hunt_spec hg c.n false s).1 hs; rw [h] at this; exact this))

/-- All starts whose black cells are `l` and at most `k` cells with numbers below `m`. -/
def walk (c : Par) : (m k : Nat) → m ≤ c.size → (l : List Nat) → (∀ i, i ∈ l → i < c.size) →
    Bd → Bool × Bd
  | 0, _, _, l, hl, b => tryOne c l hl b
  | _ + 1, 0, _, l, hl, b => tryOne c l hl b
  | m + 1, k + 1, hm, l, hl, b =>
    match walk c m (k + 1) (Nat.le_of_succ_le hm) l hl b with
    | (true, b) => walk c m k (Nat.le_of_succ_le hm) (m :: l) (fun i hi => by
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hm
        · exact hl i hi) b
    | (false, b) => (false, b)

/-- All starts with at most `k + 1` black cells whose largest number is in `m, …, m + n - 1`. -/
def tops (c : Par) (k : Nat) : (n m : Nat) → Bd → Bool
  | 0, _, _ => true
  | n + 1, m, b =>
    if hm : m < c.size then
      match walk c m k (Nat.le_of_lt hm) [m] (fun i hi => by
          rw [List.mem_singleton.mp hi]; exact hm) b with
      | (true, b) => tops c k n (m + 1) b
      | (false, _) => false
    else false

def checkTops (c : Par) (k m n : Nat) : Bool := tops c k n m freshBd

def checkBlank (c : Par) : Bool := (tryOne c [] (fun _ h => absurd h List.not_mem_nil) freshBd).1

/-! ## Soundness -/

theorem setI_toState (r : Nat) (l : List Nat) : (setI r l).toState = setState r l := by
  apply State.ext'
  · funext q
    simp only [IState.toState, setI, setState, HashSet.contains_ofList, List.contains_eq_mem]
  · rfl
  · rfl

theorem tryOne_sound {c : Par} {l hl b} (h : (tryOne c l hl b).1 = true) :
    HighwayBy c.B (setState c.r l) := by
  obtain ⟨g, a, ha, hg, hcl⟩ := b
  have hsim := startAt_sim (r := c.r) (l := l) ha c.hr hl hcl
  simp only [tryOne] at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact (hunt_sound hg h hsim).of_shift.mono c.hn
  · rw [← setI_toState]; exact checkBy_sound _ _ _ h

/-- `e` is a start whose black cells are `l` and at most `k` cells with numbers below `m`. -/
structure Rep (r m k : Nat) (l : List Nat) (e : State) : Prop where
  pos : e.pos = (0, 0)
  dir : e.dir = .N
  box : ∀ q, e.board q = true → ∃ i, i < (2 * r + 1) * (2 * r + 1) ∧ cellAt r i = q
  above : ∀ i, m ≤ i → i < (2 * r + 1) * (2 * r + 1) → (e.board (cellAt r i) = true ↔ i ∈ l)
  range : ∀ i, i ∈ l → m ≤ i ∧ i < (2 * r + 1) * (2 * r + 1)
  below : ∃ L : List Nat, L.length ≤ k ∧ ∀ i, i < m → e.board (cellAt r i) = true → i ∈ L

theorem Rep.eq {r m k l e} (h : Rep r m k l e)
    (hw : ∀ i, i < m → e.board (cellAt r i) = false) : setState r l = e := by
  apply State.ext'
  · funext q
    show decide (q ∈ l.map (cellAt r)) = e.board q
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (h.above i (h.range i hi).1 (h.range i hi).2).mpr hi
    · intro hq
      obtain ⟨i, hi, rfl⟩ := h.box q hq
      have hm : m ≤ i := Nat.le_of_not_lt fun hlt => by rw [hw i hlt] at hq; exact Bool.noConfusion hq
      exact ⟨i, (h.above i hm hi).mp hq, rfl⟩
  · exact h.pos.symm
  · exact h.dir.symm

theorem Rep.white {r m l e} (h : Rep r m 0 l e) : ∀ i, i < m → e.board (cellAt r i) = false := by
  intro i hi
  obtain ⟨L, hL, hb⟩ := h.below
  apply Bool.eq_false_iff.mpr
  intro hc
  have := List.length_pos_of_mem (hb i hi hc)
  omega

theorem Rep.down_white {r m k l e} (h : Rep r (m + 1) k l e)
    (hm : e.board (cellAt r m) = false) : Rep r m k l e where
  pos := h.pos
  dir := h.dir
  box := h.box
  above i h1 h2 := by
    by_cases e1 : i = m
    · subst e1
      rw [hm]
      exact iff_of_false Bool.false_ne_true fun hi => by have := (h.range i hi).1; omega
    · exact h.above i (by omega) h2
  range i hi := ⟨by have := (h.range i hi).1; omega, (h.range i hi).2⟩
  below := let ⟨L, hL, hb⟩ := h.below; ⟨L, hL, fun i hi => hb i (by omega)⟩

theorem Rep.down_black {r m k l e} (h : Rep r (m + 1) (k + 1) l e)
    (hs : m < (2 * r + 1) * (2 * r + 1)) (hm : e.board (cellAt r m) = true) :
    Rep r m k (m :: l) e where
  pos := h.pos
  dir := h.dir
  box := h.box
  above i h1 h2 := by
    by_cases e1 : i = m
    · subst e1; exact iff_of_true hm List.mem_cons_self
    · rw [h.above i (by omega) h2, List.mem_cons]
      exact ⟨Or.inr, fun h => h.resolve_left e1⟩
  range i hi := by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Nat.le_refl _, hs⟩
    · exact ⟨by have := (h.range i hi).1; omega, (h.range i hi).2⟩
  below := by
    obtain ⟨L, hL, hb⟩ := h.below
    refine ⟨L.erase m, ?_, fun i hi hc => ?_⟩
    · have hmem := hb m (Nat.lt_succ_self m) hm
      rw [List.length_erase_of_mem hmem]; omega
    · exact (List.mem_erase_of_ne (by omega)).mpr (hb i (by omega) hc)

theorem walk_sound {c : Par} (m k : Nat) (hm l hl b) (h : (walk c m k hm l hl b).1 = true)
    (e : State) (he : Rep c.r m k l e) : HighwayBy c.B e := by
  induction m generalizing k l b with
  | zero =>
    have h' : (tryOne c l hl b).1 = true := by cases k <;> exact h
    rw [← he.eq fun i hi => absurd hi (Nat.not_lt_zero i)]
    exact tryOne_sound h'
  | succ m ih =>
    cases k with
    | zero => rw [← he.eq he.white]; exact tryOne_sound (hl := hl) (b := b) h
    | succ k =>
      simp only [walk] at h
      split at h
      · rename_i b' hw
        cases hc : e.board (cellAt c.r m) with
        | false => exact ih (k + 1) _ l hl b (by rw [hw]) (he.down_white hc)
        | true => exact ih k _ _ _ b' h (he.down_black hm hc)
      · exact absurd h Bool.false_ne_true

theorem tops_sound {c : Par} {k : Nat} (n m : Nat) (b : Bd) (h : tops c k n m b = true) (j : Nat)
    (h1 : m ≤ j) (h2 : j < m + n) (e : State) (he : Rep c.r j k [j] e) : HighwayBy c.B e := by
  induction n generalizing m b with
  | zero => omega
  | succ n ih =>
    simp only [tops] at h
    split at h
    · split at h
      · rename_i hm _ b' hw
        by_cases hj : j = m
        · subst hj; exact walk_sound _ _ _ _ _ b (by rw [hw]) e he
        · exact ih (m + 1) b' h (by omega) (by omega)
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

/-- All starts with the ant at the origin facing north. -/
theorem rep_sound {c : Par} {k : Nat} (hblank : checkBlank c = true)
    (htops : ∀ j, j < c.size → ∃ m n, m ≤ j ∧ j < m + n ∧ checkTops c k m n = true)
    (m : Nat) (hm : m ≤ c.size) (e : State) (he : Rep c.r m (k + 1) [] e) : HighwayBy c.B e := by
  induction m with
  | zero =>
    rw [← he.eq fun i hi => absurd hi (Nat.not_lt_zero i)]
    exact tryOne_sound hblank
  | succ m ih =>
    cases hc : e.board (cellAt c.r m) with
    | false => exact ih (by omega) (he.down_white hc)
    | true =>
      obtain ⟨a, n, h1, h2, h3⟩ := htops m hm
      exact tops_sound n a _ h3 m h1 h2 e (he.down_black hm hc)

/-- `q` is at most `r` cells from `p` in each direction. -/
def Within (r : Nat) (p q : Point) : Prop :=
  p.1 - r ≤ q.1 ∧ q.1 ≤ p.1 + r ∧ p.2 - r ≤ q.2 ∧ q.2 ≤ p.2 + r

/-- The number of a cell of the box. -/
def number (r : Nat) (q : Point) : Nat := (q.2 + r).toNat * (2 * r + 1) + (q.1 + r).toNat

theorem number_spec {r : Nat} {q : Point} (h : Within r (0, 0) q) :
    number r q < (2 * r + 1) * (2 * r + 1) ∧ cellAt r (number r q) = q := by
  simp only [Within] at h
  have hx : (q.1 + r).toNat < 2 * r + 1 := by omega
  have hy : (q.2 + r).toNat * (2 * r + 1) + (2 * r + 1) ≤ (2 * r + 1) * (2 * r + 1) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨by simp only [number]; omega, ?_⟩
  simp only [cellAt, number]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hx]
  apply Prod.ext <;> simp only <;> omega

theorem cellAt_inj {r i j : Nat} (h : cellAt r i = cellAt r j) : i = j := by
  simp only [cellAt, Prod.mk.injEq] at h
  have h1 := Nat.div_add_mod i (2 * r + 1)
  have h2 := Nat.div_add_mod j (2 * r + 1)
  have e1 : i / (2 * r + 1) = j / (2 * r + 1) := by omega
  have e2 : i % (2 * r + 1) = j % (2 * r + 1) := by omega
  rw [← h1, ← h2, e1, e2]

/-- **Soundness.** If the checks pass, then every start with at most `k + 1` black cells, all within
`r` cells of the ant, is on the highway after `B` moves. The ant may be anywhere and face any way. -/
theorem near_sound {c : Par} {k : Nat} (hblank : checkBlank c = true)
    (htops : ∀ j, j < c.size → ∃ m n, m ≤ j ∧ j < m + n ∧ checkTops c k m n = true)
    (s : State) (S : List Point) (hS : S.length ≤ k + 1)
    (hblack : ∀ q, s.board q = true → q ∈ S ∧ Within c.r s.pos q) : HighwayBy c.B s := by
  have north : ∀ (s : State) (S : List Point), S.length ≤ k + 1 →
      (∀ q, s.board q = true → q ∈ S ∧ Within c.r s.pos q) → s.dir = .N → HighwayBy c.B s := by
    intro s S hS hblack hd
    refine HighwayBy.of_shift (w := (-s.pos.1, -s.pos.2))
      (rep_sound hblank htops c.size (Nat.le_refl _) _ ?_)
    have hcell : ∀ q, (shift (-s.pos.1, -s.pos.2) s).board q = true →
        add q s.pos ∈ S ∧ Within c.r (0, 0) q := by
      intro q hq
      have e : sub q (-s.pos.1, -s.pos.2) = add q s.pos := by
        apply Prod.ext <;> simp only [sub, add] <;> omega
      have h : s.board (sub q (-s.pos.1, -s.pos.2)) = true := hq
      rw [e] at h
      obtain ⟨h1, h2⟩ := hblack _ h
      refine ⟨h1, ?_⟩
      simp only [Within, add] at h2 ⊢; omega
    refine ⟨?_, hd, fun q hq => ⟨_, number_spec (hcell q hq).2⟩, fun i h1 h2 => ?_,
      fun i hi => absurd hi List.not_mem_nil, S.map fun p => number c.r (sub p s.pos), ?_, ?_⟩
    · rw [shift_pos]; apply Prod.ext <;> simp only [add] <;> omega
    · exact absurd h2 (Nat.not_lt.mpr h1)
    · rw [List.length_map]; exact hS
    · intro i hi hb
      obtain ⟨h1, h2⟩ := hcell _ hb
      refine List.mem_map.mpr ⟨_, h1, ?_⟩
      have e : sub (add (cellAt c.r i) s.pos) s.pos = cellAt c.r i := sub_add_cancel' _ _
      rw [e]
      exact cellAt_inj (number_spec h2).2
  have turn : ∀ (s : State) (S : List Point),
      (∀ q, s.board q = true → q ∈ S ∧ Within c.r s.pos q) →
      ∀ q, (rotS s).board q = true → q ∈ S.map rot ∧ Within c.r (rotS s).pos q := by
    intro s S h q hq
    obtain ⟨h1, h2⟩ := h (rotInv q) hq
    refine ⟨List.mem_map.mpr ⟨_, h1, rot_rotInv q⟩, ?_⟩
    rw [rotS_pos]
    simp only [Within, rotInv, rot] at h2 ⊢; omega
  have hl : ∀ {S : List Point}, S.length ≤ k + 1 → (S.map rot).length ≤ k + 1 := fun h => by
    rw [List.length_map]; exact h
  have t1 := turn s S hblack
  have t2 := turn _ _ t1
  have t3 := turn _ _ t2
  cases hd : s.dir with
  | N => exact north s S hS hblack hd
  | E => exact (north _ _ (hl hS) t1 (by simp [rotS_dir, hd, Dir.left])).of_rotS
  | S => exact (north _ _ (hl (hl hS)) t2 (by simp [rotS_dir, hd, Dir.left])).of_rotS.of_rotS
  | W => exact (north _ _ (hl (hl (hl hS))) t3
      (by simp [rotS_dir, hd, Dir.left])).of_rotS.of_rotS.of_rotS

end Near
end Ant
