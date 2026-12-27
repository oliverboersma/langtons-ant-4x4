import Ant.FastDef

/-!
# The fast checker is sound

`exits_of_checkExits`: if `checkExits N c x 0 (2 ^ (N * N)) = true` for each column `c < N`, or the
same in several ranges, then every `ExitState N` builds the standard highway within `LIMIT` moves,
except perhaps colouring `x`. Together with first exits (`Ant/Escape.lean`) this covers every start
in an N×N square.

The proof links the program state `R` to a `State` on the infinite grid (`Sim`). Nothing here is
trusted beyond the kernel, except `refs_ok`, a small check of the reference highway state by
`native_decide`.
-/

open Std

namespace Ant
namespace Fast

/-! ## Words and bytes -/

theorem toNat_mask (p : UInt64) : (p &&& 0xFFFF).toNat = p.toNat % 65536 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

theorem toNat_low (p : UInt64) : (p &&& 0xFF).toNat = p.toNat % 256 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem toNat_high (p : UInt64) : (p >>> 8).toNat = p.toNat / 256 := by
  rw [UInt64.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow _ _

theorem toNat_usize {p : UInt64} (hp : p.toNat < 65536) : p.toUSize.toNat = p.toNat := by
  rw [UInt64.toNat_toUSize]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem uget_eq {a : ByteArray} {p : UInt64} (hp : p.toNat < 65536) (h : p.toUSize.toNat < a.size) :
    a.data[p.toNat]? = some (a.uget p.toUSize h) := by
  have e := toNat_usize hp
  cases a with | mk d =>
  simp only [ByteArray.uget, ← e]
  exact Array.getElem?_eq_getElem h

theorem uset_eq {a : ByteArray} {p : UInt64} (hp : p.toNat < 65536) (v : UInt8)
    (h : p.toUSize.toNat < a.size) (i : Nat) :
    (a.uset p.toUSize v h).data[i]? = if p.toNat = i then some v else a.data[i]? := by
  have e := toNat_usize hp
  cases a with | mk d =>
  simp only [ByteArray.uset, Array.uset, ← e]
  rw [Array.getElem?_set]

theorem toNat_umin (a b : UInt64) : (umin a b).toNat = min a.toNat b.toNat := by
  unfold umin; split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

theorem toNat_umax (a b : UInt64) : (umax a b).toNat = max a.toNat b.toNat := by
  unfold umax; split <;> rename_i h <;> rw [UInt64.le_iff_toNat_le] at h <;> omega

/-! ## Program states and states of the ant -/

def InWin (q : Point) : Prop := 0 ≤ q.1 ∧ q.1 < 256 ∧ 0 ≤ q.2 ∧ q.2 < 256

def idx (q : Point) : Nat := (256 * q.2 + q.1).toNat

theorem idx_inj {p q : Point} (hp : InWin p) (hq : InWin q) (h : idx p = idx q) : p = q := by
  simp only [InWin, idx] at *; apply Prod.ext <;> omega

/-- `q` is black on the board `a`, with stamp `g`. -/
def IsBlack (g : UInt8) (a : ByteArray) (q : Point) : Prop := InWin q ∧ a.data[idx q]? = some g

/-- `q` is within `j` of the box of `r`. -/
def Near (r : R) (j : Int) (q : Point) : Prop :=
  (r.x0.toNat : Int) - j ≤ q.1 ∧ q.1 ≤ r.x1.toNat + j ∧
  (r.y0.toNat : Int) - j ≤ q.2 ∧ q.2 ≤ r.y1.toNat + j

/-- The program state `r` stands for the state `s`; the ant is within `j` of the box. -/
structure Sim (g : UInt8) (j : Int) (r : R) (s : State) : Prop where
  pos : s.pos = (((r.p.toNat % 256 : Nat) : Int), ((r.p.toNat / 256 : Nat) : Int))
  dir : r.t = turns s.dir
  board : ∀ q, s.board q = true ↔ IsBlack g r.a q
  near : Near r j s.pos
  box : ∀ q, s.board q = true → Near r 8 q

theorem pos_idx {g j r s} (h : Sim g j r s) : InWin s.pos ∧ idx s.pos = r.p.toNat := by
  have := r.hp
  rw [h.pos]; simp only [InWin, idx]; omega

theorem read_eq {g j r s} (h : Sim g j r s) : r.read g = s.board s.pos := by
  apply Bool.eq_iff_iff.mpr
  rw [h.board, IsBlack, (pos_idx h).2, uget_eq r.hp (idx_lt r.ha r.hp)]
  simp only [R.read, beq_iff_eq, Option.some.injEq, (pos_idx h).1, true_and]

theorem turns_rot (d : Dir) (c : Bool) :
    (turns d >>> (16 + 32 * c.toUInt64)) ||| (turns d <<< (64 - (16 + 32 * c.toUInt64))) =
      turns (if c then d.left else d.right) := by
  cases d <;> cases c <;> decide

theorem inside_iff (r : R) : r.inside = true ↔
    16 ≤ r.x0.toNat ∧ r.x1.toNat ≤ 239 ∧ 16 ≤ r.y0.toNat ∧ r.y1.toNat ≤ 239 := by
  simp only [R.inside, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, and_assoc]
  exact Iff.rfl

theorem pos_step {p : UInt64} (hp : p.toNat < 65536) (d : Dir)
    (h : 0 < p.toNat % 256 ∧ p.toNat % 256 < 255 ∧ 0 < p.toNat / 256 ∧ p.toNat / 256 < 255) :
    add (((p.toNat % 256 : Nat) : Int), ((p.toNat / 256 : Nat) : Int)) d.delta =
      (((((p + turns d) &&& 0xFFFF).toNat % 256 : Nat) : Int),
       ((((p + turns d) &&& 0xFFFF).toNat / 256 : Nat) : Int)) := by
  have e : ((p + turns d) &&& 0xFFFF).toNat = (p.toNat + (turns d).toNat) % 65536 := by
    rw [toNat_mask, UInt64.toNat_add]; omega
  rw [e]
  have hN : (turns .N).toNat = 0xFFFFFF0000010100 := by decide
  have hE : (turns .E).toNat = 0x0100FFFFFF000001 := by decide
  have hS : (turns .S).toNat = 0x00010100FFFFFF00 := by decide
  have hW : (turns .W).toNat = 0xFF0000010100FFFF := by decide
  cases d <;> simp only [hN, hE, hS, hW, Dir.delta, add, Prod.mk.injEq] <;> omega

theorem Near.mono {r : R} {i j : Int} {q : Point} (h : Near r i q) (hij : i ≤ j) : Near r j q := by
  simp only [Near] at *; omega

theorem Sim.mono {g i j r s} (h : Sim g i r s) (hij : i ≤ j) : Sim g j r s :=
  ⟨h.pos, h.dir, h.board, h.near.mono hij, h.box⟩

theorem flip_white (g : UInt8) : (false.toUInt8 - 1) &&& g = g := by
  rw [show false.toUInt8 - 1 = (255 : UInt8) by decide, ← UInt8.toNat_inj, UInt8.toNat_and,
    Nat.and_comm]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt g.toNat_lt)

theorem flip_black (g : UInt8) : (true.toUInt8 - 1) &&& g = 0 := by
  rw [show true.toUInt8 - 1 = (0 : UInt8) by decide]; simp

theorem sim_move {g : UInt8} (hg : g ≠ 0) {j : Int} {r : R} {s : State} (h : Sim g j r s)
    (hin : r.inside = true) (hj : 0 ≤ j) (hj' : j ≤ 8) :
    Sim g (j + 1) (r.move g (s.board s.pos)) (step s) := by
  rw [inside_iff] at hin
  have hw := h.near
  obtain ⟨hwin, hidx⟩ := pos_idx h
  have hdir : (r.move g (s.board s.pos)).t = turns (step s).dir := by
    simp only [R.move, h.dir, turns_rot, step]
  have hboard : ∀ q, (step s).board q = true ↔ IsBlack g (r.move g (s.board s.pos)).a q := by
    intro q
    simp only [step, R.move, IsBlack, uset_eq r.hp]
    by_cases hq : q = s.pos
    · subst hq
      rw [ite_eq_left rfl, ite_eq_left hidx.symm]
      cases s.board s.pos
      · simp [hwin, flip_white]
      · simp only [flip_black, Option.some.injEq, Bool.not_true, Bool.false_eq_true, false_iff]
        exact fun e => hg e.2.symm
    · rw [ite_eq_right hq, h.board, IsBlack]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [ite_eq_right fun e => hq (idx_inj h1 hwin (by omega))]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [ite_eq_right fun e => hq (idx_inj h1 hwin (by omega))] at h2⟩
  refine ⟨?_, hdir, hboard, ?_, ?_⟩
  · have hp : (r.move g (s.board s.pos)).p = (r.p + turns (step s).dir) &&& 0xFFFF := by
      rw [← hdir]; rfl
    rw [hp, ← pos_step r.hp, ← h.pos]
    · rfl
    · rw [h.pos] at hw; simp only [Near] at hw; omega
  · have : (step s).pos = add s.pos (step s).dir.delta := rfl
    rw [this]
    simp only [Near, R.move] at hw ⊢
    cases (step s).dir <;> simp only [Dir.delta, add] <;> omega
  · intro q hq
    by_cases e : q = s.pos
    · rw [e]; exact hw.mono hj'
    · simp only [step, ite_eq_right e] at hq; exact h.box q hq

/-! ## Many moves -/

/-- No byte exceeds the stamp. -/
def Le (g : UInt8) (a : ByteArray) : Prop := ∀ (i : Nat) (b : UInt8), a.data[i]? = some b → b ≤ g

theorem le_uset {g v : UInt8} {a : ByteArray} (h : Le g a) (hv : v ≤ g) {p : UInt64}
    (hp : p.toNat < 65536) (hs : p.toUSize.toNat < a.size) : Le g (a.uset p.toUSize v hs) := by
  intro i b hb
  rw [uset_eq hp] at hb
  split at hb
  · rw [← Option.some.inj hb]; exact hv
  · exact h i b hb

theorem le_move {g : UInt8} {r : R} (c : Bool) (h : Le g r.a) : Le g (r.move g c).a := by
  refine le_uset h ?_ r.hp _
  cases c
  · rw [flip_white]; exact UInt8.le_refl _
  · rw [flip_black]; exact UInt8.le_iff_toNat_le.mpr (Nat.zero_le _)

/-- `r'` is a later program state than `r`: the box has only grown, and as long as it stays inside,
`r'` stands for a later state of the ant. -/
structure Track (g : UInt8) (b : Nat) (r r' : R) : Prop where
  inside : r'.inside = true → r.inside = true
  sim : r'.inside = true → ∀ s, Sim g 0 r s → ∃ k, k ≤ b ∧ Sim g 0 r' (run s k)
  le : Le g r.a → Le g r'.a

theorem Track.refl (g b r) : Track g b r r := ⟨id, fun _ _ h => ⟨0, Nat.zero_le _, h⟩, id⟩

theorem Track.mono {g b b' r r'} (h : Track g b r r') (hb : b ≤ b') : Track g b' r r' :=
  ⟨h.inside, fun hi s hs => let ⟨k, h1, h2⟩ := h.sim hi s hs; ⟨k, Nat.le_trans h1 hb, h2⟩, h.le⟩

theorem Track.trans {g b b' r₁ r₂ r₃} (h : Track g b r₁ r₂) (h' : Track g b' r₂ r₃) :
    Track g (b + b') r₁ r₃ where
  inside hi := h.inside (h'.inside hi)
  sim hi s hs := by
    obtain ⟨k, hkb, hk⟩ := h.sim (h'.inside hi) s hs
    obtain ⟨l, hlb, hl⟩ := h'.sim hi _ hk
    exact ⟨k + l, by omega, by rw [run_add]; exact hl⟩
  le hl := h'.le (h.le hl)

theorem inside_grow {r : R} (h : r.grow.inside = true) : r.inside = true := by
  rw [inside_iff] at h ⊢
  simp only [R.grow, toNat_umin, toNat_umax] at h
  omega

theorem sim_grow {g r s} (h : Sim g 8 r s) : Sim g 0 r.grow s := by
  refine ⟨h.pos, h.dir, h.board, ?_, fun q hq => ?_⟩
  · rw [h.pos]
    simp only [Near, R.grow, toNat_umin, toNat_umax, toNat_low, toNat_high]; omega
  · have := h.box q hq
    simp only [Near, R.grow, toNat_umin, toNat_umax] at this ⊢; omega

theorem sim_step {g} (hg : g ≠ 0) {j : Int} {r s} (h : Sim g j r s) (hin : r.inside = true)
    (hj : 0 ≤ j) (hj' : j ≤ 8) : Sim g (j + 1) (r.step g) (step s) := by
  rw [R.step, read_eq h]; exact sim_move hg h hin hj hj'

theorem track_step8 {g} (hg : g ≠ 0) (r : R) : Track g 8 r (r.step8 g) := by
  have key : (r.step8 g).inside = true → r.inside = true := fun h =>
    inside_grow (r := (((((((r.step g).step g).step g).step g).step g).step g).step g).step g) h
  refine ⟨key, fun h s hs => ⟨8, Nat.le_refl _, ?_⟩, fun h => ?_⟩
  · have hin : r.inside = true := key h
    have h1 := sim_step hg hs hin (by decide) (by decide)
    have h2 := sim_step hg h1 hin (by decide) (by decide)
    have h3 := sim_step hg h2 hin (by decide) (by decide)
    have h4 := sim_step hg h3 hin (by decide) (by decide)
    have h5 := sim_step hg h4 hin (by decide) (by decide)
    have h6 := sim_step hg h5 hin (by decide) (by decide)
    have h7 := sim_step hg h6 hin (by decide) (by decide)
    exact sim_grow (sim_step hg h7 hin (by decide) (by decide))
  · exact le_move _ (le_move _ (le_move _ (le_move _ (le_move _ (le_move _ (le_move _
      (le_move _ h)))))))

theorem track_go {g} (hg : g ≠ 0) (n : Nat) (r : R) :
    Track g (8 * n) r (go g n r.a r.ha r.p r.hp r.t r.x0 r.x1 r.y0 r.y1) := by
  induction n generalizing r with
  | zero => exact Track.refl g _ r
  | succ n ih => exact ((track_step8 hg r).trans (ih _)).mono (by omega)

theorem track_align {g} (hg : g ≠ 0) (n : Nat) (w : UInt64) (r : R) :
    Track g n r (align g n w r) := by
  induction n generalizing w r with
  | zero => exact Track.refl g _ r
  | succ n ih =>
    have key : (r.step g).grow.inside = true → r.inside = true := fun h =>
      inside_grow (r := r.step g) h
    have h1 : Track g 1 r (r.step g).grow :=
      ⟨key, fun h s hs => ⟨1, Nat.le_refl _, sim_grow ((sim_step hg hs (key h)
        (by decide) (by decide)).mono (by decide))⟩, fun h => le_move _ h⟩
    simp only [align]
    split
    · exact h1.mono (by omega)
    · exact (h1.trans (ih _ _)).mono (by omega)

/-! ## The reference highway -/

/-- The cell `c.1` to the right and `c.2` ahead of an ant at the origin facing `d`. -/
def place (d : Dir) (c : Point) : Point :=
  (c.1 * d.right.delta.1 + c.2 * d.delta.1, c.1 * d.right.delta.2 + c.2 * d.delta.2)

/-- The black cells of the blank-grid highway, in the phase that `marker` announces, that lie at
or ahead of the ant's backward reach. -/
def refCells : List Point :=
  [(-5, 1), (-4, 2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-3, 3), (-2, -2), (-2, 0), (-2, 1),
   (-2, 2), (-2, 3), (-1, -2), (-1, 2), (0, -4), (0, -2), (0, 1), (1, -3), (1, -2), (2, -2), (2, -1)]

def refI (d : Dir) : IState := ⟨HashSet.ofList (refCells.map (place d)), (0, 0), d⟩

/-- Cell `k` of a lane, for an ant at the origin facing `d`. -/
def laneCell (d : Dir) (l : Lane) (k : Nat) : Point := place d (l.right + 2 * k, l.ahead + 2 * k)

def laneColour (l : Lane) (k : Nat) : Bool := if k = 0 then l.b0 else if k = 1 then l.b1 else false

def refCheck (d : Dir) : Bool :=
  certAt (refI d) (irun 104 (refI d)) (trace 104 (refI d)) &&
  (irun 104 (refI d)).pos == place d (2, 2) &&
  (trace 104 (refI d)).all fun x => lanes.any fun l => (List.range 8).any fun k =>
    x.1 == laneCell d l k

theorem refs_ok : (refCheck .N && refCheck .E && refCheck .S && refCheck .W) = true := by
  native_decide

theorem refCheck_all (d : Dir) : refCheck d = true := by
  have h := refs_ok
  simp only [Bool.and_eq_true] at h
  cases d
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def OnLane (d : Dir) (q : Point) : Prop := ∃ l, l ∈ lanes ∧ ∃ k, q = laneCell d l k

theorem onLane_add {d : Dir} {q : Point} (h : OnLane d q) : OnLane d (add q (place d (2, 2))) := by
  obtain ⟨l, hl, k, rfl⟩ := h
  refine ⟨l, hl, k + 1, ?_⟩
  cases d <;> simp only [laneCell, place, add, Dir.right, Dir.delta, Prod.mk.injEq] <;> omega

/-- The reference builds the highway, and only ever reads lane cells. -/
theorem ref_future (d : Dir) : Diagonal (place d (2, 2)) ∧
    HighwayFrom (refI d).toState 0 104 (place d (2, 2)) ∧ (∃ T, StandardHighwayFrom (refI d).toState T (place d (2, 2))) ∧
    ∀ n, OnLane d (run (refI d).toState n).pos := by
  have h := refCheck_all d
  simp only [refCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hcert, hpos⟩, hreads⟩ := h
  obtain ⟨hv, hw, hst⟩ := certAt_sound _ hcert
  have e : sub (irun 104 (refI d)).pos (refI d).pos = place d (2, 2) := by
    rw [hpos]; simp [refI, sub]
  rw [e] at hv hw hst
  refine ⟨hv, hw, hst, fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 104
    · obtain ⟨l, hl, k, -, hk⟩ := hreads _ (List.mem_of_getElem? (trace_getElem? 104 _ n hn))
      exact ⟨l, hl, k, hk⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 104 := ⟨n - 104, by omega⟩
      rw [(hw m (Nat.zero_le _)).1]
      exact onLane_add (ih m (by omega))

theorem place_inj {d : Dir} {a b : Point} (h : place d a = place d b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  cases d <;> simp only [place, Dir.right, Dir.delta, Prod.mk.injEq] at h ⊢ <;> omega

theorem lane_bounds : ∀ l, l ∈ lanes → -3 ≤ l.right ∧ l.right ≤ 4 ∧ -2 ≤ l.ahead ∧ l.ahead ≤ 5 := by
  decide

theorem ref_bounds : ∀ c, c ∈ refCells → c.1 ≤ 2 := by decide

theorem lane_ref_near : ∀ l, l ∈ lanes → ∀ k : Nat, k < 3 →
    refCells.contains (l.right + 2 * (k : Int), l.ahead + 2 * (k : Int)) = laneColour l k := by
  decide

theorem ref_colour (d : Dir) {l : Lane} (hl : l ∈ lanes) (k : Nat) :
    (refI d).toState.board (laneCell d l k) = laneColour l k := by
  have e : (refI d).toState.board (laneCell d l k) =
      refCells.contains (l.right + 2 * (k : Int), l.ahead + 2 * (k : Int)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [IState.toState, refI, HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨c, hc, h⟩; rw [← place_inj h]; exact hc
    · exact fun h => ⟨_, h, rfl⟩
  rw [e]
  by_cases hk : k < 3
  · exact lane_ref_near l hl k hk
  · have : laneColour l k = false := by
      simp only [laneColour]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this, Bool.eq_false_iff]
    intro h
    have h1 := ref_bounds _ (List.contains_iff_mem.mp h)
    have h2 := lane_bounds l hl
    simp only at h1; omega

theorem ref_pos (d : Dir) : (refI d).toState.pos = (0, 0) := rfl
theorem ref_dir (d : Dir) : (refI d).toState.dir = d := rfl

/-- A state that agrees with the reference on all lanes builds the highway. -/
theorem highway_of_lanes {s : State}
    (h : ∀ l, l ∈ lanes → ∀ k, s.board (add (laneCell s.dir l k) s.pos) = laneColour l k) :
    HighwayBy 0 s := by
  obtain ⟨hv, hw0, ⟨T, hw, hc⟩, hlane⟩ := ref_future s.dir
  have hcol := fun l hl k => ref_colour s.dir (l := l) hl k
  have hp := ref_pos s.dir
  have hd := ref_dir s.dir
  generalize (refI s.dir).toState = ref at *
  have hag : Agree (fun q => OnLane s.dir (sub q s.pos)) s (shift s.pos ref) := by
    refine ⟨?_, hd.symm, ?_⟩
    · rw [shift_pos, hp]; simp [add]
    · rintro q ⟨l, hl, k, hk⟩
      show _ = ref.board (sub q s.pos)
      rw [hk, hcol l hl, ← h l hl k, ← hk, add_sub_cancel']
  have hrun : ∀ n, (run s n).pos = add (run ref n).pos s.pos ∧ (run s n).dir = (run ref n).dir ∧
      readColor s n = readColor ref n := by
    intro n
    have hG : ∀ i, OnLane s.dir (sub (run (shift s.pos ref) i).pos s.pos) := fun i => by
      rw [run_shift, shift_pos, sub_add_cancel']; exact hlane i
    have ha := hag.run' n fun i _ => hG i
    refine ⟨by rw [ha.pos, run_shift]; rfl, by rw [ha.dir, run_shift]; rfl, ?_⟩
    rw [← readColor_shift s.pos ref n]
    simp only [readColor]
    rw [ha.pos]; exact ha.board _ (hG n)
  have move : ∀ T, HighwayFrom ref T 104 (place s.dir (2, 2)) →
      HighwayFrom s T 104 (place s.dir (2, 2)) := by
    intro T hw n hn
    obtain ⟨h1, h2⟩ := hw n hn
    rw [(hrun _).1, (hrun _).1, (hrun _).2.1, (hrun _).2.1]
    exact ⟨by rw [h1, add_right_comm'], h2⟩
  exact ⟨⟨T, _, hv, move T hw, fun k => by rw [(hrun _).2.2]; exact hc k⟩, _, hv, move 0 hw0⟩

/-! ## The certificate check -/

theorem black_iff {g a} (ha : a.size = 65536) (q : UInt64) :
    black g a ha q = true ↔ a.data[q.toNat % 65536]? = some g := by
  rw [← toNat_mask, uget_eq (mask_lt q) (idx_lt ha (mask_lt q))]
  simp only [black, beq_iff_eq, Option.some.injEq]

theorem allWhite_spec {g a} (ha : a.size = 65536) (v : UInt64) (n : Nat) (q : UInt64)
    (h : allWhite g a ha v n q = true) (k : Nat) (hk : k < n) :
    a.data[(q.toNat + k * v.toNat) % 65536]? ≠ some g := by
  induction n generalizing q k with
  | zero => omega
  | succ n ih =>
    simp only [allWhite] at h
    split at h
    · exact absurd h (by decide)
    · rename_i hb
      cases k with
      | zero => rw [Nat.zero_mul, Nat.add_zero]; exact fun e => hb ((black_iff ha q).mpr e)
      | succ k =>
        have := ih (q + v) h k (by omega)
        rwa [show (q + v).toNat + k * v.toNat = (q.toNat + v.toNat) % 2 ^ 64 + k * v.toNat by
          rw [UInt64.toNat_add], show ((q.toNat + v.toNat) % 2 ^ 64 + k * v.toNat) % 65536 =
            (q.toNat + (k + 1) * v.toNat) % 65536 by rw [Nat.succ_mul]; omega] at this

/-- The index step of the drift, as computed by `R.certified`. -/
def driftStep (t : UInt64) : UInt64 := t + t + (t >>> 16) + (t >>> 16)

def driftIndex : Dir → Nat
  | .N => 514 | .E => 65026 | .S => 65022 | .W => 510

theorem driftStep_eq (d : Dir) : (driftStep (turns d)).toNat % 65536 = driftIndex d := by
  cases d <;> decide

theorem lane_index : ∀ l, l ∈ lanes → ∀ d : Dir,
    (l.r * (turns d >>> 16)).toNat % 65536 + (l.f * turns d).toNat % 65536 =
      ((256 * (l.right * d.right.delta.2) + l.right * d.right.delta.1) % 65536).toNat +
      ((256 * (l.ahead * d.delta.2) + l.ahead * d.delta.1) % 65536).toNat := by
  intro l hl d
  cases d <;> revert l <;> decide

theorem residue {P A B C : Nat} {E F G Q : Int}
    (hAB : A % 65536 + B % 65536 = (E % 65536).toNat + (F % 65536).toNat)
    (hC : C % 65536 = (G % 65536).toNat) (hQ : Q = P + E + F + G) (h0 : 0 ≤ Q) (h1 : Q < 65536) :
    (((P + A) % 2 ^ 64 + B) % 2 ^ 64 + C) % 65536 = Q.toNat := by
  have e : (((P + A) % 2 ^ 64 + B) % 2 ^ 64 + C) % 65536 =
      (P + (A % 65536 + B % 65536) + C % 65536) % 65536 := by omega
  rw [e, hAB, hC]; omega

/-- Where the program looks up cell `k` of a lane. -/
theorem index_eq {g r s} (h : Sim g 0 r s) {l : Lane} (hl : l ∈ lanes) (k : Nat)
    (hw : InWin (add (laneCell s.dir l k) s.pos)) :
    ((r.p + l.r * (r.t >>> 16) + l.f * r.t).toNat + k * (driftStep r.t).toNat) % 65536 =
      idx (add (laneCell s.dir l k) s.pos) := by
  have hi := lane_index l hl s.dir
  have hm : k * (driftStep (turns s.dir)).toNat % 65536 = k * driftIndex s.dir % 65536 := by
    rw [Nat.mul_mod, driftStep_eq, Nat.mul_mod k (driftIndex s.dir)]
    congr 2; cases s.dir <;> rfl
  rw [h.dir, UInt64.toNat_add, UInt64.toNat_add]
  rw [h.pos] at hw ⊢
  cases hs : s.dir <;> rw [hs] at hi hm hw <;>
    simp only [laneCell, place, add, InWin, Dir.right, Dir.delta] at hw <;>
    simp only [driftIndex] at hm
  · exact residue hi (G := 514 * k) (by omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega)
  · exact residue hi (G := -510 * k) (by omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega)
  · exact residue hi (G := -514 * k) (by omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega)
  · exact residue hi (G := 510 * k) (by omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega) (by
      simp only [laneCell, place, add, Dir.right, Dir.delta]; omega)

theorem reach_eq {g r s} (h : Sim g 0 r s) (l : Lane) (hl : l ∈ lanes) (k : Nat)
    (hk : r.reach.toNat / 2 + 9 ≤ k) : ¬ Near r 8 (add (laneCell s.dir l k) s.pos) := by
  have hb := lane_bounds l hl
  have hn := h.near
  rw [h.pos] at hn ⊢
  simp only [Near] at hn
  have ex1 : (r.x1 - (r.p &&& 0xFF)).toNat = r.x1.toNat - r.p.toNat % 256 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_low]; omega), toNat_low]
  have ex0 : ((r.p &&& 0xFF) - r.x0).toNat = r.p.toNat % 256 - r.x0.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_low]; omega), toNat_low]
  have ey1 : (r.y1 - (r.p >>> 8)).toNat = r.y1.toNat - r.p.toNat / 256 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_high]; omega), toNat_high]
  have ey0 : ((r.p >>> 8) - r.y0).toNat = r.p.toNat / 256 - r.y0.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, toNat_high]; omega), toNat_high]
  have hEN : (turns .E == turns .N) = false := by decide
  have hSN : (turns .S == turns .N) = false := by decide
  have hSE : (turns .S == turns .E) = false := by decide
  have hWN : (turns .W == turns .N) = false := by decide
  have hWE : (turns .W == turns .E) = false := by decide
  have hEW : (turns .E == turns .W) = false := by decide
  have hSW : (turns .S == turns .W) = false := by decide
  simp only [R.reach, h.dir, toNat_umin] at hk
  cases hs : s.dir <;> rw [hs] at hk <;>
    simp only [hEN, hSN, hSE, hWN, hWE, hEW, hSW, beq_self_eq_true, Bool.true_or, Bool.or_true,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte, ex0, ex1, ey0, ey1] at hk <;>
    simp only [Near, laneCell, place, add, Dir.right, Dir.delta] <;> omega

theorem lanesOk_spec {g a} (ha : a.size = 65536) (p t v : UInt64) (n : Nat) (ls : List Lane)
    (h : lanesOk g a ha p t v n ls = true) : ∀ l, l ∈ ls →
      black g a ha (p + l.r * (t >>> 16) + l.f * t) = l.b0 ∧
      black g a ha (p + l.r * (t >>> 16) + l.f * t + v) = l.b1 ∧
      allWhite g a ha v n (p + l.r * (t >>> 16) + l.f * t + v + v) = true := by
  induction ls with
  | nil => intro l hl; exact absurd hl List.not_mem_nil
  | cons a ls ih =>
    simp only [lanesOk] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨hc.1.1, hc.1.2, hc.2⟩
      · exact ih h l hl
    · exact absurd h (by decide)

theorem certified_sound {g r s} (hc : r.certified g = true) (h : Sim g 0 r s) :
    HighwayBy 0 s := by
  simp only [R.certified, Bool.and_eq_true] at hc
  obtain ⟨hin, hl⟩ := hc
  rw [inside_iff] at hin
  apply highway_of_lanes
  intro l hmem k
  obtain ⟨h0, h1, h2⟩ := lanesOk_spec _ _ _ _ _ _ hl l hmem
  have hb := lane_bounds l hmem
  have hn := h.near
  apply Bool.eq_iff_iff.mpr
  rw [h.board]
  by_cases hk : k < 2
  · -- the first two cells, near the ant and so on the board
    have hw : InWin (add (laneCell s.dir l k) s.pos) := by
      simp only [Near] at hn
      cases s.dir <;> simp only [InWin, laneCell, place, add, Dir.right, Dir.delta] <;> omega
    rw [IsBlack, ← index_eq h hmem k hw]
    simp only [hw, true_and]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.zero_mul, Nat.add_zero, ← black_iff r.ha, h0]; simp [laneColour]
    · have e : ((r.p + l.r * (r.t >>> 16) + l.f * r.t).toNat + 1 * (driftStep r.t).toNat) % 65536 =
          (r.p + l.r * (r.t >>> 16) + l.f * r.t + driftStep r.t).toNat % 65536 := by
        rw [UInt64.toNat_add _ (driftStep r.t)]; omega
      rw [e, ← black_iff r.ha]
      simp only [driftStep]; rw [h1]; simp [laneColour]
  · have hcol : laneColour l k = false := by
      simp only [laneColour]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hcol]
    refine iff_of_false (fun hq => ?_) (by decide)
    by_cases hfar : r.reach.toNat / 2 + 9 ≤ k
    · exact reach_eq h l hmem k hfar (h.box _ ((h.board _).mpr hq))
    · obtain ⟨hw, hq⟩ := hq
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [← index_eq h hmem _ hw] at hq
      refine allWhite_spec r.ha _ _ _ h2 m (by omega) ?_
      rw [← hq]; congr 1
      show ((r.p + l.r * (r.t >>> 16) + l.f * r.t + driftStep r.t + driftStep r.t).toNat +
        m * (driftStep r.t).toNat) % 65536 = _
      rw [UInt64.toNat_add _ (driftStep r.t), UInt64.toNat_add _ (driftStep r.t), Nat.add_mul]
      omega

/-! ## The search -/

theorem hunt_spec {g} (hg : g ≠ 0) (n : Nat) (al : Bool) (r : R) :
    (Le g r.a → Le g (hunt g n al r).2.a) ∧
    ((hunt g n al r).1 = true → ∃ r', Track g (104 * n) r r' ∧ r'.certified g = true) := by
  induction n using Nat.strongRecOn generalizing al r with
  | ind n ih =>
    match n, ih with
    | 0, _ => exact ⟨id, fun h => absurd h Bool.false_ne_true⟩
    | 1, _ => exact ⟨id, fun h => absurd h Bool.false_ne_true⟩
    | 2, _ => exact ⟨id, fun h => absurd h Bool.false_ne_true⟩
    | n + 3, ih =>
      have h1 := track_go hg 13 r
      simp only [hunt]
      generalize go g 13 r.a r.ha r.p r.hp r.t r.x0 r.x1 r.y0 r.y1 = r1 at h1 ⊢
      have next : ∀ k al' r2 b, k < n + 3 → b + 104 * k ≤ 104 * (n + 3) → Track g b r r2 →
          (Le g r.a → Le g (hunt g k al' r2).2.a) ∧ ((hunt g k al' r2).1 = true →
            ∃ r', Track g (104 * (n + 3)) r r' ∧ r'.certified g = true) := by
        intro k al' r2 b hk hb h2
        obtain ⟨i1, i2⟩ := ih k hk al' r2
        exact ⟨fun h => i1 (h2.le h), fun h =>
          let ⟨r', a, c⟩ := i2 h; ⟨r', (h2.trans a).mono hb, c⟩⟩
      split
      · have h2 : Track g 234 r (if al = true then r1 else align g 130 0 r1) := by
          split
          · exact h1.mono (by decide)
          · exact (h1.trans (track_align hg _ _ _)).mono (by decide)
        generalize (if al = true then r1 else align g 130 0 r1) = r2 at h2 ⊢
        split
        · rename_i hc; exact ⟨h2.le, fun _ => ⟨r2, h2.mono (by omega), hc⟩⟩
        · exact next _ _ _ _ (by omega) (by omega) h2
      · split
        · exact next _ _ _ _ (by omega) (by omega) h1
        · exact ⟨h1.le, fun h => absurd h Bool.false_ne_true⟩

theorem hunt_sound {g} (hg : g ≠ 0) {n al r s} (h : (hunt g n al r).1 = true) (hs : Sim g 0 r s) :
    HighwayBy (104 * n) s := by
  obtain ⟨r', ht, hc⟩ := (hunt_spec hg n al r).2 h
  have hin : r'.inside = true := by
    simp only [R.certified, Bool.and_eq_true] at hc; exact hc.1
  obtain ⟨k, hkb, hk⟩ := ht.sim hin s hs
  exact (certified_sound hc hk).of_run.mono (by omega)

/-! ## Starts -/

/-- Every byte is less than the stamp, so no cell is black. -/
def Clean (g : UInt8) (a : ByteArray) : Prop :=
  ∀ (i : Nat) (b : UInt8), a.data[i]? = some b → b < g

/-- `e` is the exit state above column `c` with colouring `m`. -/
structure Coded (N c m : Nat) (e : State) : Prop where
  exit : ExitState N e
  column : e.pos.1 = c
  cells : ∀ i, i < N * N → e.board (cellOf N i) = m.testBit i

theorem cell_index {N : Nat} {q : Point} (h : InBox N 0 0 q) :
    ∃ i, i < N * N ∧ cellOf N i = q := by
  obtain ⟨x, y⟩ := q
  simp only [InBox] at h
  have hx : x.toNat < N := by omega
  have hN : 0 < N := by omega
  have hy : y.toNat * N + N ≤ N * N := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N (by omega)
  refine ⟨y.toNat * N + x.toNat, by omega, ?_⟩
  simp only [cellOf, Prod.mk.injEq]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div hN, Nat.div_eq_of_lt hx]
  omega

/-- The byte that `fill` writes for cell `i`. -/
def fillIndex (N i : Nat) : Nat := 256 * (126 + i / N) + (126 + i % N)

theorem fillIndex_lt {N i k : Nat} (hN : N ≤ 100) (hk : k ≤ N * N) (hi : i < k) :
    fillIndex N i < 65536 ∧ i / N < N ∧ i % N < N := by
  have h0 : 0 < N := Nat.pos_of_ne_zero fun h => by subst h; omega
  have h1 : i / N < N := Nat.div_lt_of_lt_mul (by omega)
  have h2 := Nat.mod_lt i h0
  exact ⟨by simp only [fillIndex]; omega, h1, h2⟩

theorem fill_spec {g : UInt8} {N m : Nat} (hN : N ≤ 100) (k : Nat) (hk : k ≤ N * N)
    (a : ByteArray) (ha : a.size = 65536) (hle : Le g a) :
    Le g (fill g N m k a ha).1 ∧ ∀ j, (fill g N m k a ha).1.data[j]? = some g ↔
      a.data[j]? = some g ∨ ∃ i, i < k ∧ m.testBit i = true ∧ fillIndex N i = j := by
  induction k generalizing a with
  | zero => exact ⟨hle, fun j => by simp [fill]⟩
  | succ k ih =>
    simp only [fill]
    split
    · rename_i hb
      have hlt := (fillIndex_lt hN hk (Nat.lt_succ_self k)).1
      have hidx : ((256 * (126 + k / N) + (126 + k % N)).toUInt64 &&& 0xFFFF).toNat =
          fillIndex N k := by
        rw [toNat_mask]
        simp only [fillIndex] at hlt ⊢
        rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
        omega
      have hq := mask_lt (256 * (126 + k / N) + (126 + k % N)).toUInt64
      obtain ⟨h1, h2⟩ := ih (by omega) _ ((uset_size _ _ _).trans ha)
        (le_uset hle (UInt8.le_refl g) hq (idx_lt ha hq))
      refine ⟨h1, fun j => ?_⟩
      rw [h2, uset_eq hq, hidx]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · split at h
          · rename_i e; exact Or.inr ⟨k, by omega, hb, e⟩
          · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, hbi, h⟩)
        · left; split
          · rfl
          · exact h
        · by_cases e : i = k
          · left; subst e; rw [ite_eq_left h]
          · exact Or.inr ⟨i, by omega, hbi, h⟩
    · rename_i hb
      obtain ⟨h1, h2⟩ := ih (by omega) a ha hle
      refine ⟨h1, fun j => ?_⟩
      rw [h2]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, hbi, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, by
            have : i ≠ k := fun e => hb (e ▸ hbi)
            omega, hbi, h⟩

theorem Clean.le {g a} (h : Clean g a) : Le g a := fun i b hb => UInt8.le_of_lt (h i b hb)

theorem start_le {g N c m a} (ha : a.size = 65536) (hN : N ≤ 100) (h : Clean g a) :
    Le g (start g N c m a ha).a := (fill_spec hN _ (Nat.le_refl _) a ha h.le).1

theorem start_sim {g N c m a e} (ha : a.size = 65536) (hN : N ≤ 100) (hclean : Clean g a)
    (h : Coded N c m e) : Sim g 0 (start g N c m a ha) (shift (126, 126) e) := by
  obtain ⟨⟨hd, hc, hab, hbl⟩, hcol, hcell⟩ := h
  have hfill := (fill_spec (m := m) hN _ (Nat.le_refl _) a ha hclean.le).2
  have hp : (start g N c m a ha).p.toNat = 256 * (126 + N) + (126 + c) := by
    simp only [start]
    rw [toNat_mask, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hx : ((126 + N).toUInt64).toNat = 126 + N := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have h126 : (126 : UInt64).toNat = 126 := by decide
  have hboard : ∀ q, (shift (126, 126) e).board q = true ↔ IsBlack g (start g N c m a ha).a q := by
    intro q
    show e.board (sub q (126, 126)) = true ↔ InWin q ∧ (fill g N m (N * N) a ha).1.data[idx q]? = _
    rw [hfill]
    constructor
    · intro hq
      have hin := hbl _ hq
      obtain ⟨i, hi, hiq⟩ := cell_index hin
      have hlt := fillIndex_lt hN (Nat.le_refl _) hi
      rw [← hiq, hcell i hi] at hq
      simp only [cellOf, sub, Prod.mk.injEq] at hiq
      refine ⟨by simp only [InBox, sub] at hin; simp only [InWin]; omega, Or.inr ⟨i, hi, hq, ?_⟩⟩
      simp only [fillIndex, idx]; omega
    · rintro ⟨hw, h | ⟨i, hi, hb, hj⟩⟩
      · exact absurd (hclean _ _ h) (by rw [UInt8.lt_iff_toNat_lt]; omega)
      · have hlt := fillIndex_lt hN (Nat.le_refl _) hi
        have : cellOf N i = sub q (126, 126) := by
          simp only [fillIndex, idx, InWin] at hj hw
          simp only [cellOf, sub, Prod.mk.injEq]; omega
        rw [← this, hcell i hi]; exact hb
  refine ⟨?_, ?_, hboard, ?_, fun q hq => ?_⟩
  · rw [hp]; simp only [shift, add, Prod.ext_iff]; omega
  · show turns .N = turns e.dir; rw [hd]
  · simp only [Near, start, shift, add, hx, h126]; omega
  · have := hbl _ hq
    simp only [InBox, sub] at this
    simp only [Near, start, hx, h126]; omega

/-! ## The slower checker -/

theorem slowFill_spec (N m k : Nat) (S : HashSet Point) (q : Point) :
    (slowFill N m k S).contains q = true ↔
      S.contains q = true ∨ ∃ i, i < k ∧ m.testBit i = true ∧ cellOf N i = q := by
  induction k generalizing S with
  | zero => simp [slowFill]
  | succ k ih =>
    simp only [slowFill]
    rw [ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · split at h
        · rename_i hb
          simp only [HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with h | h
          · exact Or.inr ⟨k, by omega, hb, h⟩
          · exact Or.inl h
        · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, hb, h⟩)
      · left; split
        · simp [HashSet.contains_insert, h]
        · exact h
      · by_cases e : i = k
        · left; subst e; rw [ite_eq_left hb]; simp [HashSet.contains_insert, h]
        · exact Or.inr ⟨i, by omega, hb, h⟩

theorem Coded.toState {N c m e} (he : Coded N c m e) : (slowState N c m).toState = e := by
  obtain ⟨⟨hd, hc, hab, hbl⟩, hcol, hcell⟩ := he
  apply State.ext'
  · funext q
    show (slowFill N m (N * N) ∅).contains q = e.board q
    apply Bool.eq_iff_iff.mpr
    rw [slowFill_spec]
    simp only [HashSet.contains_empty, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨i, hi, hb, rfl⟩; rw [hcell i hi]; exact hb
    · intro hq
      obtain ⟨i, hi, hiq⟩ := cell_index (hbl q hq)
      exact ⟨i, hi, by rw [← hcell i hi, hiq]; exact hq, hiq⟩
  · show ((c : Int), (N : Int)) = e.pos
    exact Prod.ext hcol.symm hab.symm
  · exact hd.symm

theorem slowExitWith_sound {fuel B N c m e} (h : slowExitWith fuel B N c m = true)
    (he : Coded N c m e) : HighwayBy B e := by
  simp only [slowExitWith] at h
  split at h
  · rename_i T hT
    obtain ⟨k, hk, hcert⟩ := searchT_sound _ _ _ _ hT
    obtain ⟨hv, hw, T', hst⟩ := certAt_sound _ hcert
    rw [irun_toState, he.toState] at hst hw
    have : HighwayBy (k + 0) e := HighwayBy.of_run ⟨⟨T', _, hv, hst⟩, _, hv, hw⟩
    exact this.mono (by have := of_decide_eq_true h; omega)
  · exact absurd h Bool.false_ne_true

theorem slowExit_sound {r N c m e} (h : slowExit r N c m = true) (he : Coded N c m e) :
    HighwayBy (104 * r) e := slowExitWith_sound h he

/-! ## All colourings -/

theorem fresh_clean : Clean 1 fresh.1 := by
  intro i b hb
  have h : (Array.replicate 65536 (0 : UInt8))[i]? = some b := hb
  rw [Array.getElem?_replicate] at h
  split at h
  · rw [← Option.some.inj h]; decide
  · exact absurd h (by simp)

theorem Le.clean_succ {g a} (h : Le g a) (hg : ¬ (g == 255) = true) : Clean (g + 1) a := by
  intro i b hb
  have h1 := UInt8.le_iff_toNat_le.mp (h i b hb)
  have h2 : g.toNat ≠ 255 := fun e => hg (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
  have h3 := g.toNat_lt
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add]
  have : (1 : UInt8).toNat = 1 := by decide
  omega

theorem one_le {r N c m g a} (ha : a.size = 65536) (hN : N ≤ 100) (hg : g ≠ 0) (h : Clean g a) :
    Le g (one r N c m g a ha).2.a := (hunt_spec hg _ _ _).1 (start_le ha hN h)

theorem one_sound {r N c m g a e} (ha : a.size = 65536) (hN : N ≤ 100) (hg : g ≠ 0)
    (h : Clean g a) (h1 : (one r N c m g a ha).1 = true) (he : Coded N c m e) :
    HighwayBy (104 * r) e :=
  (hunt_sound hg h1 (start_sim ha hN h he)).of_shift

theorem loop_sound {r N c x : Nat} (hN : N ≤ 100) (n m : Nat) (g : UInt8) (a : ByteArray)
    (ha : a.size = 65536) (hg : g ≠ 0) (hclean : Clean g a) (h : loop r N c x n m g a ha = true) :
    ∀ k, m ≤ k → k < m + n → k ≠ x → ∀ e, Coded N c k e → HighwayBy (104 * r) e := by
  induction n generalizing m g a with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    have hle := one_le (r := r) (N := N) (c := c) (m := m) ha hN hg hclean
    have hsound := fun h e (he : Coded N c m e) => one_sound (r := r) ha hN hg hclean h he
    simp only [loop] at h
    generalize one r N c m g a ha = res at h hle hsound
    obtain ⟨ok, s⟩ := res
    simp only at h
    split at h
    · rename_i hok
      have hthis : m ≠ x → ∀ e, Coded N c m e → HighwayBy (104 * r) e := by
        intro hx e he
        rcases Bool.or_eq_true_iff.mp hok with h1 | h1
        · rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
          · exact hsound h1 e he
          · exact absurd (beq_iff_eq.mp h1) hx
        · exact slowExit_sound h1 he
      intro k h1 h2
      by_cases hk : k = m
      · subst hk; exact hthis
      · split at h
        · exact ih (m + 1) 1 _ _ (by decide) fresh_clean h k (by omega) (by omega)
        · rename_i hg'
          have hc := hle.clean_succ hg'
          have hg1 : g + 1 ≠ 0 := by
            intro e
            have h3 := g.toNat_lt
            have h4 : (g + 1).toNat = 0 := by rw [e]; decide
            have h5 : g.toNat ≠ 255 := fun e => hg' (beq_iff_eq.mpr (UInt8.toNat_inj.mp e))
            rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 by decide] at h4
            omega
          exact ih (m + 1) (g + 1) _ _ hg1 hc h k (by omega) (by omega)
    · exact absurd h Bool.false_ne_true

theorem checkExitsBy_sound {r N c x m n : Nat} (hN : N ≤ 100)
    (h : checkExitsBy r N c x m n = true) :
    ∀ k, m ≤ k → k < m + n → k ≠ x → ∀ e, Coded N c k e → HighwayBy (104 * r) e :=
  loop_sound hN n m 1 _ _ (by decide) fresh_clean h

theorem exists_colouring (f : Nat → Bool) (n : Nat) :
    ∃ m, m < 2 ^ n ∧ ∀ i, i < n → m.testBit i = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨m, hm, h⟩ := ih
    cases hf : f n with
    | false =>
      refine ⟨m, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · subst e; rw [hf]; exact Nat.testBit_lt_two_pow hm
      · exact h i (by omega)
    | true =>
      refine ⟨2 ^ n + m, by rw [Nat.pow_succ]; omega, fun i hi => ?_⟩
      by_cases e : i = n
      · subst e; rw [hf, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hm]; rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega)]; exact h i (by omega)

/-- **The fast checker proves the exit states.** The colourings of each column may be split into
any ranges, and one colouring `x c` of each column may be left out. -/
theorem exits_of_checkExitsBy (r N : Nat) (hN : N ≤ 100) (x : Nat → Nat)
    (h : ∀ c, c < N → ∀ k, k < 2 ^ (N * N) →
      ∃ m n, m ≤ k ∧ k < m + n ∧ checkExitsBy r N c (x c) m n = true)
    (e : State) (he : ExitState N e) :
    HighwayBy (104 * r) e ∨ ∃ c, c < N ∧ x c < 2 ^ (N * N) ∧ Coded N c (x c) e := by
  obtain ⟨k, hk, hbits⟩ := exists_colouring (fun i => e.board (cellOf N i)) (N * N)
  have hc := he.column
  have hcoded : Coded N e.pos.1.toNat k e := ⟨he, by omega, fun i hi => (hbits i hi).symm⟩
  obtain ⟨m, n, h1, h2, h3⟩ := h e.pos.1.toNat (by omega) k hk
  by_cases hx : k = x e.pos.1.toNat
  · exact Or.inr ⟨_, by omega, hx ▸ hk, hx ▸ hcoded⟩
  · exact Or.inl (checkExitsBy_sound hN h3 k h1 h2 hx e hcoded)

/-- The same for the fixed `LIMIT` of the 5×5 proof. -/
theorem exits_of_checkExits (N : Nat) (hN : N ≤ 100) (x : Nat → Nat)
    (h : ∀ c, c < N → ∀ k, k < 2 ^ (N * N) →
      ∃ m n, m ≤ k ∧ k < m + n ∧ checkExits N c (x c) m n = true)
    (e : State) (he : ExitState N e) :
    HighwayBy LIMIT e ∨ ∃ c, c < N ∧ x c < 2 ^ (N * N) ∧ Coded N c (x c) e :=
  exits_of_checkExitsBy 3270 N hN x h e he

end Fast
end Ant
