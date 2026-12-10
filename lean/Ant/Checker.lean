import Std
import Ant.Certificate

/-!
# An executable checker, proved sound

`search` simulates the ant with a hash set of black cells. Every 104 moves it
tries the certificate of `Ant.Certificate`. `search_sound` shows that when
`search` returns `true`, the ant (as defined in `Ant.Spec`) builds the standard
highway. The computation is then left to `native_decide`; only the computation
is trusted, not the checker's logic.
-/

open Std

namespace Ant

/-! ## Implementation state -/

structure IState where
  black : HashSet Point
  pos : Point
  dir : Dir

def IState.toState (c : IState) : State :=
  { board := fun q => c.black.contains q, pos := c.pos, dir := c.dir }

def istep (c : IState) : IState :=
  let b := c.black.contains c.pos
  let d := if b then c.dir.left else c.dir.right
  { black := if b then c.black.erase c.pos else c.black.insert c.pos
    pos := add c.pos d.delta
    dir := d }

theorem istep_toState (c : IState) : (istep c).toState = step c.toState := by
  apply State.ext'
  · funext q
    simp only [IState.toState, istep, step]
    cases hb : c.black.contains c.pos
    · simp only [Bool.false_eq_true, ↓reduceIte, HashSet.contains_insert]
      by_cases hq : q = c.pos
      · subst hq; simp [hb]
      · simp [hq, Ne.symm hq]
    · simp only [↓reduceIte, HashSet.contains_erase]
      by_cases hq : q = c.pos
      · subst hq; simp
      · simp [hq, Ne.symm hq]
  · rfl
  · rfl

/-- `n` moves, tail-recursive so the hash set is updated in place. -/
def irun : Nat → IState → IState
  | 0, c => c
  | n + 1, c => irun n (istep c)

theorem irun_toState (n : Nat) (c : IState) : (irun n c).toState = run c.toState n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [irun, ih, istep_toState, run_succ']

/-- Positions and colours read during the next `n` moves. -/
def trace : Nat → IState → List (Point × Bool)
  | 0, _ => []
  | n + 1, c => (c.pos, c.black.contains c.pos) :: trace n (istep c)

theorem trace_getElem? (n : Nat) (c : IState) (i : Nat) (hi : i < n) :
    (trace n c)[i]? = some ((run c.toState i).pos, readColor c.toState i) := by
  induction n generalizing c i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [trace, List.getElem?_cons_succ]
      rw [ih (istep c) i (by omega), istep_toState, run_succ', readColor, readColor, run_succ']

/-! ## The certificate check -/

def fval (v p : Point) : Int := p.1 * v.1 + p.2 * v.2

def diagB (v : Point) : Bool := (v.1 == 2 || v.1 == -2) && (v.2 == 2 || v.2 == -2)

def matchesStd (r : List Bool) (sh : Nat) : Bool :=
  (List.range 104).all fun k => r.getD k false == stdWord.getD ((k + sh) % 104) false

/-- Check the certificate for the period from `c` to `c'`, with `tr` the trace of that period. -/
def certAt (c c' : IState) (tr : List (Point × Bool)) : Bool :=
  let v := sub c'.pos c.pos
  let L := tr.foldl (fun m x => min m (fval v x.1)) (fval v c.pos)
  diagB v && c'.dir == c.dir &&
  tr.all (fun x => decide (L ≤ fval v x.1)) &&
  c'.black.toList.all (fun q => !decide (L ≤ fval v (sub q v)) || c.black.contains (sub q v)) &&
  c.black.toList.all (fun p => !decide (L ≤ fval v p) || c'.black.contains (add p v)) &&
  (List.range 104).any (matchesStd (tr.map Prod.snd))

theorem diagonal_of_diagB {v : Point} (h : diagB v = true) : Diagonal v := by
  simp only [diagB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h

theorem fval_add_diag {v : Point} (hv : Diagonal v) (p : Point) :
    fval v (add p v) = fval v p + 8 := by
  obtain ⟨h1, h2⟩ := hv
  simp only [fval, add]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> omega

theorem certAt_sound (c : IState) (h : certAt c (irun 104 c) (trace 104 c) = true) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom c.toState T v := by
  -- Treat the simulated period as opaque data from here on.
  have hirun := irun_toState 104 c
  have htr := trace_getElem? 104 c
  generalize irun 104 c = c' at h hirun
  generalize trace 104 c = tr at h htr
  simp only [certAt, matchesStd, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hdiag, hdir⟩, hvis⟩, hafter⟩, hbefore⟩, ⟨sh, hsh, hmatch⟩⟩ := h
  have hv := diagonal_of_diagB hdiag
  generalize hvdef : sub c'.pos c.pos = v at hv hvis hafter hbefore
  generalize List.foldl _ _ tr = L at hvis hafter hbefore
  have cert : Certificate c.toState 104 v (fun p => L ≤ fval v p) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; show L ≤ fval v (add p v); rw [fval_add_diag hv]; exact Int.le_trans hp (by omega)
    · intro i hi
      exact hvis _ (List.mem_of_getElem? (htr i hi))
    · rw [← hirun, ← hvdef]; exact (add_sub_self _ _).symm
    · rw [← hirun]; exact hdir
    · intro q hq
      rw [← hirun]
      show c'.black.contains q = c.black.contains (sub q v)
      cases hc : c'.black.contains q
      · cases hc' : c.black.contains (sub q v)
        · rfl
        · have hmem : sub q v ∈ c.black.toList := by
            rw [HashSet.mem_toList, HashSet.mem_iff_contains]; exact hc'
          rcases hbefore _ hmem with h1 | h1
          · exact absurd hq h1
          · rw [add_sub_cancel'] at h1; rw [h1] at hc; exact hc.symm
      · have hmem : q ∈ c'.black.toList := by
          rw [HashSet.mem_toList, HashSet.mem_iff_contains]; exact hc
        rcases hafter _ hmem with h1 | h1
        · exact absurd hq h1
        · exact h1.symm
  obtain ⟨hw, hper⟩ := cert.highway (by decide)
  -- the colours read in the certified period
  have hread : ∀ i, i < 104 → readColor c.toState i = (tr.map Prod.snd).getD i false := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr i hi]
    rfl
  refine ⟨(104 - sh) % 104, v, hv, hw.mono (Nat.zero_le _), fun k => ?_⟩
  have hsh' := List.mem_range.mp hsh
  have hlt := Nat.mod_lt ((104 - sh) % 104 + k) (by decide : 0 < 104)
  rw [readColor_mod' hper, hread _ hlt, hmatch _ (List.mem_range.mpr hlt)]
  congr 1
  omega

/-! ## Search -/

/-- Try the certificate every 104 moves, for at most `fuel` periods. -/
def search : Nat → IState → Bool
  | 0, _ => false
  | fuel + 1, c =>
    let c' := irun 104 c
    if diagB (sub c'.pos c.pos) && c'.dir == c.dir then
      if certAt c c' (trace 104 c) then true else search fuel c'
    else search fuel c'

theorem search_sound (fuel : Nat) (c : IState) (h : search fuel c = true) :
    ∃ T v, Diagonal v ∧ StandardHighwayFrom c.toState T v := by
  induction fuel generalizing c with
  | zero => simp [search] at h
  | succ fuel ih =>
    have next : search fuel (irun 104 c) = true →
        ∃ T v, Diagonal v ∧ StandardHighwayFrom c.toState T v := by
      intro hs
      obtain ⟨T, v, hv, hst⟩ := ih _ hs
      rw [irun_toState] at hst
      exact ⟨104 + T, v, hv, hst.of_run⟩
    simp only [search] at h
    split at h
    · split at h
      · rename_i hcert; exact certAt_sound c hcert
      · exact next h
    · exact next h

/-! ## Enumerating the 4×4 square -/

/-- Cell `k` (`k < 16`) of the square, relative to the ant, when the ant sits on cell `a`. -/
def boxCell (a k : Nat) : Point :=
  (((k % 4 : Nat) : Int) - ((a % 4 : Nat) : Int), ((k / 4 : Nat) : Int) - ((a / 4 : Nat) : Int))

def blackOf (a : Nat) : Nat → List Bool → HashSet Point → HashSet Point
  | _, [], s => s
  | k, b :: bs, s => blackOf a (k + 1) bs (if b then s.insert (boxCell a k) else s)

theorem blackOf_contains (a : Nat) (bs : List Bool) :
    ∀ (k : Nat) (s : HashSet Point) (q : Point),
      (blackOf a k bs s).contains q = true ↔
        s.contains q = true ∨ ∃ i, ∃ h : i < bs.length, bs[i] = true ∧ boxCell a (k + i) = q := by
  induction bs with
  | nil => intro k s q; simp [blackOf]
  | cons b bs ih =>
    intro k s q
    simp only [blackOf, ih]
    constructor
    · rintro (h | ⟨i, hi, hb, hc⟩)
      · cases b
        · exact Or.inl (by simpa using h)
        · simp only [↓reduceIte, HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with h | h
          · exact Or.inr ⟨0, by simp, rfl, by simpa using h⟩
          · exact Or.inl h
      · exact Or.inr ⟨i + 1, by simpa using hi, by simpa using hb, by rw [← hc]; congr 1; omega⟩
    · rintro (h | ⟨i, hi, hb, hc⟩)
      · left; cases b <;> simp [h, HashSet.contains_insert]
      · cases i with
        | zero =>
          left
          simp only [List.getElem_cons_zero] at hb
          subst hb
          simp [HashSet.contains_insert, ← hc]
        | succ i =>
          right
          exact ⟨i, by simpa using hi, by simpa using hb, by rw [← hc]; congr 1; omega⟩

def initI (a : Nat) (bs : List Bool) : IState :=
  { black := blackOf a 0 bs ∅, pos := (0, 0), dir := .N }

/-- `allLists n p`: `p` holds on every Boolean list of length `n`. -/
def allLists : Nat → (List Bool → Bool) → Bool
  | 0, p => p []
  | n + 1, p => allLists n (fun l => p (false :: l)) && allLists n (fun l => p (true :: l))

theorem allLists_sound (n : Nat) (p : List Bool → Bool) (h : allLists n p = true) :
    ∀ l : List Bool, l.length = n → p l = true := by
  induction n generalizing p with
  | zero => intro l hl; rw [List.length_eq_zero_iff.mp hl]; exact h
  | succ n ih =>
    simp only [allLists, Bool.and_eq_true] at h
    intro l hl
    match l, hl with
    | false :: l, hl => exact ih _ h.1 l (by simpa using hl)
    | true :: l, hl => exact ih _ h.2 l (by simpa using hl)

/-- 2000 periods = 208,000 moves; the longest case needs 152,984. -/
def FUEL : Nat := 2000

/-- Every colouring of the 4×4 square, with the ant on cell `a` facing north. -/
def checkAnt (a : Nat) : Bool := allLists 16 fun bs => search FUEL (initI a bs)

end Ant
