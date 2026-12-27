import Ant.Escape

/-!
# A fast checker for first exits: the program

`checkExits N c x m n` simulates the exit states of an N×N square (`ExitState`) with the ant above
column `c` and colourings `m, …, m + n - 1`, and returns `true` if each one except colouring `x`
builds the standard highway within `LIMIT` moves. `Ant/Fast.lean` proves that. This file is only the program.

* **Board.** A `ByteArray` of 256×256 cells. Cell `(x, y)` is byte `256 * y + x`. A cell is black
  if its byte equals the current stamp `g`, and white otherwise. Each start gets a new stamp, so
  the board has to be cleared only once in 255 starts.
* **Direction.** A `UInt64` with the four index steps "forward, right, back, left", 16 bits each.
  A turn is a rotation by 16 or 48 bits, and the ant moves by adding the lowest 16 bits.
* **Box.** Every 8 moves the ant's cell is added to a bounding box.
* **Certificate.** When the ant has moved by (±2, ±2) in 104 moves, the program runs on to one fixed
  phase of the highway, `refCells`. There the ant will only ever read 22 "lanes": cells
  `r, r + v, r + 2v, …`, where `v` is the drift. If the colours on the lanes agree with the
  reference, the ant's future is the highway. Outside the box everything is white, so only the
  part of the lanes near the box has to be looked up.
* **Rare long trips.** If the ant nears the edge of the board, or the rounds run out, the slower
  checker of `Ant/Checker.lean` decides (`slowExit`).
-/

open Std

namespace Ant
namespace Fast

/-- The steps "forward, right, back, left" as index differences mod 2^16, 16 bits each. -/
def turns : Dir → UInt64
  | .N => 0xFFFFFF0000010100
  | .E => 0x0100FFFFFF000001
  | .S => 0x00010100FFFFFF00
  | .W => 0xFF0000010100FFFF

/-- Program state: board, ant's cell, direction, bounding box. -/
structure R where
  a : ByteArray
  ha : a.size = 65536
  p : UInt64
  hp : p.toNat < 65536
  t : UInt64
  x0 : UInt64
  x1 : UInt64
  y0 : UInt64
  y1 : UInt64

theorem mask_lt (p : UInt64) : (p &&& 0xFFFF).toNat < 65536 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem idx_lt {a : ByteArray} (ha : a.size = 65536) {p : UInt64} (hp : p.toNat < 65536) :
    p.toUSize.toNat < a.size := by
  rw [ha, UInt64.toNat_toUSize]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hp

theorem uset_size {a : ByteArray} (i : USize) (v : UInt8) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; simp [ByteArray.uset, ByteArray.size]

/-- Is the ant's cell black? -/
@[inline] def R.read (g : UInt8) (r : R) : Bool :=
  r.a.uget r.p.toUSize (idx_lt r.ha r.hp) == g

/-- One move. `c` is the colour of the ant's cell. -/
@[inline] def R.move (g : UInt8) (r : R) (c : Bool) : R :=
  let s := 16 + 32 * c.toUInt64
  let t := (r.t >>> s) ||| (r.t <<< (64 - s))
  { r with
    a := r.a.uset r.p.toUSize ((c.toUInt8 - 1) &&& g) (idx_lt r.ha r.hp)
    ha := (uset_size _ _ _).trans r.ha
    p := (r.p + t) &&& 0xFFFF
    hp := mask_lt _
    t := t }

@[inline] def R.step (g : UInt8) (r : R) : R := r.move g (r.read g)

@[inline] def umin (a b : UInt64) : UInt64 := if a ≤ b then a else b
@[inline] def umax (a b : UInt64) : UInt64 := if a ≤ b then b else a

/-- Add the ant's cell to the box. -/
@[inline] def R.grow (r : R) : R :=
  { r with
    x0 := umin r.x0 (r.p &&& 0xFF)
    x1 := umax r.x1 (r.p &&& 0xFF)
    y0 := umin r.y0 (r.p >>> 8)
    y1 := umax r.y1 (r.p >>> 8) }

@[inline] def R.step8 (g : UInt8) (r : R) : R :=
  ((((((((r.step g).step g).step g).step g).step g).step g).step g).step g).grow

/-- `8 * n` moves. The fields are separate arguments so that they stay in registers. -/
def go (g : UInt8) : Nat → (a : ByteArray) → a.size = 65536 → (p : UInt64) → p.toNat < 65536 →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → R
  | 0, a, ha, p, hp, t, x0, x1, y0, y1 => ⟨a, ha, p, hp, t, x0, x1, y0, y1⟩
  | n + 1, a, ha, p, hp, t, x0, x1, y0, y1 =>
    let r := R.step8 g ⟨a, ha, p, hp, t, x0, x1, y0, y1⟩
    go g n r.a r.ha r.p r.hp r.t r.x0 r.x1 r.y0 r.y1

/-- The last 16 colours read before the reference phase. -/
def marker : UInt64 := 0x342F

/-- Move on, at most `n` moves, until the last 16 colours read are `marker`. -/
def align (g : UInt8) : Nat → UInt64 → R → R
  | 0, _, r => r
  | n + 1, w, r =>
    let c := r.read g
    let r := (r.move g c).grow
    let w := ((w <<< 1) ||| c.toUInt64) &&& 0xFFFF
    if w == marker then r else align g n w r

/-- Has the box stayed away from the edge of the board? -/
@[inline] def R.inside (r : R) : Bool :=
  16 ≤ r.x0 && r.x1 ≤ 239 && 16 ≤ r.y0 && r.y1 ≤ 239

/-- A lane: its first cell, `right` and `ahead` of the ant, and whether its first and second
cells are black in the reference. All later cells are white. -/
structure Lane where
  right : Int
  ahead : Int
  /-- the first cell's index difference is `r * right step + f * forward step` -/
  r : UInt64
  f : UInt64
  b0 : Bool
  b1 : Bool

def lane (right ahead : Int) (b0 b1 : Bool) : Lane :=
  ⟨right, ahead, (right % 65536).toNat.toUInt64, (ahead % 65536).toNat.toUInt64, b0, b1⟩

def lanes : List Lane :=
  [lane (-3) (-1) true false, lane (-3) 0 true true, lane (-2) (-2) true false,
   lane (-2) (-1) false true, lane (-2) 0 true false, lane (-2) 1 true false,
   lane (-2) 2 true false, lane (-2) 3 true false, lane (-2) 4 false false,
   lane (-1) (-2) true false, lane (-1) (-1) false false, lane (-1) 0 false false,
   lane (-1) 3 false false, lane (-1) 4 false false, lane (-1) 5 false false,
   lane 0 (-1) false false, lane 1 (-1) false false, lane 2 (-1) true false,
   lane 2 0 false false, lane 3 (-1) false false, lane 3 0 false false, lane 4 0 false false]

@[inline] def black (g : UInt8) (a : ByteArray) (ha : a.size = 65536) (q : UInt64) : Bool :=
  a.uget (q &&& 0xFFFF).toUSize (idx_lt ha (mask_lt q)) == g

/-- The cells `q, q + v, …`, `n` in all, are white. -/
def allWhite (g : UInt8) (a : ByteArray) (ha : a.size = 65536) (v : UInt64) : Nat → UInt64 → Bool
  | 0, _ => true
  | n + 1, q => if black g a ha q then false else allWhite g a ha v n (q + v)

def lanesOk (g : UInt8) (a : ByteArray) (ha : a.size = 65536) (p t v : UInt64) (n : Nat) :
    List Lane → Bool
  | [] => true
  | l :: ls =>
    let q := p + l.r * (t >>> 16) + l.f * t
    if black g a ha q == l.b0 && black g a ha (q + v) == l.b1 && allWhite g a ha v n (q + v + v)
    then lanesOk g a ha p t v n ls else false

/-- How far the box reaches ahead of the ant, in the direction of the drift. -/
@[inline] def R.reach (r : R) : UInt64 :=
  let x := r.p &&& 0xFF
  let y := r.p >>> 8
  let dx := if r.t == turns .N || r.t == turns .E then r.x1 - x else x - r.x0
  let dy := if r.t == turns .N || r.t == turns .W then r.y1 - y else y - r.y0
  umin dx dy

def R.certified (g : UInt8) (r : R) : Bool :=
  r.inside && lanesOk g r.a r.ha r.p r.t (r.t + r.t + (r.t >>> 16) + (r.t >>> 16)) (r.reach.toNat / 2 + 7) lanes

/-- `p` to `q` is a move by (±2, ±2). -/
@[inline] def drifted (p q : UInt64) : Bool :=
  let d := (q - p) &&& 0xFFFF
  d == 514 || d == 510 || d == 65026 || d == 65022

/-- Look for the highway, for at most `104 * n` moves. `al` says that the last round should have
ended in the reference phase; after a failed check with `al`, align again. A round is 104 moves, and
aligning takes at most 130 more, which count as two rounds. Also returns the board, for reuse. -/
def hunt (g : UInt8) : Nat → Bool → R → Bool × R
  | n + 3, al, r =>
    let p := r.p
    let t := r.t
    let r := go g 13 r.a r.ha r.p r.hp r.t r.x0 r.x1 r.y0 r.y1
    if r.t == t && drifted p r.p then
      let r := if al then r else align g 130 0 r
      if r.certified g then (true, r) else hunt g n (!al) r
    else if r.inside then hunt g (n + 2) false r else (false, r)
  | _, _, r => (false, r)

/-- Blacken cell `(126 + i % N, 126 + i / N)` for every bit `i < k` of `m`. -/
def fill (g : UInt8) (N m : Nat) : Nat → (a : ByteArray) → a.size = 65536 →
    { a : ByteArray // a.size = 65536 }
  | 0, a, ha => ⟨a, ha⟩
  | i + 1, a, ha =>
    if m.testBit i then
      let q := (256 * (126 + i / N) + (126 + i % N)).toUInt64
      fill g N m i (a.uset (q &&& 0xFFFF).toUSize g (idx_lt ha (mask_lt q)))
        ((uset_size _ _ _).trans ha)
    else fill g N m i a ha

/-- The exit state with the ant above column `c` and the colouring `m`. -/
def start (g : UInt8) (N c m : Nat) (a : ByteArray) (ha : a.size = 65536) : R :=
  let b := fill g N m (N * N) a ha
  let p := (256 * (126 + N) + (126 + c)).toUInt64
  { a := b.1, ha := b.2, p := p &&& 0xFFFF, hp := mask_lt p, t := turns .N
    x0 := 126, x1 := (126 + N).toUInt64, y0 := 126, y1 := (126 + N).toUInt64 }

/-! ## The slower checker, for the few starts that need more room -/

def cellOf (N k : Nat) : Point := (((k % N : Nat) : Int), ((k / N : Nat) : Int))

def slowFill (N m : Nat) : Nat → HashSet Point → HashSet Point
  | 0, s => s
  | i + 1, s => slowFill N m i (if m.testBit i then s.insert (cellOf N i) else s)

def slowState (N c m : Nat) : IState := ⟨slowFill N m (N * N) ∅, ((c : Int), (N : Int)), .N⟩

/-- On the highway after `B` moves? -/
def slowExitWith (fuel B N c m : Nat) : Bool :=
  match searchT fuel 0 (slowState N c m) with
  | some T => decide (T ≤ B)
  | none => false

/-- On the highway after `104 * r` moves? -/
def slowExit (r : Nat) : (N c m : Nat) → Bool := slowExitWith (r + 130) (104 * r)

/-! ## All colourings in a range -/

/-- An all-white board. -/
def fresh : { a : ByteArray // a.size = 65536 } :=
  ⟨⟨Array.replicate 65536 0⟩, Array.size_replicate⟩

/-- One start. Also returns the board, for reuse. -/
def one (r N c m : Nat) (g : UInt8) (a : ByteArray) (ha : a.size = 65536) : Bool × R :=
  hunt g r false (start g N c m a ha)

/-- Colourings `m, …, m + n - 1` except `x`, given a board on which every byte is less than `g`. -/
def loop (r N c x : Nat) : (n m : Nat) → (g : UInt8) → (a : ByteArray) → a.size = 65536 → Bool
  | 0, _, _, _, _ => true
  | n + 1, m, g, a, ha =>
    match one r N c m g a ha with
    | (ok, s) =>
      if ok || m == x || slowExit r N c m then
        if g == 255 then loop r N c x n (m + 1) 1 fresh.1 fresh.2
        else loop r N c x n (m + 1) (g + 1) s.a s.ha
      else false

/-- Is each of these starts on the highway after `104 * r` moves? -/
def checkExitsBy (r N c x m n : Nat) : Bool := loop r N c x n m 1 fresh.1 fresh.2

/-- Every start that `checkExits` accepts is on the highway after this many moves. -/
def LIMIT : Nat := 340080

def checkExits (N c x m n : Nat) : Bool := checkExitsBy 3270 N c x m n

end Fast
end Ant
