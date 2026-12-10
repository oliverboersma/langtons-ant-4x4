/-!
# Langton's ant: the model and the statements

This file is everything a reader has to trust about *what* is proved: the
rule, the infinite grid, and what "builds the standard highway" means.
It contains no proofs. Everything else in the project proves facts about these
definitions.

Conventions: `Point = ℤ × ℤ`, x grows to the east and y to the north. A board
is a function `Point → Bool` with `true` meaning black, so the grid is genuinely
infinite. On a white cell the ant turns right and on a black cell it turns
left. Then it flips the cell it stands on and moves one cell forward.
-/

namespace Ant

abbrev Point := Int × Int

def add (p q : Point) : Point := (p.1 + q.1, p.2 + q.2)
def sub (p q : Point) : Point := (p.1 - q.1, p.2 - q.2)

inductive Dir where
  | N | E | S | W
  deriving DecidableEq, Repr

def Dir.right : Dir → Dir
  | .N => .E | .E => .S | .S => .W | .W => .N

def Dir.left : Dir → Dir
  | .N => .W | .W => .S | .S => .E | .E => .N

def Dir.delta : Dir → Point
  | .N => (0, 1) | .E => (1, 0) | .S => (0, -1) | .W => (-1, 0)

structure State where
  board : Point → Bool
  pos : Point
  dir : Dir

/-- One move: white → turn right, black → turn left; flip the cell; step forward. -/
def step (s : State) : State :=
  let b := s.board s.pos
  let d := if b then s.dir.left else s.dir.right
  { board := fun q => if q = s.pos then !b else s.board q
    pos := add s.pos d.delta
    dir := d }

/-- The state after `n` moves. -/
def run (s : State) : Nat → State
  | 0 => s
  | n + 1 => step (run s n)

/-- The colour the ant reads at move `n + 1` (the cell it stands on after `n` moves). -/
def readColor (s : State) (n : Nat) : Bool :=
  (run s n).board (run s n).pos

/-- From time `T` on, the ant's position advances by `v` and its heading repeats
every `P` moves, forever. -/
def HighwayFrom (s : State) (T P : Nat) (v : Point) : Prop :=
  ∀ n, T ≤ n →
    (run s (n + P)).pos = add (run s n).pos v ∧ (run s (n + P)).dir = (run s n).dir

def Diagonal (v : Point) : Prop :=
  (v.1 = 2 ∨ v.1 = -2) ∧ (v.2 = 2 ∨ v.2 = -2)

/-- The colours read during one period of Langton's highway (L = black read,
R = white read), as produced by the ant on the blank grid. -/
def stdWord : List Bool :=
  ("LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRL" ++
   "RRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR").toList.map (· == 'L')

/-- The standard highway: period 104, and from time `T` on the ant reads exactly
the colours of `stdWord`, cyclically. -/
def StandardHighwayFrom (s : State) (T : Nat) (v : Point) : Prop :=
  HighwayFrom s T 104 v ∧ ∀ k, readColor s (T + k) = stdWord.getD (k % 104) false

/-- `q` lies in the 4×4 square with lower-left cell `(x0, y0)`. -/
def InSquare (x0 y0 : Int) (q : Point) : Prop :=
  x0 ≤ q.1 ∧ q.1 < x0 + 4 ∧ y0 ≤ q.2 ∧ q.2 < y0 + 4

end Ant
