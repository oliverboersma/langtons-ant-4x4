import Ant.Exact

namespace Ant

/-- The colouring left out in each column (`2 ^ 36` means none). -/
def leftOut6 (c : Nat) : Nat := if c = 2 then 48614093259 else 2 ^ 36

/-- Part `p` of 256 of the 6×6 exit states with the ant above column `c`: each of these 2^28
colourings, except the one left out, is on the highway 449,280 moves after the exit. -/
def Part6 (c p : Nat) : Prop :=
  Fast.checkExitsBy 4320 6 c (leftOut6 c) (p * 2 ^ 28) (2 ^ 28) = true

instance (c p : Nat) : Decidable (Part6 c p) := inferInstanceAs (Decidable (_ = true))

end Ant
