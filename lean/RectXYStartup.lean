import RectXYStartup.Witness

/-!
Sharp startup costs for rectangular spirals with independent counts.

For agreement of infinite turn suffixes, both time offsets are arbitrary.
The boundary result synchronizes to the canonical start of the chosen lap.
In either case the matching ant starts from any finite set, normalized
at the origin facing north.
-/
namespace RectXY.Startup
open Ant Corner SmallSeed RectXY.Optimal
set_option Elab.async false
set_option maxHeartbeats 1000000
attribute [local irreducible] seed lap word A B V grid

/-- The least startup score and exact minimum count allowing at most
two turns before a join anywhere in the remaining trajectory. -/
theorem sharp (x y : Nat) :
    (∀ X T u, Same X T (Family.board x y) u → 1462+32*(x+y) ≤ 2*X.card + T) ∧
    (∀ X T u, T ≤ 2 → Same X T (Family.board x y) u → 730+16*(x+y) ≤ X.card) ∧
    (∃ W : Finset Cell, W.card = 730+16*(x+y) ∧ Same W 2 (Family.board x y) 89) := by
  have h := Family.joined x y
  refine ⟨fun _ _ _ => any_phase h (Nat.zero_le _),?_,two_rights h⟩
  intro X T u early same
  have lower := any_phase h (Nat.zero_le u) same
  omega

/-- At the exact lap entrance the least score is 19 higher.
One right turn attains the bound. -/
theorem boundary_sharp (x y : Nat) :
    (∀ X T, Same X T (Family.board x y) 0 → 1481+32*(x+y) ≤ 2*X.card + T) ∧
    (∀ X T, T ≤ 1 → Same X T (Family.board x y) 0 → 740+16*(x+y) ≤ X.card) ∧
    (∃ W : Finset Cell, W.card = 740+16*(x+y) ∧ Same W 1 (Family.board x y) 0) := by
  have h := Family.joined x y
  refine ⟨fun _ _ => boundary h 0,?_,one_right h⟩
  intro X T early same
  have lower : 1481+32*(x+y) ≤ 2*X.card + T := boundary h 0 same
  omega

#check at_phase
#check any_phase
#check boundary
#check sharp
#check boundary_sharp
#print axioms sharp
#print axioms boundary_sharp

end RectXY.Startup
