import Suffix.Sweeps
import Suffix.Upper

/-!
Sharp startup bounds for exact synchronization with the Gundersen spiral.
The only hypothesis on the two trajectories is equality of the infinite
turn sequences after independently chosen offsets. It does not impose
a pose, a lap boundary, an upper bound on either offset, or a common grid.
-/
namespace Suffix
open Ant Corner
attribute [local irreducible] seed

/-- Every synchronization state contains at least 731 black cells. -/
theorem at_join (X : Finset Cell) (T t : Nat)
    (same : ∀ j, turn (run X (T+j)) = turn (run seed (t+j))) :
    731 ≤ (run X T).black.card := by
  obtain ⟨Y,h,lo,_⟩ := strong t
  obtain ⟨s,ok⟩ := h.covered (A:=X) (u:=T) same
  exact lo.trans ok.card

/-- Initial black cells and time must jointly meet this bound.
Both (731,0) and (730,2) attain equality at reference offset 89. -/
theorem startup_bound (X : Finset Cell) (T t : Nat)
    (same : ∀ j, turn (run X (T+j)) = turn (run seed (t+j))) :
    1462 ≤ 2 * X.card + T := by
  obtain ⟨Y,h,_,bound⟩ := strong t
  obtain ⟨s,ok⟩ := h.covered (A:=X) (u:=T) same
  exact bound X T s ok

theorem immediate_lower_bound (X : Finset Cell) (t : Nat)
    (same : ∀ j, turn (run X j) = turn (run seed (t+j))) :
    731 ≤ X.card := by
  have h := at_join X 0 t (fun j => by rw [Nat.zero_add]; exact same j)
  exact h

theorem two_step_lower_bound (X : Finset Cell) (T t : Nat) (short : T ≤ 2)
    (same : ∀ j, turn (run X (T+j)) = turn (run seed (t+j))) :
    730 ≤ X.card := by
  have h := startup_bound X T t same
  omega

set_option maxHeartbeats 2000000 in
/-- On a white grid the first fourteen turns attain the growth bound. -/
theorem growth_sharp :
    (Growth.rights ∅ 0 14 : Int) - 3 * (Growth.lefts ∅ 0 14 : Int) = 6 := by
  decide +kernel

#check growth_sharp
#check immediate_lower_bound
#check immediate_upper_bound
#check two_step_lower_bound
#check two_step_upper_bound
#check Growth.turn_bound
#check Growth.black_growth
#check at_join
#check startup_bound
#print axioms at_join
#print axioms startup_bound

end Suffix
