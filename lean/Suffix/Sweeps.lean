import Suffix.Base

/-! Check the first three laps and finish the argument for every phase. -/
namespace Suffix
open Ant Corner SmallSeed SmallSeed.Buffer
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
attribute [local irreducible] seed lap

private theorem lap2 :
    backwards (entry Quarter.nw 2) (lap 2) start3 837 = some (start2,805) := by
  rw [lap,measured.1,measured.2.1,measured.2.2]
  decide +kernel

private theorem lap1 :
    backwards (entry Quarter.nw 1) (lap 1) start2 805 = some (start1,773) := by
  rw [lap,measured.1,measured.2.1,measured.2.2]
  decide +kernel

private theorem lap0 :
    backwards (entry Quarter.nw 0) (lap 0) start1 773 = some (referenceMask,741) := by
  rw [reconstructed]
  decide +kernel

private theorem back_lap {k m n u v : Nat}
    (start : Certified (clock (k+1)) m n)
    (ok : backwards (entry Quarter.nw k) (lap k) m n = some (u,v)) :
    Certified (clock k) u v ∧ ∀ j ≤ (lap k).length, Strong (clock k+j) := by
  rw [tick] at start
  exact backwards_sound (lap_trace k) start ok

theorem strong (t : Nat) : Strong t := by
  obtain ⟨k,j,rfl,hj⟩ := covers t
  by_cases h : 3 ≤ k
  · obtain ⟨Y,req,num⟩ := late_bound k j hj (at_least_four (k+1) (by omega))
    exact Strong.large req (by omega)
  have two := back_lap at_three lap2
  have one := back_lap two.1 lap1
  have zero := back_lap one.1 lap0
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact zero.2 j hj.le
  · exact one.2 j hj.le
  · exact two.2 j hj.le

#print axioms strong
end Suffix
