import Suffix.Masks
import Suffix.Weight

/-!
Concrete lap-start witnesses. The first lap footprint meets a forward
partner iterate of every reference black cell. Pulling this fact outwards
gives 837 required cells at lap 3 and at least 869 at all later laps.
-/
namespace Suffix
open Ant Corner SmallSeed SmallSeed.Buffer
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
attribute [local irreducible] seed lap

private theorem base_check :
    footprint origin firstData = reads0 ∧
    (sites referenceMask).all (touched reads0) = true := by decide +kernel

private theorem project3 :
    (sites start3).all (fun z => bit referenceMask (rewind 3 z)) = true ∧
    (sites start3).length = 837 := by decide +kernel

private theorem project4 :
    (sites start4).all (fun z => bit referenceMask (rewind 4 z)) = true ∧
    (sites start4).length = 869 := by decide +kernel

private theorem first_live (z : Cell) (h : bit referenceMask z = true) :
    Live 0 z := base_live base_check.1 base_check.2 h

theorem at_three : Certified (clock 3) start3 837 :=
  ⟨required_of_live (mask_live first_live project3.1),
   (count_cells _).trans project3.2⟩

theorem at_least_four (m : Nat) (hm : 4 ≤ m) :
    ∃ X : Finset Cell, Required (clock m) X ∧ 869 ≤ X.card :=
  persist (k:=4) ⟨cells start4,mask_live first_live project4.1,
    by rw [count_cells,project4.2]⟩ m hm

end Suffix
