import RectXYOptimal.Base
import RectXYFamily

/-! Finite base-lap checks for every pair of axis expansions. -/
namespace RectXY.Optimal
open Ant Corner SmallSeed SmallSeed.Buffer Suffix
set_option Elab.async false
attribute [local irreducible] seed lap A B V grid referenceMask start1
set_option maxHeartbeats 500000000
set_option maxRecDepth 100000

private theorem at_end :
    (sites start1).length = 773 ∧
    (sites start1).all (fun z => bit referenceMask (f z)) = true := by decide +kernel

private theorem confirmed :
    checkAll [.ne,.se,.sw,.nw] start1 773 = true := by decide +kernel

theorem size1 : (cells start1).card = 773 := (count_cells _).trans at_end.1

theorem set1 : cells start1 = Family.marks 1 1 := by
  have incl : cells start1 ⊆ Family.marks 1 1 := by
    intro z hz
    have b := List.all_eq_true.mp at_end.2 z (List.mem_toFinset.mp hz)
    rw [← reference_color] at b
    have q : f z ∈ grid := (seed_iff _).mp (of_decide_eq_true b)
    rw [Family.marks_spec]
    exact q
  exact Finset.eq_of_subset_of_card_le incl (by rw [Family.marks_count,size1])

theorem base_chain : Chain [.ne,.se,.sw,.nw] (Family.marks 1 1) := by
  rw [← set1]
  exact all_sound size1 confirmed

#print axioms base_chain

end RectXY.Optimal
