import Corner.Finite

/-! Exact set equalities and cardinalities for the first two boards. -/
namespace Corner
open Ant Bits

/-- The enlarged copy is black after lap zero at every one of its sites. -/
theorem included (z : Cell) (h : f z ∈ S 0) : z ∈ S 1 := by
  rw [actual_color,first_colors.2]
  exact List.all_eq_true.mp copy_check z ((enlarged_spec z).mpr h)

/-- There are exactly 873 black cells at the next start. -/
theorem after_count : (S 1).card = 873 := by
  have eq : (sites afterMask).toFinset = S 1 := by
    apply Finset.ext
    intro z
    rw [List.mem_toFinset,sites_spec,actual_color,first_colors.2]
  rw [← eq,List.toFinset_card_of_nodup (sites_distinct afterMask)]
  exact difference_check.1

/-- The 100 diamonds in Figure 3 are the complete set difference. -/
theorem diamond_count : D.card = 100 := by
  have eq : extraList.toFinset = D := by
    apply Finset.ext
    intro z
    rw [List.mem_toFinset,extras_spec]
  rw [← eq,List.toFinset_card_of_nodup extras_unique]
  exact difference_check.2.1

/-- Some of the diamonds were already black at the outset. -/
theorem old_black : ∃ z, z ∈ D ∧ z ∈ S 0 := by
  obtain ⟨z,h,g⟩ := List.any_eq_true.mp difference_check.2.2
  refine ⟨z,?_,?_⟩
  · rw [← extras_spec]
    exact h
  · rwa [actual_color,first_colors.1]

private theorem complement (s b d : Finset Cell) (l : List Cell)
    (eq : ∀ z, z ∈ d ↔ z ∈ b ∧ f z ∉ s) (inc : ∀ z, f z ∈ s → z ∈ b)
    (spec : ∀ z, z ∈ l ↔ f z ∈ s)
    (h : b.card = 873) (g : d.card = 100) : l.toFinset.card = 773 := by
  have e : l.toFinset = b \ d := by
    ext z
    rw [List.mem_toFinset,spec,Finset.mem_sdiff,eq]
    exact ⟨fun m => ⟨inc z m,fun a => a.2 m⟩,
      fun m => Classical.byContradiction fun n => m.2 ⟨m.1,n⟩⟩
  have sub : d ⊆ b := fun z m => ((eq z).mp m).1
  rw [e,Finset.card_sdiff sub,h,g]

-- Keep the simplifier from expanding 2488 individual states here.
attribute [local irreducible] S D
/-- The part remaining after the 100 extras are removed is exactly
the enlargement on the full plane. Thus its cardinality is 773. -/
theorem copy_count : enlargedList.toFinset.card = 773 := by
  exact complement (S 0) (S 1) D enlargedList diamonds included enlarged_spec after_count diamond_count

/-- The four initial counts in Appendix B, with the enlarged set given
as a finite set whose membership agrees with the printed definition. -/
theorem B3 : (S 0).card = 741 ∧ (enlargedList.toFinset).card = 773 ∧
    (S 1).card = 873 ∧ D.card = 100 ∧ (∃ z, z ∈ D ∧ z ∈ S 0) :=
  ⟨(congrArg Finset.card observed_zero).trans cardinality.1,copy_count,after_count,
    diamond_count,old_black⟩

#print axioms included
#print axioms after_count
#print axioms diamond_count
#print axioms old_black
#print axioms copy_count
#print axioms B3
end Corner
