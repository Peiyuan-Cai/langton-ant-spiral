import Corner.DotTest

/-! Logical reading of the last two finite computations. -/
namespace Corner
open Ant Quarter Bits
attribute [local irreducible] D extraList dotList dots

/-- Membership in the computed set is exactly a positive mask lookup. -/
theorem dot_spec (z : Cell) : z ∈ dots ↔ dotted z = true := by
  rw [dots,List.mem_toFinset]
  exact ((pack_spec dotList dot_check.1).1 z).symm

/-- Appendix B.4 counts 1,012 distinct square coordinates. -/
theorem dot_count : dots.card = 1012 := by
  rw [dots]
  exact (pack_spec dotList dot_check.1).2.symm.trans dot_check.2.1

/-- Every diamond has its first partner in the set. -/
theorem begin_dots (z : Cell) (h : z ∈ D) : f z ∈ dots := by
  rw [dots,List.mem_toFinset,dotList,batch,List.mem_flatMap]
  refine ⟨z,?_,?_⟩
  · rwa [extras_spec]
  exact List.mem_cons_self

/-- Once dotted, a site has a dotted partner, including at every cycle. -/
theorem next_dot (z : Cell) (h : z ∈ dots) : f z ∈ dots := by
  rw [dots,List.mem_toFinset] at h
  rw [dot_spec]
  exact List.all_eq_true.mp dot_check.2.2 z h

/-- Gray and dotted sites in Figure 5 are disjoint. -/
theorem dots_missed_zero (z : Cell) (h : z ∈ dots) : T 0 z = [] := by
  rw [T,reconstructed,show entry nw 0 = origin from rfl]
  apply Classical.byContradiction
  intro ne
  have g := checked no_hit z ne
  rw [(dot_spec z).mp h] at g
  contradiction

#print axioms dot_spec
#print axioms dot_count
#print axioms begin_dots
#print axioms next_dot
#print axioms dots_missed_zero
end Corner
