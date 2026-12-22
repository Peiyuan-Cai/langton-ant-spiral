import Corner.Counts

/-! The two cases of the disjoint union on page 9, including every
square outside the portion of the board that was read. -/
namespace Corner
open Ant

/-- Pointwise assertion of (4). Disjointness requires that the
source of every extra square be white at the earlier time. -/
structure CopyRule (d : Finset Cell) (old now : Board) : Prop where
  copy : ∀ z, z ∉ d → now z = old (f z)
  extras : ∀ z, z ∈ d → now z = true ∧ old (f z) = false

def UnionLaw (s b d : Finset Cell) : Prop :=
  (b : Set Cell) = E s ∪ (d : Set Cell) ∧ Disjoint (E s) (d : Set Cell)

def BoardRule (k : Nat) := CopyRule D (color k) (color (k+1))
def Identity (k : Nat) := UnionLaw (S k) (S (k+1)) D

/-- For arbitrary observed boards the pointwise cases are equivalent
to a disjoint equality of subsets of the entire lattice. -/
theorem disjoint_iff (s b d : Finset Cell) (u v : Board)
    (old : ∀ z, z ∈ s ↔ u z = true) (now : ∀ z, z ∈ b ↔ v z = true) :
    UnionLaw s b d ↔ CopyRule d u v := by
  unfold UnionLaw
  constructor
  · intro h
    have mem (z : Cell) : v z = true ↔ u (f z) = true ∨ z ∈ d := by
      have he := Set.ext_iff.mp h.1 z
      simpa only [Set.mem_union,E,Set.mem_setOf_eq,Finset.mem_coe,old,now] using he
    constructor
    · intro z g
      apply Bool.eq_iff_iff.mpr
      simpa only [g,or_false] using mem z
    · intro z g
      refine ⟨(mem z).mpr (Or.inr g),Bool.eq_false_iff.mpr ?_⟩
      intro a
      have sep := Set.disjoint_left.mp h.2
      exact sep (a:=z) ((old _).mpr a) g
  · intro h
    constructor
    · ext z
      simp only [Set.mem_union,E,Set.mem_setOf_eq,Finset.mem_coe,old,now]
      by_cases g : z ∈ d
      · simp only [g,(h.extras z g).1,or_true,eq_self_iff_true]
      · simp only [g,h.copy z g,or_false]
    · apply Set.disjoint_left.mpr
      intro z
      simp only [E,Set.mem_setOf_eq,Finset.mem_coe,old]
      intro a g
      rw [(h.extras z g).2] at a
      contradiction

/-- Inclusion of an enlarged copy and the observed difference give
a disjoint union without any further geometric premise. -/
theorem of_difference (s b d : Finset Cell)
    (diff : ∀ z, z ∈ d ↔ z ∈ b ∧ f z ∉ s) (inc : ∀ z, f z ∈ s → z ∈ b) :
    UnionLaw s b d := by
  constructor
  · ext z
    simp only [E,Set.mem_union,Set.mem_setOf_eq,Finset.mem_coe,diff]
    constructor
    · intro h
      by_cases g : f z ∈ s
      · exact Or.inl g
      · exact Or.inr ⟨h,g⟩
    · exact fun g => g.elim (inc z) And.left
  · apply Set.disjoint_left.mpr
    intro z h g
    exact ((diff z).mp g).2 h

attribute [local irreducible] S D color

/-- On every actual pair of boards this is precisely the printed rule. -/
theorem cases_iff (k : Nat) : Identity k ↔ BoardRule k :=
  disjoint_iff (S k) (S (k+1)) D (color k) (color (k+1))
    (actual_color k) (actual_color (k+1))

/-- Equation (2), with disjointness on every square. -/
theorem equation2 : Identity 0 :=
  of_difference (S 0) (S 1) D diamonds included

#print axioms disjoint_iff
#print axioms of_difference
#print axioms cases_iff
#print axioms equation2
end Corner
