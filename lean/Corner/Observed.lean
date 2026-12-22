import Corner.Timeline

/-! The observed black sets in paper coordinates and the finite sets in B.3. -/
namespace Corner
open Ant Bits

def S (k : Nat) : Finset Cell := (run seed (clock k)).black.image paper
def color (k : Nat) := colors (run seed (clock k))
def surplus (old now : Finset Cell) := now.filter (fun z => f z ∉ old)
def D := surplus (S 0) (S 1)

private theorem mem_surplus (old now : Finset Cell) (z : Cell) :
    z ∈ surplus old now ↔ z ∈ now ∧ f z ∉ old := Finset.mem_filter

/-- Membership in the observed board at time tₖ, at every point of ℤ². -/
theorem mem_S (k : Nat) (z : Cell) :
    z ∈ S k ↔ physical z ∈ (run seed (clock k)).black := by
  rw [S,Finset.mem_image]
  constructor
  · rintro ⟨q,h,rfl⟩
    rwa [from_paper]
  · exact fun h => ⟨physical z,h,to_paper z⟩

/-- Each observed Boolean color tells exactly whether z belongs to Sₖ. -/
theorem actual_color (k : Nat) (z : Cell) : z ∈ S k ↔ color k z = true := by
  rw [mem_S,color,colors,decide_eq_true_eq]

/-- S at time zero is the grid of Appendix A. -/
theorem observed_zero : S 0 = S₀ := by
  ext z
  rw [mem_S,show clock 0 = 0 from rfl,run,seed_iff,S₀,List.mem_toFinset]

/-- The first two observed boards are exactly the two numerical masks. -/
theorem first_colors : color 0 = bit initialMask ∧ color 1 = bit afterMask :=
  ⟨input_color,after_first.2⟩

/-- D is defined by the two observed boards on the whole lattice. -/
theorem diamonds (z : Cell) : z ∈ D ↔ z ∈ S 1 ∧ f z ∉ S 0 :=
  mem_surplus (S 0) (S 1) z

private theorem difference_aux (old now : Finset Cell) :
    (surplus old now : Set Cell) = (now : Set Cell) \ E old := by
  ext z
  exact mem_surplus old now z

/-- In the notation of page 5, D = S₁ minus E(S₀). -/
theorem difference : (D : Set Cell) = (S 1 : Set Cell) \ E (S 0) :=
  difference_aux (S 0) (S 1)

namespace Bits

def decodeIndex (i : Nat) : Cell := ((i%101 : Nat) - (50 : Int), (i/101 : Nat) - (50 : Int))
def sites (n : Nat) : List Cell := ((List.range 10201).filter n.testBit).map decodeIndex

private theorem back {i : Nat} (hi : i < 10201) :
    inside (decodeIndex i) = true ∧ idx (decodeIndex i) = i := by
  simp only [inside,decodeIndex,idx,decide_eq_true_eq]
  omega

private theorem forth {z : Cell} (hz : inside z = true) :
    idx z < 10201 ∧ decodeIndex (idx z) = z := by
  simp only [inside,decodeIndex,idx,decide_eq_true_eq,Prod.ext_iff] at *
  omega

/-- Enumerating the set bits recovers exactly the represented black squares. -/
theorem sites_spec (m : Nat) (z : Cell) : z ∈ sites m ↔ bit m z = true := by
  simp only [sites,List.mem_map,List.mem_filter,List.mem_range,bit,Bool.and_eq_true]
  constructor
  · rintro ⟨i,⟨hi,h⟩,rfl⟩
    exact ⟨(back hi).1, by rwa [(back hi).2]⟩
  · rintro ⟨hz,h⟩
    exact ⟨idx z,⟨(forth hz).1,h⟩,(forth hz).2⟩

/-- Different bits in this range represent different sites. -/
theorem sites_distinct (m : Nat) : (sites m).Nodup := by
  unfold sites
  apply List.Nodup.map_on _ (List.nodup_range.filter _)
  intro i hi j hj e
  have a := (back (List.mem_range.mp (List.mem_filter.mp hi).1)).2
  have b := (back (List.mem_range.mp (List.mem_filter.mp hj).1)).2
  exact a.symm.trans ((congrArg idx e).trans b)

end Bits

/-- The four candidates tested for each old square in Appendix B.3. -/
def children (q : Cell) : List Cell :=
  [(q.1-2,q.2-2),(q.1-2,q.2+2),(q.1+2,q.2-2),(q.1+2,q.2+2)].filter
    (fun z => decide (f z = q))

/-- Testing all four candidates finds exactly the full preimage of one site. -/
theorem children_spec (z q : Cell) : z ∈ children q ↔ f z = q := by
  rw [children,List.mem_filter,decide_eq_true_eq]
  apply and_iff_right_of_imp
  intro h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff,f,preimages] at *
  omega

def enlargedList := (sites initialMask).flatMap children
def extraList := (sites afterMask).filter (fun z => !(bit initialMask (f z)))

/-- The computed enlargement is the entire preimage, with no clipping
at the edge of the displayed board or the mask. -/
theorem enlarged_spec (z : Cell) : z ∈ enlargedList ↔ f z ∈ S 0 := by
  simp only [enlargedList,List.mem_flatMap,children_spec,sites_spec,actual_color,
    first_colors.1,exists_eq_right']

/-- The extra list is exactly D as defined from the actual boards. -/
theorem extras_spec (z : Cell) : z ∈ extraList ↔ z ∈ D := by
  simp only [extraList,List.mem_filter,sites_spec,diamonds,actual_color,first_colors.1,
    first_colors.2,Bool.not_eq_true]
  cases bit initialMask (f z) <;> simp

/-- Filtering the observed list never counts a square twice. -/
theorem extras_unique : extraList.Nodup := (sites_distinct afterMask).filter _

#print axioms mem_S
#print axioms actual_color
#print axioms observed_zero
#print axioms first_colors
#print axioms diamonds
#print axioms difference
#print axioms Bits.sites_spec
#print axioms Bits.sites_distinct
#print axioms children_spec
#print axioms enlarged_spec
#print axioms extras_spec
#print axioms extras_unique
end Corner
