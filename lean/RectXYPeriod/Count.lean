import RectXYPeriod.Reduce

/-!
The first difference of the size of a lifted set is its number of
marks in the four-row or four-column strip. The number in the strip
does not change, so the size is affine along either expansion axis.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 1500000

def strip (a : Axis) (z : Cell) := decide (-2 ≤ signed a z ∧ signed a z < 2)
def count (a : Axis) (X : Finset Cell) := (X.filter fun z => strip a z = true).card

def lo (a : Axis) (q : Cell) := plus (move a sw) q
def hi (a : Axis) (q : Cell) := plus (move a ne) q

theorem sign_lo (a : Axis) (q : Cell) : signed a (lo a q) = signed a q - 2 := by
  cases a <;> simp [lo,move,plus,signed] <;> omega

theorem sign_hi (a : Axis) (q : Cell) : signed a (hi a q) = signed a q + 2 := by
  cases a <;> simp [hi,move,plus,signed] <;> omega

theorem low_iff (a : Axis) (q : Cell) : fold a (lo a q) = q ↔ signed a q < 2 := by
  cases a <;> simp only [fold,sign_lo] <;> split <;>
    simp only [lo,move,plus,Prod.ext_iff] <;> omega

theorem high_iff (a : Axis) (q : Cell) : fold a (hi a q) = q ↔ -2 ≤ signed a q := by
  cases a <;> simp only [fold,sign_hi] <;> split <;>
    simp only [hi,move,plus,Prod.ext_iff] <;> omega

def children (a : Axis) (q : Cell) : List Cell :=
  if signed a q < -2 then [lo a q] else
  if signed a q < 2 then [lo a q,hi a q] else [hi a q]

theorem children_spec (a : Axis) (q z : Cell) :
    z ∈ children a q ↔ fold a z = q := by
  have lo_eq := low_iff a q
  have hi_eq := high_iff a q
  constructor
  · unfold children
    split_ifs
    · rw [List.mem_singleton]
      rintro rfl
      exact lo_eq.mpr (by omega)
    · rw [List.mem_cons,List.mem_singleton]
      rintro (rfl|rfl)
      · exact lo_eq.mpr (by omega)
      · exact hi_eq.mpr (by omega)
    · rw [List.mem_singleton]
      rintro rfl
      exact hi_eq.mpr (by omega)
  · intro eq
    rcases alternatives a q z eq with rfl|rfl
    · change fold a (lo a q) = q at eq
      have h := lo_eq.mp eq
      change lo a q ∈ _
      unfold children
      split_ifs <;> first | omega | simp
    · change fold a (hi a q) = q at eq
      have h := hi_eq.mp eq
      change hi a q ∈ _
      unfold children
      split_ifs <;> first | omega | simp

private theorem distinct (a : Axis) (q : Cell) : lo a q ≠ hi a q := by
  intro h
  have e := congrArg (signed a) h
  rw [sign_lo,sign_hi] at e
  omega

private theorem nodup (a : Axis) {L : List Cell} (h : L.Nodup) :
    (L.flatMap (children a)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro q _
    unfold children
    split_ifs <;> simp [distinct]
  · refine List.Pairwise.imp ?_ h
    intro p q ne
    apply List.disjoint_left.mpr
    intro z hp hq
    exact ne (((children_spec _ _ _).mp hp).symm.trans ((children_spec _ _ _).mp hq))

private theorem cardinal (a : Axis) (L : List Cell) :
    (L.flatMap (children a)).length = L.length + (L.filter (strip a)).length ∧
    ((L.flatMap (children a)).filter (strip a)).length = (L.filter (strip a)).length := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.flatMap_cons,List.length_append,List.filter_append,List.length_append,
      ih.1,ih.2,List.length_cons]
    simp only [children,strip,List.filter_cons,sign_lo,sign_hi,decide_eq_true_eq]
    split_ifs <;> simp only [strip,List.filter_cons,List.filter_nil,List.length_cons,
      List.length_nil,sign_lo,sign_hi,decide_eq_true_eq] <;> split_ifs <;>
      simp only [List.length_cons,List.length_nil] <;> omega

noncomputable def expand (a : Axis) (X : Finset Cell) := (X.toList.flatMap (children a)).toFinset

theorem expand_spec (a : Axis) (X : Finset Cell) (z : Cell) :
    z ∈ expand a X ↔ fold a z ∈ X := by
  simp only [expand,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,children_spec]
  exact ⟨fun ⟨q,hq,eq⟩ => eq.symm ▸ hq,fun h => ⟨_,h,rfl⟩⟩

private theorem filter_len {L : List Cell} (h : L.Nodup) (a : Axis) :
    (L.filter (strip a)).length = count a L.toFinset := by
  have h' : (L.filter (strip a)).toFinset = L.toFinset.filter (fun z => strip a z = true) := by
    ext z
    simp [List.mem_filter]
  rw [← List.toFinset_card_of_nodup (h.filter _),h']
  rfl

theorem expand_size (a : Axis) (X : Finset Cell) :
    (expand a X).card = X.card + count a X := by
  rw [expand,List.toFinset_card_of_nodup (nodup _ X.nodup_toList),(cardinal a X.toList).1,
    filter_len X.nodup_toList,Finset.length_toList,Finset.toList_toFinset]

theorem expand_count (a : Axis) (X : Finset Cell) : count a (expand a X) = count a X := by
  rw [expand,← filter_len (nodup _ X.nodup_toList),(cardinal a X.toList).2,
    filter_len X.nodup_toList,Finset.toList_toFinset]

#print axioms expand_size
#print axioms expand_count
end RectXY.Period
