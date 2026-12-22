import RectXY

/-!
Explicit finite initial boards for every rectangular spiral.

The preimage of one coordinate outside the central strip is a singleton.
Inside the strip it is an arithmetic progression of length n+1 and step 4.
The printed grid has sixteen black sites in each of the two strips and
none in their intersection. Hence enlarging by x horizontally and
y vertically gives 741+16*(x+y) distinct cells, for arbitrary x and y.
The boards in this file do not need to fit in any fixed finite window.
-/
namespace RectXY.Family
open Ant Corner SmallSeed SmallSeed.Buffer
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
attribute [local irreducible] seed lap referenceMask grid

private def central (x : Int) := decide (-2 ≤ x ∧ x ≤ 1)

/-- A direct description of the full inverse image on one axis. -/
private def row (n : Nat) (x : Int) : List Int :=
  if central x then
    (List.range (n+1)).map fun (i : Nat) => x - 2*(n : Int) + 4*(i : Int)
  else [if x < 0 then x - 2*(n : Int) else x + 2*(n : Int)]

private theorem middle (x : Int) (hx : -2 ≤ x ∧ x ≤ 1) (n : Nat) (y : Int) :
    shrink^[n] y = x ↔
      ∃ i : Nat, i ≤ n ∧ y = x - 2*(n : Int) + 4*(i : Int) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih]
    constructor
    · rintro ⟨i,hi,eq⟩
      unfold shrink at eq
      split at eq
      · exact ⟨i,by omega,by omega⟩
      · exact ⟨i+1,by omega,by omega⟩
    · rintro ⟨i,hi,eq⟩
      by_cases sign : y < 0
      · exact ⟨i,by omega,by rw [shrink,if_pos sign]; omega⟩
      · exact ⟨i-1,by omega,by rw [shrink,if_neg sign]; omega⟩

private theorem row_spec (n : Nat) (x y : Int) : y ∈ row n x ↔ shrink^[n] y = x := by
  unfold row
  cases hx : central x with
  | true =>
    have center : -2 ≤ x ∧ x ≤ 1 := of_decide_eq_true hx
    rw [if_pos rfl,List.mem_map,middle x center]
    simp only [List.mem_range,Nat.lt_succ_iff]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩,fun ⟨i,hi,e⟩ => ⟨i,hi,e.symm⟩⟩
  | false =>
    have away : ¬ (-2 ≤ x ∧ x ≤ 1) := of_decide_eq_false hx
    rw [if_neg (by decide),List.mem_singleton]
    split
    · exact (lower_axis x (by omega) n y).symm
    · exact (upper_axis x (by omega) n y).symm

private theorem row_unique (n : Nat) (x : Int) : (row n x).Nodup := by
  unfold row
  split
  · apply List.Nodup.map _ List.nodup_range
    intro i j eq
    change x - 2*(n : Int) + 4*(i : Int) = x - 2*(n : Int) + 4*(j : Int) at eq
    omega
  · exact List.nodup_singleton _

private theorem row_size (n : Nat) (x : Int) :
    (row n x).length = if central x then n+1 else 1 := by
  unfold row
  split <;> simp

private def product (xs ys : List Int) : List Cell :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem product_size (xs ys : List Int) :
    (product xs ys).length = xs.length * ys.length := by
  unfold product
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

private theorem product_unique {xs ys : List Int} (hx : xs.Nodup) (hy : ys.Nodup) :
    (product xs ys).Nodup := by
  rw [product,List.nodup_flatMap]
  constructor
  · intro x _
    exact List.Nodup.map (fun _ _ e => (Prod.mk.inj e).2) hy
  · refine List.Pairwise.imp ?_ hx
    intro a b ne
    apply List.disjoint_left.mpr
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hb
    exact ne (Prod.mk.inj eq).1.symm

private def copiesOf (x y : Nat) (q : Cell) :=
  product (row x q.1) (row y q.2)

private theorem copies_spec (x y : Nat) (q z : Cell) :
    z ∈ copiesOf x y q ↔ back x y z = q := by
  rw [back_xy,Prod.ext_iff]
  simp only [copiesOf,product,List.mem_flatMap,List.mem_map,row_spec]
  constructor
  · rintro ⟨p,hp,q,hq,rfl⟩
    exact ⟨hp,hq⟩
  · exact fun h => ⟨z.1,h.1,z.2,h.2,rfl⟩

private theorem copies_unique (x y : Nat) {xs : List Cell} (nodup : xs.Nodup) :
    (xs.flatMap (copiesOf x y)).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro q _
    exact product_unique (row_unique _ _) (row_unique _ _)
  · refine List.Pairwise.imp ?_ nodup
    intro p q ne
    apply List.disjoint_left.mpr
    intro z hp hq
    exact ne (((copies_spec _ _ _ _).mp hp).symm.trans ((copies_spec _ _ _ _).mp hq))

private def separated (z : Cell) := !(central z.1 && central z.2)
private def columns (z : Cell) := central z.1
private def rows (z : Cell) := central z.2

private theorem totals (x y : Nat) (xs : List Cell) (clean : xs.all separated = true) :
    (xs.flatMap (copiesOf x y)).length =
      xs.length + x * (xs.filter columns).length + y * (xs.filter rows).length := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at clean
    rw [List.flatMap_cons,List.length_append,ih clean.2,copiesOf,product_size,row_size,row_size]
    cases hx : central z.1 <;> cases hy : central z.2 <;>
      simp [columns,rows,separated,hx,hy,Nat.mul_succ] at clean ⊢ <;> omega

set_option maxHeartbeats 100000000 in
private theorem strip_count :
    grid.all separated = true ∧ (grid.filter columns).length = 16 ∧
      (grid.filter rows).length = 16 := by
  rw [enumerate_eq]
  decide +kernel

/-- Count any enlarged finite set missing the central four-by-four square.
Each horizontal enlargement adds one copy of every point in the central
columns. Each vertical enlargement adds one copy in the central rows. -/
theorem expansion_count {x y : Nat} {X Y : Finset Cell}
    (proj : ∀ z, z ∈ Y ↔ back x y z ∈ X)
    (clear : ∀ z ∈ X, ¬ ((-2 ≤ z.1 ∧ z.1 ≤ 1) ∧ (-2 ≤ z.2 ∧ z.2 ≤ 1))) :
    Y.card = X.card + x * (X.filter fun z => -2 ≤ z.1 ∧ z.1 ≤ 1).card
      + y * (X.filter fun z => -2 ≤ z.2 ∧ z.2 ≤ 1).card := by
  have e : Y = (X.toList.flatMap (copiesOf x y)).toFinset := by
    ext z
    simp only [proj,List.mem_toFinset,List.mem_flatMap,Finset.mem_toList,copies_spec]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨q,hq,eq⟩ => eq.symm ▸ hq⟩
  have ok : X.toList.all separated = true := by
    apply List.all_eq_true.mpr
    intro z hz
    have c := clear z (Finset.mem_toList.mp hz)
    rw [separated,Bool.not_eq_true',Bool.eq_false_iff]
    intro both
    rw [Bool.and_eq_true] at both
    exact c ⟨of_decide_eq_true both.1,of_decide_eq_true both.2⟩
  have colEq : (X.toList.filter columns).toFinset =
      X.filter (fun z => -2 ≤ z.1 ∧ z.1 ≤ 1) := by
    ext z
    simp [List.mem_filter,columns,central]
  have rowEq : (X.toList.filter rows).toFinset =
      X.filter (fun z => -2 ≤ z.2 ∧ z.2 ≤ 1) := by
    ext z
    simp [List.mem_filter,rows,central]
  rw [e,List.toFinset_card_of_nodup (copies_unique x y X.nodup_toList),totals _ _ _ ok,
      Finset.length_toList,← colEq,← rowEq,List.toFinset_card_of_nodup (X.nodup_toList.filter _),
      List.toFinset_card_of_nodup (X.nodup_toList.filter _)]

/-- All black sites in the original paper coordinates. -/
def marks (x y : Nat) : Finset Cell := (grid.flatMap (copiesOf x y)).toFinset

theorem marks_spec (x y : Nat) (z : Cell) :
    z ∈ marks x y ↔ back x y z ∈ grid := by
  rw [marks,List.mem_toFinset,List.mem_flatMap]
  exact ⟨fun ⟨q,hq,h⟩ => ((copies_spec _ _ _ _).mp h).symm ▸ hq,
    fun h => ⟨_,h,(copies_spec _ _ _ _).mpr rfl⟩⟩

theorem marks_count (x y : Nat) : (marks x y).card = 741 + 16*(x+y) := by
  rw [marks,List.toFinset_card_of_nodup (copies_unique x y grid_distinct),totals _ _ _ strip_count.1,
    Corner.marks_count,strip_count.2.1,strip_count.2.2]
  omega

/-- The starting head faces north at the northwest entrance. -/
def start (x y : Nat) : Start := ⟨(target x y).1,0⟩

/-- Translate the coordinates to the origin as required by Ant.run. -/
def board (x y : Nat) : Finset Cell :=
  (marks x y).image fun z => physical ((start x y).tr z)

theorem cardinality (x y : Nat) : (board x y).card = 741 + 16*(x+y) := by
  have inj : Function.Injective (fun z => physical ((start x y).tr z)) :=
    fun _ _ e => (start x y).inj (physical_inj e)
  exact (Finset.card_image_of_injective _ inj).trans (marks_count x y)

theorem joined (x y : Nat) : Joined (board x y) (start x y) 0 x y := by
  refine ⟨(initial_pose _).trans (start x y).start.symm,?_⟩
  intro z _
  apply Bool.eq_iff_iff.mpr
  rw [← reference_color]
  simp only [colors,run,decide_eq_true_eq,board,Finset.mem_image,seed_iff,← marks_spec]
  exact ⟨fun ⟨q,hq,e⟩ => (start x y).inj (physical_inj e) ▸ hq,fun h => ⟨z,h,rfl⟩⟩

/-- Constructive existence for every pair of nonnegative parameters. -/
theorem family (x y : Nat) :
    ∃ X : Finset Cell, X.card = 741 + 16*(x+y) ∧
      (∀ n, Reads X (start x y) (time 0 x y n) (target (x+n) (y+n)) (word (x+n) (y+n))) ∧
      (∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run X t) ≠ turn (run X (t+P))) ∧
      ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) :=
  ⟨board x y,cardinality x y,(joined x y).forever,
    (joined x y).nonperiodic,(joined x y).not_highway⟩

#check family
#print axioms cardinality
#print axioms family

end RectXY.Family
