import RectXYOptimal.Actual
import RectXYOptimal.Lap
import Suffix.Upper

/-!
Exact immediate synchronization costs for all rectangular spirals.

Each turn suffix of the lap with independent parameters x and y requires at least 731+16*(x+y) black cells
at synchronization. This bound is attained at offset 89 of that lap.
The exact cost at the start of the lap is 741+16*(x+y). We allow
arbitrary initial finite boards and impose no pose or frame condition
on the matching trajectory.
-/
namespace RectXY.Optimal
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V grid

variable {Y X : Finset Cell} {s : Start} {t x y T : Nat}

def Same (X : Finset Cell) (T : Nat) (Y : Finset Cell) (u : Nat) :=
  ∀ i, turn (run X (T+i)) = turn (run Y (u+i))

/-- The exact phase minimum as a finite set, for every offset. -/
theorem minimum (h : Joined Y s t x y) (n j : Nat) (hj : j < (word (x+n) (y+n)).length) :
    (∃ W : Finset Cell, W.card = (demand (x+n) (y+n) j).card ∧
      Same W 0 Y (time t x y n+j)) ∧
    (∀ X T, Same X T Y (time t x y n+j) →
      (demand (x+n) (y+n) j).card ≤ (run X T).black.card) := by
  have exactSet := at_phase h n j hj.le
  have loc := (h.forever n j hj).1
  constructor
  · obtain ⟨W,count,matching⟩ := exactSet.attain loc
    exact ⟨W,count,fun i => by rw [Nat.zero_add]; exact matching i⟩
  · intro X T same
    obtain ⟨_,present⟩ := exactSet.covered loc same
    exact present.card

theorem at_join (h : Joined Y s t x y) (n j : Nat) (hj : j < (word (x+n) (y+n)).length)
    (same : Same X T Y (time t x y n+j)) :
    731 + 16*(x+n+(y+n)) ≤ (run X T).black.card :=
  ((lap_bound (x+n) (y+n)).1 _ hj.le).trans ((minimum h n j hj).2 X T same)

/-- Independent startup times. The matched reference offset can be
anywhere at or after its own join. -/
theorem any_phase (h : Joined Y s t x y) {u : Nat} (hu : t ≤ u)
    (same : Same X T Y u) : 731 + 16*(x+y) ≤ (run X T).black.card := by
  obtain ⟨n,j,rfl,hj⟩ := time_covers x y hu
  have a := at_join h n j hj same
  omega

private theorem base89 : (demand 0 0 89).card = 731 := by
  obtain ⟨W,num,same⟩ := Suffix.immediate_upper_bound
  have early : 89 < (word (0+0) (0+0)).length := by rw [duration]; omega
  have h : Same W 0 seed (time 0 0 0 0+89) :=
    fun i => by rw [Nat.zero_add]; exact same i
  have upper : (demand 0 0 89).card ≤ W.card :=
    (minimum reference_join 0 89 early).2 W 0 h
  have lower : 731 ≤ (demand 0 0 89).card := (lap_bound 0 0).1 _ early.le
  omega

theorem count89 (x y : Nat) : (demand x y 89).card = 731+16*(x+y) := by
  have early : 89 ≤ B.length := by rw [lengths_letters.1]; omega
  rw [((lap_bound x y).2 89 early).2,base89]

/-- Offset 89 realizes the uniform lower bound on each lap. -/
theorem attain (h : Joined Y s t x y) (n : Nat) :
    ∃ W : Finset Cell, W.card = 731 + 16*(x+n+(y+n)) ∧
      Same W 0 Y (time t x y n+89) := by
  obtain ⟨W,num,same⟩ := (minimum h n 89 (by rw [duration]; omega)).1
  exact ⟨W,num.trans (count89 _ _),same⟩

/-- Exact bound at an arbitrary lap boundary, including the join. -/
theorem boundary (h : Joined Y s t x y) (n : Nat) :
    (∃ W : Finset Cell, W.card = 741 + 16*(x+n+(y+n)) ∧ Same W 0 Y (time t x y n)) ∧
    (∀ X T, Same X T Y (time t x y n) → 741 + 16*(x+n+(y+n)) ≤ (run X T).black.card) := by
  have loc : pose (run Y (time t x y n)) = s.frame (target (x+n) (y+n)) :=
    (h.forever n 0 (by rw [duration]; omega)).1
  have exactSet := at_lap h n
  constructor
  · obtain ⟨W,count,same⟩ := exactSet.attain loc
    exact ⟨W,count.trans (Family.marks_count _ _),fun i => by rw [Nat.zero_add]; exact same i⟩
  · intro X T same
    obtain ⟨_,present⟩ := exactSet.covered loc same
    rw [← Family.marks_count]
    exact present.card

/-- A canonical board gives the claimed sharp minimum for every x,y. -/
theorem sharp (x y : Nat) :
    (∀ X T u, Same X T (Family.board x y) u →
      731+16*(x+y) ≤ (run X T).black.card) ∧
    (∃ W : Finset Cell, W.card = 731+16*(x+y) ∧ Same W 0 (Family.board x y) 89) :=
  ⟨fun _ _ _ => any_phase (Family.joined x y) (Nat.zero_le _),attain (Family.joined x y) 0⟩

#check sharp
#check at_join
#check attain
#check boundary
#print axioms sharp
#print axioms boundary

end RectXY.Optimal
