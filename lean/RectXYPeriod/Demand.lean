import RectXYPeriod.Origin
import RectXYPeriod.Count

/-!
Finite entrance demands for the entire signed family, independently
of the existence of an ant realizing the prescriptions. The demand
satisfies a backward recursion and two exact enlargement formulas.
-/
namespace RectXY.Period
open Ant Corner Quarter
open RectXY.Optimal (need need_mem)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads

private theorem sufficient (u v k : Nat) (hu : 8 ≤ u+k) (hv : 8 ≤ v+k) :
    ∃ X : Finset Cell, ∀ z, z ∈ X ↔ required u v z := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ v by omega)
    rw [Nat.add_comm 8 x,Nat.add_comm 8 y]
    exact ⟨_,ordinary_required x y⟩
  | succ k ih =>
    obtain ⟨X,h⟩ := ih (u+1) (v+1) (by omega) (by omega)
    refine ⟨need (start u v nw) (circuit u v) X,fun z => ?_⟩
    rw [need_mem,one]
    unfold reads
    cases history z (start u v nw) (circuit u v) with
    | nil => exact h z
    | cons _ _ => exact Iff.rfl

noncomputable def marks (u v : Nat) : Finset Cell :=
  Classical.choose (sufficient u v 8 (by omega) (by omega))

theorem marked (u v : Nat) (z : Cell) : z ∈ marks u v ↔ required u v z :=
  Classical.choose_spec (sufficient u v 8 (by omega) (by omega)) z

theorem regular_marks (x y : Nat) : marks (x+8) (y+8) = Family.marks x y := by
  ext z
  exact (marked _ _ _).trans (ordinary_required x y z).symm

theorem backward (u v : Nat) :
    marks u v = need (start u v nw) (circuit u v) (marks (u+1) (v+1)) := by
  ext z
  rw [marked,one,need_mem]
  unfold reads
  cases history z (start u v nw) (circuit u v) with
  | nil => exact (marked _ _ _).symm
  | cons _ _ => exact Iff.rfl

variable {u v : Nat} {a : Axis}

theorem enlarged (ok : 2 ≤ axis u v a) :
    marks (u+dx a) (v+dy a) = expand a (marks u v) := by
  ext z
  have e : sequence (u+dx a) (v+dy a) z = sequence u v (fold a z) :=
    funext (fun i => later ok i z)
  rw [expand_spec,marked,marked,required,required,e]

theorem next_enlarged (ok : 2 ≤ axis u v a) :
    marks (u+dx a+1) (v+dy a+1) = expand a (marks (u+1) (v+1)) := by
  rw [Nat.add_right_comm u (dx a) 1,Nat.add_right_comm v (dy a) 1]
  exact enlarged (by cases a <;> simp only [axis] at * <;> omega)

theorem marks_reduce (u v : Nat) (z : Cell) :
    z ∈ marks u v ↔ project u v z ∈ marks (cap u) (cap v) := by
  have e : sequence u v z = sequence (cap u) (cap v) (project u v z) :=
    funext (fun i => reduce u v i z)
  rw [marked,marked,required,required,e]

#print axioms backward
#print axioms enlarged
#print axioms marks_reduce
end RectXY.Period
