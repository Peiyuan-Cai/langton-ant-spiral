import RectXYPeriod.Profile
import RectXYOptimal

/-!
Recover the four phase profiles of the ordinary rectangles. The
earlier proof uses the origin-centered projection. It is needed only
for large sizes in the affine extrapolation below.
-/
namespace RectXY.Period
open Ant Corner Quarter
open RectXY.Optimal (Lift Valid Base End need stage pos index)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

theorem at_regular (x y : Nat) (c : Quarter) :
    start (x+8) (y+8) c = pos x y c := by
  rw [Optimal.pos_base]
  unfold start
  congr 1
  cases c <;> simp only [drift,Optimal.delta,Prod.mk.injEq] <;> omega

theorem at_zero (c : Quarter) : start 8 8 c = entry c 0 := by
  cases c <;> simp [start,drift,slide,plus]

theorem part_zero (c : Quarter) : part 8 8 c = side c 0 := by
  have e := part_regular 0 0 c
  cases c <;> exact e

theorem preceding_zero (c : Quarter) (X : Finset Cell) : preceding 8 8 c X = End c X := by
  rw [preceding,at_zero,part_zero]
  rfl

theorem anchored (c : Quarter) : Base c (terminal 8 8 c) := by
  have chain := Optimal.base_chain
  simp only [Optimal.Chain] at chain
  have first : marks (8+1) (8+1) = Family.marks 1 1 := regular_marks 1 1
  cases c <;> simp only [terminal,first,preceding_zero]
  · exact chain.2.2.2.1
  · exact chain.2.2.1
  · exact chain.2.1
  · exact chain.1

private theorem through (x y : Nat) (c : Quarter)
    (h : Lift x y (terminal (x+8) (y+8) c) (terminal 8 8 c)) :
    Lift x y (preceding (x+8) (y+8) c (terminal (x+8) (y+8) c))
      (preceding 8 8 c (terminal 8 8 c)) ∧
    ∀ j ≤ (block c).length,
      Lift x y (profile (x+8) (y+8) c j) (profile 8 8 c j) := by
  have ok := (feasible_regular x y).parts c
  rw [at_regular,part_regular] at ok
  simp only [preceding,profile,at_zero,part_zero]
  simp only [at_regular,part_regular]
  exact (Optimal.side_bound h (anchored c) ok).2

theorem terminals (x y : Nat) (c : Quarter) :
    Lift x y (terminal (x+8) (y+8) c) (terminal 8 8 c) := by
  have neLift : Lift x y (terminal (x+8) (y+8) ne) (terminal 8 8 ne) := by
    have pull : marks (x+8+1) (y+8+1) = Family.marks (x+1) (y+1) := by
      rw [Nat.add_right_comm x 8 1,Nat.add_right_comm y 8 1,regular_marks]
    have first : marks (8+1) (8+1) = Family.marks 1 1 := regular_marks 1 1
    rw [terminal,terminal,pull,first]
    exact Optimal.terminal x y
  have seLift : Lift x y (terminal (x+8) (y+8) se) (terminal 8 8 se) :=
    (through x y ne neLift).1
  have swLift : Lift x y (terminal (x+8) (y+8) sw) (terminal 8 8 sw) :=
    (through x y se seLift).1
  cases c
  · exact (through x y sw swLift).1
  · exact swLift
  · exact seLift
  · exact neLift

theorem profiles (x y : Nat) (c : Quarter) {j : Nat} (hj : j ≤ (block c).length) :
    Lift x y (profile (x+8) (y+8) c j) (profile 8 8 c j) :=
  (through x y c (terminals x y c)).2 j hj

theorem terminal_origin (c : Quarter) : 732 ≤ (terminal 8 8 c).card := (anchored c).1

theorem profile_origin (c : Quarter) {j : Nat} (hj : j ≤ (block c).length) :
    731 ≤ (profile 8 8 c j).card := by
  rw [profile,at_zero,part_zero,side,Optimal.stage_left hj]
  exact (anchored c).2.2 j hj

theorem origin89 : (profile 8 8 nw 89).card = 731 := by
  have h : 89 ≤ B.length := by rw [lengths_letters.1]; omega
  have first : marks (8+1) (8+1) = Family.marks 1 1 := regular_marks 1 1
  have at0 : start 8 8 nw = target 0 0 := start_regular 0 0
  have lap0 : circuit 8 8 = word 0 0 := circuit_regular 0 0
  rw [← phase_first _ _ h,phase,at0,lap0,first]
  exact Optimal.count89 0 0

#print axioms profiles
#print axioms origin89
end RectXY.Period
