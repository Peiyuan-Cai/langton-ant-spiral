import RectXYPeriod.Basic

/-! Spatial bounds on the four reference corners and adjacent connectors.
Only the four blocks and eight copies of V require finite checks. -/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap A B V

def region (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -6 ∧ 31 ≤ z.2)
  | sw => decide (z.1 ≤ -23 ∧ z.2 ≤ -7)
  | se => decide (7 ≤ z.1 ∧ z.2 ≤ -24)
  | ne => decide (24 ≤ z.1 ∧ 6 ≤ z.2)

def front (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -28 ∧ 31 ≤ z.2)
  | sw => decide (z.1 ≤ -23 ∧ z.2 ≤ -29)
  | se => decide (29 ≤ z.1 ∧ z.2 ≤ -24)
  | ne => decide (22 ≤ z.1 ∧ 38 ≤ z.2)

def rear (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -28 ∧ z.2 ≤ -4)
  | sw => decide (4 ≤ z.1 ∧ z.2 ≤ -29)
  | se => decide (29 ≤ z.1 ∧ 3 ≤ z.2)
  | ne => decide (z.1 ≤ -5 ∧ 38 ≤ z.2)

def wall (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -28)
  | sw => decide (z.2 ≤ -29)
  | se => decide (29 ≤ z.1)
  | ne => decide (38 ≤ z.2)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 30000000 in
theorem windows (c : Quarter) :
    allAt (region c) (entry c 0) (block c) = true ∧
    allAt (front c) (beginRun c 0) V = true ∧
    allAt (rear c) (lastStart c 0) V = true := by
  cases c <;>
    simp only [block,lastStart,beginnings.1,beginnings.2.1,beginnings.2.2.1,
      beginnings.2.2.2,measured.1,measured.2.1,measured.2.2] <;> decide +kernel

private theorem parallel (c : Quarter) (z : Cell) :
    wall c (minus (along c) z) = wall c z := by
  cases c <;> simp [along,wall,minus]

theorem straight (c : Quarter) (n : Nat) : Within (wall c) (beginRun c 0) (copies V n) := by
  induction n with
  | zero => intro z e; exact (e rfl).elim
  | succ n ih =>
    intro z hit
    rw [copies,history_join,single,history_slide] at hit
    by_cases h : history z (beginRun c 0) V = []
    · rw [h,List.nil_append] at hit
      exact (parallel c z).symm.trans (ih _ hit)
    · have e := checked (windows c).2.1 _ h
      cases c <;> simp only [front,wall,decide_eq_true_eq] at e ⊢ <;> omega

#print axioms windows

end RectXY.Period
