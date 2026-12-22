import Corner.Rule
import Corner.Dots

/-! §6. We carry the actual walk, visit lists and disjoint union together. -/
namespace Corner
open Ant Quarter

def Result (k : Nat) (d : Board) : Prop := ∀ z, accepts (color k z) (d z) (T k z)

/-- The two induction assertions with the local reading of the first.
The second is exactly the disjoint union, including all unvisited sites. -/
structure LapProof (k : Nat) : Prop where
  start : pose (run seed (clock k)) = entry nw k
  real : Follows seed (clock k) (entry nw k) (lap k) (color (k+1))
  localReads : Result k (color (k+1))
  union : Identity k

attribute [local irreducible] S D color T lap seed

/-- The simulated first lap and equation (2) start the joint induction. -/
theorem base : LapProof 0 := by
  have init : color 0 = colors (run seed 0) := by rw [color,show clock 0 = 0 from rfl]
  have endC : color (0+1) = Bits.bit afterMask := first_colors.2
  have zero : entry nw 0 = origin := rfl
  refine ⟨?_,?_,?_,equation2⟩
  · rw [zero,show clock 0 = 0 from rfl,initial_pose]
  · rw [zero,show clock 0 = 0 from rfl,reconstructed,endC]
    exact first_execution.2.2
  · unfold Result T
    rw [zero,reconstructed,endC,init]
    exact first_execution.2.1

/-- The actual finish of lap k is the prescribed start of lap k+1. -/
theorem next_start {k : Nat} (h : LapProof k) :
    pose (run seed (clock (k+1))) = entry nw (k+1) := by
  rw [tick,h.real.finish,finish_lap]

def predict (d : Finset Cell) (c : Board) : Board :=
  fun z => if z ∈ d then true else c (f z)

/-- The two pointwise checks of page 9. Outside D, repeat a successful
ordered test. In D, both lists are empty, so the extra site remains
black and the corresponding earlier site remains white. -/
theorem transfer {k : Nat} (h : LapProof k) :
    Result (k+1) (predict D (color (k+1))) ∧
    CopyRule D (color (k+1)) (predict D (color (k+1))) := by
  have rule := (cases_iff k).mp h.union
  have same (z : Cell) : T (k+1) z = T k (f z) := comparison k z
  have extra (z : Cell) (d : z ∈ D) :
      accepts (color (k+1) z) (predict D (color (k+1)) z) (T (k+1) z) ∧
      predict D (color (k+1)) z = true ∧ color (k+1) (f z) = false := by
    obtain ⟨black,white⟩ := rule.extras z d
    have empty := lemma3 k z d
    have earlier := h.localReads (f z)
    rw [← same z,empty,accepts] at earlier
    rw [predict,if_pos d,empty,accepts]
    exact ⟨black,rfl,earlier.symm.trans white⟩
  constructor
  · intro z
    by_cases d : z ∈ D
    · exact (extra z d).1
    · rw [predict,if_neg d,rule.copy z d,same]
      exact h.localReads (f z)
  · constructor
    · intro z d
      rw [predict,if_neg d]
    · exact fun z d => (extra z d).2

/-- The chronological implication on page 9. The step proof consumes
one entry of one list at a time, without any order assumption between sites. -/
theorem execute_lap {k : Nat} {d : Board}
    (p : pose (run seed (clock k)) = entry nw k) (ok : Result k d) :
    Follows seed (clock k) (entry nw k) (lap k) d ∧ color (k+1) = d := by
  unfold Result T at ok
  rw [color] at ok
  have r := execute (B₀:=seed) (t:=clock k) (p:=entry nw k) (w:=lap k) (d:=d) p ok
  refine ⟨r,?_⟩
  rw [color,tick]
  exact r.board

/-- From both assertions for lap k, deduce both for the longer lap.
Disjointness is propagated here, using the empty lists in D. -/
theorem advance_lap {k : Nat} (h : LapProof k) : LapProof (k+1) := by
  obtain ⟨valid,relation⟩ := transfer h
  have p := next_start h
  obtain ⟨steps,actual⟩ := execute_lap (k:=k+1) (d:=predict D (color (k+1))) p valid
  refine ⟨p,?_,?_,(cases_iff (k+1)).mpr ?_⟩
  · rw [actual]
    exact steps
  · rw [actual]
    exact valid
  · rw [BoardRule,actual]
    exact relation

/-- Induction proves every proposed lap of the printed grid is actual. -/
theorem follows (k : Nat) : LapProof k := by
  induction k with
  | zero => exact base
  | succ k ih => exact advance_lap ih

/-- Equation (4) at every lap in centered coordinates. -/
theorem equation4 (k : Nat) :
    (S (k+1) : Set Cell) = E (S k) ∪ (D : Set Cell) ∧
    Disjoint (E (S k)) (D : Set Cell) := (follows k).union

/-- Every claimed pose and letter on lap k agrees with the ant of
the original question at update tₖ + j. -/
theorem walk (k j : Nat) (h : j < (lap k).length) :
    pose (run seed (clock k+j)) = stop (entry nw k) ((lap k).take j) ∧
    ((lap k).map letter)[j]? = some (a (clock k+j)) :=
  (follows k).real.visits j h

#print axioms base
#print axioms next_start
#print axioms transfer
#print axioms execute_lap
#print axioms advance_lap
#print axioms follows
#print axioms equation4
#print axioms walk
end Corner
