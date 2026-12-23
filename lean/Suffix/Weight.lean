import Suffix.Required

/-!
Bound the cost of restoring any suffix of a lap. The first component
of each score is the total R-L. The second is its largest suffix sum.
-/
namespace Suffix
open Ant Corner
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap

def score : Word → Int × Int
  | [] => (0,0)
  | b :: w =>
    let tail := score w
    let net := gain b + tail.1
    (net,max net tail.2)

private theorem score_append (w v : Word) :
    (score (w ++ v)).1 = (score w).1 + (score v).1 ∧
    (score (w ++ v)).2 ≤ max ((score w).2 + (score v).1) (score v).2 := by
  induction w with
  | nil =>
    simp only [List.nil_append,score]
    constructor <;> omega
  | cons b w ih =>
    simp only [List.cons_append,score]
    constructor <;> omega

private theorem suffix_score (w : Word) (j : Nat) :
    (score (w.drop j)).1 ≤ (score w).2 := by
  induction w generalizing j with
  | nil => simp [score]
  | cons b w ih =>
    cases j with
    | zero =>
      simp only [List.drop_zero,score]
      omega
    | succ j =>
      have h := ih j
      simp only [List.drop_succ_cons,score]
      omega

def Budget (w : Word) (n : Int) : Prop :=
  0 ≤ n ∧ (score w).1 = n ∧ (score w).2 ≤ n+1

theorem Budget.join {w v : Word} {n m : Int} (x : Budget w n) (y : Budget v m) :
    Budget (w ++ v) (n + m) := by
  have a := score_append w v
  unfold Budget at *
  refine ⟨by omega,by omega,by omega⟩

set_option maxRecDepth 10000 in
private theorem costs : Budget B 31 ∧ Budget A 39 ∧ Budget V 0 := by
  rw [measured.1,measured.2.1,measured.2.2]
  unfold Budget
  decide +kernel

private theorem lane_bound (n : Nat) : Budget (copies V n) 0 := by
  induction n with
  | zero => simp [copies,Budget,score]
  | succ n ih => exact costs.2.2.join ih

theorem lap_bound (k : Nat) : Budget (lap k) 132 := by
  have west := costs.1.join (lane_bound (11+k))
  have ordinary := costs.1.join (lane_bound (9+k))
  have north := costs.2.1.join (lane_bound (9+k))
  rw [lap,four]
  exact ((west.join ordinary).join ordinary).join north

/-- Take a required set at the end of any word back to any prefix.
Its size can decrease by at most the net gain of the remaining suffix. -/
theorem Trace.restore_suffix {t : Nat} {p : Pose} {w : Word}
    (h : Trace t p w) {X : Finset Cell} (req : Required (t+w.length) X)
    (j : Nat) (hj : j ≤ w.length) :
    ∃ Y : Finset Cell, Required (t+j) Y ∧
      (X.card : Int) ≤ (Y.card : Int) + (score (w.drop j)).1 := by
  induction w generalizing p j t with
  | nil =>
    have e : j = 0 := by simpa using hj
    subst j
    exact ⟨X,req,by simp [score]⟩
  | cons b w ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at req
    cases j with
    | zero =>
      obtain ⟨Z,hz,weight⟩ := ih h.tail req 0 (Nat.zero_le _)
      obtain ⟨prev,step⟩ := h.previous hz
      refine ⟨restore p.1 b Z,prev,?_⟩
      simp only [List.drop_zero,score] at weight ⊢
      omega
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add,List.drop_succ_cons]
      exact ih h.tail req j (Nat.le_of_succ_le_succ hj)

theorem late_bound (k j : Nat) (hj : j < (lap k).length)
    (big : ∃ X : Finset Cell, Required (clock (k+1)) X ∧ 869 ≤ X.card) :
    ∃ Y : Finset Cell, Required (clock k+j) Y ∧ 736 ≤ Y.card := by
  obtain ⟨X,valid,hcard⟩ := big
  rw [tick] at valid
  obtain ⟨Y,hy,cost⟩ := (lap_trace k).restore_suffix valid j hj.le
  have top := suffix_score (lap k) j
  have maxCost := (lap_bound k).2.2
  exact ⟨Y,hy,by omega⟩

end Suffix
