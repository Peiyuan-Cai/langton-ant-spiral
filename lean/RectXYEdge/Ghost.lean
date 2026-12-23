import RectXYEdge.Phases

/-!
Two initial right turns leave one surplus site. At offset 89 that
site is already behind the ant. This geometric argument excludes it
from the entire remaining trajectory at every signed parameter pair.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

def q₁ : Cell := (-16,38)
def q₂ : Cell := (-16,39)
def pose89 : Pose := ((-17,38),e 3)
def surplus (u v : Nat) := plus (drift u v nw) q₁

set_option maxRecDepth 10000 in
theorem short :
    stop origin (B.take 89) = pose89 ∧
    history q₁ pose89 (B.drop 89) = [] ∧
    history q₂ pose89 (B.drop 89) = [true,false] := by
  rw [measured.1]
  decide +kernel

set_option maxRecDepth 10000 in
private theorem close_laps (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 3) :
    history (-16+2*(i : Int),38-2*(i : Int)) origin B = [] := by
  rw [measured.1]
  have choices : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl <;> decide +kernel

private theorem later_nw (u v i : Nat) (pos : 1 ≤ i) :
    history (surplus u v) (start (u+i) (v+i) nw) B = [] := by
  rw [start,history_slide]
  have eq : minus (drift (u+i) (v+i) nw) (surplus u v) =
      (-16+2*(i : Int),38-2*(i : Int)) := by
    simp only [surplus,q₁,minus,plus,drift,Prod.mk.injEq]
    omega
  rw [eq]
  by_cases hi : i ≤ 3
  · exact close_laps i pos hi
  · by_contra hit
    have d := checked (windows nw).1 _ hit
    simp only [region,decide_eq_true_eq] at d
    omega

private theorem other_blocks (u v i : Nat) (c : Quarter) (h : c ≠ nw) :
    history (surplus u v) (start (u+i) (v+i) c) (block c) = [] := by
  rw [start,history_slide]
  by_contra hit
  have d := checked (windows c).1 _ hit
  cases c <;> simp only [surplus,q₁,region,minus,plus,drift,decide_eq_true_eq] at d <;>
    first | contradiction | omega

/-- From the first of n+1 connectors on the north run, each subsequent
copy advances four columns west. -/
private theorem north_bound (n : Nat) (z : Cell)
    (hit : history z (beginRun ne 0) (copies V (n+1)) ≠ []) :
    22 ≤ z.1 + 4*(n : Int) := by
  induction n generalizing z with
  | zero =>
    rw [copies,history_join,copies,history,List.append_nil] at hit
    have d := checked (windows ne).2.1 _ hit
    simp only [front,decide_eq_true_eq] at d
    omega
  | succ n ih =>
    rw [copies,history_join,single,history_slide] at hit
    by_cases empty : history z (beginRun ne 0) V = []
    · rw [empty,List.nil_append] at hit
      have h := ih _ hit
      simp only [minus,along] at h
      omega
    · have d := checked (windows ne).2.1 _ empty
      simp only [front,decide_eq_true_eq] at d
      omega

private theorem no_track (u v i : Nat) (c : Quarter) :
    history (surplus u v) (gate (u+i) (v+i) c) (track (u+i) (v+i) c) = [] := by
  rw [gate,track,history_slide]
  by_contra hit
  have d := straight c _ _ hit
  cases c with
  | ne =>
    have h := north_bound (u+i) _ hit
    simp only [surplus,q₁,wall,minus,plus,drift,decide_eq_true_eq] at d h
    omega
  | nw | sw | se =>
    simp only [surplus,q₁,wall,minus,plus,drift,decide_eq_true_eq] at d
    omega

private theorem no_part (u v i : Nat) (c : Quarter) (h : c ≠ nw) :
    history (surplus u v) (start (u+i) (v+i) c) (part (u+i) (v+i) c) = [] := by
  rw [part,history_join,corner_end,other_blocks _ _ _ _ h,no_track,List.nil_append]

private theorem no_rest (u v i : Nat) :
    history (surplus u v) (gate (u+i) (v+i) nw) (rest (u+i) (v+i)) = [] := by
  simp only [rest,history_join,transfer,join,finish,nextQ,reduceCtorEq,if_false,
    no_track,no_part u v i sw (by decide),no_part u v i se (by decide),
    no_part u v i ne (by decide),List.nil_append]

private theorem no_future (u v i : Nat) (pos : 1 ≤ i) :
    reads (u+i) (v+i) (surplus u v) = [] := by
  have done : stop (start (u+i) (v+i) nw) B = gate (u+i) (v+i) nw := corner_end _ _ _
  rw [reads,split,history_join,done,later_nw _ _ _ pos,no_rest,List.nil_append]

theorem early (u v : Nat) :
    (circuit u v).take 89 = B.take 89 := by
  rw [split,List.take_append_of_le_length (by rw [lengths_letters.1]; decide)]

theorem no_tail (u v : Nat) :
    history (surplus u v) (stop (start u v nw) ((circuit u v).take 89))
      ((circuit u v).drop 89) = [] := by
  have ge : 89 ≤ B.length := by rw [lengths_letters.1]; decide
  have done : stop (start u v nw) B = gate u v nw := corner_end u v nw
  have later : history (surplus u v) (gate u v nw) (rest u v) = [] := no_rest u v 0
  rw [early,split,List.drop_append_of_le_length ge,history_join,← stop_join,
    List.take_append_drop,done,later,List.append_nil]
  rw [start,stop_slide,history_slide]
  have e : minus (drift u v nw) (surplus u v) = q₁ := by
    simp [surplus,minus,plus]
  rw [e,show entry nw 0 = origin from rfl,short.1,short.2.1]

private theorem cannot_reach {X : Finset Cell} {t u v : Nat} {s : Start} {z : Cell}
    (b : Tables) (h : Link X s t u v) (miss : ¬ active u v z) :
    ¬ Optimal.Seen X t s z := by
  rintro ⟨i,seen⟩
  induction i using Nat.strong_induction_on generalizing t u v with
  | h i ih =>
    obtain ⟨path,nextLink⟩ := h.next (b.feasible u v)
    by_cases first : i < (circuit u v).length
    · rw [(path i first).1] at seen
      have eq : (stop (start u v nw) ((circuit u v).take i)).1 = z := s.inj seen
      have hit := Optimal.read_at (start u v nw) (circuit u v) i first
      rw [eq] at hit
      exact miss ⟨0,by simpa only [sequence,reads,Nat.add_zero] using hit⟩
    · let k := i-(circuit u v).length
      have lt : k < i := by unfold k; rw [duration] at first ⊢; omega
      have eq : t+i = t+(circuit u v).length+k := by unfold k; omega
      rw [eq] at seen
      have later : ¬ active (u+1) (v+1) z := by
        rintro ⟨j,hj⟩
        exact miss ⟨j+1,by rw [shift]; exact hj⟩
      exact ih k lt nextLink later seen

theorem unseen {X : Finset Cell} {t u v : Nat} {s : Start}
    (b : Tables) (h : Link X s t u v) :
    ¬ Optimal.Seen X (t+89) s (surplus u v) := by
  rintro ⟨i,seen⟩
  obtain ⟨path,nextLink⟩ := h.next (b.feasible u v)
  by_cases first : 89+i < (circuit u v).length
  · rw [Nat.add_assoc,(path _ first).1] at seen
    have eq : (stop (start u v nw) ((circuit u v).take (89+i))).1 = surplus u v :=
      s.inj seen
    rw [List.take_add,stop_join] at eq
    have enough : i < ((circuit u v).drop 89).length := by rw [List.length_drop]; omega
    have hit := Optimal.read_at (stop (start u v nw) ((circuit u v).take 89))
      ((circuit u v).drop 89) i enough
    rw [eq] at hit
    exact hit (no_tail u v)
  · have miss : ¬ active (u+1) (v+1) (surplus u v) := by
      rintro ⟨j,hj⟩
      rw [sequence,Nat.add_assoc,Nat.add_assoc] at hj
      exact hj (no_future _ _ _ (by omega))
    refine cannot_reach b nextLink miss ⟨89+i-(circuit u v).length,?_⟩
    rw [show t+(circuit u v).length+(89+i-(circuit u v).length) = t+89+i by omega]
    exact seen

#print axioms unseen


#print axioms no_tail
#print axioms no_future
end RectXY.Period.Edge
