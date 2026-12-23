import RectXYEdge.All

/-!
The table says precisely which corner offsets attain the minimum.
The three other corners and all connector interiors have at least
three units of slack, which is useful for the startup inequality.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter
open RectXY.Optimal (Good stage need need_append)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

private def Threshold (c : Quarter) (j n : Nat) :=
  (n = 475 ↔ c = nw ∧ (j = 89 ∨ j = 108)) ∧
  (c ≠ nw → 478 ≤ n) ∧
  (j = 0 → 479 ≤ n)

private instance (c : Quarter) (j n : Nat) : Decidable (Threshold c j n) := by
  unfold Threshold
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem threshold (c : Quarter) (j : Nat) (hj : j ≤ (block c).length) :
    Threshold c j (demandCount c j) := by
  have h : (List.range ((block c).length+1)).all
      (fun i => decide (Threshold c i (demandCount c i))) = true := by
    cases c <;> simp only [block,lengths_letters.1,lengths_letters.2.1] <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))

variable {u v : Nat}

theorem Tables.terminal_bound (t : Tables) (u v : Nat) (c : Quarter) :
    479+16*(u+v) ≤ (Period.terminal u v c).card := by
  have startMin (q : Quarter) : 479+16*(u+v) ≤ (profile u v q 0).card := by
    rw [t.chart u v q 0 (Nat.zero_le _)]
    have size := (threshold q 0 (Nat.zero_le _)).2.2 rfl
    omega
  cases c
  · exact startMin sw
  · exact startMin se
  · exact startMin ne
  · rw [Period.terminal,initial_count t.eight]
    omega

theorem Tables.track_bound (t : Tables) (u v : Nat) (c : Quarter) :
    Good (478+16*(u+v)) (gate u v c) (Period.track u v c) (terminal u v c) := by
  have vld := (t.feasible u v).parts c
  rw [part,Period.track] at vld
  have ok := vld.split.2.lane.2
  rw [corner_end] at ok
  have size := t.terminal_bound u v c
  intro j hj
  exact Nat.le_trans (by omega : 478+16*(u+v) ≤ (terminal u v c).card-1) (ok j hj)

theorem Tables.side_bound (t : Tables) (u v : Nat) {c : Quarter} (h : c ≠ nw) :
    Good (478+16*(u+v)) (start u v c) (part u v c) (terminal u v c) := by
  rw [part]
  apply Good.append
  · intro j hj
    have eq := t.chart u v c j hj
    rw [profile,part,Optimal.stage_left hj] at eq
    rw [eq]
    have size := (threshold c j hj).2.1 h
    omega
  rw [corner_end]
  exact t.track_bound _ _ _

def rest (u v : Nat) :=
  track u v nw ++ (part u v sw ++ (part u v se ++ part u v ne))

theorem split (u v : Nat) : circuit u v = B ++ rest u v := by
  rw [circuit,part,List.append_assoc]
  rfl

theorem Tables.remaining (t : Tables) (u v : Nat) :
    Good (478+16*(u+v)) (gate u v nw) (rest u v) (marks (u+1) (v+1)) := by
  rw [rest]
  apply Good.append
  · simp only [need_append,stop_join,transfer,join,finish,nextQ,reduceCtorEq,if_false]
    exact t.track_bound u v nw
  rw [transfer]
  change Good _ (start u v sw) _ _
  apply Good.append
  · simp only [need_append,stop_join,join,finish,nextQ,reduceCtorEq,if_false]
    exact t.side_bound u v (c:=sw) (by decide)
  rw [join]
  change Good _ (start u v se) _ _
  apply Good.append
  · rw [join]
    exact t.side_bound u v (c:=se) (by decide)
  rw [join]
  exact t.side_bound u v (c:=ne) (by decide)

theorem Tables.after (t : Tables) {j : Nat} (hj : j ≤ (circuit u v).length)
    (late : B.length ≤ j) : 478+16*(u+v) ≤ (phase u v j).card := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le late
  rw [split,List.length_append] at hj
  have done : stop (start u v nw) B = gate u v nw := corner_end u v nw
  rw [phase,split,stage,List.take_append,List.drop_append,stop_join,done]
  exact t.remaining u v _ (by omega)

theorem Tables.only (t : Tables) {j : Nat} (hj : j ≤ (circuit u v).length) :
    (phase u v j).card = 475+16*(u+v) ↔ j = 89 ∨ j = 108 := by
  by_cases early : j ≤ B.length
  · rw [phase_first _ _ early,t.chart u v nw j early,Nat.add_right_cancel_iff]
    simpa only [eq_self_iff_true,true_and] using (threshold nw j early).1
  · have bound := t.after hj (by omega)
    rw [lengths_letters.1] at early
    omega

#print axioms Tables.only
end RectXY.Period.Edge
