import RectXYOptimal.Checked
import RectXYOptimal.Transfer
import RectXYOptimal.Lifetime

/-!
The demand at any phase is bounded below using the translated
corners and the lane gains. The first corner also admits the exact
cardinality shift at every offset.
-/
namespace RectXY.Optimal
open Ant Corner Quarter SmallSeed Suffix
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local irreducible] seed lap word A B V grid

/-- The exact demand, before normalizing coordinates. -/
def demand (d k j : Nat) :=
  stage (target d k) (word d k) (Family.marks (d+1) (k+1)) j

theorem valid (d k : Nat) : Valid (target d k) (word d k) (Family.marks (d+1) (k+1)) := by
  have plan : Legal (target d k) (word d k)
      (fun z => color 0 (back d k z)) (fun z => color 1 (back d k z)) := by
    intro z
    rw [history_project]
    exact (follows 0).localReads _
  have marked (z : Cell) (hz : z ∈ Family.marks (d+1) (k+1)) : color 1 (back d k z) = true := by
    have a := live_marks hz
    rw [back_next] at a
    exact a.advance.1
  exact (Valid.of_legal plan marked).1

theorem terminal (d k : Nat) : Lift d k (Family.marks (d+1) (k+1)) (Family.marks 1 1) := by
  constructor
  · intro z
    rw [Family.marks_spec,Family.marks_spec]
    rw [back_next]
    rfl
  · rw [Family.marks_count,Family.marks_count]
    omega

theorem parts (d k : Nat) : word d k =
    side nw (index d k nw) ++ (side sw (index d k sw) ++
    (side se (index d k se) ++ side ne (index d k ne))) := by
  simp only [word,index,List.append_assoc]

theorem lap_bound (d k : Nat) :
    Good (731+16*(d+k)) (target d k) (word d k) (Family.marks (d+1) (k+1)) ∧
    ∀ j ≤ B.length, Lift d k (demand d k j) (demand 0 0 j) := by
  have whole := valid d k
  rw [launch,parts] at whole
  obtain ⟨u,v⟩ := whole.split
  rw [join] at v
  change Valid (pos d k sw) _ _ at v
  obtain ⟨v,w⟩ := v.split
  rw [join] at w
  change Valid (pos d k se) _ _ at w
  obtain ⟨w,x⟩ := w.split
  rw [join] at x
  change Valid (pos d k ne) _ _ at x
  simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false] at u v w
  have base := base_chain
  simp only [Chain] at base
  obtain ⟨gn,ln,_⟩ := side_bound (terminal d k) base.1 x
  obtain ⟨ge,le,_⟩ := side_bound ln base.2.1 w
  obtain ⟨gs,ls,_⟩ := side_bound le base.2.2.1 v
  obtain ⟨gw,_,corner⟩ := side_bound ls base.2.2.2.1 u
  constructor
  · rw [launch,parts]
    apply Good.append
    · simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false]
      exact gw
    rw [join]
    change Good _ (pos d k sw) _ _
    apply Good.append
    · simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false]
      exact gs
    rw [join]
    change Good _ (pos d k se) _ _
    apply Good.append
    · rw [join]
      exact ge
    rw [join]
    exact gn
  · intro j hj
    have early (m : Nat) : j ≤ (side nw m).length := by
      rw [side,List.length_append]
      exact hj.trans (Nat.le_add_right _ _)
    unfold demand
    rw [launch,launch,parts,parts,stage_left (early _),stage_left (early _)]
    simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false]
    have eq := corner j hj
    unfold End at eq
    exact eq

#print axioms lap_bound

end RectXY.Optimal
