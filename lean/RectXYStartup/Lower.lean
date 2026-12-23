import RectXYStartup.Scan

/-!
Transfer the certified startup costs to every offset of every lap.
Only the first step of each matching suffix is anchored in time.
No bound on the length or shape of the startup word is assumed.
-/
namespace RectXY.Startup
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix RectXY.Optimal
set_option Elab.async false
set_option maxHeartbeats 3000000
attribute [local irreducible] seed lap word A B V grid start1 referenceMask

private def Full (d k : Nat) (p : Pose) (w : Word) (X : Finset Cell) :=
  ∀ j ≤ w.length, Cost (1462+32*(d+k)) (stop p (w.take j)) (stage p w X j) 0

private theorem Full.append {d k : Nat} {p : Pose} {w r : Word} {X : Finset Cell}
    (front : Full d k p w (need (stop p w) r X)) (tail : Full d k (stop p w) r X) :
    Full d k p (w ++ r) X := by
  intro j hj
  by_cases early : j ≤ w.length
  · rw [stage_left early,List.take_append_of_le_length early]
    exact front j early
  · rw [List.length_append] at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show w.length ≤ j by omega)
    unfold stage
    rw [List.take_append,List.drop_append,stop_join]
    exact tail _ (by omega)

private theorem strong_side {d k : Nat} {c : Quarter} {X Y : Finset Cell}
    (lift : Lift d k X Y) (base : Base c Y) (checked : All c (entry c 0) (side c 0) Y)
    (valid : Valid (pos d k c) (side c (index d k c)) X) :
    Full d k (pos d k c) (side c (index d k c)) X ∧
    Lift d k (need (pos d k c) (side c (index d k c)) X) (End c Y) := by
  obtain ⟨_,next,front⟩ := side_bound lift base valid
  refine ⟨?_,next⟩
  intro j hj
  by_cases early : j ≤ (block c).length
  · have early0 : j ≤ (side c 0).length := by rw [side,List.length_append]; omega
    have eq : stop (pos d k c) ((side c (index d k c)).take j) =
        slide (delta d k c) (stop (entry c 0) ((side c 0).take j)) := by
      rw [pos_base,stop_slide,side,side,List.take_append_of_le_length early,
          List.take_append_of_le_length early]
    rw [eq]
    exact checked.2 j early0 d k _ (front j early)
  · apply Cost.large
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show (block c).length ≤ j by omega)
    rw [side,List.length_append] at hj
    rw [side] at valid
    have laneCount : X.card-1 ≤
        (stage (stop (pos d k c) (block c)) (lane c (index d k c)) X i).card :=
      valid.split.2.lane.2 i (by omega : i ≤ (lane c (index d k c)).length)
    have size := lift.2
    have big := checked.1
    rw [side,stage,List.take_append,List.drop_append,stop_join]
    unfold stage at laneCount
    omega

private theorem full_lap (d k : Nat) :
    Full d k (target d k) (word d k) (Family.marks (d+1) (k+1)) := by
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
  have localChecks := tested
  simp only [Chain] at base
  simp only [Sequence] at localChecks
  obtain ⟨gn,ln⟩ := strong_side (terminal d k) base.1 localChecks.1 x
  obtain ⟨ge,le⟩ := strong_side ln base.2.1 localChecks.2.1 w
  obtain ⟨gs,ls⟩ := strong_side le base.2.2.1 localChecks.2.2.1 v
  obtain ⟨gw,_⟩ := strong_side ls base.2.2.2.1 localChecks.2.2.2.1 u
  rw [launch,parts]
  apply Full.append
  · simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false]
    exact gw
  rw [join]
  change Full _ _ (pos d k sw) _ _
  apply Full.append
  · simp only [need_append,stop_join,join,nextQ,reduceCtorEq,if_false]
    exact gs
  rw [join]
  change Full _ _ (pos d k se) _ _
  apply Full.append
  · rw [join]
    exact ge
  rw [join]
  exact gn

theorem zero_marks : cells referenceMask = Family.marks 0 0 := by
  ext z
  rw [in_cells,← reference_color,Family.marks_spec]
  change decide (physical z ∈ seed) = true ↔ z ∈ grid
  rw [decide_eq_true_eq,seed_iff]

theorem enlarge (d k : Nat) : Lift d k (Family.marks d k) (cells referenceMask) := by
  rw [zero_marks]
  constructor
  · intro z
    rw [Family.marks_spec,Family.marks_spec]
    rfl
  · rw [Family.marks_count,Family.marks_count]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem start_tree :
    tree 1481 nw 16 (target 0 0) referenceMask 741 0 = true := by decide +kernel

private theorem start_cost (d k : Nat) :
    Cost (1481+32*(d+k)) (target d k) (Family.marks d k) 0 := by
  have count : (cells referenceMask).card = 741 := by rw [zero_marks,Family.marks_count]
  rw [launch,pos_base]
  exact tree_sound count start_tree d k _ (enlarge d k)

variable {Y X : Finset Cell} {s : Start} {t x y T : Nat}

theorem at_phase (h : Joined Y s t x y) (n j : Nat) (hj : j < (word (x+n) (y+n)).length)
    (same : Same X T Y (time t x y n+j)) :
    1462 + 32*(x+n+(y+n)) ≤ 2*X.card + T := by
  obtain ⟨r,present⟩ := (Optimal.at_phase h n j hj.le).covered (h.forever n j hj).1 same
  exact full_lap (x+n) (y+n) j hj.le X T r present

theorem any_phase (h : Joined Y s t x y) {u : Nat} (hu : t ≤ u) (same : Same X T Y u) :
    1462 + 32*(x+y) ≤ 2*X.card + T := by
  obtain ⟨n,j,rfl,hj⟩ := time_covers x y hu
  have a := at_phase h n j hj same
  omega

theorem boundary (h : Joined Y s t x y) (n : Nat) (same : Same X T Y (time t x y n)) :
    1481 + 32*(x+n+(y+n)) ≤ 2*X.card + T := by
  have loc : pose (run Y (time t x y n)) = s.frame (target (x+n) (y+n)) :=
    (h.forever n 0 (by rw [duration]; omega)).1
  obtain ⟨r,present⟩ := (at_lap h n).covered loc same
  exact start_cost (x+n) (y+n) X T r present

#print axioms at_phase
#print axioms any_phase
#print axioms boundary

end RectXY.Startup
