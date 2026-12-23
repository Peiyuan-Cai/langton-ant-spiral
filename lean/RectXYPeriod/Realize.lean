import RectXYPeriod.Feasible

/-!
Run a compatible signed family from its exact entrance demand.
After eight laps the offset is nonnegative and the original
rectangular nonperiodicity theorem applies.
-/
namespace RectXY.Period
open Ant Corner Quarter SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

variable {u v t : Nat} {X : Finset Cell} {s : Start}

private theorem read_forces {z : Cell} {f : Nat → Bool}
    (h : Compatible (sequence u v z) f) (hit : active u v z) :
    f 0 = true ↔ z ∈ marks u v := by
  rw [marked]
  refine ⟨fun yes => ?_,compatible_first h⟩
  obtain ⟨i,hi⟩ := hit
  induction i generalizing u v f with
  | zero =>
    have e := h 0
    rw [one]
    change accepts (f 0) (f 1) (reads u v z) at e
    change reads u v z ≠ [] at hi
    cases eq : reads u v z with
    | nil => contradiction
    | cons b w =>
      rw [eq] at e
      exact e.1.symm.trans yes
  | succ i ih =>
    have e := h 0
    rw [one]
    change accepts (f 0) (f 1) (reads u v z) at e
    cases eq : reads u v z with
    | nil =>
      rw [eq] at e
      rw [shift] at hi
      exact ih (later_compatible h) (Eq.trans (Eq.symm e) yes) hi
    | cons b w =>
      rw [eq] at e
      exact e.1.symm.trans yes

/-- The same framed execution principle used for ordinary rectangles. -/
private def view (X : Finset Cell) (s : Start) (t : Nat) : Board :=
  fun q => colors (run X t) (s.tr q)

private theorem realize {X : Finset Cell} {s : Start} {t : Nat} {p : Pose}
    {w : Word} {d : Board} (loc : pose (run X t) = s.frame p)
    (ok : Legal p w (view X s t) d) :
    pose (run X (t+w.length)) = s.frame (stop p w) ∧
      view X s (t+w.length) = d ∧ Reads X s t p w := by
  induction w generalizing p t with
  | nil => exact ⟨loc,funext ok,fun j h => by simp at h⟩
  | cons b w ih =>
    obtain ⟨read,tail⟩ := (legal_cons ..).mp ok
    have now : colors (run X t) (pose (run X t)).1 = b := by
      rw [loc]
      exact read
    obtain ⟨letterNow,moved,toggled⟩ := one_step _ now
    have pos : pose (run X (t+1)) = s.frame (advance p b) := by
      rw [run,moved,loc,Start.motion]
    have board : view X s (t+1) = Corner.flip (view X s t) p.1 := by
      funext z
      have eq : (s.frame p).1 = s.tr z ↔ p.1 = z := s.inj.eq_iff
      simp only [view,run,toggled,loc,Corner.flip,eq]
    rw [← board] at tail
    obtain ⟨finish,colorsEnd,letters⟩ := ih pos tail
    have e : t+(b::w).length = t+1+w.length := by rw [List.length_cons]; omega
    refine ⟨by rw [e]; exact finish,by rw [e]; exact colorsEnd,?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨loc,congrArg some letterNow.symm⟩
    | succ j =>
      rw [show t+(j+1) = t+1+j by omega]
      exact letters _ (Nat.lt_of_succ_lt_succ hj)

def Link (X : Finset Cell) (s : Start) (t u v : Nat) :=
  pose (run X t) = s.frame (start u v nw) ∧
    ∀ z, active u v z → (colors (run X t) (s.tr z) = true ↔ z ∈ marks u v)

theorem Link.next (h : Link X s t u v) (good : Feasible u v) :
    Reads X s t (start u v nw) (circuit u v) ∧
      Link X s (t+(circuit u v).length) (u+1) (v+1) := by
  classical
  choose f hf using good
  let result : Board := fun z => if active u v z then f z 1 else view X s t z
  have legal : Legal (start u v nw) (circuit u v) (view X s t) result := by
    intro z
    by_cases hit : active u v z
    · have eq : view X s t z = f z 0 :=
        Bool.eq_iff_iff.mpr ((h.2 z hit).trans (read_forces (hf z) hit).symm)
      rw [eq,show result z = f z 1 by simp only [result,hit,if_true]]
      simpa only [sequence,reads,Nat.add_zero] using hf z 0
    · have empty : history z (start u v nw) (circuit u v) = [] := by
        by_contra ne
        exact hit ⟨0,by simpa only [sequence,reads,Nat.add_zero] using ne⟩
      rw [empty,accepts]
      simp only [result,hit,if_false]
  obtain ⟨pos,board,letters⟩ := realize h.1 legal
  rw [Period.next] at pos
  refine ⟨letters,pos,?_⟩
  intro z hit
  have now : active u v z := by
    obtain ⟨i,hi⟩ := hit
    exact ⟨i+1,by rw [shift]; exact hi⟩
  change view X s _ z = true ↔ _
  rw [board,show result z = f z 1 by simp only [result,now,if_true]]
  exact read_forces (later_compatible (hf z)) hit

theorem Link.regular {x y : Nat} (h : Link X s t (x+8) (y+8)) : Joined X s t x y := by
  refine ⟨by rw [← start_regular]; exact h.1,?_⟩
  intro z hit
  have active0 : active (x+8) (y+8) z := by
    rw [active,ordinary]
    exact hit
  apply Bool.eq_iff_iff.mpr
  rw [h.2 z active0,regular_marks,Family.marks_spec,← Buffer.reference_color]
  change _ ↔ decide (physical (back x y z) ∈ seed) = true
  rw [decide_eq_true_eq,seed_iff]

theorem Link.later (h : Link X s t u v) (good : Feasible u v) (i : Nat) :
    ∃ d, Link X s d (u+i) (v+i) := by
  induction i with
  | zero => exact ⟨t,h⟩
  | succ i ih =>
    obtain ⟨d,g⟩ := ih
    have consistent (n : Nat) : Feasible (u+n) (v+n) := by
      induction n with
      | zero => exact good
      | succ n ih => exact ih.next
    exact ⟨_,(g.next (consistent i)).2⟩

def frame (u v : Nat) : Start := ⟨(start u v nw).1,0⟩

noncomputable def board (u v : Nat) : Finset Cell :=
  (marks u v).image fun z => physical ((frame u v).tr z)

theorem board_size (u v : Nat) : (board u v).card = (marks u v).card := by
  have inj : Function.Injective (fun z => physical ((frame u v).tr z)) :=
    fun _ _ e => (frame u v).inj (physical_inj e)
  exact Finset.card_image_of_injective _ inj

theorem linked (u v : Nat) : Link (board u v) (frame u v) 0 u v := by
  refine ⟨?_,?_⟩
  · have first : (frame u v).beginPose = start u v nw := by
      rw [frame,initial]
      rfl
    rw [initial_pose,← first,Start.start]
  · intro z _
    simp only [colors,run,decide_eq_true_eq,board,Finset.mem_image]
    exact ⟨fun ⟨q,hq,e⟩ => (frame u v).inj (physical_inj e) ▸ hq,fun h => ⟨z,h,rfl⟩⟩

theorem reaches (h : Feasible u v) :
    ∃ t, Joined (board u v) (frame u v) t u v := by
  obtain ⟨d,g⟩ := (linked u v).later h 8
  exact ⟨d,g.regular⟩

#print axioms reaches
end RectXY.Period
