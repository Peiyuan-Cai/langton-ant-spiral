import RectXYPeriod.Affine
import RectXYPeriod.Feasible

/-!
Demand at a corner phase, including the whole future after the corner.
A corner suffix retains the same comparison as the full block. Its
terminal set has already been projected through all later sides.
-/
namespace RectXY.Period
open Ant Corner Quarter
open RectXY.Optimal (need stage need_mem need_append stage_left Valid)
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] seed lap word A B V reads marks

def preceding (u v : Nat) (c : Quarter) (X : Finset Cell) :=
  need (start u v c) (part u v c) X

noncomputable def terminal (u v : Nat) : Quarter → Finset Cell
  | ne => marks (u+1) (v+1)
  | se => preceding u v ne (marks (u+1) (v+1))
  | sw => preceding u v se (preceding u v ne (marks (u+1) (v+1)))
  | nw => preceding u v sw (preceding u v se (preceding u v ne (marks (u+1) (v+1))))

noncomputable def profile (u v : Nat) (c : Quarter) (j : Nat) :=
  stage (start u v c) (part u v c) (terminal u v c) j

variable {u v : Nat} {a : Axis}

theorem Feasible.parts (h : Feasible u v) (c : Quarter) :
    Valid (start u v c) (part u v c) (terminal u v c) := by
  have whole := h.valid
  rw [circuit] at whole
  obtain ⟨b,r⟩ := whole.split
  rw [join] at r
  change Valid (start u v sw) _ _ at r
  obtain ⟨s,r⟩ := r.split
  rw [join] at r
  change Valid (start u v se) _ _ at r
  obtain ⟨t,e⟩ := r.split
  rw [join] at e
  simp only [need_append,stop_join,join,finish,nextQ,reduceCtorEq,if_false] at b s t
  cases c
  · exact b
  · exact s
  · exact t
  · exact e

theorem suffix_visit (ok : 2 ≤ axis u v a) (c : Quarter) (j : Nat) (z : Cell) :
    history z (stop (start (u+dx a) (v+dy a) c) ((block c).take j)) ((block c).drop j) =
      history (fold a z) (stop (start u v c) ((block c).take j)) ((block c).drop j) := by
  rw [start_delta,stop_slide]
  apply same (c:=c)
  intro q hit
  apply safe_block ok
  have e := history_join q (start u v c) ((block c).take j) ((block c).drop j)
  rw [List.take_append_drop] at e
  rw [e]
  intro bad
  exact hit (List.append_eq_nil_iff.mp bad).2

theorem expanded_need {p q : Pose} {w r : Word} (X : Finset Cell)
    (hist : ∀ z, history z p w = history (fold a z) q r) :
    need p w (expand a X) = expand a (need q r X) := by
  ext z
  rw [expand_spec,need_mem,need_mem,hist]
  cases history (fold a z) q r with
  | nil => exact expand_spec _ _ _
  | cons _ _ => exact Iff.rfl

theorem preceding_expand (ok : 2 ≤ axis u v a) (c : Quarter) (X : Finset Cell) :
    preceding (u+dx a) (v+dy a) c (expand a X) = expand a (preceding u v c X) :=
  expanded_need _ (part_visit ok c)

theorem terminal_expand (c : Quarter) : Expands (fun u v => terminal u v c) := by
  intro u v a h
  cases c <;> simp only [terminal,next_enlarged h,preceding_expand h]

theorem profile_expand (c : Quarter) {j : Nat} (hj : j ≤ (block c).length) :
    Expands (fun u v => profile u v c j) := by
  intro u v a h
  have t : terminal (u+dx a) (v+dy a) c = expand a (terminal u v c) := terminal_expand c h
  dsimp only [profile]
  rw [part,part,stage_left hj,stage_left hj,t,corner_end,corner_end,
    expanded_need _ (track_visit h c)]
  exact expanded_need _ (suffix_visit h c j)

noncomputable def phase (u v j : Nat) :=
  stage (start u v nw) (circuit u v) (marks (u+1) (v+1)) j

theorem phase_first (u v : Nat) {j : Nat} (hj : j ≤ B.length) :
    phase u v j = profile u v nw j := by
  have h : j ≤ (part u v nw).length := by
    rw [part,List.length_append]
    exact hj.trans (Nat.le_add_right _ _)
  rw [phase,circuit,stage_left h]
  simp only [need_append,stop_join,join,finish,nextQ,reduceCtorEq,if_false]
  rfl

#print axioms profile_expand
#print axioms phase_first
end RectXY.Period
