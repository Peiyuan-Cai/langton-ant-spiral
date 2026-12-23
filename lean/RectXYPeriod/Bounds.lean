import RectXYPeriod.Cuts
import RectXYPeriod.Boxes

/-!
The bounds are uniform in the other axis. A fixed-length side remains
strictly off the affected strip. On a lengthened side the first and
last connectors are on opposite sides of the cut.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap A B V

variable {a : Axis} {u v : Nat} {c : Quarter}

theorem safe_block (ok : 2 ≤ axis u v a) (z : Cell)
    (hit : history z (start u v c) (block c) ≠ []) : far a c z := by
  rw [start,history_slide] at hit
  have bound := checked (windows c).1 _ hit
  cases a <;> cases c <;>
    simp only [axis,region,far,low,signed,drift,minus,decide_eq_true_eq,Bool.false_eq_true,
      if_false,if_true] at ok bound ⊢ <;> split <;> omega

theorem safe_track (ok : 2 ≤ axis u v a) (fixed : ¬ lengthens a c) (z : Cell)
    (hit : history z (gate u v c) (track u v c) ≠ []) : far a c z := by
  rw [gate,track,history_slide] at hit
  have bound := straight c _ _ hit
  cases a <;> cases c <;> simp [lengthens] at fixed <;>
    simp only [axis,wall,far,low,signed,drift,minus,decide_eq_true_eq,Bool.false_eq_true,
      if_false,if_true] at ok bound ⊢ <;> split <;> omega

theorem safe_front (ok : 2 ≤ axis u v a) (grow : lengthens a c) (z : Cell)
    (hit : history z (gate (u+dx a) (v+dy a) c) V ≠ []) : near a c z := by
  rw [gate,history_slide] at hit
  have bound := checked (windows c).2.1 _ hit
  cases a <;> cases c <;> simp [lengthens] at grow <;>
    simp only [axis,front,near,low,signed,drift,minus,dx,dy,decide_eq_true_eq,Bool.false_eq_true,
      if_false,if_true] at ok bound ⊢ <;> split <;> omega

theorem safe_rear (ok : 2 ≤ axis u v a) (grow : lengthens a c) (z : Cell)
    (hit : history z (stop (gate (u+dx a) (v+dy a) c) (track u v c)) V ≠ []) :
    near a (nextQ c) z := by
  rw [tail a u v c grow,history_slide] at hit
  have bound := checked (windows c).2.2 _ hit
  cases a <;> cases c <;> simp [lengthens] at grow <;>
    simp only [axis,rear,near,low,signed,drift,nextQ,minus,dx,dy,decide_eq_true_eq,
      Bool.false_eq_true,if_false,if_true] at ok bound ⊢ <;> split <;> omega

#print axioms safe_block
#print axioms safe_track
#print axioms safe_front
#print axioms safe_rear

end RectXY.Period
