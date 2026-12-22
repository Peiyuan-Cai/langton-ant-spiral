import Corner.Timeline

/-!
First half of Lemma 2. Run identities are valid at arbitrary query
squares, before any restriction to a quarter. One connector remains
at the far end in each comparison.
-/
namespace Corner
open Ant Quarter

def lastStart (c : Quarter) (k : Nat) : Pose :=
  stop (beginRun c k) (copies V (count c k - 1))

/-- The final V in the north run ends at the next lap's start.
The same corner translation therefore aligns both ends of the lap. -/
theorem northwest (k : Nat) :
    endRun ne k = entry nw (k+1) ∧
    endRun ne (k+1) = slide (shift nw) (endRun ne k) := ⟨rfl,end_shift ne k⟩

/-- The last connector in this very lap finishes at the advertised endpoint. -/
theorem last_end (c : Quarter) (k : Nat) :
    stop (lastStart c k) V = endRun c k := by
  have pos : 0 < count c k := by cases c <;> simp only [count,baseCount] <;> omega
  rw [lastStart,← stop_join,← copies_snoc,Nat.sub_add_cancel pos]
  exact arrival c k

/-- The connector just before a corner moves with that corner.
This holds for the northern connector at the end of the same lap. -/
theorem last_shift (c : Quarter) (k : Nat) :
    lastStart c (k+1) = slide (shift (nextQ c)) (lastStart c k) := by
  apply trace_back V
  rw [stop_slide,last_end,last_end,end_shift]

/-- Trace the two incoming runs backwards from the common endpoint.
After one extra initial V the longer run has exactly the translated
starting pose of the shorter one. -/
theorem backward (c : Quarter) (k : Nat) :
    stop (beginRun c (k+1)) V = slide (shift (nextQ c)) (beginRun c k) := by
  apply trace_back (lane c k)
  rw [← stop_join,← lane_head,arrival,stop_slide,arrival,end_shift]

/-- Forward comparison from any corner matches all but the new last V. -/
theorem outgoing (c : Quarter) (k : Nat) (z : Cell) :
    runList c (k+1) z = runList c k (minus (shift c) z) ++
      history z (lastStart c (k+1)) V := by
  unfold runList
  rw [lane_tail,history_join]
  have eq : stop (beginRun c (k+1)) (lane c k) = lastStart c (k+1) := by
    rw [lastStart, count, show baseCount c + (k+1) - 1 = count c k by unfold count; omega]
    rfl
  rw [eq,begin_shift,history_slide]

/-- Backward comparison matches the suffix in its original time order.
Only the first V, near the preceding corner, is extra. -/
theorem incoming (c : Quarter) (k : Nat) (z : Cell) :
    runList c (k+1) z = history z (beginRun c (k+1)) V ++
      runList c k (minus (shift (nextQ c)) z) := by
  unfold runList
  rw [lane_head,history_join,backward,history_slide]

/-- The middle block matches without any deletion. -/
theorem middle (c : Quarter) (k : Nat) (z : Cell) :
    cornerList c (k+1) z = cornerList c k (minus (shift c) z) := by
  unfold cornerList
  rw [entry_shift,history_slide]

/-- Figure 4. The initial eleven western connectors are a suffix on
lap 1 and the initial nine southern connectors are a prefix.
The southwest corner lies in between with the same slide. -/
theorem lower_left (z : Cell) :
    runList nw 1 z = history z (beginRun nw 1) V ++ runList nw 0 (minus (-2,-2) z) ∧
    cornerList sw 1 z = cornerList sw 0 (minus (-2,-2) z) ∧
    runList sw 1 z = runList sw 0 (minus (-2,-2) z) ++ history z (lastStart sw 1) V :=
  ⟨incoming nw 0 z,middle sw 0 z,outgoing sw 0 z⟩

#print axioms northwest
#print axioms last_end
#print axioms last_shift
#print axioms backward
#print axioms outgoing
#print axioms incoming
#print axioms middle
#print axioms lower_left
end Corner
