import RectXYPeriod.Bounds

/-!
Comparison for every corner and connector run. Enlarging a slot adds
one V. Depending on the query cell, align the new run at one of its
ends. The unmatched connector at the other end is then disjoint.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap A B V

variable {a : Axis} {u v : Nat}

theorem block_visit (ok : 2 ≤ axis u v a) (c : Quarter) (z : Cell) :
    history z (start (u+dx a) (v+dy a) c) (block c) =
      history (fold a z) (start u v c) (block c) := by
  rw [start_delta]
  exact same (safe_block ok) z

theorem track_visit (ok : 2 ≤ axis u v a) (c : Quarter) (z : Cell) :
    history z (gate (u+dx a) (v+dy a) c) (track (u+dx a) (v+dy a) c) =
      history (fold a z) (gate u v c) (track u v c) := by
  by_cases grow : lengthens a c
  · by_cases out : near a c z
    · have append : track (u+dx a) (v+dy a) c = track u v c ++ V := by
        rw [track,track,slot_delta,if_pos grow,copies_snoc]
      have missed : history z (stop (gate (u+dx a) (v+dy a) c) (track u v c)) V = [] := by
        by_contra nonempty
        exact (other grow z).mp (safe_rear ok grow z nonempty) out
      rw [append,history_join,missed,List.append_nil,gate_delta,history_slide,on_side out]
    · have prepend : track (u+dx a) (v+dy a) c = V ++ track u v c := by
        rw [track,track,slot_delta,if_pos grow,copies]
      have missed : history z (gate (u+dx a) (v+dy a) c) V = [] := by
        by_contra nonempty
        exact out (safe_front ok grow z nonempty)
      rw [prepend,history_join,missed,List.nil_append,splice a u v c grow,history_slide,
          on_side ((other grow z).mpr out)]
  · have keep : track (u+dx a) (v+dy a) c = track u v c := by
      rw [track,track,slot_delta,if_neg grow]
    rw [keep,gate_delta]
    exact same (safe_track ok grow) z

theorem part_visit (ok : 2 ≤ axis u v a) (c : Quarter) (z : Cell) :
    history z (start (u+dx a) (v+dy a) c) (part (u+dx a) (v+dy a) c) =
      history (fold a z) (start u v c) (part u v c) := by
  rw [part,part,history_join,history_join,corner_end,corner_end,block_visit ok,track_visit ok]

def reads (u v : Nat) (z : Cell) := history z (start u v nw) (circuit u v)

private theorem parts (u v : Nat) (z : Cell) : reads u v z =
    history z (start u v nw) (part u v nw) ++
    (history z (start u v sw) (part u v sw) ++
    (history z (start u v se) (part u v se) ++
     history z (start u v ne) (part u v ne))) := by
  simp only [reads,circuit,history_join,join,finish,nextQ,reduceCtorEq,if_false,if_true]

theorem compare (ok : 2 ≤ axis u v a) (z : Cell) :
    reads (u+dx a) (v+dy a) z = reads u v (fold a z) := by
  rw [parts,parts]
  simp only [part_visit ok]

theorem later (ok : 2 ≤ axis u v a) (i : Nat) (z : Cell) :
    reads (u+dx a+i) (v+dy a+i) z = reads (u+i) (v+i) (fold a z) := by
  have bound : 2 ≤ axis (u+i) (v+i) a := by
    cases a <;> simp only [axis] at * <;> omega
  rw [Nat.add_right_comm u (dx a) i,Nat.add_right_comm v (dy a) i,compare bound]

#print axioms later

end RectXY.Period
