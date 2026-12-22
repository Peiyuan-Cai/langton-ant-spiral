import RectXY.Basic

/-!
Use ordinary lap y for the vertical sides and ordinary lap x for the
horizontal sides. Signed translations move their endpoints to a common
rectangle. The ordered lists at all sites are projected directly to lap
zero of the original spiral, for every pair of nonnegative x and y.
-/
namespace RectXY
open Ant Corner Quarter SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap firstData B A V

private def index (x y : Nat) : Quarter → Nat
  | nw | se => y
  | sw | ne => x

private def offset (x y : Nat) : Quarter → Cell
  | nw => (2*((y : Int)-x),0)
  | sw => (0,2*((x : Int)-y))
  | se => (2*((x : Int)-y),0)
  | ne => (0,2*((y : Int)-x))

private def launch (x y : Nat) (c : Quarter) : Pose :=
  slide (offset x y c) (entry c (index x y c))

private theorem start_at (x y : Nat) : target x y = launch x y nw := by
  simp only [target,launch,offset,entry,index,slide,plus,Prod.mk.injEq,eq_self_iff_true,and_true,true_and]
  omega

private theorem joins (x y : Nat) (c : Quarter) :
    stop (launch x y c) (side c (index x y c)) =
      launch (if c = ne then x+1 else x) (if c = ne then y+1 else y) (nextQ c) := by
  rw [launch,stop_slide,side_end]
  cases c <;>
    simp only [launch,offset,index,endRun,entry,slide,plus,nextQ,Prod.mk.injEq,eq_self_iff_true,and_true,true_and,
      reduceCtorEq,if_false,if_true] <;> omega

private theorem side_history (c : Quarter) (n : Nat) (z : Cell) :
    history z (entry c n) (side c n) = pairList c n z := by
  rw [side,history_join]
  rfl

private theorem to_zero (c : Quarter) (n : Nat) (z : Cell) :
    pairList c n z = pairList c 0 (rewind n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pairList,corner_match,run_match]
    exact ih _

private theorem clearance (c : Quarter) (z : Cell) (hit : pairList c 0 z ≠ []) :
    half c z = true := by
  by_cases seen : cornerList c 0 z = []
  · have laneHit : runList c 0 z ≠ [] := by
      intro absent
      apply hit
      rw [pairList,seen,absent,List.nil_append]
    exact run_bound c 0 (count c 0) z laneHit
  · have h := (neighbors c 0).1 z seen
    cases c <;> simp only [deep,half,decide_eq_true_eq] at h ⊢ <;> omega

/-- For any site that could be read on a base side, the complete
preimage agrees under both descriptions of the enlarged side. -/
private theorem preimage (x y : Nat) (c : Quarter) (z q : Cell) (h : half c q = true) :
    rewind (index x y c) (minus (offset x y c) z) = q ↔ back x y z = q := by
  rw [rewind_xy,back,Prod.ext_iff,Prod.ext_iff]
  cases c with
  | nw =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.1) (by omega),if_pos (show q.1 < 0 by omega)]
    omega
  | sw =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.2) (by omega),if_pos (show q.2 < 0 by omega)]
    omega
  | se =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.1) (by omega),if_neg (show ¬ q.1 < 0 by omega)]
    omega
  | ne =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.2) (by omega),if_neg (show ¬ q.2 < 0 by omega)]
    omega

private theorem single_side (x y : Nat) (c : Quarter) (z : Cell) :
    history z (launch x y c) (side c (index x y c)) = pairList c 0 (back x y z) := by
  rw [launch,history_slide,side_history,to_zero]
  let a := rewind (index x y c) (minus (offset x y c) z)
  let b := back x y z
  by_cases eq : a = b
  · exact congrArg (pairList c 0) eq
  have left : pairList c 0 a = [] := by
    by_contra hit
    exact eq ((preimage x y c z a (clearance c a hit)).mp rfl).symm
  have right : pairList c 0 b = [] := by
    by_contra hit
    exact eq ((preimage x y c z b (clearance c b hit)).mpr rfl)
  exact left.trans right.symm

private theorem pieces (x y : Nat) : word x y =
    side nw (index x y nw) ++ side sw (index x y sw) ++
    side se (index x y se) ++ side ne (index x y ne) := rfl

theorem finish (x y : Nat) :
    stop (target x y) (word x y) = target (x+1) (y+1) := by
  rw [pieces,start_at,start_at]
  simp only [stop_join,joins,nextQ,reduceCtorEq,if_false,if_true]

/-- Ordered read histories, including empty lists and repeated visits. -/
theorem history_project (x y : Nat) (z : Cell) :
    history z (target x y) (word x y) = T 0 (back x y z) := by
  rw [pieces,start_at,history_join,history_join,history_join,chronological]
  simp only [stop_join,joins,nextQ,reduceCtorEq,if_false,if_true,single_side]

theorem duration (x y : Nat) : (word x y).length = 2488 + 64*x + 64*y := by
  simp only [word,side,lane,count,baseCount,block,List.length_append,span,
    lengths_letters.1,lengths_letters.2.1]
  omega

#print axioms finish
#print axioms history_project

end RectXY
