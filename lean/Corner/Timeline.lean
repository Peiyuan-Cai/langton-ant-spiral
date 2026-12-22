import Corner.Motion

/-! §2 and the order of visits in §4. -/
namespace Corner
open Ant Quarter

/-- A string of n connectors takes exactly 32n turns. -/
theorem span (n : Nat) : (copies V n).length = 32*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,List.length_append,lengths_letters.2.2.1,ih]
    omega

/-- The 303+352+303+288+303+288+363+288 split in §2, at lap zero. -/
theorem offsets :
    (side nw 0).length = 655 ∧
    (side nw 0 ++ side sw 0).length = 1246 ∧
    (side nw 0 ++ side sw 0 ++ side se 0).length = 1837 ∧
    (side nw 0 ++ side sw 0 ++ side se 0 ++ A).length = 2200 ∧
    (lane nw 0).length = 352 ∧ (lane ne 0).length = 288 := by
  simp only [side,lane,count,baseCount,block,List.length_append,span,
    lengths_letters.1,lengths_letters.2.1]
  decide +kernel

/-- One extra connector on each side adds 128 turns per lap. -/
theorem duration (k : Nat) : (lap k).length = 2488 + 128*k := by
  rw [four_sides]
  simp only [side,lane,count,baseCount,block,List.length_append,span,
    lengths_letters.1,lengths_letters.2.1]
  omega

def clock (k : Nat) := k * (2424 + 64*k)

/-- The displayed closed form for tₖ. -/
theorem polynomial (k : Nat) : clock k = 64*k^2 + 2424*k := by
  rw [clock,Nat.mul_add,Nat.pow_two,Nat.mul_comm k 2424,Nat.mul_comm k (64*k),
    Nat.mul_assoc,Nat.add_comm]

/-- The interval from tₖ to tₖ₊₁ contains precisely lap k. -/
theorem tick (k : Nat) : clock (k+1) = clock k + (lap k).length := by
  rw [duration,clock,clock,Nat.succ_mul k _,Nat.mul_succ 64 k,
    ← Nat.add_assoc 2424 (64*k),Nat.mul_add k _ 64]
  omega

private theorem sum_one (xs : List Nat) (a : Nat) : (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp
  | cons n xs ih => rw [List.cons_append,List.sum_cons,ih,List.sum_cons,Nat.add_assoc]

/-- The time tₖ is the sum of all the preceding lap lengths. -/
theorem start_sum (k : Nat) :
    clock k = ((List.range k).map (fun i => 2488+128*i)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tick,duration,ih,List.range_succ,List.map_append,List.map_singleton,sum_one]

/-- In particular the start times are unbounded. -/
theorem time_ge (k : Nat) : k ≤ clock k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [tick,duration]; omega

/-- Every t is covered by a lap. -/
theorem covers (t : Nat) : ∃ k j, t = clock k + j ∧ j < (lap k).length := by
  induction t with
  | zero => exact ⟨0,0,rfl,by rw [duration]; decide⟩
  | succ t ih =>
    obtain ⟨k,j,rfl,h⟩ := ih
    by_cases e : j+1 = (lap k).length
    · exact ⟨k+1,0,by rw [tick]; omega,by rw [duration]; omega⟩
    · exact ⟨k,j+1,rfl,by omega⟩

def T (k : Nat) (z : Cell) : Word := history z (entry nw k) (lap k)
def cornerList (c : Quarter) (k : Nat) (z : Cell) :=
  history z (entry c k) (block c)
def runList (c : Quarter) (k : Nat) (z : Cell) :=
  history z (beginRun c k) (lane c k)
def pairList (c : Quarter) (k : Nat) (z : Cell) := cornerList c k z ++ runList c k z

/-- All eight lists occur in their original chronological order. In
particular at the northwest, the west run comes right after B and
the north run stays last. We do not cyclically permute a visit list. -/
theorem chronological (k : Nat) (z : Cell) : T k z =
    pairList nw k z ++ pairList sw k z ++ pairList se k z ++ pairList ne k z := by
  rw [T,four_sides,history_join,history_join,history_join]
  simp only [stop_join,side_end,endRun,nextQ,reduceCtorEq,if_false]
  simp only [side,history_join,cornerList,pairList,runList,beginRun]

#print axioms span
#print axioms offsets
#print axioms duration
#print axioms polynomial
#print axioms tick
#print axioms start_sum
#print axioms time_ge
#print axioms covers
#print axioms chronological
end Corner
