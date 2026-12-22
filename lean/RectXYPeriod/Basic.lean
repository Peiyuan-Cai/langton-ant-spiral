import RectXYFrontier

/-!
Signed rectangles, with natural parameters u = x+8 and v = y+8.
Thus zero is the smallest legal value on each axis. The geometric
proof below uses no assumption on the colors read by a prescribed path.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap A B V

def drift (u v : Nat) : Quarter → Cell
  | nw => (16 - 2*(u : Int), 2*(v : Int) - 16)
  | sw => (16 - 2*(u : Int), 16 - 2*(v : Int))
  | se => (2*(u : Int) - 16, 16 - 2*(v : Int))
  | ne => (2*(u : Int) - 16, 2*(v : Int) - 16)

def start (u v : Nat) (c : Quarter) := slide (drift u v c) (entry c 0)
def gate (u v : Nat) (c : Quarter) := slide (drift u v c) (beginRun c 0)

def slots (u v : Nat) : Quarter → Nat
  | nw => v+3
  | sw | ne => u+1
  | se => v+1

def track (u v : Nat) (c : Quarter) := copies V (slots u v c)
def part (u v : Nat) (c : Quarter) := block c ++ track u v c

def circuit (u v : Nat) :=
  part u v nw ++ (part u v sw ++ (part u v se ++ part u v ne))

theorem as_grammar (u v : Nat) :
    circuit u v = Frontier.grammar (u+1) (v+1) := rfl

theorem initial (u v : Nat) :
    start u v nw = ((8 - 2*(u : Int),24 + 2*(v : Int)),(0,1)) := by
  simp only [start,entry,drift,slide,plus,Prod.mk.injEq,eq_self_iff_true,and_true]
  omega

theorem corner_end (u v : Nat) (c : Quarter) :
    stop (start u v c) (block c) = gate u v c := by
  rw [start,stop_slide]
  rfl

theorem first_end (u v : Nat) (c : Quarter) :
    stop (gate u v c) V = slide (along c) (gate u v c) := by
  rw [gate,stop_slide,single,slide_order]

private def steps (c : Quarter) (n : Nat) : Cell :=
  ((n : Int)*(along c).1,(n : Int)*(along c).2)

theorem repeated (u v : Nat) (c : Quarter) (n : Nat) :
    stop (gate u v c) (copies V n) = slide (steps c n) (gate u v c) := by
  induction n with
  | zero => simp [copies,stop,slide,steps,plus]
  | succ n ih =>
    rw [copies,stop_join,first_end,stop_slide,ih]
    clear ih
    simp only [steps,slide,plus,Int.ofNat_succ,Int.add_mul,Int.one_mul,
      Prod.mk.injEq,eq_self_iff_true,and_true]
    omega

def finish (u v : Nat) (c : Quarter) :=
  start (if c = ne then u+1 else u) (if c = ne then v+1 else v) (nextQ c)

theorem transfer (u v : Nat) (c : Quarter) :
    stop (gate u v c) (track u v c) = finish u v c := by
  rw [track,repeated]
  cases c <;> simp only [finish,gate,start,slots,steps,along,entry,drift,nextQ,
    beginnings.1,beginnings.2.1,beginnings.2.2.1,beginnings.2.2.2,
    slide,plus,reduceCtorEq,if_false,if_true,Prod.mk.injEq,eq_self_iff_true,and_true]
    <;> omega

theorem join (u v : Nat) (c : Quarter) :
    stop (start u v c) (part u v c) = finish u v c := by
  rw [part,stop_join,corner_end,transfer]

theorem next (u v : Nat) :
    stop (start u v nw) (circuit u v) = start (u+1) (v+1) nw := by
  simp only [circuit,stop_join,join,finish,nextQ,reduceCtorEq,if_false,if_true]

inductive Axis where
  | x | y
  deriving DecidableEq, Repr

def dx : Axis → Nat | .x => 1 | .y => 0
def dy : Axis → Nat | .x => 0 | .y => 1

def axis (u v : Nat) : Axis → Nat | .x => u | .y => v
def lengthens (a : Axis) (c : Quarter) : Bool :=
  if c = nw ∨ c = se then a == .y else a == .x

def move : Axis → Quarter → Cell
  | .x, nw | .x, sw => (-2,0)
  | .x, se | .x, ne => (2,0)
  | .y, nw | .y, ne => (0,2)
  | .y, sw | .y, se => (0,-2)

theorem slot_delta (a : Axis) (u v : Nat) (c : Quarter) :
    slots (u+dx a) (v+dy a) c =
      if lengthens a c then slots u v c + 1 else slots u v c := by
  cases a <;> cases c <;> simp [slots,dx,dy,lengthens]

theorem start_delta (a : Axis) (u v : Nat) (c : Quarter) :
    start (u+dx a) (v+dy a) c = slide (move a c) (start u v c) := by
  cases a <;> cases c <;> simp only [start,drift,move,dx,dy,slide,plus,
    Prod.mk.injEq,eq_self_iff_true,and_true] <;> omega

theorem gate_delta (a : Axis) (u v : Nat) (c : Quarter) :
    gate (u+dx a) (v+dy a) c = slide (move a c) (gate u v c) := by
  rw [← corner_end,start_delta,stop_slide,corner_end]

theorem finish_delta (a : Axis) (u v : Nat) (c : Quarter) :
    finish (u+dx a) (v+dy a) c = slide (move a (nextQ c)) (finish u v c) := by
  cases c <;> simp only [finish,reduceCtorEq,if_false,if_true,Nat.add_right_comm u (dx a) 1,
    Nat.add_right_comm v (dy a) 1,start_delta]

theorem splice (a : Axis) (u v : Nat) (c : Quarter) (h : lengthens a c) :
    stop (gate (u+dx a) (v+dy a) c) V = slide (move a (nextQ c)) (gate u v c) := by
  apply trace_back (track u v c)
  rw [← stop_join,stop_slide,transfer,← finish_delta]
  have e : V ++ track u v c = track (u+dx a) (v+dy a) c := by
    rw [track,track,slot_delta,if_pos h,copies]
  rw [e,transfer]

theorem tail (a : Axis) (u v : Nat) (c : Quarter) (h : lengthens a c) :
    stop (gate (u+dx a) (v+dy a) c) (track u v c) =
      slide (drift (u+dx a) (v+dy a) (nextQ c)) (lastStart c 0) := by
  apply trace_back V
  rw [← stop_join,stop_slide,last_end]
  have e : track u v c ++ V = track (u+dx a) (v+dy a) c := by
    rw [track,track,slot_delta,if_pos h,copies_snoc]
  rw [e,transfer]
  cases c <;> simp only [finish,start,endRun,entry,nextQ,reduceCtorEq,if_true,if_false,
    slide,plus,drift,Prod.mk.injEq,eq_self_iff_true,and_true]
  omega

#print axioms next

end RectXY.Period
