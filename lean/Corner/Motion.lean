import Corner.Record
import Corner.Slide

/-!
§2, Figure 2 and the four arrows on page 3. Each run is named for
the corner at which it starts. In particular ne denotes the north run.
No assertion about the colors after lap 0 is used in the geometry.
-/
namespace Corner
open Ant Quarter

def home : Pose := ((0,0),(0,1))

/-- Figure 2, headings and endpoints from (0,0) facing north.
Each of the three words is taken from the actual first lap. -/
theorem motions :
    stop home B = ((-24,-5),(-1,0)) ∧ stop home A = ((-34,-7),(-1,0)) ∧
    stop home V = ((-4,0),(0,1)) := by
  rw [measured.1,measured.2.1,measured.2.2]
  decide +kernel

/-- For every cardinal heading V restores the heading and advances
four squares to the left of it. -/
theorem connector (z : Cell) (d : Fin 4) :
    stop (z,e d) V = slide (-4*(e d).2,4*(e d).1) (z,e d) := by
  have g : ∀ h : Fin 4, stop ((0,0),e h) V = ((-4*(e h).2,4*(e h).1),e h) := by
    rw [measured.2.2]
    decide +kernel
  have t := stop_slide z ((0,0),e d) V
  rw [g] at t
  simpa [slide,plus,Int.add_comm] using t

def block : Quarter → Word
  | ne => A
  | _ => B

def baseCount : Quarter → Nat
  | nw => 11
  | _ => 9

def count (c : Quarter) (k : Nat) := baseCount c + k
def lane (c : Quarter) (k : Nat) := copies V (count c k)
def side (c : Quarter) (k : Nat) := block c ++ lane c k

/-- The factorization of (1), in chronological order from the northwest. -/
theorem four_sides (k : Nat) :
    lap k = side nw k ++ side sw k ++ side se k ++ side ne k := rfl

def along : Quarter → Cell
  | nw => (0,-4)
  | sw => (4,0)
  | se => (0,4)
  | ne => (-4,0)

/-- The extra connector changes the slide at one corner into the slide
at the next. Specifically (−2,2) + (0,−4) = (−2,−2) in the west. -/
theorem extra (c : Quarter) : plus (along c) (shift c) = shift (nextQ c) := by
  cases c <;> decide +kernel

/-- The changes in the four run displacements sum to zero. -/
theorem cancel : plus (along ne) (plus (along se) (plus (along sw) (along nw))) = (0,0) :=
  by decide +kernel

def entry (c : Quarter) (k : Nat) : Pose :=
  match c with
  | nw => ((-8-2*(k : Int),40+2*(k : Int)),(0,1))
  | sw => ((-32-2*(k : Int),-9-2*(k : Int)),(-1,0))
  | se => ((9+2*(k : Int),-33-2*(k : Int)),(0,-1))
  | ne => ((33+2*(k : Int),8+2*(k : Int)),(1,0))

def beginRun (c : Quarter) (k : Nat) := stop (entry c k) (block c)
def endRun (c : Quarter) (k : Nat) := entry (nextQ c) (if c = ne then k+1 else k)

/-- The same block starts with the same heading two rows and two
columns farther out, in each of the four directions. -/
theorem entry_shift (c : Quarter) (k : Nat) :
    entry c (k+1) = slide (shift c) (entry c k) := by
  cases c <;> simp only [entry,slide,shift,plus,Prod.mk.injEq,eq_self_iff_true,and_true] <;>
    constructor <;> omega

/-- The outgoing run starts with the same slide as the corner. -/
theorem begin_shift (c : Quarter) (k : Nat) :
    beginRun c (k+1) = slide (shift c) (beginRun c k) := by
  rw [beginRun,entry_shift,stop_slide,beginRun]

/-- The finish of a run shifts with the next corner. On the north
side it is the northwest start of lap k+1, including when k=0. -/
theorem end_shift (c : Quarter) (k : Nat) :
    endRun c (k+1) = slide (shift (nextQ c)) (endRun c k) := by
  unfold endRun
  split <;> exact entry_shift _ _

/-- These are the four connector starts on the initial lap. -/
theorem beginnings :
    beginRun nw 0 = ((-32,35),(-1,0)) ∧ beginRun sw 0 = ((-27,-33),(0,-1)) ∧
    beginRun se 0 = ((33,-28),(1,0)) ∧ beginRun ne 0 = ((26,42),(0,1)) := by
  simp only [beginRun,block,measured.1,measured.2.1]
  decide +kernel

private theorem single_zero (c : Quarter) :
    stop (beginRun c 0) V = slide (along c) (beginRun c 0) := by
  cases c <;>
    simp only [beginnings.1,beginnings.2.1,beginnings.2.2.1,beginnings.2.2.2,measured.2.2] <;>
    decide +kernel

/-- Every additional V displaces the head four units along its side.
A run is therefore made of translates of its first connector. -/
theorem single (c : Quarter) (k : Nat) :
    stop (beginRun c k) V = slide (along c) (beginRun c k) := by
  induction k with
  | zero => exact single_zero c
  | succ k ih => rw [begin_shift,stop_slide,ih,slide_order]

/-- One more copy can be placed at either end of a run. -/
theorem copies_snoc (u : Word) (n : Nat) :
    copies u (n+1) = copies u n ++ u := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change u ++ copies u (n+1) = (u ++ copies u n) ++ u
    rw [ih,List.append_assoc]

/-- Longer runs have one extra copy at the start when aligned by their ends. -/
theorem lane_head (c : Quarter) (k : Nat) : lane c (k+1) = V ++ lane c k := rfl

/-- Longer runs have one extra copy at the end when aligned by their starts. -/
theorem lane_tail (c : Quarter) (k : Nat) : lane c (k+1) = lane c k ++ V :=
  copies_snoc V (count c k)

set_option maxRecDepth 20000 in
private theorem arrival_zero (c : Quarter) :
    stop (beginRun c 0) (lane c 0) = endRun c 0 := by
  cases c <;> simp only [beginnings.1,beginnings.2.1,beginnings.2.2.1,
    beginnings.2.2.2,lane,measured.2.2] <;> decide +kernel

/-- Adding a connector in the displacement of the run carries the
old endpoint to the next corner. This proves all the proposed poses. -/
theorem arrival (c : Quarter) (k : Nat) :
    stop (beginRun c k) (lane c k) = endRun c k := by
  induction k with
  | zero => exact arrival_zero c
  | succ k ih =>
    rw [lane_head,stop_join,single,stop_slide,begin_shift,stop_slide,ih,end_shift]
    have compose (p : Pose) :
        slide (along c) (slide (shift c) p) = slide (shift (nextQ c)) p := by
      rw [← extra c]
      simp only [slide,plus,Prod.mk.injEq,eq_self_iff_true,and_true]
      constructor <;> omega
    exact compose _

/-- Each of the four sides is the corner followed by its outgoing run. -/
theorem side_end (c : Quarter) (k : Nat) : stop (entry c k) (side c k) = endRun c k := by
  rw [side,stop_join]
  exact arrival c k

/-- Each lap ends two west and two north of where it began, facing north. -/
theorem finish_lap (k : Nat) : stop (entry nw k) (lap k) = entry nw (k+1) := by
  rw [four_sides,stop_join,stop_join,stop_join,side_end]
  change stop (stop (stop (entry sw k) (side sw k)) (side se k)) (side ne k) = _
  rw [side_end]
  change stop (stop (entry se k) (side se k)) (side ne k) = _
  rw [side_end]
  exact side_end ne k

#print axioms motions
#print axioms connector
#print axioms four_sides
#print axioms extra
#print axioms cancel
#print axioms entry_shift
#print axioms begin_shift
#print axioms end_shift
#print axioms beginnings
#print axioms single
#print axioms copies_snoc
#print axioms lane_head
#print axioms lane_tail
#print axioms arrival
#print axioms side_end
#print axioms finish_lap
end Corner
