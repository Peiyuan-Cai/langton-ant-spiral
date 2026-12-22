import Challenge
import Mathlib.Data.Finset.Card

/-!
The ant of Challenge.lean in the coordinates of Appendix A.
A pose is a position and the direction of arrival, before the turn.
Throughout this proof true means black for a color and left for a turn.
-/

namespace Corner
open Ant

abbrev Pose := Cell × Cell
abbrev Word := List Bool
abbrev Board := Cell → Bool

def origin : Pose := ((-8,40),(0,1))
def physical (z : Cell) : Cell := (z.1+8, z.2-40)
def paper (p : Cell) : Cell := (p.1-8, p.2+40)
def pose (s : State) : Pose := (paper s.pos, e s.heading)
def colors (s : State) : Board := fun z => decide (physical z ∈ s.black)
def letter (b : Bool) := if b then 'L' else 'R'
def spin (b : Bool) (d : Cell) : Cell := if b then (-d.2,d.1) else (d.2,-d.1)
def advance (p : Pose) (b : Bool) : Pose :=
  let d := spin b p.2
  ((p.1.1 + d.1, p.1.2 + d.2), d)
def flip (c : Board) (z : Cell) : Board := fun q => if z = q then !(c q) else c q

/-- Translating by (8,−40) identifies the entire paper grid with ℤ². -/
@[simp] theorem from_paper (p : Cell) : physical (paper p) = p := by simp [physical,paper]

/-- The inverse translation also cancels on the entire paper grid. -/
@[simp] theorem to_paper (p : Cell) : paper (physical p) = p := by simp [physical,paper]

/-- The change of coordinates identifies no two cells. -/
theorem physical_inj : Function.Injective physical := fun p q h => by
  simpa only [to_paper] using congrArg paper h

/-- The hypothesis of starting at the origin facing north is exactly the marked pose. -/
theorem initial_pose (B₀ : Finset Cell) : pose (run B₀ 0) = origin := by rfl

private theorem rotation : ∀ b : Bool, ∀ d : Fin 4,
    spin b (e d) = e (if b then d-1 else d+1) := by decide +kernel

/-- A prescribed bit equal to the current color yields precisely a(t), the
rotated step and the one flipped square in the problem's transition. -/
theorem one_step (s : State) {b : Bool} (h : colors s (pose s).1 = b) :
    turn s = letter b ∧ pose (step s) = advance (pose s) b ∧
    colors (step s) = flip (colors s) (pose s).1 := by
  subst b
  simp only [turn,letter,pose,colors,from_paper,advance,rotation,decide_eq_true_eq,
    step,eq_self_iff_true,true_and]
  constructor
  · simp only [paper,Prod.mk.injEq,eq_self_iff_true,and_true]
    constructor <;> omega
  · funext z
    have hz : paper s.pos = z ↔ s.pos = physical z := by
      constructor
      · intro g; rw [← g,from_paper]
      · intro g; rw [g,to_paper]
    by_cases m : s.pos ∈ s.black
    · by_cases g : s.pos = physical z
      · simp only [flip,hz,colors,if_pos m,if_pos g]
        simp [← g,m]
      · simp [flip,hz,colors,m,g,Ne.symm g]
    · by_cases g : s.pos = physical z
      · simp only [flip,hz,colors,if_neg m,if_pos g]
        simp [← g,m]
      · simp [flip,hz,colors,m,g,Ne.symm g]

def stop (p : Pose) : Word → Pose
  | [] => p
  | b :: w => stop (advance p b) w

/-- Entries are at the square occupied before turning. The terminal
position alone never counts as a visit. -/
def history (q : Cell) (p : Pose) : Word → Word
  | [] => []
  | b :: w =>
    let tail := history q (advance p b) w
    if p.1 = q then b :: tail else tail

/-- For a single square, every requested letter matches and the last
color is d. In particular an empty list leaves the color unchanged. -/
def accepts (c d : Bool) : Word → Prop
  | [] => c = d
  | b :: w => c = b ∧ accepts (!c) d w

def Legal (p : Pose) (w : Word) (c d : Board) : Prop :=
  ∀ q, accepts (c q) (d q) (history q p w)

/-- Following two successive lists of turns ends at the second endpoint. -/
theorem stop_join (p : Pose) (u v : Word) :
    stop p (u ++ v) = stop (stop p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih (advance p b)

/-- At a fixed square both parts contribute their visits in order, including repeats. -/
theorem history_join (q : Cell) (p : Pose) (u v : Word) :
    history q p (u ++ v) = history q p u ++ history q (stop p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append,history,stop,ih]
    split <;> rfl

/-- The first entry on exactly one list is consumed by this step.
This equivalence connects the independent tests at squares to time order. -/
theorem legal_cons (p : Pose) (b : Bool) (w : Word) (c d : Board) :
    Legal p (b::w) c d ↔
      c p.1 = b ∧ Legal (advance p b) w (flip c p.1) d := by
  constructor
  · intro h
    have here := h p.1
    simp only [history,ite_true,accepts] at here
    refine ⟨here.1, ?_⟩
    intro q
    by_cases e : p.1 = q
    · subst q
      simpa only [flip,ite_true] using here.2
    · simpa only [flip,history,if_neg e] using h q
  · rintro ⟨h,t⟩ q
    by_cases e : p.1 = q
    · subst q
      simp only [history,ite_true,accepts,h,true_and]
      simpa only [flip,ite_true,h] using t p.1
    · simpa only [flip,history,if_neg e] using t q

/-- What the actual ant does from t to t + |w|, including every pre-turn
pose, every letter of a, the final pose and the color at every square. -/
structure Follows (B₀ : Finset Cell) (t : Nat) (p : Pose) (w : Word) (d : Board) : Prop where
  finish : pose (run B₀ (t+w.length)) = stop p w
  board : colors (run B₀ (t+w.length)) = d
  visits : ∀ j : Nat, j < w.length →
    pose (run B₀ (t+j)) = stop p (w.take j) ∧
    (w.map letter)[j]? = some (turn (run B₀ (t+j)))

/-- Page 9. The head of the appropriate list forces the next actual turn.
Induction on the remaining steps proves the entire prescription. -/
theorem execute {B₀ : Finset Cell} {t : Nat} {p : Pose} {w : Word} {d : Board}
    (loc : pose (run B₀ t) = p) (ok : Legal p w (colors (run B₀ t)) d) :
    Follows B₀ t p w d := by
  induction w generalizing t p with
  | nil => exact ⟨loc, funext ok, fun j h => by simp at h⟩
  | cons b w ih =>
    subst p
    obtain ⟨h,todo⟩ := (legal_cons ..).mp ok
    obtain ⟨a,m,c⟩ := one_step _ h
    have rest := ih (t:=t+1) (p:=advance (pose (run B₀ t)) b) m
      (by rw [run,c]; exact todo)
    have e : t+(b::w).length = t+1+w.length := by simp only [List.length_cons]; omega
    refine ⟨?_,?_,?_⟩
    · rw [e,stop]
      exact rest.finish
    · rw [e]
      exact rest.board
    · intro j h'
      cases j with
      | zero => exact ⟨rfl, congrArg some a.symm⟩
      | succ j =>
        rw [show t+(j+1) = t+1+j by omega]
        exact rest.visits _ (Nat.lt_of_succ_lt_succ h')

#print axioms from_paper
#print axioms to_paper
#print axioms physical_inj
#print axioms initial_pose
#print axioms one_step
#print axioms stop_join
#print axioms history_join
#print axioms legal_cons
#print axioms execute
end Corner
