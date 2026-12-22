import RectXYPeriod.Reduce
import RectXYOptimal.Lifetime
import RectXYOptimal.Transfer

/-!
The initial color forced by an infinite prescribed trajectory is
black precisely when the first nonempty history starts with L. For
ordinary rectangles this recovers the already certified boards.
-/
namespace RectXY.Period
open Ant Corner Quarter SmallSeed Suffix
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V grid reads

def sequence (u v : Nat) (z : Cell) (i : Nat) := reads (u+i) (v+i) z
def firstBlack (s : Nat → Word) : Prop :=
  ∃ i w, s i = true::w ∧ ∀ j < i, s j = []
def required (u v : Nat) (z : Cell) : Prop := firstBlack (sequence u v z)
def active (u v : Nat) (z : Cell) : Prop := ∃ i, sequence u v z i ≠ []

theorem live {u v : Nat} {z : Cell} (h : required u v z) : active u v z := by
  obtain ⟨i,w,eq,_⟩ := h
  exact ⟨i,by rw [eq]; exact List.cons_ne_nil _ _⟩

theorem shift (u v : Nat) (z : Cell) (i : Nat) :
    sequence u v z (i+1) = sequence (u+1) (v+1) z i := by
  unfold sequence
  rw [show u+(i+1)=u+1+i by omega,show v+(i+1)=v+1+i by omega]

theorem one (u v : Nat) (z : Cell) :
    required u v z ↔
    match reads u v z with
    | [] => required (u+1) (v+1) z
    | b::_ => b = true := by
  have e : sequence u v z 0 = reads u v z := rfl
  cases h : reads u v z with
  | nil =>
    constructor
    · rintro ⟨i,w,hit,empty⟩
      cases i with
      | zero => rw [e,h] at hit; contradiction
      | succ i =>
        rw [shift] at hit
        exact ⟨i,w,hit,fun j lt => by rw [← shift]; exact empty _ (by omega)⟩
    · rintro ⟨i,w,hit,empty⟩
      refine ⟨i+1,w,by rw [shift,hit],?_⟩
      intro j lt
      cases j with
      | zero => exact e.trans h
      | succ j => rw [shift]; exact empty _ (by omega)
  | cons b w =>
    constructor
    · rintro ⟨i,r,hit,empty⟩
      cases i with
      | zero => rw [e,h] at hit; exact (List.cons.inj hit).1
      | succ i => have a := empty 0 (by omega); rw [e,h] at a; contradiction
    · intro left
      change b = true at left
      exact ⟨0,w,by rw [e,h,left],by intro j hj; omega⟩

theorem start_regular (x y : Nat) : start (x+8) (y+8) nw = target x y := by
  rw [initial]
  simp only [target,Prod.mk.injEq,eq_self_iff_true,and_true]
  omega

theorem part_regular (x y : Nat) (c : Quarter) :
    part (x+8) (y+8) c = side c (Optimal.index x y c) := by
  cases c <;> simp only [part,track,slots,side,lane,Corner.count,baseCount,Optimal.index]
    <;> congr 2 <;> omega

theorem circuit_regular (x y : Nat) : circuit (x+8) (y+8) = word x y := by
  simp only [circuit,part_regular,Optimal.index,word,List.append_assoc]

theorem ordinary (x y : Nat) (z : Cell) :
    sequence (x+8) (y+8) z = fun i => T i (back x y z) := by
  funext i
  rw [sequence,Nat.add_right_comm x 8 i,Nat.add_right_comm y 8 i,reads,
    start_regular,circuit_regular,history_later]

private theorem unchanged {i : Nat} {z : Cell} (empty : ∀ j < i, T j z = []) :
    color 0 z = color i z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : accepts (color i z) (color (i+1) z) (T i z) := (follows i).localReads z
    rw [empty i (by omega)] at h
    exact (ih (fun j hj => empty _ (by omega))).trans h

private theorem first_ordinary (z : Cell) : firstBlack (fun i => T i z) ↔ Live 0 z := by
  classical
  constructor
  · rintro ⟨i,w,hit,empty⟩
    have a : accepts (color i z) (color (i+1) z) (T i z) := (follows i).localReads z
    change T i z = true::w at hit
    rw [hit] at a
    exact ⟨(unchanged empty).trans a.1,i,by rw [Nat.zero_add,hit]; exact List.cons_ne_nil _ _⟩
  · rintro ⟨black,seen⟩
    simp only [Nat.zero_add] at seen
    have least (n : Nat) (h : T n z ≠ []) :
        ∃ i, T i z ≠ [] ∧ ∀ j < i, T j z = [] := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases done : ∀ j < n, T j z = []
        · exact ⟨n,h,done⟩
        · push_neg at done
          obtain ⟨j,hj,hit⟩ := done
          exact ih j hj hit
    obtain ⟨i,hit,empty⟩ := seen.elim least
    have a : accepts (color i z) (color (i+1) z) (T i z) := (follows i).localReads z
    cases h : T i z with
    | nil => contradiction
    | cons b w =>
      rw [h] at a
      have e : b = true := a.1.symm.trans ((unchanged empty).symm.trans black)
      exact ⟨i,w,by change T i z = _; rw [h,e],empty⟩

theorem ordinary_required (x y : Nat) (z : Cell) :
    z ∈ Family.marks x y ↔ required (x+8) (y+8) z := by
  rw [required,ordinary,first_ordinary]
  refine ⟨Optimal.live_marks,fun h => ?_⟩
  rw [Family.marks_spec]
  exact (seed_iff _).mp (of_decide_eq_true h.1)

#print axioms ordinary_required
end RectXY.Period
