import Isolation.Count

/-!
Translate an observed history and its successor block to the same frame.
The read convention agrees with the growth argument in Suffix.Growth.
-/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 2000000

def readBit (X : Finset Cell) (t : Nat) :=
  colors (run X t) (pose (run X t)).1

def Reads (X : Finset Cell) (t : Nat) : Word → Prop
  | [] => True
  | b :: w => readBit X t = b ∧ Reads X (t+1) w

theorem Reads.legal {X : Finset Cell} {t : Nat} {w : Word}
    (h : Reads X t w) :
    Legal (pose (run X t)) w (colors (run X t)) (colors (run X (t+w.length))) := by
  induction w generalizing t with
  | nil => intro z; exact rfl
  | cons b w ih =>
    rw [Reads] at h
    have next := ih h.2
    obtain ⟨_,moved,toggled⟩ := one_step (run X t) (b:=b) h.1
    rw [show run X (t+1) = step (run X t) from rfl,moved,toggled] at next
    rw [legal_cons,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ⟨h.1,next⟩

theorem Reads.extend {X : Finset Cell} {t : Nat} {w : Word}
    (h : Reads X t w) : Reads X t (w ++ [readBit X (t+w.length)]) := by
  induction w generalizing t with
  | nil => simp [Reads]
  | cons b w ih =>
    rw [Reads] at h
    rw [List.cons_append,Reads,List.length_cons,show t+(w.length+1) = t+1+w.length by omega]
    exact ⟨h.1,ih h.2⟩

def Ending (X : Finset Cell) (t : Nat) (w : Word) : Prop :=
  ∃ u, Reads X u w ∧ u + w.length = t

theorem Ending.trim {X : Finset Cell} {t : Nat} {w : Word}
    (h : Ending X t w) (n : Nat) : Ending X t (w.drop n) := by
  induction w generalizing n with
  | nil => simpa using h
  | cons b w ih =>
    cases n with
    | zero => exact h
    | succ n =>
      obtain ⟨u,read,eq⟩ := h
      rw [Reads] at read
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at eq
      exact ih ⟨u+1,read.2,eq⟩ n

theorem Reads.append {X : Finset Cell} {t : Nat} {u v : Word}
    (h : Reads X t u) (h' : Reads X (t+u.length) v) : Reads X t (u++v) := by
  induction u generalizing t with
  | nil => exact h'
  | cons b u ih =>
    rw [Reads] at h
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at h'
    exact ⟨h.1,ih h.2 h'⟩

theorem Ending.append {X : Finset Cell} {t : Nat} {u v : Word}
    (h : Ending X t u) (h' : Reads X t v) : Ending X (t+v.length) (u++v) := by
  obtain ⟨s,read,rfl⟩ := h
  exact ⟨s,read.append h',by simp [Nat.add_assoc]⟩

theorem Reads.finish {X : Finset Cell} {t : Nat} {w : Word}
    (h : Reads X t w) : pose (run X (t+w.length)) = stop (pose (run X t)) w := by
  induction w generalizing t with
  | nil => rfl
  | cons b w ih =>
    rw [Reads] at h
    have m := (one_step (run X t) (b:=b) h.1).2.1
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add,ih h.2]
    rw [show run X (t+1) = step (run X t) from rfl,m,stop]

theorem aligned {X : Finset Cell} {t : Nat} {u v : Word}
    (h : Ending X t u) (h' : Reads X t v) :
    ∃ s, (Data.mk u v).fits (view s (run X t).black)
                            (view s (run X (t+v.length)).black) := by
  obtain ⟨r,read,rfl⟩ := h
  let s := run X r
  refine ⟨s,?_⟩
  intro z
  let cell := paper (world s z)
  have a := read.legal cell
  have b := h'.legal cell
  have hp : history cell (pose s) u = history z north u := history_frame s z u
  have hs : history cell (pose (run X (r+u.length))) v =
      history z (stop north u) v := by
    have g := history_frame s z (u++v)
    rw [history_join,history_join,history_frame] at g
    rw [read.finish]
    exact List.append_cancel_left g
  change accepts _ _ (history cell (pose s) u) at a
  rw [hp] at a
  rw [hs] at b
  refine ⟨colors s cell,?_,?_⟩
  · simpa only [colors,cell,from_paper,view,Data.past,s] using a
  · simpa only [colors,cell,from_paper,view,Data.now,Data.atStart] using b

def alternating : Word → Bool
  | [] => true
  | [_] => true
  | b::c::w => (b != c) && alternating (c::w)

private theorem accepts_alternating {a b : Bool} {w : Word} (h : accepts a b w) :
    alternating w = true := by
  induction w generalizing a with
  | nil => rfl
  | cons c w ih =>
    cases w with
    | nil => rfl
    | cons d w =>
      rw [accepts] at h
      have e := ih h.2
      rw [accepts] at h
      rw [alternating,e,← h.2.1,← h.1]
      cases a <;> rfl

theorem Ending.consistent {X : Finset Cell} {t : Nat} {w : Word}
    (h : Ending X t w) (z : Cell) : alternating (history z north w) = true := by
  obtain ⟨s,read,_⟩ := h
  rw [← history_frame (run X s)]
  exact accepts_alternating (read.legal _)

#print axioms aligned
end Isolation
