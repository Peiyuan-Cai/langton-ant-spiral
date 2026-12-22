import RectXYDistinct

/-!
A complete classification of common infinite turn suffixes for
rectangular spirals. The difference x-y determines the suffix class.
At specified positions after the two joins, equality additionally
requires alignment of the absolute phases.
-/
namespace RectXY
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] seed lap word A B V

def CommonTail (X Y : Finset Cell) : Prop :=
  ∃ a b : Nat, ∀ j, turn (run X (a+j)) = turn (run Y (b+j))

variable {X Y Z : Finset Cell} {s r : Start} {t u x y v w a b : Nat}

theorem CommonTail.refl (X : Finset Cell) : CommonTail X X :=
  ⟨0,0,fun _ => rfl⟩

theorem CommonTail.symm (h : CommonTail X Y) : CommonTail Y X := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨b,a,fun j => (e j).symm⟩

theorem CommonTail.trans (h : CommonTail X Y) (g : CommonTail Y Z) :
    CommonTail X Z := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨c,d,f⟩ := g
  refine ⟨a+c,d+b,fun j => ?_⟩
  rw [Nat.add_assoc,Nat.add_assoc,e,show b+(c+j) = c+(b+j) by omega,f]

/-- Matching the lap parameters is enough, independent of the
physical poses or any marks outside the remaining walk. -/
theorem Joined.agree (h : Joined X s t x y) (g : Joined Y r u x y) (i : Nat) :
    turn (run X (t+i)) = turn (run Y (u+i)) := by
  induction i using Nat.strong_induction_on generalizing t u x y with
  | h i ih =>
    by_cases early : i < (word x y).length
    · exact Option.some.inj ((h.next.1 i early).2.symm.trans (g.next.1 i early).2)
    · let j := i-(word x y).length
      have small : j < i := by unfold j; rw [duration] at early ⊢; omega
      have result := ih j small h.next.2 g.next.2
      rwa [show t+(word x y).length+j=t+i by unfold j; omega,
           show u+(word x y).length+j=u+i by unfold j; omega] at result

private theorem ascend (h : Joined X s t x y) (g : Joined Y r u v w)
    (later : u ≤ b) (le : x ≤ v) (shape : (x : Int)-y = (v : Int)-w)
    (clock : a+u+phase x y = b+t+phase v w) :
    ∀ j, turn (run X (a+j)) = turn (run Y (b+j)) := by
  let k := v-x
  have horiz : x+k = v := by unfold k; omega
  have vert : y+k = w := by unfold k; omega
  have current := h.later k
  have align := time_phase t x y k
  rw [horiz,vert] at current align
  intro j
  have eq := current.agree g (b-u+j)
  rwa [show time t x y k + (b-u+j) = a+j by omega,
    show u+(b-u+j)=b+j by omega] at eq

/-- A complete test at specified offsets after both joins. -/
theorem Joined.match_iff (h : Joined X s t x y) (g : Joined Y r u v w)
    (ha : t ≤ a) (hb : u ≤ b) :
    (∀ j, turn (run X (a+j)) = turn (run Y (b+j))) ↔
      (x : Int)-y = (v : Int)-w ∧ a+u+phase x y = b+t+phase v w := by
  refine ⟨rigidity h g,?_⟩
  rintro ⟨shape,clock⟩
  rcases Nat.le_total x v with le|le
  · exact ascend h g hb le shape clock
  · exact fun j => (ascend g h ha le shape.symm clock.symm j).symm

/-- The offsets here are unrestricted. Even a common suffix starting
before both joins forces the same signed difference. -/
theorem Joined.common_iff (h : Joined X s t x y) (g : Joined Y r u v w) :
    CommonTail X Y ↔ (x : Int)-y = (v : Int)-w := by
  constructor
  · rintro ⟨_,_,same⟩
    exact (rigidity h g same).1
  · intro eq
    have right := g.later x
    rw [Nat.add_comm v x,show w+x = y+v by omega] at right
    exact ⟨_,_,(h.later v).agree right⟩

#print axioms Joined.common_iff
#print axioms Joined.match_iff
end RectXY
