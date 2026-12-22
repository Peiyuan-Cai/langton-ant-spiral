import Corner.Marked
import Corner.Comparison
import Mathlib.Logic.Function.Iterate

/-! Page 8. Exactness and permanence of the dots. -/
namespace Corner
open Ant Quarter

/-- In either coordinate the partner map moves a coordinate of
absolute value greater than two towards zero by two. It preserves
the interval from −2 to 2. -/
theorem inward (x : Int) :
    (2 < x.natAbs → (shrink x).natAbs + 2 = x.natAbs) ∧
    (x.natAbs ≤ 2 → (shrink x).natAbs ≤ 2) := by
  unfold shrink
  split <;> omega

/-- The j-th entry on the partner chain is the positive iterate j+1.
The original diamond does not count merely by being a diamond. -/
theorem on_trail (n : Nat) (d z : Cell) :
    z ∈ trail n d ↔ ∃ j : Nat, j < n ∧ z = f^[j+1] d := by
  induction n generalizing d with
  | zero => simp [trail]
  | succ n ih =>
    rw [trail,List.mem_cons,ih]
    constructor
    · rintro (e | ⟨j,h,e⟩)
      · exact ⟨0,Nat.zero_lt_succ _,e⟩
      · exact ⟨j+1,Nat.succ_lt_succ h,e⟩
    · rintro ⟨j,h,e⟩
      cases j with
      | zero => exact Or.inl e
      | succ j => exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ h,e⟩

attribute [local irreducible] S D color extraList dots dotList

/-- All and only the points counted have a chain of at most 18
positive partner steps from an observed diamond. -/
theorem short_chain (z : Cell) : z ∈ dots ↔
    ∃ d ∈ D, ∃ j : Nat, j < 18 ∧ z = f^[j+1] d := by
  rw [dots,List.mem_toFinset,dotList,batch]
  simp only [List.mem_flatMap,extras_spec,on_trail]

/-- No positive iterate is missing, and every point counted was generated. -/
theorem exact_dots (z : Cell) :
    z ∈ dots ↔ ∃ d ∈ D, ∃ j : Nat, z = f^[j+1] d := by
  constructor
  · intro h
    obtain ⟨d,hd,j,_,e⟩ := (short_chain z).mp h
    exact ⟨d,hd,j,e⟩
  · rintro ⟨d,hd,j,rfl⟩
    induction j with
    | zero => exact begin_dots d hd
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact next_dot _ ih

/-- All positive iterates lie in the finite square [−50,50]². -/
theorem bounded (d : Cell) (h : d ∈ D) (i : Nat) :
    (f^[i] d).1.natAbs ≤ 50 ∧ (f^[i] d).2.natAbs ≤ 50 := by
  induction i with
  | zero =>
    have yes := (actual_color 1 d).mp ((diamonds d).mp h).1
    rw [first_colors.2,Bits.bit,Bool.and_eq_true,Bits.inside,decide_eq_true_eq] at yes
    exact yes.1
  | succ i ih =>
    have hx := inward (f^[i] d).1
    have hy := inward (f^[i] d).2
    rw [Function.iterate_succ_apply',f]
    omega

/-- With no colors supplied, passing to the next proposed lap
discards every visit at every dot and diamond if the prior lap misses the dots. -/
theorem propagate (k : Nat) (h : ∀ z ∈ dots, T k z = []) :
    ∀ z, z ∈ dots ∨ z ∈ D → T (k+1) z = [] := by
  intro z hz
  rw [comparison]
  exact h _ (hz.elim (next_dot z) (begin_dots z))

/-- Lap 0 misses the entire dot set. Induction preserves this for every lap. -/
theorem dots_missed (k : Nat) : ∀ z ∈ dots, T k z = [] := by
  induction k with
  | zero => exact dots_missed_zero
  | succ k ih => exact fun z h => propagate k ih z (Or.inl h)

/-- Lemma 3. No proposed lap with positive index visits a diamond. -/
theorem lemma3 (k : Nat) (z : Cell) (h : z ∈ D) : T (k+1) z = [] :=
  propagate k (dots_missed k) z (Or.inr h)

#print axioms inward
#print axioms on_trail
#print axioms short_chain
#print axioms exact_dots
#print axioms bounded
#print axioms propagate
#print axioms dots_missed
#print axioms lemma3
end Corner
