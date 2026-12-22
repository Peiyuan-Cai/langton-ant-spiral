import RectXYPeriod.Demand

/-!
Consistency is checked at one site at a time. It is reflected as
well as preserved by enlargement, because each fold is surjective.
The saturated pair (2,2) inherits consistency directly from (8,8).
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 1200000
attribute [local irreducible] seed lap word A B V reads marks

def Compatible (s : Nat → Word) (f : Nat → Bool) :=
  ∀ i, accepts (f i) (f (i+1)) (s i)
def Feasible (u v : Nat) := ∀ z, ∃ f, Compatible (sequence u v z) f

variable {u v : Nat} {a : Axis} {z : Cell}

theorem compatible_first {s : Nat → Word} {f : Nat → Bool}
    (good : Compatible s f) (h : firstBlack s) : f 0 = true := by
  obtain ⟨i,w,hit,empty⟩ := h
  have same (n : Nat) (hn : n ≤ i) : f 0 = f n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := good n
      rw [empty n (by omega)] at e
      exact (ih (by omega)).trans e
  have e := good i
  rw [hit] at e
  exact (same i (by omega)).trans e.1

theorem later_compatible {f : Nat → Bool} (h : Compatible (sequence u v z) f) :
    Compatible (sequence (u+1) (v+1) z) (fun i => f (i+1)) := by
  intro i
  rw [← shift]
  exact h (i+1)

theorem Feasible.next (h : Feasible u v) : Feasible (u+1) (v+1) := by
  intro q
  obtain ⟨f,hf⟩ := h q
  exact ⟨_,later_compatible hf⟩

theorem feasible_regular (x y : Nat) : Feasible (x+8) (y+8) := by
  intro q
  rw [ordinary]
  exact ⟨fun i => color i (back x y q),fun i => (follows i).localReads _⟩

theorem feasible_iff (u v : Nat) : Feasible u v ↔ Feasible (cap u) (cap v) := by
  have e (q : Cell) : sequence u v q = sequence (cap u) (cap v) (project u v q) :=
    funext (fun i => reduce u v i q)
  constructor
  · intro h q
    obtain ⟨p,rfl⟩ := onto u v q
    rw [← e]
    exact h p
  · intro h q
    rw [e]
    exact h _

theorem feasible (hu : 2 ≤ u) (hv : 2 ≤ v) : Feasible u v := by
  rw [feasible_iff,show cap u = cap (0+8) by unfold cap; omega,
    show cap v = cap (0+8) by unfold cap; omega]
  exact (feasible_iff _ _).mp (feasible_regular 0 0)

/-- Only eight base pairs remain once the ordinary family is available. -/
theorem feasible_of_eight
    (base : ∀ i j, i ≤ 2 → j ≤ 2 → i+j < 4 → Feasible i j) (u v : Nat) :
    Feasible u v := by
  rw [feasible_iff]
  by_cases h : cap u + cap v < 4
  · exact base _ _ (bound _) (bound _) h
  · have x := bound u
    have y := bound v
    exact feasible (by omega) (by omega)

theorem Feasible.valid (h : Feasible u v) :
    Optimal.Valid (start u v nw) (circuit u v) (marks (u+1) (v+1)) := by
  choose f hf using h
  have ok : Legal (start u v nw) (circuit u v) (fun z => f z 0) (fun z => f z 1) :=
    fun q => by simpa only [sequence,reads,Nat.add_zero] using hf q 0
  apply (Optimal.Valid.of_legal ok ?_).1
  intro q hit
  exact compatible_first (later_compatible (hf q)) ((marked _ _ q).mp hit)

#print axioms feasible
#print axioms Feasible.valid
end RectXY.Period
