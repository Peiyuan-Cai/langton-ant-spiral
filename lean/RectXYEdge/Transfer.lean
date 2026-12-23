import RectXYSigned

/-!
What remains at the eight exceptional pairs. It suffices to check
one strip of a profile when that axis can grow. There is no need to
check a simultaneous expansion, which was proved by extrapolation.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

def Score (u v : Nat) (c : Quarter) (j n : Nat) :=
  475 + 16*(u+v) ≤ n ∧
  (j = 0 → 476 + 16*(u+v) ≤ n) ∧
  (c = nw → j = 0 → n = 485 + 16*(u+v)) ∧
  (c = nw → j = 89 → n = 475 + 16*(u+v))

instance (u v : Nat) (c : Quarter) (j n : Nat) : Decidable (Score u v c j n) := by
  unfold Score
  infer_instance

def Rated (u v : Nat) :=
  ∀ c j, j ≤ (block c).length → Score u v c j (profile u v c j).card

def Uniform (u v : Nat) (a : Axis) :=
  ∀ c j, j ≤ (block c).length → count a (profile u v c j) = 16

structure Base (u v : Nat) : Prop where
  feasible : Feasible u v
  rated : Rated u v
  uniform : ∀ a, axis u v a = 2 → Uniform u v a

variable {u v : Nat} {a : Axis}

private theorem enlarged_rating (h : Rated u v) (s : Uniform u v a)
    (ok : 2 ≤ axis u v a) : Rated (u+dx a) (v+dy a) ∧ Uniform (u+dx a) (v+dy a) a := by
  constructor
  · intro c j hj
    have e : profile (u+dx a) (v+dy a) c j = expand a (profile u v c j) := profile_expand c hj ok
    rw [e,expand_size,s c j hj]
    have old := h c j hj
    unfold Score at *
    have sum : dx a + dy a = 1 := by cases a <;> decide
    refine ⟨by omega,fun h => ?_,fun hc hj => ?_,fun hc hj => ?_⟩
    · have := old.2.1 h
      omega
    · have := old.2.2.1 hc hj
      omega
    · have := old.2.2.2 hc hj
      omega
  · intro c j hj
    have e : profile (u+dx a) (v+dy a) c j = expand a (profile u v c j) := profile_expand c hj ok
    rw [e,expand_count,s c j hj]

def Eight := ∀ i j, i ≤ 2 → j ≤ 2 → i+j < 4 → Base i j

theorem rated_margins (b : Eight) (h : u < 2 ∨ v < 2) : Rated u v := by
  have up (m : Nat) (hm : m < 2) (n : Nat) (hn : 2 ≤ n) :
      Rated m n ∧ Uniform m n .y := by
    induction hn with
    | refl =>
      have first := b m 2 (by omega) (by decide) (by omega)
      exact ⟨first.rated,first.uniform .y rfl⟩
    | step hn ih => exact enlarged_rating ih.1 ih.2 hn
  have out (m : Nat) (hm : m < 2) (n : Nat) (hn : 2 ≤ n) :
      Rated n m ∧ Uniform n m .x := by
    induction hn with
    | refl =>
      have first := b 2 m (by decide) (by omega) (by omega)
      exact ⟨first.rated,first.uniform .x rfl⟩
    | step hn ih => exact enlarged_rating ih.1 ih.2 hn
  by_cases big : 2 ≤ u
  · exact (out _ (by omega) _ big).1
  by_cases tall : 2 ≤ v
  · exact (up _ (by omega) _ tall).1
  exact (b _ _ (by omega) (by omega) (by omega)).rated

theorem initial_profile (u v : Nat) : profile u v nw 0 = marks u v := by
  rw [← phase_first _ _ (Nat.zero_le _),backward]
  rfl

theorem initial_count (b : Eight) (u v : Nat) : (marks u v).card = 485+16*(u+v) := by
  by_cases h : u < 2 ∨ v < 2
  · rw [← initial_profile]
    exact (rated_margins b h nw 0 (Nat.zero_le _)).2.2.1 rfl rfl
  exact entrance (by omega) (by omega)

theorem estimates_all (b : Eight) (u v : Nat) : Estimates u v := by
  by_cases h : u < 2 ∨ v < 2
  · have p := rated_margins b h
    refine ⟨?_,fun c j hj => (p c j hj).1,?_,initial_count b u v⟩
    · intro c
      have atStart (q : Quarter) := (p q 0 (Nat.zero_le _)).2.1 rfl
      cases c
      · exact atStart sw
      · exact atStart se
      · exact atStart ne
      · rw [terminal,initial_count b]
        omega
    · exact (p nw 89 (by change 89 ≤ B.length; rw [lengths_letters.1]; omega)).2.2.2 rfl rfl
  exact estimates (by omega) (by omega)

theorem all_of_eight (b : Eight) (u v : Nat) : Sharp u v :=
  of_estimates (feasible_of_eight (fun i j hi hj h => (b i j hi hj h).feasible) u v)
    (fun _ => estimates_all b _ _)

#print axioms all_of_eight
end RectXY.Period.Edge
