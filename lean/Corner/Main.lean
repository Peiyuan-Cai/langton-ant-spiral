import Corner.Period

/-! Theorem 1 and its consequence for the literal conjecture. -/
namespace Corner
open Ant Quarter

attribute [local irreducible] seed lap a

private theorem north : ∀ d : Fin 4, e d = (0,1) → d = 0 := by decide +kernel

/-- The actual start of lap k in the physical coordinates of PROBLEM.md.
After translating to the page this reads (−8−2k,40+2k), facing north. -/
theorem lap_start (k : Nat) :
    (run seed (clock k)).pos = (-2*(k:Int),2*(k:Int)) ∧
    (run seed (clock k)).heading = 0 := by
  have h := (follows k).start
  simp only [pose,entry,Prod.mk.injEq] at h
  refine ⟨?_,north _ h.2⟩
  have g := h.1
  simp only [paper,Prod.ext_iff] at g ⊢
  omega

/-- No onset and phase can work on the specified board. The witness
is an index j ≥ 0 of a disagreeing letter in the exact word of Challenge. -/
theorem fails_of_mismatch {B₀ : Finset Cell}
    (miss : ∀ T : Nat, ∃ t ≥ T, turn (run B₀ t) ≠ turn (run B₀ (t+104)))
    (T r : Nat) :
    ∃ j : Nat, w[(r+j)%104]? ≠ some (turn (run B₀ (T+j))) := by
  obtain ⟨t,h,g⟩ := miss T
  let j := t-T
  have s : T+j = t := by unfold j; omega
  by_cases eq : w[(r+j)%104]? = some (turn (run B₀ (T+j)))
  · refine ⟨j+104,fun e => g ?_⟩
    rw [show (r+(j+104))%104 = (r+j)%104 by omega,← Nat.add_assoc,s] at e
    rw [s] at eq
    exact Option.some.inj (eq.symm.trans e)
  · exact ⟨j,eq⟩

end Corner

namespace Ant
open Corner
attribute [local irreducible] Corner.seed Corner.lap Corner.a

/-- Theorem 1. The starting board is the translated scan of Appendix A.
The expanding square spiral is specified step for step in (1). Every lap
starts facing north, displaced by (−2k,2k) in the original coordinates.
Every positive period has arbitrarily late disagreements. -/
theorem theorem1 :
    seed.card = 741 ∧ (0,0) ∉ seed ∧
    (∀ k : Nat, clock k = 64*k^2 + 2424*k ∧ (lap k).length = 2488+128*k ∧
      (run seed (clock k)).pos = (-2*(k:Int),2*(k:Int)) ∧
      (run seed (clock k)).heading = 0 ∧
      ∀ j : Nat, j < (lap k).length →
        pose (run seed (clock k+j)) = stop (entry Quarter.nw k) ((lap k).take j) ∧
        ((lap k).map letter)[j]? = some (turn (run seed (clock k+j)))) ∧
    ∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run seed t) ≠ turn (run seed (t+P)) := by
  refine ⟨cardinality.2,marked_start.2.2.1,?_,?_⟩
  · intro k
    refine ⟨polynomial k,duration k,(lap_start k).1,(lap_start k).2,?_⟩
    intro j hj
    have e := walk k j hj
    rw [a] at e
    exact e
  · intro T P p
    have h := aperiodic T P p
    simp only [a] at h
    exact h

/-- This single, completely specified board disagrees eventually with
every proposed 104-period tail, for each onset and each phase. -/
theorem counterexample (T r : Nat) :
    ∃ j : Nat, w[(r+j)%104]? ≠ some (turn (run seed (T+j))) :=
  fails_of_mismatch (B₀:=seed) (fun t => theorem1.2.2.2 t 104 (by decide)) T r

/-- Negation of the precise statement in the unchanged Challenge.lean. -/
theorem not_highwayConjecture : ¬ HighwayConjecture := by
  intro h
  obtain ⟨T,r,_,every⟩ := h seed
  obtain ⟨j,wrong⟩ := counterexample T r
  exact wrong (every j)

#print axioms Corner.lap_start
#print axioms Corner.fails_of_mismatch
#print axioms theorem1
#print axioms counterexample
#print axioms not_highwayConjecture
end Ant
