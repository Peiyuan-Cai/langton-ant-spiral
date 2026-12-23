import Isolation.Table
import Isolation.Sound

/-!
A weighted population estimate for every interval of every ant run.
It counts isolated black cells using the four edge neighbours.
-/
namespace Isolation
open Ant
set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem interval (X : Finset Cell) (t n : Nat) :
    11 * (run X (t+n)).black.card + 4 * (islands (run X (t+n)).black).card ≤
    11 * (run X t).black.card + 4 * (islands (run X t).black).card + 5*n + 40 := by
  have h : Ending X t (table 0).tag := ⟨t,True.intro,rfl⟩
  have e := bounds table X forest checked n t 0 h
  change energy X (t+n) ≤ energy X t + 5*(n : Int) + 2*20 at e
  unfold energy at e
  omega

theorem growth (X : Finset Cell) (n : Nat) :
    11 * (run X n).black.card ≤ 11 * X.card + 4 * (islands X).card + 5*n + 40 := by
  have h := interval X 0 n
  rw [Nat.zero_add,run] at h
  exact (Nat.le_add_right _ _).trans h

/-- The initial configuration contributes only a constant independent of n. -/
theorem population (X : Finset Cell) (n : Nat) :
    11 * (run X n).black.card ≤ 5*n + 15 * X.card + 40 := by
  have h := growth X n
  have i := islands_le X
  omega

/-- With the coefficients above the additive constant 40 is optimal. -/
theorem sharp :
    11 * (run ∅ 14).black.card + 4 * (islands (run ∅ 14).black).card = 5*14+40 ∧
    (run ∅ 14).black.card = 10 ∧ (islands (run ∅ 14).black).card = 0 := by
  decide +kernel

#print axioms interval
#print axioms growth
#print axioms population
#print axioms sharp
end Isolation
