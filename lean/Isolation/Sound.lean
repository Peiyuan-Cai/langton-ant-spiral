import Isolation.Table

/- Import the table first so that Lean generates the inspectTree equation
lemmas only once. The argument below is parametric in all entries. -/

/-! Finite certificates imply estimates on arbitrary intervals of any run. -/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 2000000

variable {N : Nat} (entries : Fin N → Entry) (X : Finset Cell)

def estimate (n t : Nat) (e : Entry) : Prop :=
  energy X (t+n) ≤ energy X t + 5*n + 2*e.cap

def BoundAt (n : Nat) : Prop :=
  ∀ (t : Nat) (i : Fin N), Ending X t (entries i).tag → estimate X n t (entries i)

private theorem descend {n t : Nat} {p : Entry}
    (smaller : ∀ m < n, BoundAt entries X m)
    (past : Ending X t p.tag)
    (c : Code N) (w : Word)
    (good : inspectTree entries p w c = true)
    (read : Reads X t w) (pos : 0 < w.length) (fits : w.length ≤ n) :
    estimate X n t p := by
  induction c generalizing w with
  | clash z =>
    rw [inspectTree,(past.append read).consistent z] at good
    contradiction
  | stop i =>
    simp only [inspectTree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    have next : Ending X (t+w.length) (entries i).tag := by
      have g : Ending X (t+w.length) (endingWith (p.tag ++ w) (entries i).tag) :=
        (past.append read).trim _
      rwa [good.1] at g
    have rest := smaller (n-w.length) (by omega) (t+w.length) i next
    have a := block_estimate past read
    unfold estimate at rest ⊢
    rw [show t+w.length+(n-w.length) = t+n by omega] at rest
    omega
  | extend r l hr hl =>
    simp only [inspectTree,Bool.and_eq_true,decide_eq_true_eq] at good
    rcases good with ⟨⟨last,g⟩,h⟩
    by_cases e : w.length = n
    · have a := block_estimate past read
      rw [e] at a
      unfold estimate
      omega
    · have more := read.extend
      cases bit : readBit X (t+w.length) <;> rw [bit] at more
      · exact hr _ g more (by simp) (by simp; omega)
      · exact hl _ h more (by simp) (by simp; omega)

theorem bounds (codes : Fin N → Code N × Code N)
    (checked : ∀ i, Checked entries codes i) (n : Nat) : BoundAt entries X n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t i past
    by_cases z : n = 0
    · simp [estimate,z]
      omega
    have next : Reads X t [readBit X t] := ⟨rfl,True.intro⟩
    cases bit : readBit X t <;> rw [bit] at next
    · exact descend entries X ih past _ _ (checked i).1 next (by decide) (by simp; omega)
    · exact descend entries X ih past _ _ (checked i).2 next (by decide) (by simp; omega)

#print axioms bounds
end Isolation
