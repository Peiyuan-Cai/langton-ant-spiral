import Isolation.Trace

/-! Score one whole block, including the change in isolated sites. -/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 2000000

def increment (b : Bool) : Int := if b then -8 else 3

def weight : Word → Int
  | [] => 0
  | b::w => increment b + weight w

def energy (X : Finset Cell) (t : Nat) : Int :=
  11 * ((run X t).black.card : Int) + 4 * ((islands (run X t).black).card : Int)

def Data.score (d : Data) := weight d.block + 2 * d.bound

private theorem one (X : Finset Cell) (t : Nat) :
    11 * ((run X (t+1)).black.card : Int) =
    11 * ((run X t).black.card : Int) + 5 + 2 * increment (readBit X t) := by
  have eq : readBit X t = decide ((run X t).pos ∈ (run X t).black) := by
    simp [readBit,colors,pose]
  rw [eq,show run X (t+1) = step (run X t) from rfl]
  by_cases black : (run X t).pos ∈ (run X t).black
  · have g := Finset.card_erase_add_one black
    simp [step,black,increment]
    omega
  · simp [step,black,increment,Finset.card_insert_of_not_mem black]
    omega

private theorem telescope {X : Finset Cell} {t : Nat} {w : Word} (h : Reads X t w) :
    11 * ((run X (t+w.length)).black.card : Int) =
    11 * ((run X t).black.card : Int) + 5 * w.length + 2 * weight w := by
  induction w generalizing t with
  | nil => simp [weight]
  | cons b w ih =>
    rw [Reads] at h
    have e := one X t
    rw [h.1] at e
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add,ih h.2,weight]
    omega

theorem block_estimate {X : Finset Cell} {t : Nat} {p w : Word}
    (h : Ending X t p) (r : Reads X t w) :
    energy X (t+w.length) ≤ energy X t + 5*w.length + 2*(Data.mk p w).score := by
  obtain ⟨_,aligned'⟩ := aligned h r
  have count := aligned'.upper
  have t' := telescope r
  unfold energy Data.score
  change _ ≤ _ + 2*(weight w+2*(Data.mk p w).bound)
  omega

#print axioms block_estimate
end Isolation
