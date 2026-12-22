import SmallSeed.Prefix

/-!
A flat index for efficient replay of a known finite route.
Successful executions imply exactly SmallSeed.drive. No edge wraps.
-/
namespace SmallSeed.Fast
open Ant Corner Buffer
set_option maxHeartbeats 2000000

def dir (d : Nat) : Cell := e ⟨d%4, Nat.mod_lt _ (by decide)⟩
def poseOf (p d : Nat) : Pose := (decodeIndex p, dir d)
def stepDir (d : Nat) (b : Bool) : Nat := (d + (if b then 3 else 1)) % 4
def move (p h : Nat) : Nat :=
  if h == 0 then p + 129 else if h == 1 then p + 1 else if h == 2 then p - 129 else p - 1

def interior (p : Nat) : Bool :=
  !(p < 129 || p ≥ 16512 || p%129 == 0 || p%129 == 128)

def runFlat : Nat → Nat → Nat → Nat → Nat → Option (Pose × Nat × Nat)
  | 0,p,d,m,u => some (poseOf p d,m,u)
  | n+1,p,d,m,u =>
    if interior p then
      let h := stepDir d (m.testBit p)
      let w := 2^p
      runFlat n (move p h) h (m ^^^ w) (if u.testBit p then u ^^^ w else u)
    else none

private theorem index (p : Nat) (ok : interior p = true) :
    inside (decodeIndex p) = true ∧ idx (decodeIndex p) = p := by
  simp [interior] at ok
  simp [inside,decodeIndex,idx]
  omega

private theorem direction (d : Nat) (b : Bool) :
    spin b (dir d) = dir (stepDir d b) := by
  have small : ∀ (h : Fin 4) (c : Bool), spin c (e h) = dir (stepDir h.val c) :=
    by decide +kernel
  have eq : stepDir (d%4) b = stepDir d b := by
    unfold stepDir
    cases b <;> simp
  rw [← eq]
  exact small ⟨d%4, Nat.mod_lt _ (by decide)⟩ b

private theorem motion (p d : Nat) (b : Bool) (ok : interior p = true) :
    advance (poseOf p d) b = poseOf (move p (stepDir d b)) (stepDir d b) := by
  simp [interior] at ok
  simp only [advance,poseOf,direction,Prod.mk.injEq,and_true]
  have h : stepDir d b < 4 := Nat.mod_lt _ (by decide)
  generalize stepDir d b = r at *
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [move,dir,e,decodeIndex] <;> omega

/-- Replay in the smaller language is sufficient for the full evaluator. -/
theorem sound {n p d m u : Nat} {answer : Pose × Nat × Nat}
    (h : runFlat n p d m u = some answer) :
    drive n (poseOf p d) m u = some answer := by
  induction n generalizing p d m u with
  | zero => simpa [runFlat,drive] using h
  | succ n ih =>
    rw [runFlat] at h
    split at h
    · rename_i ok
      obtain ⟨hin,heq⟩ := index p ok
      rw [drive,if_pos (show inside (poseOf p d).1 = true from hin)]
      have color (v : Nat) : bit v (poseOf p d).1 = v.testBit p := by
        simp [bit,poseOf,hin,heq]
      have flipAt (v : Nat) : toggle v (poseOf p d).1 = v ^^^ 2^p := by
        simp [toggle,poseOf,heq]
      rw [color,motion _ _ _ ok,flipAt,seen,color,flipAt]
      exact ih h
    · contradiction

#print axioms sound
end SmallSeed.Fast
