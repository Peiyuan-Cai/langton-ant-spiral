import RectXYDistinct.Decode

/-!
Rigidity of two-axis rectangle parameters from turn suffixes alone.

Any two trajectories with a common infinite turn suffix have the same
signed enlargement difference and the same phase after accounting for
their independent time offsets. Equality of absolute sizes follows at
any corresponding northeast marker far enough along the shared suffix.
-/
namespace RectXY
open Ant Corner SmallSeed Marker
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] A B V lap word seed

/-- Absolute phase chosen so increasing both parameters by one advances
the clock by precisely one lap. On the diagonal this equals clock x. -/
def phase (x y : Nat) := 1212*(x+y) + 16*((x+y)*(x+y))

theorem phase_step (x y : Nat) :
    phase (x+1) (y+1) = phase x y + (word x y).length := by
  rw [phase,phase,duration,show x+1+(y+1) = x+y+2 by omega]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem time_phase (t x y n : Nat) :
    time t x y n + phase x y = t + phase (x+n) (y+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [time,Nat.add_succ,Nat.add_succ,phase_step]
    omega

private def stream (X : Finset Cell) (j : Nat) := turn (run X j)

private theorem pair {X : Finset Cell} {s : Start} {t x y : Nat}
    (h : Joined X s t x y) (n : Nat) :
    Says (stream X) (time t x y n) (word (x+n) (y+n)) ∧
    Says (stream X) (time t x y n+(word (x+n) (y+n)).length) (word (x+n+1) (y+n+1)) := by
  refine ⟨fun j hj => (h.forever n j hj).2,?_⟩
  rw [← time,show x+n+1 = x+(n+1) by omega,show y+n+1 = y+(n+1) by omega]
  exact fun j hj => (h.forever (n+1) j hj).2

theorem rigidity {X Y : Finset Cell} {s r : Start} {t u x y v w a b : Nat}
    (left : Joined X s t x y) (right : Joined Y r u v w)
    (same : ∀ j, turn (run X (a+j)) = turn (run Y (b+j))) :
    (x : Int)-y = (v : Int)-w ∧ a + u + phase x y = b + t + phase v w := by
  let n := a+u
  let p := time t x y n + (lead (x+n) (y+n)).length
  let j := p-a
  have lo : a+u ≤ p := by
    have start := time_ge t x y n
    unfold p
    unfold n at *
    omega
  have xpos : a+j = time t x y n + (lead (x+n) (y+n)).length := by
    change a+j = p
    unfold j
    omega
  have ylo : u ≤ b+j := by unfold j; omega
  obtain ⟨m,i,ypos,within⟩ := time_covers v w ylo
  obtain ⟨current,next⟩ := pair left n
  obtain ⟨other,later⟩ := pair right m
  have copied : Says (stream Y) (time u v w m+i) (signature (x+n) (y+n)) := by
    apply (found current next).transport
    intro e
    rw [← xpos,← ypos,Nat.add_assoc,Nat.add_assoc]
    exact same _
  have anchor : Says (stream Y) (time u v w m+i) A := by
    rw [signature] at copied
    exact copied.split.1
  have offset := locate other later within anchor
  rw [offset] at copied ypos
  obtain ⟨width,height⟩ := decode copied (found other later)
  have xclock := time_phase t x y n
  have yclock := time_phase u v w m
  rw [width,height] at xclock xpos
  exact ⟨by omega,by omega⟩

theorem distinct {X Y : Finset Cell} {s r : Start} {t u x y v w : Nat}
    (left : Joined X s t x y) (right : Joined Y r u v w)
    (ne : (x : Int)-y ≠ (v : Int)-w) (a b : Nat) :
    ∃ j, turn (run X (a+j)) ≠ turn (run Y (b+j)) := by
  by_contra none
  have same : ∀ j, turn (run X (a+j)) = turn (run Y (b+j)) :=
    fun j => Classical.byContradiction fun h => none ⟨j,h⟩
  exact ne (rigidity left right same).1

theorem distinct_from_reference {X : Finset Cell} {s : Start} {t x y : Nat}
    (h : Joined X s t x y) (ne : x ≠ y) (a b : Nat) :
    ∃ j, turn (run X (a+j)) ≠ turn (run seed (b+j)) :=
  distinct h reference_join (by omega) a b

#check rigidity
#check distinct
#check distinct_from_reference
#print axioms rigidity
#print axioms distinct

end RectXY
