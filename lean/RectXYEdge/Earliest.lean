import RectXYEdge.Classes

/-!
A finite test for the exact earliest match, given any verified
regular checkpoint. No search over offsets or dimensions is needed.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
open RectXY.Optimal (Same)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

variable {d : Int} {X : Finset Cell} {s : Start} {t T j x y : Nat}

def baseClock (d : Int) := clock (base d).1 (base d).2

theorem offset (ok : Tables) (h : Joined X s t x y)
    (p : Same X T (representative d) j) :
    d = (x : Int)-y ∧ T + clock (x+8) (y+8) = j + t + baseClock d := by
  obtain ⟨q,g,eq⟩ := checkpoint ok (base d).1 (base d).2
  obtain ⟨shape,timeEq⟩ := rigidity h g p
  rw [base_diff] at shape
  rw [clock_shift,baseClock]
  exact ⟨shape.symm,by omega⟩

theorem finite_test (ok : Tables) (h : Joined X s t x y) :
    Target d X T ↔
      d = (x : Int)-y ∧
      ∃ j, T + clock (x+8) (y+8) = j + t + baseClock d ∧
        ∀ i, T+i < t → turn (run X (T+i)) = turn (run (representative d) (j+i)) := by
  rw [canonical ok]
  constructor
  · rintro ⟨j,matchAll⟩
    obtain ⟨shape,eq⟩ := offset ok h matchAll
    exact ⟨shape,j,eq,fun i _ => matchAll i⟩
  · rintro ⟨shape,j,eq,verified⟩
    have anchor : Target d X t := shape.symm ▸ of_joined ok h
    obtain ⟨q,follows⟩ := (canonical ok).mp anchor
    have align := (offset ok h follows).2
    refine ⟨j,fun i => ?_⟩
    by_cases early : T+i < t
    · exact verified i early
    · have result := follows (T+i-t)
      rwa [show t+(T+i-t)=T+i by omega,show q+(T+i-t)=j+i by omega] at result

def Earliest (d : Int) (X : Finset Cell) (T : Nat) :=
  Target d X T ∧ ∀ U < T, ∀ e, ¬ Target e X U

private theorem prior (ok : Tables) {U : Nat} {e : Int}
    (now : Same X T (representative d) j)
    (earlier : Target e X U) (lt : U < T) :
    ∃ k, j = k+1 ∧ Same X (T-1) (representative d) k := by
  have this : Target d X T := (canonical ok).mpr ⟨j,now⟩
  have sameClass := (classify ok this earlier).mp (CommonTail.refl X)
  subst e
  obtain ⟨q,old⟩ := (canonical ok).mp earlier
  have align : Same (representative d) j (representative d) (q+(T-U)) := by
    intro i
    have e := old (T-U+i)
    rw [show U+(T-U+i)=T+i by omega,← Nat.add_assoc] at e
    exact (now i).symm.trans e
  have eq := ((aligned_iff ok).mp align).2
  refine ⟨q+(T-1-U),by omega,fun i => ?_⟩
  have result := old (T-1-U+i)
  rwa [show U+(T-1-U+i)=T-1+i by omega,← Nat.add_assoc] at result

theorem earliest_zero (ok : Tables) (now : Same X T (representative d) 0) :
    Earliest d X T := by
  refine ⟨(canonical ok).mpr ⟨0,now⟩,?_⟩
  intro U lt e earlier
  obtain ⟨k,eq,_⟩ := prior ok now earlier lt
  omega

theorem earliest_iff (ok : Tables) (now : Same X (T+1) (representative d) (j+1)) :
    Earliest d X (T+1) ↔ turn (run X T) ≠ turn (run (representative d) j) := by
  constructor
  · intro first same
    apply first.2 T (by omega) d
    apply (canonical ok).mpr
    refine ⟨j,fun i => ?_⟩
    cases i with
    | zero => exact same
    | succ i =>
      rw [show T+(i+1)=T+1+i by omega,show j+(i+1)=j+1+i by omega]
      exact now i
  · intro mismatch
    refine ⟨(canonical ok).mpr ⟨j+1,now⟩,?_⟩
    intro U lt e earlier
    obtain ⟨k,eq,same⟩ := prior ok now earlier lt
    have r : j = k := by omega
    subst k
    exact mismatch (same 0)

#print axioms finite_test
#print axioms earliest_iff
end RectXY.Period.Edge
