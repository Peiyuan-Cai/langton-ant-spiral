import RectXYPeriod.Demand

/-!
Extrapolation from the regular family. On either axis, the cardinality
is affine from parameter 2 onward. The slope and intercept are therefore
already determined by any two regular values. No new finite profile or
two-dimensional clearance calculation is needed in this range.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 1000000
attribute [local irreducible] seed lap word A B V reads marks

def Expands (F : Nat → Nat → Finset Cell) :=
  ∀ {u v : Nat} {a : Axis}, 2 ≤ axis u v a →
    F (u+dx a) (v+dy a) = expand a (F u v)

theorem steps {a : Axis} {F : Nat → Finset Cell}
    (grow : ∀ n, 2 ≤ n → F (n+1) = expand a (F n))
    {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    (F (n+k)).card = (F n).card + k*count a (F n) ∧
    count a (F (n+k)) = count a (F n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,grow _ (by omega),expand_size,expand_count,ih.1,ih.2,Nat.succ_mul]
    omega

theorem line {a : Axis} {F : Nat → Finset Cell}
    (grow : ∀ n, 2 ≤ n → F (n+1) = expand a (F n))
    {c k : Nat} (large : ∀ n, (F (n+8)).card + c = k+16*n)
    {n : Nat} (hn : 2 ≤ n) :
    (F n).card + c + 128 = k+16*n ∧ count a (F n) = 16 := by
  have m := (steps grow hn 8).1
  have s := (steps grow hn 9).1
  have e := large n
  have d := large (n+1)
  rw [show n+1+8=n+9 by omega] at d
  omega

theorem plane {F : Nat → Nat → Finset Cell}
    (grow : Expands F) {k : Nat}
    (large : ∀ x y, (F (x+8) (y+8)).card = k+16*(x+y))
    {u v : Nat} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (F u v).card + 256 = k+16*(u+v) := by
  have rows (y : Nat) : (F u (y+8)).card + 128 = (k + 16*u) + 16*y := by
    have g (n : Nat) (h : 2 ≤ n) :
        F (n+1) (y+8) = expand .x (F n (y+8)) :=
      grow (u:=n) (v:=y+8) (a:=.x) h
    have h (n : Nat) : (F (n+8) (y+8)).card + 0 = k+16*y+16*n := by
      rw [large]; omega
    have e := (line (F:=fun n => F n (y+8)) g h hu).1
    omega
  have g (n : Nat) (h : 2 ≤ n) : F u (n+1) = expand .y (F u n) :=
    grow (u:=u) (v:=n) (a:=.y) h
  have e := (line (F:=F u) g rows hv).1
  omega

/-- The regular family alone certifies the exact entrance count for
all signed offsets x,y at least -6. -/
theorem entrance {u v : Nat} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (marks u v).card = 485 + 16*(u+v) := by
  have h (x y : Nat) : (marks (x+8) (y+8)).card = 741+16*(x+y) := by
    rw [regular_marks,Family.marks_count]
  have e := plane enlarged h hu hv
  omega

#print axioms plane
#print axioms entrance
end RectXY.Period
