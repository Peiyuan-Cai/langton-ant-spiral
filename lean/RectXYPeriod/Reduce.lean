import RectXYPeriod.Compare

/-! Universal reduction to the nine pairs with both parameters at most 2.
The two maps are applied in a specified order, with no commutation
hypothesis. Each equality concerns the full ordered list at one site. -/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap A B V reads

def cap (n : Nat) := min n 2
def project (u v : Nat) (q : Cell) :=
  (fold .y)^[v-2] ((fold .x)^[u-2] q)

theorem bound (n : Nat) : cap n ≤ 2 := by unfold cap; omega

theorem project_x {u : Nat} (v : Nat) (h : 2 ≤ u) (z : Cell) :
    project (u+1) v z = project u v (fold .x z) := by
  unfold project
  rw [show u+1-2 = u-2+1 by omega,Function.iterate_succ_apply]

theorem project_y {v : Nat} {u : Nat} (hu : u ≤ 2) (hv : 2 ≤ v) (z : Cell) :
    project u (v+1) z = project u v (fold .y z) := by
  unfold project
  rw [show u-2=0 by omega,show v+1-2 = v-2+1 by omega,Function.iterate_succ_apply]
  rfl

theorem small {u v : Nat} (hu : u ≤ 2) (hv : v ≤ 2) (z : Cell) : project u v z = z := by
  unfold project
  rw [show u-2=0 by omega,show v-2=0 by omega]
  rfl

/-- Induction principle with exactly nine initial pairs. -/
theorem induction {P : Nat → Nat → Prop}
    (base : ∀ u v, u ≤ 2 → v ≤ 2 → P u v)
    (up : ∀ u v, u ≤ 2 → 2 ≤ v → P u v → P u (v+1))
    (out : ∀ u v, 2 ≤ u → P u v → P (u+1) v) (u v : Nat) : P u v := by
  have vertical (i : Nat) (hi : i ≤ 2) (j : Nat) : P i j := by
    induction j with
    | zero => exact base _ _ hi (by decide)
    | succ j ih =>
      by_cases large : 2 ≤ j
      · exact up _ _ hi large ih
      · exact base _ _ hi (by omega)
  induction u with
  | zero => exact vertical 0 (by decide) v
  | succ i ih =>
    by_cases large : 2 ≤ i
    · exact out _ _ large ih
    · exact vertical _ (by omega) v

/-- A complete history of the signed family is a fixed pullback of
one of the nine base histories. This also holds for every future lap. -/
theorem reduce (u v : Nat) :
    ∀ i z, reads (u+i) (v+i) z = reads (cap u+i) (cap v+i) (project u v z) := by
  apply induction (P:=fun x y => ∀ i z, reads (x+i) (y+i) z =
    reads (cap x+i) (cap y+i) (project x y z))
  · intro x y hx hy i z
    rw [small hx hy,show cap x = x by unfold cap; omega,show cap y = y by unfold cap; omega]
  · intro x y hx hy ih i z
    have e := later (u:=x) (v:=y) (a:=.y) hy i z
    change reads (x+i) (y+1+i) z = reads (x+i) (y+i) (fold .y z) at e
    rw [e,ih,project_y hx hy,show cap (y+1) = cap y by unfold cap; omega]
  · intro x y hx ih i z
    have e := later (u:=x) (v:=y) (a:=.x) hx i z
    change reads (x+1+i) (y+i) z = reads (x+i) (y+i) (fold .x z) at e
    rw [e,ih,project_x y hx,show cap (x+1) = cap x by unfold cap; omega]

def transition (u v : Nat) (z : Cell) := project (u+1) (v+1) z

theorem after_one (u v i : Nat) (z : Cell) :
    reads (u+(i+1)) (v+(i+1)) z =
      reads (cap (u+1)+i) (cap (v+1)+i) (transition u v z) := by
  rw [show u+(i+1)=u+1+i by omega,show v+(i+1)=v+1+i by omega]
  exact reduce (u+1) (v+1) i z

/-- Every base query is an image of an enlarged query. -/
theorem onto (u v : Nat) : Function.Surjective (project u v) := by
  intro z
  obtain ⟨q,hq⟩ := (surjective Axis.y).iterate (v-2) z
  obtain ⟨p,hp⟩ := (surjective Axis.x).iterate (u-2) q
  exact ⟨p,by rw [project,hp,hq]⟩

#print axioms reduce
#print axioms after_one
#print axioms onto

end RectXY.Period
