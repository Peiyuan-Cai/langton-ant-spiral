import RectXYEdge.Combine

/-!
There is one normalized cost table for all four corner profiles.
The small window needed in the startup argument is independent of
both signed parameters after northwest translation.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

structure Tables : Prop where
  edge : ∀ u v, u ≤ 2 → v ≤ 2 → u+v < 4 → ∃ m, Verified u v m
  center : Details 2 2

variable {u v : Nat} {a : Axis}

theorem Tables.eight (t : Tables) : Eight := by
  intro u v hu hv small
  obtain ⟨_,e⟩ := t.edge u v hu hv small
  exact e.toBase

theorem Tables.base (t : Tables) (u v : Nat) (hu : u ≤ 2) (hv : v ≤ 2) : Details u v := by
  by_cases small : u+v < 4
  · obtain ⟨_,e⟩ := t.edge u v hu hv small
    exact e.toDetails
  have eu : u = 2 := by omega
  have ev : v = 2 := by omega
  rw [eu,ev]
  exact t.center

theorem Tables.feasible (t : Tables) (u v : Nat) : Feasible u v :=
  feasible_of_eight (fun i j hi hj h => (t.eight i j hi hj h).feasible) u v

theorem Tables.chart (t : Tables) (u v : Nat) : Chart u v := by
  intro c j hj
  by_cases hu : 2 ≤ u
  · by_cases hv : 2 ≤ v
    · have p := profile_shift hu hv c hj
      have b := profile_shift (u:=2) (v:=2) (by decide) (by decide) c hj
      rw [t.center.chart c j hj] at b
      omega
    · obtain ⟨_,e⟩ := t.edge 2 v (by decide) (by omega) (by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
      have grow (n : Nat) (h : 2 ≤ n) :
          profile (n+1) v c j = expand .x (profile n v c j) :=
        profile_expand c hj (u:=n) (v:=v) (a:=.x) h
      have s := (steps (F:=fun n => profile n v c j) grow (n:=2) (by decide) k).1
      rw [e.uniform .x rfl c j hj,e.chart c j hj] at s
      omega
  · by_cases hv : 2 ≤ v
    · obtain ⟨_,e⟩ := t.edge u 2 (by omega) (by decide) (by omega)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
      have grow (n : Nat) (h : 2 ≤ n) :
          profile u (n+1) c j = expand .y (profile u n c j) :=
        profile_expand c hj (u:=u) (v:=n) (a:=.y) h
      have s := (steps (F:=fun n => profile u n c j) grow (n:=2) (by decide) k).1
      rw [e.uniform .y rfl c j hj,e.chart c j hj] at s
      omega
    · exact (t.base u v (by omega) (by omega)).chart c j hj

private theorem land (ok : 2 ≤ axis u v a) {z : Cell} (hz : window z = true) :
    fold a (plus (drift (u+dx a) (v+dy a) nw) z) = plus (drift u v nw) z := by
  cases a <;> simp only [axis,window,decide_eq_true_eq,fold,signed,drift,plus,dx,dy,
    Prod.ext_iff] at ok hz ⊢ <;> split_ifs <;> omega

private theorem align_more (ok : 2 ≤ axis u v a) (h : Aligned u v) :
    Aligned (u+dx a) (v+dy a) := by
  intro z hz
  have eq : terminal (u+dx a) (v+dy a) nw = expand a (terminal u v nw) :=
    terminal_expand nw ok
  rw [eq,expand_spec,land ok hz]
  exact h z hz

theorem Tables.aligned (t : Tables) (u v : Nat) : Aligned u v := by
  apply Period.induction (P:=Aligned)
  · intro x y hx hy
    exact (t.base x y hx hy).aligned
  · intro x y _ hy h
    exact align_more (a:=.y) hy h
  · intro x y hx h
    exact align_more (a:=.x) hx h

#print axioms Tables.chart
#print axioms Tables.aligned
end RectXY.Period.Edge
