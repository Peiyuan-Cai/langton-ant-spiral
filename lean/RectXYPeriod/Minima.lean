import RectXYPeriod.Recover

/-!
Apply the extrapolation independently at all corner offsets. Interior
connector offsets need only the suffix-gain estimate on V.
-/
namespace RectXY.Period
open Ant Corner Quarter
open RectXY.Optimal (need need_append stage stage_left Good)
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

structure Estimates (u v : Nat) : Prop where
  enough : ∀ c, 476 + 16*(u+v) ≤ (terminal u v c).card
  corner : ∀ c j, j ≤ (block c).length → 475 + 16*(u+v) ≤ (profile u v c j).card
  exact89 : (profile u v nw 89).card = 475 + 16*(u+v)
  initial_size : (marks u v).card = 485 + 16*(u+v)

variable {u v : Nat}

theorem profile_shift (hu : 2 ≤ u) (hv : 2 ≤ v) (c : Quarter) {j : Nat}
    (hj : j ≤ (block c).length) :
    (profile u v c j).card + 256 = (profile 8 8 c j).card + 16*(u+v) :=
  plane (F:=fun x y => profile x y c j) (profile_expand c hj)
    (fun x y => (profiles x y c hj).2) hu hv

theorem terminal_shift (hu : 2 ≤ u) (hv : 2 ≤ v) (c : Quarter) :
    (terminal u v c).card + 256 = (terminal 8 8 c).card + 16*(u+v) :=
  plane (F:=fun x y => terminal x y c) (terminal_expand c)
    (fun x y => (terminals x y c).2) hu hv

theorem estimates (hu : 2 ≤ u) (hv : 2 ≤ v) : Estimates u v where
  enough c := by
    have := terminal_shift hu hv c
    have := terminal_origin c
    omega
  corner c j hj := by
    have := profile_shift hu hv c hj
    have := profile_origin c hj
    omega
  exact89 := by
    have e := profile_shift hu hv nw (j:=89) (by change 89 ≤ B.length; rw [lengths_letters.1]; omega)
    rw [origin89] at e
    omega
  initial_size := entrance hu hv

theorem Estimates.part (e : Estimates u v) (f : Feasible u v) (c : Quarter) :
    Good (475 + 16*(u+v)) (start u v c) (Period.part u v c) (terminal u v c) := by
  rw [Period.part]
  apply Good.append
  · intro j hj
    have a := e.corner c j hj
    rw [profile,Period.part,stage_left hj] at a
    exact a
  · intro j hj
    have a := e.enough c
    have vld := f.parts c
    rw [Period.part,track] at vld
    exact Nat.le_trans (by omega : 475+16*(u+v) ≤ (terminal u v c).card-1)
      (vld.split.2.lane.2 j hj)

theorem Estimates.all (e : Estimates u v) (f : Feasible u v) :
    Good (475 + 16*(u+v)) (start u v nw) (circuit u v) (marks (u+1) (v+1)) := by
  rw [circuit]
  apply Good.append
  · simp only [need_append,stop_join,join,finish,nextQ,reduceCtorEq,if_false]
    exact e.part f nw
  rw [join]
  change Good _ (start u v sw) _ _
  apply Good.append
  · simp only [need_append,stop_join,join,finish,nextQ,reduceCtorEq,if_false]
    exact e.part f sw
  rw [join]
  change Good _ (start u v se) _ _
  apply Good.append
  · rw [join]
    exact e.part f se
  rw [join]
  exact e.part f ne

theorem minimum (hu : 2 ≤ u) (hv : 2 ≤ v) :
    (∀ j ≤ (circuit u v).length, 475 + 16*(u+v) ≤ (phase u v j).card) ∧
    (phase u v 89).card = 475 + 16*(u+v) ∧
    (marks u v).card = 485 + 16*(u+v) := by
  have e := estimates hu hv
  refine ⟨e.all (feasible hu hv),?_,e.initial_size⟩
  rw [phase_first u v (j:=89) (by rw [lengths_letters.1]; omega)]
  exact e.exact89

#print axioms minimum
end RectXY.Period
