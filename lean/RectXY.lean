import RectXY.Coupling

/-!
An ant joining any of the rectangular spirals is not eventually periodic.

The west side and the entire southwest corner are unchanged as turn
words. They contain both letters used in Gundersen's endpoint argument.
We compare only this common prefix of each lap, with a fresh time offset
on every lap.
-/
namespace RectXY
open Ant Corner Quarter SmallSeed
set_option Elab.async false
set_option maxHeartbeats 1000000
attribute [local irreducible] seed lap a B A V

/-- The original reference is the pair (0,0). -/
theorem reference_join : Joined seed refStart 0 0 0 := by
  refine ⟨(initial_pose _).trans (ref_frame _).symm,?_⟩
  intro z _
  rw [ref_tr,Buffer.reference_color]
  rfl

theorem time_covers (x y : Nat) {t u : Nat} (h : t ≤ u) :
    ∃ n j, u = time t x y n + j ∧ j < (word (x+n) (y+n)).length := by
  induction h with
  | refl => exact ⟨0,0,rfl,by rw [duration]; omega⟩
  | step h ih =>
    obtain ⟨n,j,e,lt⟩ := ih
    by_cases final : j+1 = (word (x+n) (y+n)).length
    · exact ⟨n+1,0,by rw [time]; omega,by rw [duration]; omega⟩
    · exact ⟨n,j+1,by omega,by omega⟩

/-- A complete comparison at any later lap with the given initial pair. -/
theorem history_later (x y i : Nat) (z : Cell) :
    history z (target (x+i) (y+i)) (word (x+i) (y+i)) = T i (back x y z) := by
  rw [history_project]
  have eq : back (x+i) (y+i) z = rewind i (back x y z) := by
    rw [back,rewind_xy,back,Nat.add_comm x i,Nat.add_comm y i,
        Function.iterate_add_apply,Function.iterate_add_apply]
  rw [eq,← compare_many,Nat.zero_add]

private def front (y : Nat) := side nw y ++ B

private theorem split_front (x y : Nat) :
    word x y = front y ++ (lane sw x ++ side se y ++ side ne x) := by
  simp only [word,front,side,block,List.append_assoc]

private theorem within (x y j : Nat) (h : j < (front y).length) :
    j < (word x y).length := by
  rw [split_front,List.length_append]
  omega

private theorem common {X : Finset Cell} {s : Start} {t x y : Nat}
    (reads : Reads X s t (target x y) (word x y))
    (j : Nat) (hj : j < (front y).length) :
    turn (run X (t+j)) = a (clock y+j) := by
  have eq : lap y = word y y := four_sides y
  have first := (reads j (within _ _ _ hj)).2
  have second := (walk y j (by rw [eq]; exact within _ _ _ hj)).2
  rw [split_front,List.getElem?_map,List.getElem?_append_left hj] at first
  rw [eq,split_front,List.getElem?_map,List.getElem?_append_left hj] at second
  exact Option.some.inj (first.symm.trans second)

/-- The two offsets are 15 within the first of the last P western
connectors and 15 within the next corner block, exactly 32*P apart. -/
private theorem mismatch {X : Finset Cell} {s : Start} {t x y : Nat}
    (reads : Reads X s t (target x y) (word x y)) {P : Nat}
    (hp : 0 < P) (enough : P ≤ 11+y) :
    ∃ u ≥ t, turn (run X u) ≠ turn (run X (u+P)) := by
  let j := (beforeLast y P).length + 15
  have late : j + 32*P < (front y).length := by
    simp only [j,beforeLast,front,side,block,lane,count,baseCount,List.length_append,
      span,lengths_letters.1]
    omega
  obtain ⟨_,_,left,right⟩ := endpoints y P hp enough
  have pos : clock y + j = firstL y P := by rw [firstL,Nat.add_assoc]
  have diff : turn (run X (t+j)) ≠ turn (run X (t+j+32*P)) := by
    rw [Nat.add_assoc,common reads j (by omega),common reads _ late,← Nat.add_assoc (clock y) j (32*P),
      pos,left,right]
    decide
  obtain ⟨i,_,ne⟩ := intervals (fun r => turn (run X r)) (t+j) P 32 diff
  exact ⟨t+j+i*P,by omega,ne⟩

/-- Nonperiodicity after an arbitrary prefix on the full lattice. -/
theorem Joined.nonperiodic {X : Finset Cell} {s : Start} {t x y : Nat}
    (joined : Joined X s t x y)
    (T P : Nat) (hp : 0 < P) :
    ∃ u ≥ T, turn (run X u) ≠ turn (run X (u+P)) := by
  have reads := joined.forever (T+P)
  obtain ⟨u,hu,ne⟩ := mismatch reads hp (by omega)
  have lo := time_ge t x y (T+P)
  exact ⟨u,by omega,ne⟩

theorem Joined.not_highway {X : Finset Cell} {s : Start} {t x y : Nat}
    (joined : Joined X s t x y) :
    ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) := by
  rintro ⟨T,r,_,all⟩
  obtain ⟨j,ne⟩ := fails_of_mismatch (B₀:=X)
    (fun u => joined.nonperiodic u 104 (by decide)) T r
  exact ne (all j)

/-- Apply the unbounded argument to the actual state certified by a
finite prefix and a projected guard. -/
theorem nonperiodic {X : Finset Cell} {s : Start} {t x y m : Nat}
    (fit : Fits X s t (target x y) m) (safe : Safe x y m)
    (T P : Nat) (hp : 0 < P) :
    ∃ u ≥ T, turn (run X u) ≠ turn (run X (u+P)) :=
  (joined_of_fit fit safe).nonperiodic T P hp

theorem not_highway {X : Finset Cell} {s : Start} {t x y m : Nat}
    (fit : Fits X s t (target x y) m) (safe : Safe x y m) :
    ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) :=
  (joined_of_fit fit safe).not_highway

#check forever
#check nonperiodic
#check not_highway
#print axioms nonperiodic
#print axioms not_highway

end RectXY
