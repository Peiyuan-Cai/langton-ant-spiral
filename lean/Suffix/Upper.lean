import Suffix.PhaseRR

/-!
Two witnesses for the exact suffix at time 89. The first starts there,
the second reaches it after two right turns.
The first 2399 letters use a finite word check. The closed guard
then certifies the infinite remainder from lap 1.
-/
namespace Suffix
open Ant Corner SmallSeed SmallSeed.Buffer
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000000
attribute [local irreducible] seed lap

private def spells (p : Pose) (m : Nat) : Word → Bool
  | [] => true
  | b :: w => inside p.1 && (bit m p.1 == b) &&
      spells (advance p b) (toggle m p.1) w

private theorem spells_sound {X : Finset Cell} {s : Start} {t : Nat} {p : Pose}
    {m : Nat} {w : Word} (fit : Fits X s t p m) (pass : spells p m w = true)
    (j : Nat) (hj : j < w.length) :
    (w.map letter)[j]? = some (turn (run X (t+j))) := by
  induction w generalizing p m t j with
  | nil => simp at hj
  | cons b w ih =>
    simp only [spells,Bool.and_eq_true,beq_iff_eq] at pass
    obtain ⟨⟨insideP,letterP⟩,later⟩ := pass
    cases j with
    | zero =>
      have first : colors (run X t) (pose (run X t)).1 = b := by
        rw [fit.1]
        exact (fit.2 _).trans letterP
      exact congrArg some (one_step _ first).1.symm
    | succ j =>
      have move : drive 1 p m 0 = some (advance p b,toggle m p.1,seen 0 p.1) := by
        rw [drive,if_pos insideP,letterP,drive]
      have next := (drive_sound move fit).1
      rw [show t+(j+1) = t+1+j by omega]
      exact ih next later j (Nat.lt_of_succ_lt_succ hj)

private theorem phase_spells :
    spells Phase89.candidate.start.beginPose Phase89.candidate.before
      ((lap 0).drop 89) = true := by
  rw [reconstructed]
  decide +kernel

theorem starts_at_89 (j : Nat) :
    turn (run Phase89.candidate.board j) = turn (run seed (89+j)) := by
  by_cases early : j < 2399
  · have len : (lap 0).length = 2488 := by rw [duration]
    have bound : j < ((lap 0).drop 89).length := by rw [List.length_drop,len]; omega
    have first := spells_sound Phase89.verified.initial phase_spells j bound
    rw [Nat.zero_add,List.map_drop,List.getElem?_drop] at first
    have second := (walk 0 (89+j) (by omega)).2
    rw [show clock 0 = 0 from rfl,Nat.zero_add] at second
    exact Option.some.inj (first.symm.trans second)
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 2399 ≤ j by omega)
    rw [e,← Nat.add_assoc]
    exact (Phase89.synchronized u).2

theorem immediate_upper_bound :
    ∃ X : Finset Cell, X.card = 731 ∧
      ∀ j, turn (run X j) = turn (run seed (89+j)) :=
  ⟨Phase89.candidate.board,Phase89.cardinality,starts_at_89⟩

private theorem rr_spells :
    spells PhaseRR.candidate.start.beginPose PhaseRR.candidate.before
      (false :: false :: (lap 0).drop 89) = true := by
  rw [reconstructed]
  decide +kernel

theorem after_two (j : Nat) :
    turn (run PhaseRR.candidate.board (2+j)) = turn (run seed (89+j)) := by
  by_cases early : j < 2399
  · have len : (lap 0).length = 2488 := by rw [duration]
    have bound : j+2 < (false :: false :: (lap 0).drop 89).length := by
      rw [List.length_cons,List.length_cons,List.length_drop,len]
      omega
    have first := spells_sound PhaseRR.verified.initial rr_spells (j+2) bound
    rw [Nat.zero_add] at first
    change (((lap 0).drop 89).map letter)[j]? =
      some (turn (run PhaseRR.candidate.board (j+2))) at first
    rw [List.map_drop,List.getElem?_drop,Nat.add_comm j 2] at first
    have second := (walk 0 (89+j) (by omega)).2
    rw [show clock 0 = 0 from rfl,Nat.zero_add] at second
    exact Option.some.inj (first.symm.trans second)
  · obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 2399 ≤ j by omega)
    rw [e,← Nat.add_assoc,← Nat.add_assoc]
    exact PhaseRR.synchronized u

theorem two_step_upper_bound :
    ∃ X : Finset Cell, X.card = 730 ∧
      ∀ j, turn (run X (2+j)) = turn (run seed (89+j)) :=
  ⟨PhaseRR.candidate.board,PhaseRR.cardinality,after_two⟩

#print axioms immediate_upper_bound
#print axioms two_step_upper_bound

end Suffix
