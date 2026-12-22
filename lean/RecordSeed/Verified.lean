import RecordSeed.ReplayA
import RecordSeed.ReplayB
import RecordSeed.ReplayC
import RecordSeed.ReplayD

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

-- Keep proof assembly from unnecessarily evaluating long trajectories.
attribute [local irreducible] drive

theorem verified : Checks candidate where
  fits := by decide +kernel
  encoded := by decide +kernel
  distinct := by decide +kernel
  replay := (chain ant0 (chain ant1 (chain ant2 (chain ant3 (chain ant4 (chain ant5 (chain ant6 (chain ant7 (chain ant8 (chain ant9 (chain ant10 (chain ant11 (chain ant12 ant13)))))))))))))
  refReplay := by
    have replayed := (chain ref0 (chain ref1 (chain ref2 ref3)))
    exact replayed
  united := by decide +kernel
  projected := by decide +kernel
  closed := by decide +kernel
  clear := by decide +kernel

theorem cardinality : candidate.board.card = 167 := verified.card

theorem initial_color : decide ((0,0) ∈ candidate.board) = false :=
  verified.origin_color.trans (by decide +kernel)

theorem counterexample :
    ∃ X : Finset Cell, X.card = 167 ∧
      (∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run X t) ≠ turn (run X (t+P))) ∧
      ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) :=
  ⟨candidate.board,cardinality,verified.nonperiodic,verified.not_highway⟩

theorem ref_time : clock candidate.lapNo = 7848 := by decide +kernel

theorem synchronized (t : Nat) :
    pose (run candidate.board (26298 + t)) = candidate.start.frame (pose (run seed (7848 + t))) ∧
    turn (run candidate.board (26298 + t)) = turn (run seed (7848 + t)) :=
  ⟨(verified.sync t).1,verified.turns t⟩


/-- Conditional optimality for this exact turn prefix, with the head normalized.
This places no restriction on the size of a seed with a different prefix. -/
theorem prefix_bound (B : Finset Cell)
    (same : ∀ j < 20190, turn (run candidate.board j) = turn (run B j)) :
    167 ≤ B.card :=
  verified.prefix_bound (n:=20190) (chain ant0 (chain ant1 (chain ant2 (chain ant3 (chain ant4 (chain ant5 (chain ant6 (chain ant7 (chain ant8 ant9))))))))) same

#print axioms prefix_bound
end RecordSeed
