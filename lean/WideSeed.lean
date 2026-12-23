import WideSeed.Verified

namespace WideSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem laps (n : Nat) :
    RectXY.Reads candidate.board candidate.start (RectXY.time 24218 1 0 n)
      (RectXY.target (1+n) (0+n)) (RectXY.word (1+n) (0+n)) :=
  joined.forever n

theorem nonperiodic (T P : Nat) (hp : 0 < P) :
    ∃ t ≥ T, turn (run candidate.board t) ≠ turn (run candidate.board (t+P)) :=
  joined.nonperiodic T P hp

theorem not_highway :
    ¬ ∃ T r : Nat, r < 104 ∧
      ∀ j : Nat, w[(r+j)%104]? = some (turn (run candidate.board (T+j))) :=
  joined.not_highway

theorem counterexample :
    ∃ X : Finset Cell, X.card = 145 ∧
      (∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run X t) ≠ turn (run X (t+P))) ∧
      ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j))) :=
  ⟨candidate.board,cardinality,nonperiodic,not_highway⟩

#print axioms verified
#print axioms cardinality
#print axioms initial_color
#print axioms joined
#print axioms laps
#print axioms nonperiodic
#print axioms not_highway
#print axioms counterexample

end WideSeed
