import RecordSeed.Verified

/-! Main conclusions for the explicit list in RecordSeed/Input.lean. -/
namespace RecordSeed
open SmallSeed
open Ant

/-- Any positive candidate period has disagreements arbitrarily far out. -/
theorem nonperiodic (T P : Nat) (hp : 0 < P) :
    ∃ t ≥ T, turn (run candidate.board t) ≠ turn (run candidate.board (t + P)) :=
  verified.nonperiodic T P hp

/-- This board refutes the exact standard-highway predicate of Challenge.lean. -/
theorem not_highway :
    ¬ ∃ T r : Nat, r < 104 ∧
      ∀ j : Nat, w[(r+j)%104]? = some (turn (run candidate.board (T+j))) :=
  verified.not_highway

#check initial_color
#check counterexample
#check cardinality
#check synchronized
#check nonperiodic
#check not_highway
#print axioms verified
#print axioms initial_color
#print axioms cardinality
#print axioms synchronized
#print axioms nonperiodic
#print axioms not_highway
#print axioms counterexample

end RecordSeed
