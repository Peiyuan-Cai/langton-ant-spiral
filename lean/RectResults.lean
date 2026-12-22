import RectXYFamily
import RectXYDistinct
import TallSeed
import WideSeed

/-!
Countably many inequivalent turn sequences and two finite examples.
The comparison allows arbitrary offsets for both infinite streams.
-/
namespace RectResults
open Ant Corner

/-- Any two of these inputs with different indices have no common infinite
turn suffix. This excludes every shift, including shifts within a corner. -/
theorem infinite_family :
    ∃ B : Nat → Finset Cell,
      (∀ d, (B d).card = 741 + 16*d) ∧
      (∀ d T P : Nat, 0 < P → ∃ j ≥ T, turn (run (B d) j) ≠ turn (run (B d) (j+P))) ∧
      (∀ d e : Nat, d ≠ e → ∀ a b : Nat, ∃ j : Nat,
        turn (run (B d) (a+j)) ≠ turn (run (B e) (b+j))) := by
  refine ⟨fun d => RectXY.Family.board d 0,?_,?_,?_⟩
  · intro d
    simpa using RectXY.Family.cardinality d 0
  · intro d
    exact (RectXY.Family.joined d 0).nonperiodic
  · intro d e h
    exact RectXY.distinct (RectXY.Family.joined d 0) (RectXY.Family.joined e 0) (by omega)

/-- Vertical and horizontal elongations with the same absolute difference
of one still have disjoint sets of infinite turn suffixes. -/
theorem different_rectangles (a b : Nat) :
    ∃ j, turn (run TallSeed.candidate.board (a+j)) ≠
      turn (run WideSeed.candidate.board (b+j)) :=
  RectXY.distinct TallSeed.joined WideSeed.joined (by decide) a b

theorem no_reference_suffix (a b : Nat) :
    (∃ j, turn (run WideSeed.candidate.board (a+j)) ≠ turn (run seed (b+j))) ∧
    (∃ j, turn (run TallSeed.candidate.board (a+j)) ≠ turn (run seed (b+j))) :=
  ⟨RectXY.distinct_from_reference WideSeed.joined (by decide) a b,
   RectXY.distinct_from_reference TallSeed.joined (by decide) a b⟩

/-- Includes every other input that follows the original spiral after a delay. -/
theorem no_square_suffix {X Y : Finset Cell} {u v t x y : Nat} {s : SmallSeed.Start}
    (rect : RectXY.Joined Y s t x y) (ne : x ≠ y)
    (matchRef : ∀ j, turn (run X (u+j)) = turn (run seed (v+j))) (a b : Nat) :
    ∃ j, turn (run Y (a+j)) ≠ turn (run X (b+j)) := by
  obtain ⟨i,diff⟩ := RectXY.distinct_from_reference rect ne (a+u) (v+b)
  refine ⟨u+i,?_⟩
  rw [show b+(u+i) = u+(b+i) by omega,matchRef,← Nat.add_assoc,← Nat.add_assoc]
  exact diff

theorem explicit :
    ∃ B : Finset Cell, B.card = 145 ∧
      (∀ T P : Nat, 0 < P → ∃ j ≥ T, turn (run B j) ≠ turn (run B (j+P))) ∧
      (∀ a b : Nat, ∃ j : Nat, turn (run B (a+j)) ≠ turn (run seed (b+j))) :=
  ⟨WideSeed.candidate.board, WideSeed.cardinality, WideSeed.nonperiodic,
    fun a b => (no_reference_suffix a b).1⟩

#print axioms infinite_family
#print axioms different_rectangles
#print axioms no_reference_suffix
#print axioms no_square_suffix
#print axioms explicit
end RectResults
