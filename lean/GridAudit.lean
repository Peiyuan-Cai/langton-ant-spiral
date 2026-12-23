import SmallSeed

/-! Independently read the text grid and state the result for the normalized board. -/
namespace GridAudit
open Ant
set_option Elab.async false
set_option maxHeartbeats 500000000
set_option maxRecDepth 200000

private def raw : List Char := (include_str "../board.txt").toList
private def readRows : Nat → List Char → List (List Char)
  | 0, _ => []
  | n+1, text => text.take 61 :: readRows n (text.drop 61)
private def rows := readRows 67 (raw.drop 8)

theorem format_ok :
    raw.take 8 = "29 54 0\n".toList ∧ raw.length = 4095 ∧
    rows.all (fun row => row[60]? == some '\n' &&
      (row.take 60).all (fun c => c == '.' || c == 'X')) = true :=
  by decide +kernel

/-- Row 29, column 54 is the origin. The top row is north. -/
def cells : List Cell :=
  (List.range 60).flatMap fun (j : Nat) =>
    (List.range 67).reverse.filterMap fun (i : Nat) =>
      if (rows[i]?.bind fun row => row[j]?) == some 'X'
      then some ((j : Int) - 54, 29 - (i : Int))
      else none

def board := cells.toFinset

private theorem input_eq :
    cells = SmallSeed.candidate.input.map
      (fun z => Corner.physical (SmallSeed.candidate.start.tr z)) :=
  by decide +kernel

theorem board_eq : board = SmallSeed.candidate.board := by
  unfold board
  rw [input_eq]
  ext p
  simp only [SmallSeed.Data.board, List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem statement :
    board.card = 173 ∧ (0,0) ∉ board ∧
    (∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run board t) ≠ turn (run board (t+P))) ∧
    ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run board (T+j))) := by
  rw [board_eq]
  exact ⟨SmallSeed.cardinality, of_decide_eq_false SmallSeed.initial_color,
    SmallSeed.nonperiodic, SmallSeed.not_highway⟩

#print axioms format_ok
#print axioms board_eq
#print axioms statement
end GridAudit
