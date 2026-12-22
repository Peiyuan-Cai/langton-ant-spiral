import Corner.Initial

/-!
B.1. Simulate the grid once. Extract B, A and V from the actual record,
then use those blocks for the proposed walks. Data on the right of
the replay equality help reduction only. Nothing about a later lap is assumed.
-/
namespace Corner
open Ant Bits

def copies (u : Word) : Nat → Word
  | 0 => []
  | n+1 => u ++ copies u n

def four (b a v : Word) (k : Nat) : Word :=
  (b ++ copies v (11+k)) ++ (b ++ copies v (9+k)) ++
  (b ++ copies v (9+k)) ++ (a ++ copies v (9+k))

def encode (w : String) := w.toList.map fun c => c == 'L'
def afterMask := 0x33000000000000000000000003e4c0000000030000000000002c493000000030000000000003511240000002d000000000002ecc4700000012c000000000033113e800000055333333333029cc0000000000b7ffffffffeb2911f80000002d8cccccccccaacc3e800000028c00000000033d180800000010240000000038ac7080000000412000000008a01064000000008200000000709c0070000000281000000000429003800000028180000000012c000800000010000000000005100040000000400000000000120007000000008000000000004000380000002800000000000000008000000280000000000000000400000010000000000000000070000000480000000000000003800000008000000000000000080000002c80000000000000004000000288000000000000000700000010c8000000000000003800000048800000000000000080000002cc800000000000000400000038880000000000000070000001fcc80000000000000380000004f880000000000000080000001c74800000000000004000000045380000000000000700000001dc5000000000000038000000044400000000000000800000001c5a000000000000040000000044200000000000007000000001c200000000000003800000000720000000000000080000000032000000000000004000000003a000000000000007000000001d0000000000000038000000005800000000000000800000000200000000000000040000000038000000000000007000000001c0000000000000038000000004000000000000000800000000200000000000000040000000038000000000000007000000001c0000000000000038000000004000000000000000800000000200000000000000040000000038000000000000007000000001c0000000000000038000000004000000000000000800000000200000000000000340000000038000000000000017000000001c00000000000000b80000000040000000000000098000000002000000000000009c0000000038000000000000087000000001c00000000000008440000000040000000000000b4700000000200000000000000444000000038000000000000147700000001c0000000000000394400000004000000000000025c7000000020000000000000023e4000000380000000000000267f0000001c0000000000000022380000004000000000000002668000000200000000000000022400000038000400000000002610000001c0009000000000032280000004001140000000001268000000200069000000000082000000038012840000000009240000001c00721c0000000048100000004c100a200000000062800000021c6a3e666666666368000000203179ffffffffffda00000002f866a99999999999540000003f1129800000000006900000000067280000000000168000002f911980000000000018000001c466e80000000000018000000491158000000000000000000019246800000000000000000000064f800000000000000000000001980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def shortData := encode "RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"
def longData := encode "RRRLRLLLLRRRRLRRRRLRLLRRRRLLRLRLRLRLRLRRLRRLLLLRRLLLLRRLRRRRLRRRRLLLLRLRRLLRLRRLLLLRRLLLLRRLRRRRLRLRRLLRLRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRLLLLRRLLRLRRRRLRLLRRLLRRLRLLRRRRLLRLRRLLRLRRRRLLLLRLR"
def laneData := encode "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
def firstData := four shortData longData laneData 0

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 100000000

/-- An actual forward run with no turn word as input, from the printed grid. -/
theorem replay :
    simulate 2488 origin initialMask = some (firstData,afterMask) := by decide +kernel

/-- The first 2,488 turns and final colors agree everywhere with the finite replay. -/
theorem first_execution :
    firstData.length = 2488 ∧ Legal origin firstData (colors (run seed 0)) (bit afterMask) ∧
    Follows seed 0 origin firstData (bit afterMask) := by
  have h := simulate_sound replay
  have ok := h.2
  rw [← input_color] at ok
  exact ⟨h.1,ok,execute (initial_pose seed) ok⟩

def a (t : Nat) := turn (run seed t)
def record : List Char := (List.range 2488).map a

/-- Each turn of the record is the turn made by the original ant at that time. -/
theorem record_eq : record = firstData.map letter := by
  apply List.ext_getElem?
  intro i
  rw [record,List.getElem?_map]
  by_cases h : i < 2488
  · have here := first_execution.2.2.visits i (by rw [first_execution.1]; exact h)
    rw [List.getElem?_range h,here.2,Nat.zero_add]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega),
        List.getElem?_eq_none (by rw [List.length_map,first_execution.1]; omega)]
    rfl

def readBits (s : List Char) : Word := s.map fun c => c == 'L'
def B := readBits (record.take 303)
def A := readBits ((record.drop 1837).take 363)
def V := readBits (record.drop 2456)
def lap (k : Nat) := four B A V k

/-- The three blocks extracted at their offsets in the actual record.
The northeast offset is 303+352+303+288+303+288. -/
theorem measured : B = shortData ∧ A = longData ∧ V = laneData := by
  unfold B A V
  rw [record_eq]
  decide +kernel

/-- The turn counts, the complete printed connector, the common prefix
and the two different sixteenth letters at zero-based offset 15. -/
theorem lengths_letters :
    B.length = 303 ∧ A.length = 363 ∧ V.length = 32 ∧
    V.map letter = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR".toList ∧
    V.take 15 = B.take 15 ∧ (V.map letter)[15]? = some 'L' ∧
    (B.map letter)[15]? = some 'R' := by
  rw [measured.1,measured.2.1,measured.2.2]
  decide +kernel

/-- The measured blocks in (1) reconstruct the entire first lap. -/
theorem reconstructed : lap 0 = firstData := by
  rw [lap,measured.1,measured.2.1,measured.2.2]
  rfl

/-- The exact word identity of B.1, with actual letters. -/
theorem first_lap : record = (lap 0).map letter := by rw [record_eq,reconstructed]

/-- Before update 2488 the ant is at (−10,42), north, with the computed board. -/
theorem after_first :
    pose (run seed 2488) = ((-10,42),(0,1)) ∧ colors (run seed 2488) = bit afterMask := by
  have hp := first_execution.2.2.finish
  have hc := first_execution.2.2.board
  rw [first_execution.1,Nat.zero_add] at hp hc
  refine ⟨hp.trans ?_,hc⟩
  decide +kernel

#print axioms replay
#print axioms first_execution
#print axioms record_eq
#print axioms measured
#print axioms lengths_letters
#print axioms reconstructed
#print axioms first_lap
#print axioms after_first
end Corner
