import Corner.Match

/-! Appendix B.2 and the separation argument on page 7. -/
namespace Corner
open Ant Quarter

def allAt (test : Cell → Bool) (p : Pose) : Word → Bool
  | [] => true
  | b::w => test p.1 && allAt test (advance p b) w

def Within (test : Cell → Bool) (p : Pose) (w : Word) : Prop :=
  ∀ z, history z p w ≠ [] → test z = true

/-- A test at every pre-turn position controls all nonempty lists. -/
theorem checked {test : Cell → Bool} {p : Pose} {w : Word} (h : allAt test p w = true) :
    Within test p w := by
  induction w generalizing p with
  | nil => intro z hn; exact (hn rfl).elim
  | cons b w ih =>
    rw [allAt,Bool.and_eq_true] at h
    intro z hn
    by_cases e : p.1 = z
    · exact e ▸ h.1
    · rw [history,if_neg e] at hn
      exact ih h.2 z hn

def deep (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -3 ∧ 3 ≤ z.2)
  | sw => decide (z.1 ≤ -3 ∧ z.2 ≤ -3)
  | se => decide (3 ≤ z.1 ∧ z.2 ≤ -3)
  | ne => decide (3 ≤ z.1 ∧ 3 ≤ z.2)

def half (c : Quarter) (z : Cell) : Bool :=
  match c with
  | nw => decide (z.1 ≤ -3)
  | sw => decide (z.2 ≤ -3)
  | se => decide (3 ≤ z.1)
  | ne => decide (3 ≤ z.2)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 30000000 in
/-- B.2. For each corner and its outgoing run on lap 0, check the
corner and first V at that corner, and the last V at the next corner.
In particular the last V of the north run is checked in the northwest. -/
theorem B2 (c : Quarter) :
    allAt (deep c) (entry c 0) (block c) = true ∧
    allAt (deep c) (beginRun c 0) V = true ∧
    allAt (deep (nextQ c)) (lastStart c 0) V = true := by
  cases c <;>
    simp only [block,lastStart,beginnings.1,beginnings.2.1,beginnings.2.2.1,
      beginnings.2.2.2,measured.1,measured.2.1,measured.2.2] <;> decide +kernel

/-- Both absolute coordinates increase by two under the corner's own
shift. The corner and its adjacent connectors stay at least three out. -/
theorem farther (c : Quarter) (z : Cell) (h : deep c z = true) :
    deep c (plus (shift c) z) = true ∧
    (plus (shift c) z).1.natAbs = z.1.natAbs + 2 ∧
    (plus (shift c) z).2.natAbs = z.2.natAbs + 2 := by
  cases c <;> simp only [deep,shift,plus,decide_eq_true_eq] at * <;> omega

private theorem move_out {c : Quarter} {p : Pose} {w : Word} (h : Within (deep c) p w) :
    Within (deep c) (slide (shift c) p) w := by
  intro z g
  rw [history_slide] at g
  have result := (farther c _ (h _ g)).1
  simpa [plus,minus] using result

/-- The same bounds hold on lap k for every corner and both ends of
every run. This uses the matched last connector, not a scan over laps. -/
theorem neighbors (c : Quarter) (k : Nat) :
    Within (deep c) (entry c k) (block c) ∧
    Within (deep c) (beginRun c k) V ∧
    Within (deep (nextQ c)) (lastStart c k) V := by
  induction k with
  | zero => exact ⟨checked (B2 c).1,checked (B2 c).2.1,checked (B2 c).2.2⟩
  | succ k ih =>
    rw [entry_shift,begin_shift,last_shift]
    exact ⟨move_out ih.1,move_out ih.2.1,move_out ih.2.2⟩

/-- Every one of the four available slides preserves the quarter of
a square this far from the cuts. The unshifted square is included. -/
theorem same_quarter (c s : Quarter) (z : Cell) (h : deep c z = true) :
    quarter z = c ∧ quarter (plus (shift s) z) = c := by
  cases c <;> cases s <;>
    simp only [deep,quarter,plus,shift,decide_eq_true_eq] at * <;>
    split_ifs <;> first | omega | exact ⟨rfl,rfl⟩

private theorem deep_half {c : Quarter} {z : Cell} (h : deep c z = true) :
    half c z = true := by
  cases c <;> simp only [deep,half,decide_eq_true_eq] at * <;> omega

private theorem parallel (c : Quarter) (z : Cell) :
    half c (minus (along c) z) = half c z := by
  cases c <;> simp [half,along,minus]

/-- The successive connectors are translates parallel to the side.
The whole run has the same row or column bound as its first V. -/
theorem run_bound (c : Quarter) (k n : Nat) :
    Within (half c) (beginRun c k) (copies V n) := by
  induction n with
  | zero => intro z h; exact (h rfl).elim
  | succ n ih =>
    intro z h
    rw [copies,history_join,single,history_slide] at h
    by_cases g : history z (beginRun c k) V = []
    · rw [g,List.nil_append] at h
      exact (parallel c z).symm.trans (ih _ h)
    · exact deep_half ((neighbors c k).2.1 z g)

/-- A run stays on its own side of the cut even after any of the four
slides. Thus its square can only be in one of the two adjacent quarters. -/
theorem stays (c s : Quarter) (z : Cell) (h : half c z = true) :
    (quarter z = c ∨ quarter z = nextQ c) ∧
    (quarter (plus (shift s) z) = c ∨ quarter (plus (shift s) z) = nextQ c) := by
  cases c <;> cases s <;>
    simp only [half,quarter,plus,shift,nextQ,decide_eq_true_eq] at * <;>
    split_ifs <;> first | omega | simp

#print axioms checked
#print axioms B2
#print axioms farther
#print axioms neighbors
#print axioms same_quarter
#print axioms run_bound
#print axioms stays
end Corner
