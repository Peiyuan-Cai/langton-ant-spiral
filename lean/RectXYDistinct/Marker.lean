import RectXY

/-!
Recognizing the northeast corner from letters alone.

The first seventeen letters RRRLRLLLLRRRRLRRR of A and B mark exactly
the starts of corner blocks in the permitted concatenations of A, B and V.
The actual A word cannot begin at a B marker, by their letters at offset
235. All checks include windows straddling two adjacent blocks.
-/
namespace RectXY
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] A B V lap word seed

/-- The indicated finite word occurs in the infinite stream at offset t. -/
def Says (u : Nat → Char) (t : Nat) (w : Word) : Prop :=
  ∀ j < w.length, (w.map letter)[j]? = some (u (t+j))

namespace Says
variable {u v : Nat → Char} {t s : Nat} {w r : Word}

theorem split (h : Says u t (w ++ r)) : Says u t w ∧ Says u (t+w.length) r := by
  constructor
  · intro j hj
    have a := h j (by rw [List.length_append]; omega)
    rwa [List.getElem?_map,List.getElem?_append_left hj,← List.getElem?_map] at a
  · intro j hj
    have a := h (w.length+j) (by rw [List.length_append]; omega)
    rwa [List.getElem?_map,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      ← List.getElem?_map,← Nat.add_assoc] at a

theorem append (h : Says u t w) (g : Says u (t+w.length) r) :
    Says u t (w ++ r) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases before : j < w.length
  · rw [List.getElem?_map,List.getElem?_append_left before,← List.getElem?_map]
    exact h _ before
  · rw [List.getElem?_map,List.getElem?_append_right (by omega),← List.getElem?_map]
    have a := g (j-w.length) (by omega)
    rwa [show t+w.length+(j-w.length) = t+j by omega] at a

theorem transport (h : Says u t w) (same : ∀ i, u (t+i) = v (s+i)) : Says v s w :=
  fun j hj => (h j hj).trans (congrArg some (same j))

end Says

namespace Marker
variable {u : Nat → Char} {t : Nat}

private def marker := "RRRLRLLLLRRRRLRRR".toList

/-- Inspect each of the first n starting positions once. The following
block supplies the lookahead for windows crossing a block boundary. -/
private def inspect : Nat → List Char → Bool → Bool
  | 0, _, _ => true
  | _+1, [], _ => false
  | n+1, c::cs, first =>
    (first || !((c::cs).take 17 == marker)) && inspect n cs false

private theorem inspect_sound {n j : Nat} {cs : List Char} {first : Bool}
    (ok : inspect n cs first = true) (hj : j < n)
    (hit : (cs.drop j).take 17 = marker) :
    first = true ∧ j = 0 := by
  induction n generalizing j cs first with
  | zero => omega
  | succ n ih =>
    cases cs with
    | nil => cases ok
    | cons c cs =>
      rw [inspect,Bool.and_eq_true] at ok
      cases j with
      | zero =>
        rw [List.drop_zero] at hit
        exact ⟨by simpa [hit] using ok.1,rfl⟩
      | succ j =>
        rw [List.drop_succ_cons] at hit
        have no := (ih ok.2 (Nat.lt_of_succ_lt_succ hj) hit).1
        contradiction

private def scan (w r : Word) (first : Bool) : Bool :=
  inspect w.length ((w ++ r).map letter) first

set_option maxRecDepth 10000 in
set_option maxHeartbeats 200000000 in
private theorem checked :
    scan B V true = true ∧ scan A V true = true ∧
    scan V V false = true ∧ scan V B false = true ∧ scan V A false = true ∧
    (A.map letter).take 17 = "RRRLRLLLLRRRRLRRR".toList ∧
    (A.map letter)[235]? = some 'L' ∧ (B.map letter)[235]? = some 'R' := by
  rw [measured.1,measured.2.1,measured.2.2]
  decide +kernel

private theorem recognized {w r : Word} {first : Bool}
    (pass : scan w r first = true) (room : 17 ≤ r.length)
    (here : Says u t w) (after : Says u (t+w.length) r)
    {j : Nat} (hj : j < w.length) (hit : Says u (t+j) A) :
    first = true ∧ j = 0 := by
  have eq : (((w ++ r).map letter).drop j).take 17 = (A.map letter).take 17 := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < 17
    · rw [List.getElem?_take_of_lt hi,List.getElem?_take_of_lt hi,List.getElem?_drop,
        (here.append after) (j+i) (by rw [List.length_append]; omega),
        hit i (by rw [lengths_letters.2.1]; omega),Nat.add_assoc]
    · rw [List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) (by omega)),
        List.getElem?_eq_none (Nat.le_trans (List.length_take_le _ _) (by omega))]
  exact inspect_sound pass hj (eq.trans checked.2.2.2.2.2.1)

private theorem no_overlap (b : Says u t B) (a : Says u t A) : False := by
  have x := a 235 (by rw [lengths_letters.2.1]; decide)
  have y := b 235 (by rw [lengths_letters.1]; decide)
  have e := x.trans y.symm
  rw [checked.2.2.2.2.2.2.1,checked.2.2.2.2.2.2.2] at e
  contradiction

/-- A cannot start in the interior of A itself. -/
theorem only_start (a : Says u t A) (next : Says u (t+A.length) V)
    {j : Nat} (hj : j < A.length) (hit : Says u (t+j) A) : j = 0 :=
  (recognized checked.2.1 (by rw [lengths_letters.2.2.1]; decide) a next hj hit).2

/-- A stretch that contains no start of A, including its first site
and excluding the endpoint. -/
def Quiet (u : Nat → Char) (t n : Nat) : Prop := ∀ j < n, ¬ Says u (t+j) A

theorem Quiet.join {m n : Nat} (h : Quiet u t m) (g : Quiet u (t+m) n) :
    Quiet u t (m+n) := by
  intro j hj hit
  by_cases a : j < m
  · exact h _ a hit
  · exact g (j-m) (by omega) (by rwa [show t+m+(j-m) = t+j by omega])

private theorem short (b : Says u t B) (next : Says u (t+B.length) V) :
    Quiet u t B.length := by
  intro j hj hit
  have e := (recognized checked.1 (by rw [lengths_letters.2.2.1]; decide) b next hj hit).2
  subst j
  exact no_overlap b hit

private theorem connector {r : Word} (p : r = V ∨ r = B ∨ r = A)
    (here : Says u t V) (next : Says u (t+V.length) r) : Quiet u t V.length := by
  have proof : scan V r false = true ∧ 17 ≤ r.length := by
    rcases p with rfl|rfl|rfl
    · exact ⟨checked.2.2.1,by rw [lengths_letters.2.2.1]; decide⟩
    · exact ⟨checked.2.2.2.1,by rw [lengths_letters.1]; decide⟩
    · exact ⟨checked.2.2.2.2.1,by rw [lengths_letters.2.1]; decide⟩
  intro j hj hit
  have impossible := (recognized proof.1 proof.2 here next hj hit).1
  contradiction

theorem first {n : Nat} (pos : 0 < n) (line : Says u t (copies V n)) : Says u t V := by
  cases n with
  | zero => omega
  | succ n =>
    rw [copies] at line
    exact line.split.1

theorem line {n : Nat} {r : Word} (p : r = B ∨ r = A)
    (body : Says u t (copies V n)) (next : Says u (t+(copies V n).length) r) :
    Quiet u t (copies V n).length := by
  induction n generalizing t with
  | zero => exact fun _ h => by simp [copies] at h
  | succ n ih =>
    rw [copies] at body
    rw [copies,List.length_append,← Nat.add_assoc] at next
    rw [copies,List.length_append]
    have head : Quiet u t V.length := by
      by_cases e : n = 0
      · subst n
        exact connector (Or.inr p) body.split.1 next
      · exact connector (Or.inl rfl) body.split.1 (first (by omega) body.split.2)
    exact head.join (ih body.split.2 next)

theorem side_quiet {n : Nat} {r : Word} (pos : 0 < n) (p : r = B ∨ r = A)
    (body : Says u t (B ++ copies V n)) (next : Says u (t+(B ++ copies V n).length) r) :
    Quiet u t (B ++ copies V n).length := by
  rw [List.length_append,← Nat.add_assoc] at next
  rw [List.length_append]
  obtain ⟨front,remainder⟩ := body.split
  exact (short front (first pos remainder)).join (line p remainder next)

#print axioms only_start
#print axioms side_quiet

end Marker
end RectXY
