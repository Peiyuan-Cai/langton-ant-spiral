import Suffix.Weight

/-!
Backward propagation of the set of necessary black cells through a
prescribed path. The definition is independent of any finite window.
-/
namespace RectXY.Optimal
open Ant Corner Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] A B V seed lap

/-- Black cells needed at the start of the word, given the ones needed
after the word. A first visit overrides the terminal requirement. -/
def need : Pose → Word → Finset Cell → Finset Cell
  | _, [], X => X
  | p, b::w, X => restore p.1 b (need (advance p b) w X)

def stage (p : Pose) (w : Word) (X : Finset Cell) (j : Nat) :=
  need (stop p (w.take j)) (w.drop j) X

theorem need_mem (p : Pose) (w : Word) (X : Finset Cell) (z : Cell) :
    z ∈ need p w X ↔
      match history z p w with
      | [] => z ∈ X
      | b::_ => b = true := by
  induction w generalizing p with
  | nil => simp [need,history]
  | cons b w ih =>
    by_cases e : p.1 = z
    · subst z
      cases b <;> simp [need,restore,history]
    · have ne := Ne.symm e
      cases b <;> simp [need,restore,history,e,ne,ih]

theorem need_append (p : Pose) (w r : Word) (X : Finset Cell) :
    need p (w ++ r) X = need p w (need (stop p w) r X) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [List.cons_append,need,need,stop,ih]

theorem stage_left {p : Pose} {w r : Word} {X : Finset Cell} {j : Nat}
    (hj : j ≤ w.length) :
    stage p (w ++ r) X j = stage p w (need (stop p w) r X) j := by
  induction w generalizing p j with
  | nil =>
    have e : j = 0 := by simpa using hj
    subst j
    rfl
  | cons b w ih =>
    cases j with
    | zero => exact need_append _ _ _ _
    | succ j => exact ih (p:=advance p b) (Nat.le_of_succ_le_succ hj)

/-- A uniform lower bound at every offset, including the endpoint. -/
def Good (n : Nat) (p : Pose) (w : Word) (X : Finset Cell) :=
  ∀ j ≤ w.length, n ≤ (stage p w X j).card

theorem Good.append {n : Nat} {p : Pose} {w r : Word} {X : Finset Cell}
    (front : Good n p w (need (stop p w) r X)) (tail : Good n (stop p w) r X) :
    Good n p (w ++ r) X := by
  intro j hj
  by_cases early : j ≤ w.length
  · rw [stage_left early]
    exact front j early
  · rw [List.length_append] at hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show w.length ≤ j by omega)
    unfold stage
    rw [List.take_append,List.drop_append,stop_join]
    exact tail _ (by omega)

/-- An L leaves its site white. The next required set cannot contain it.
This condition is all that is needed for the backward gain estimate. -/
def Valid : Pose → Word → Finset Cell → Prop
  | _, [], _ => True
  | p, b::w, X => Valid (advance p b) w X ∧
      (b = true → p.1 ∉ need (advance p b) w X)

theorem Valid.of_legal {p : Pose} {w : Word} {X : Finset Cell} {c d : Board}
    (path : Legal p w c d) (black : ∀ z ∈ X, d z = true) :
    Valid p w X ∧ ∀ z ∈ need p w X, c z = true := by
  induction w generalizing p c with
  | nil => exact ⟨True.intro,fun z hz => (path z).trans (black z hz)⟩
  | cons b w ih =>
    obtain ⟨read,rest⟩ := (legal_cons ..).mp path
    obtain ⟨valid,prior⟩ := ih rest
    refine ⟨⟨valid,?_⟩,?_⟩
    · intro left marked
      have e := prior _ marked
      simp [Corner.flip,read,left] at e
    · intro z hz
      rw [need] at hz
      by_cases atP : p.1 = z
      · subst z
        cases b with
        | true => exact read
        | false => simp [restore] at hz
      · have mem : z ∈ need (advance p b) w X := by
          cases b <;> simpa [restore,Ne.symm atP] using hz
        simpa only [Corner.flip,if_neg atP] using prior z mem

theorem Valid.split {p : Pose} {w r : Word} {X : Finset Cell}
    (h : Valid p (w ++ r) X) :
    Valid p w (need (stop p w) r X) ∧ Valid (stop p w) r X := by
  induction w generalizing p with
  | nil => exact ⟨True.intro,h⟩
  | cons b w ih =>
    rw [List.cons_append,Valid] at h
    obtain ⟨early,late⟩ := ih h.1
    rw [need_append] at h
    exact ⟨⟨early,h.2⟩,late⟩

private theorem gain_bound {p : Pose} {w : Word} {X : Finset Cell}
    (h : Valid p w X) :
    (X.card : Int) ≤ ((need p w X).card : Int) + (score w).1 := by
  induction w generalizing p with
  | nil => simp [score,need]
  | cons b w ih =>
    have later := ih h.1
    cases b with
    | true =>
      have new := Finset.card_insert_of_not_mem (h.2 rfl)
      simp only [need,restore,if_true,new,score,gain]
      omega
    | false =>
      have gone : (need (advance p false) w X).card ≤
          ((need (advance p false) w X).erase p.1).card + 1 := by
        by_cases mem : p.1 ∈ need (advance p false) w X
        · exact (Finset.card_erase_add_one mem).symm.le
        · rw [Finset.erase_eq_of_not_mem mem]; omega
      simp only [need,restore,Bool.false_eq_true,if_false,score,gain]
      omega

private theorem suffix_bound {p : Pose} {w : Word} {X : Finset Cell} (h : Valid p w X)
    (j : Nat) (hj : j ≤ w.length) :
    (X.card : Int) ≤ ((stage p w X j).card : Int) + (score w).2 := by
  induction w generalizing p j with
  | nil =>
    have e : j = 0 := by simpa using hj
    subst j
    simp [stage,need,score]
  | cons b w ih =>
    cases j with
    | zero =>
      have a := gain_bound h
      change (X.card : Int) ≤ ((need p (b::w) X).card : Int) + _
      simp only [score] at a ⊢
      omega
    | succ j =>
      have a := ih h.1 j (Nat.le_of_succ_le_succ hj)
      change (X.card : Int) ≤ ((stage (advance p b) w X j).card : Int) + _
      simp only [score]
      omega

private theorem budget (n : Nat) : Budget (copies V n) 0 := by
  have v : Budget V 0 := by rw [measured.2.2]; unfold Budget; decide +kernel
  induction n with
  | zero => simp [copies,Budget,score]
  | succ n ih => exact v.join ih

/-- The whole lane has net gain zero. Any suffix gains at most one. -/
theorem Valid.lane {p : Pose} {n : Nat} {X : Finset Cell}
    (h : Valid p (copies V n) X) :
    X.card ≤ (need p (copies V n) X).card ∧ Good (X.card-1) p (copies V n) X := by
  obtain ⟨_,net,peak⟩ := budget n
  constructor
  · have g := gain_bound h
    omega
  · intro j hj
    have g := suffix_bound h j hj
    omega

end RectXY.Optimal
