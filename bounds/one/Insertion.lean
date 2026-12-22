/-
A line of sites differing by multiples of a displacement is indexed by
integers. Each entry holds the list of colours read at that site in time
order. Even the permanent highway visits each individual site finitely.
-/
import Std

namespace OneMark

abbrev Visits := Int → List Bool

def forward (B : Visits) : Nat → Visits
  | 0, _ => []
  | n + 1, x => forward B n x ++ B (x - n)

def backward (R : Visits) : Nat → Visits
  | 0, _ => []
  | n + 1, x => R (x - n) ++ backward R n x

theorem forward_split (B : Visits) (n : Nat) (x : Int) :
    forward B (n + 1) x = B x ++ forward B n (x - 1) := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [forward, ih, forward, List.append_assoc]
    have : x - ((n + 1 : Nat) : Int) = x - 1 - (n : Int) := by omega
    rw [this]

theorem backward_split (R : Visits) (n : Nat) (x : Int) :
    backward R (n + 1) x = backward R n (x - 1) ++ R x := by
  induction n with
  | zero => simp [backward]
  | succ n ih =>
    rw [backward, ih, backward, List.append_assoc]
    have : x - ((n + 1 : Nat) : Int) = x - 1 - (n : Int) := by omega
    rw [this]

def word (P B C R Q : Visits) (n : Nat) (x : Int) : List Bool :=
  P x ++ forward B n x ++ C (x - n) ++ backward R n x ++ Q x

def consistent : Bool → List Bool → Prop
  | _, [] => True
  | b, c :: cs => c = b ∧ consistent (!b) cs

/-- The moving mark and moving middle are translated by the number of
repetitions. The two repeated blocks occur in opposite chronological orders. -/
theorem line_insertion (P B C R Q : Visits) (Z : Int → Bool)
    (cut : Int) (m : Nat)
    (fixed : ∀ x, cut ≤ x → P x = [] ∧ Q x = [])
    (blocks : ∀ x, cut < x → B x = [] ∧ R x = [])
    (moving : ∀ x, x ≤ cut - m →
        C x = [] ∧ Z x = false ∧ B x = [] ∧ R x = [])
    (base : ∀ x, consistent (Z (x - m)) (word P B C R Q m x)) :
    ∀ n : Nat, m ≤ n → ∀ x, consistent (Z (x - n)) (word P B C R Q n x) := by
  intro n hn
  induction hn with
  | refl => exact base
  | @step n hn ih =>
    have order : m ≤ n := hn
    intro x
    by_cases side : x ≤ cut
    · obtain ⟨c, z, b, r⟩ := moving (x - n) (by omega)
      obtain ⟨c', z', _, _⟩ := moving (x - ((n + 1 : Nat) : Int)) (by omega)
      have same := ih x
      simp only [word, forward, backward, c, c', z, z', b, r, List.append_nil,
        List.nil_append] at same ⊢
      exact same
    · obtain ⟨p, q⟩ := fixed x (by omega)
      obtain ⟨p', q'⟩ := fixed (x - 1) (by omega)
      obtain ⟨b, r⟩ := blocks x (by omega)
      have eq : x - ((n + 1 : Nat) : Int) = x - 1 - (n : Int) := by omega
      have same := ih (x - 1)
      simp only [word, forward_split, backward_split, p, q, p', q', b, r, eq,
        List.append_nil, List.nil_append] at same ⊢
      exact same

/-- The turn script determines its own geometric path. This separate predicate
checks the board reads and flips along that path. -/
def follows {α : Type} [DecidableEq α] : (α → Bool) → List (α × Bool) → Prop
  | _, [] => True
  | b, (p, c) :: xs =>
      c = b p ∧ follows (fun q => if q = p then !c else b q) xs

def atSite {α : Type} [DecidableEq α] (q : α) : List (α × Bool) → List Bool
  | [] => []
  | (p,c) :: xs => if q = p then c :: atSite q xs else atSite q xs

theorem replay {α : Type} [DecidableEq α] (b : α → Bool) (xs : List (α × Bool))
    (h : ∀ p, consistent (b p) (atSite p xs)) : follows b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons event xs ih =>
    obtain ⟨p, c⟩ := event
    have now := h p
    simp only [atSite, if_true, consistent] at now
    refine ⟨now.1, ih _ ?_⟩
    intro q
    by_cases eq : q = p
    · subst q
      rw [if_pos rfl, now.1]
      exact now.2
    · simpa only [atSite, if_neg eq] using h q

theorem consistent_prefix (b : Bool) (xs ys : List Bool)
    (h : consistent b (xs ++ ys)) : consistent b xs := by
  induction xs generalizing b with
  | nil => trivial
  | cons c xs ih =>
    simp only [List.cons_append, consistent] at h ⊢
    exact ⟨h.1, ih _ h.2⟩

/-- Apply the visit-list test to any finite prefix of an infinite script
whose visit lists at individual sites are finite. -/
theorem replay_prefix {α : Type} [DecidableEq α] (b : α → Bool) (full : α → List Bool)
    (ok : ∀ p, consistent (b p) (full p))
    (xs : List (α × Bool)) (initial : ∀ p, ∃ ys, full p = atSite p xs ++ ys) :
    follows b xs := by
  apply replay
  intro p
  obtain ⟨ys,h⟩ := initial p
  apply consistent_prefix _ _ ys
  rw [← h]
  exact ok p

#print axioms replay_prefix

#print axioms line_insertion
end OneMark
