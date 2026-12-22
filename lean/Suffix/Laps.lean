import Suffix.Required

/-!
Lap-start witnesses for the first three laps and for every later lap.
Tests of the 0th lap live in the finite buffer. All propagation arguments
use the original infinite-grid equations.
-/
namespace Suffix
open Ant Corner SmallSeed SmallSeed.Buffer
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap referenceMask firstData D
set_option maxRecDepth 4000

def cells (m : Nat) := (sites m).toFinset

theorem in_cells {m : Nat} {z : Cell} : z ∈ cells m ↔ bit m z = true :=
  List.mem_toFinset.trans (sites_spec m z)

theorem count_cells (m : Nat) : (cells m).card = (sites m).length :=
  List.toFinset_card_of_nodup (sites_distinct m)

/-- A black cell that will be read during this lap or a later lap. -/
def Live (k : Nat) (z : Cell) : Prop :=
  color k z = true ∧ ∃ i, T (k+i) z ≠ []

private theorem visit_of_history {z : Cell} {p : Pose} {w : Word} (h : history z p w ≠ []) :
    ∃ j < w.length, (stop p (w.take j)).1 = z := by
  induction w generalizing p with
  | nil => simp [history] at h
  | cons b w ih =>
    by_cases here : p.1 = z
    · exact ⟨0,by simp,here⟩
    · rw [history,if_neg here] at h
      obtain ⟨j,jlt,read⟩ := ih h
      exact ⟨j+1,by simp [jlt],read⟩

private theorem later_clock (k i : Nat) : clock k ≤ clock (k+i) := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [Nat.add_succ,tick]; omega

theorem required_of_live {k : Nat} {X : Finset Cell} (h : ∀ z ∈ X, Live k z) :
    Required (clock k) X := by
  intro z hz
  obtain ⟨col,i,visit⟩ := h z hz
  obtain ⟨j,hj,pos⟩ := visit_of_history (z:=z) (p:=entry Quarter.nw (k+i))
    (w:=lap (k+i)) visit
  exact ⟨col,clock (k+i) + j,by have := later_clock k i; omega,
    by rw [(walk _ _ hj).1,pos]⟩

/-- Every preimage of a live site is live one lap later. -/
theorem Live.advance {k : Nat} {z : Cell} (h : Live k (f z)) : Live (k+1) z := by
  obtain ⟨col,i,visit⟩ := h
  constructor
  · have rule := (cases_iff k).mp (follows k).union
    by_cases extra : z ∈ D
    · exact (rule.extras z extra).1
    · exact (rule.copy z extra).trans col
  · refine ⟨i,?_⟩
    rw [show k+1+i = (k+i)+1 by omega,comparison]
    exact visit

theorem Live.descendants {k : Nat} {z : Cell} (h : Live 0 (rewind k z)) :
    Live k z := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih => exact (ih (z:=f z) h).advance

private def outer (v : Int) : Int := if v < 0 then v-2 else v+2

private def liftSite (z : Cell) : Cell := (outer z.1,outer z.2)

private theorem right_inv (z : Cell) : f (liftSite z) = z := by
  have h (v : Int) : shrink (outer v) = v := by
    rw [preimages]
    unfold outer
    split <;> omega
  exact Prod.ext (h _) (h _)

/-- One distinct live descendant for every live site, for arbitrarily
many laps. Multiplicities greater than one only strengthen this bound. -/
theorem persist {k n : Nat}
    (initial : ∃ X : Finset Cell, (∀ z ∈ X, Live k z) ∧ n ≤ X.card)
    (m : Nat) (hm : k ≤ m) : ∃ X : Finset Cell, Required (clock m) X ∧ n ≤ X.card := by
  suffices ∃ X : Finset Cell, (∀ z ∈ X, Live m z) ∧ n ≤ X.card by
    obtain ⟨X,live,count⟩ := this
    exact ⟨X,required_of_live live,count⟩
  induction hm with
  | refl => exact initial
  | step hm ih =>
    obtain ⟨X,live,count⟩ := ih
    have inj : Function.Injective liftSite :=
      fun x y e => (right_inv x).symm.trans ((congrArg f e).trans (right_inv y))
    refine ⟨X.image liftSite,?_,by rwa [Finset.card_image_of_injective _ inj]⟩
    intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    apply Live.advance
    rw [right_inv]
    exact live _ hq

/-- Collect a subset of the read sites. Skipping sites outside the buffer
can only weaken the lower bound. -/
def footprint (p : Pose) : Word → Nat
  | [] => 0
  | b :: w =>
    let tail := footprint (advance p b) w
    if inside p.1 then put tail p.1 else tail

private theorem footprint_sound {p : Pose} {w : Word} {z : Cell}
    (h : bit (footprint p w) z = true) : history z p w ≠ [] := by
  induction w generalizing p with
  | nil => simp [footprint,bit] at h
  | cons b w ih =>
    by_cases here : p.1 = z
    · simp [history,here]
    · rw [history,if_neg here]
      apply ih
      rw [footprint] at h
      split at h
      · rename_i insideP
        exact ((put_bit _ insideP _).mp h).resolve_left (Ne.symm here)
      · exact h

def touched (F : Nat) (z : Cell) := (List.range 7).any (fun i => bit F (rewind i z))

theorem base_live {F : Nat} (ok : footprint origin firstData = F)
    (hit : (sites referenceMask).all (touched F) = true)
    {z : Cell} (black : bit referenceMask z = true) : Live 0 z := by
  have test := List.all_eq_true.mp hit z ((sites_spec _ _).mpr black)
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp test
  refine ⟨?_,i,?_⟩
  · change colors (run seed 0) z = true
    rw [reference_color]
    exact black
  · rw [compare_many,T,reconstructed,show entry Quarter.nw 0 = origin from rfl]
    rw [← ok] at hi
    exact footprint_sound hi

theorem mask_live {k m : Nat} (init : ∀ z, bit referenceMask z = true → Live 0 z)
    (test : (sites m).all (fun z => bit referenceMask (rewind k z)) = true) :
    ∀ z ∈ cells m, Live k z := by
  intro z hz
  have used := List.all_eq_true.mp test z (List.mem_toFinset.mp hz)
  exact (init _ used).descendants

end Suffix
