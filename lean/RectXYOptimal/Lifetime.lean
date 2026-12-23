import RectXYFamily
import Suffix.Base

/-!
All sites of each enlarged grid are eventually visited. The existing
837-cell lower certificate at regular lap three already accounts for
every site of that enlarged grid. Pulling it inward gives the claim for
every original mark, with no further evaluations of the trajectory.
-/
namespace RectXY.Optimal
open Ant Corner SmallSeed Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] seed lap word A B V grid D

private theorem live_step (k : Nat) (z : Cell) :
    Live (k+1) z ↔ Live k (f z) := by
  refine ⟨?_,Live.advance⟩
  rintro ⟨black,i,hit⟩
  rw [show k+1+i = k+i+1 by omega] at hit
  have absent : z ∉ D := fun h => hit (lemma3 _ _ h)
  have copyColor := ((cases_iff k).mp (follows k).union).copy z absent
  exact ⟨copyColor.symm.trans black,i,by rwa [comparison] at hit⟩

theorem read_at (p : Pose) (u : Word) (j : Nat) (hj : j < u.length) :
    history (stop p (u.take j)).1 p u ≠ [] := by
  induction u generalizing p j with
  | nil => simp at hj
  | cons b u ih =>
    cases j with
    | zero => simp [history,stop]
    | succ j =>
      simp only [List.take_succ_cons,stop,history]
      split
      · exact List.cons_ne_nil _ _
      · exact ih _ j (Nat.lt_of_succ_lt_succ hj)

private theorem live_three {z : Cell} (hz : z ∈ cells start3) : Live 3 z := by
  obtain ⟨black,t,le,pos⟩ := at_three.1 z hz
  obtain ⟨k,j,e,hr⟩ := covers t
  have monotone {u v : Nat} (h : u ≤ v) : clock u ≤ clock v := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih => rw [tick]; omega
  have ge : 3 ≤ k := by
    by_contra lt
    have bound := monotone (show k+1 ≤ 3 by omega)
    rw [tick] at bound
    omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ge
  refine ⟨black,i,?_⟩
  rw [← pos,e,(walk _ _ hr).1]
  exact read_at _ _ _ hr

private theorem live_base (z : Cell) : Live 3 z ↔ Live 0 (back 3 3 z) := by
  rw [live_step 2,live_step 1,live_step 0]
  rfl

private def farther (x : Int) := if x < 0 then x-2 else x+2

private theorem onto (n : Nat) (q : Cell) : ∃ z, rewind n z = q := by
  induction n with
  | zero => exact ⟨q,rfl⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    have a (x : Int) : shrink (farther x) = x := by
      rw [Corner.preimages]
      unfold farther
      split <;> omega
    have eq : f (farther z.1,farther z.2) = z := Prod.ext (a _) (a _)
    exact ⟨_,by rw [rewind,eq,h]⟩

theorem all_live {q : Cell} (black : q ∈ grid) : Live 0 q := by
  have sub : cells start3 ⊆ Family.marks 3 3 := by
    intro z hz
    have b := ((live_base z).mp (live_three hz)).1
    rw [Family.marks_spec]
    exact (seed_iff _).mp (of_decide_eq_true b)
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Family.marks_count,at_three.2])
  obtain ⟨z,hz⟩ := onto 3 q
  change back 3 3 z = q at hz
  rw [← hz] at black ⊢
  apply (live_base _).mp
  apply live_three
  rwa [eq,Family.marks_spec]

theorem live_marks {x y : Nat} {z : Cell} (mark : z ∈ Family.marks x y) :
    Live 0 (back x y z) :=
  all_live ((Family.marks_spec x y z).mp mark)

end RectXY.Optimal
