import RectXYOptimal

/-!
Lifting a finite predecessor tree to all rectangles.

The score 2*cardinality + elapsed time increases by 32*(d+k) under
the enlargement. Each visited predecessor site must be in the same
deep quadrant as the corner. Both its preimage and the translated
ant pose are then uniquely determined.
-/
namespace RectXY.Startup
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix RectXY.Optimal
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V grid

/-- Any earlier trajectory reaching this pose and set pays at least g.
The number j is the already explored part of the startup history. -/
def Cost (g : Nat) (p : Pose) (X : Finset Cell) (j : Nat) :=
  ∀ (W : Finset Cell) (u : Nat) (s : Start), Covers W u s p X → g ≤ 2*W.card + u + j

theorem Cost.large {g j : Nat} {p : Pose} {X : Finset Cell}
    (h : g+6 ≤ 2*X.card+j) : Cost g p X j := by
  intro W u s covers
  have now := covers.card
  have growth := Growth.black_growth W 0 u
  rw [Nat.zero_add,show (run W 0).black = W from rfl] at growth
  omega

private theorem Cost.step {g j : Nat} {p : Pose} {X : Finset Cell}
    (enough : g ≤ 2*X.card+j)
    (right : Cost g (undo p false) (restore (prev p) false X) (j+1))
    (left : prev p ∈ X ∨ Cost g (undo p true) (restore (prev p) true X) (j+1)) :
    Cost g p X j := by
  intro W u s h
  cases u with
  | zero =>
    have now : X.card ≤ W.card := h.card
    omega
  | succ u =>
    cases b : colors (run W u) (pose (run W u)).1 with
    | false =>
      have ok := right W u s (h.retreat b).1
      omega
    | true =>
      obtain ⟨prior,white⟩ := h.retreat b
      have ok := left.resolve_left (white rfl) W u s prior
      omega

theorem translated {d k : Nat} {c : Quarter} {q : Cell} (h : deep c q = true) (z : Cell) :
    z = plus (delta d k c) q ↔ back d k z = q := by
  rw [← deep_probe d k c z q h]
  simp only [plus,minus,Prod.ext_iff]
  omega

theorem mark_at {d k : Nat} {c : Quarter} {q : Cell} {X Y : Finset Cell}
    (h : deep c q = true) (eq : Lift d k X Y) :
    plus (delta d k c) q ∈ X ↔ q ∈ Y := by
  rw [eq.1,(translated h _).mp rfl]

theorem restore_lift {d k : Nat} {c : Quarter} {q : Cell} {X Y : Finset Cell}
    (h : deep c q = true) (lift : Lift d k X Y) (b : Bool) :
    Lift d k (restore (plus (delta d k c) q) b X) (restore q b Y) := by
  have pair := mark_at h lift
  obtain ⟨proj,size⟩ := lift
  constructor
  · intro z
    cases b <;> simp [restore,translated h,proj]
  · by_cases old : q ∈ Y
    · have present := pair.mpr old
      have x := Finset.card_erase_add_one present
      have y := Finset.card_erase_add_one old
      cases b <;> simp only [restore,Bool.false_eq_true,if_false,if_true,
        Finset.card_insert_of_mem old,Finset.card_insert_of_mem present] <;> omega
    · have absent := mt pair.mp old
      cases b <;> simp only [restore,Bool.false_eq_true,if_false,if_true,
        Finset.erase_eq_of_not_mem absent,Finset.erase_eq_of_not_mem old,
        Finset.card_insert_of_not_mem old,Finset.card_insert_of_not_mem absent] <;> omega

private theorem prior (p : Pose) (v : Cell) :
    prev (slide v p) = plus v (prev p) := by
  simp only [prev,slide,minus,plus,Prod.ext_iff]
  omega

private theorem undo_slide (p : Pose) (v : Cell) (b : Bool) :
    undo (slide v p) b = slide v (undo p b) := Prod.ext (prior p v) rfl

/-- A base node certifies all possible enlargement parameters. -/
def Uniform (g : Nat) (c : Quarter) (p : Pose) (Y : Finset Cell) (j : Nat) :=
  ∀ d k X, Lift d k X Y → Cost (g+32*(d+k)) (slide (delta d k c) p) X j

private theorem Uniform.large {g j : Nat} {c : Quarter} {p : Pose} {Y : Finset Cell}
    (h : g+6 ≤ 2*Y.card+j) : Uniform g c p Y j := by
  intro d k X lift
  apply Cost.large
  rw [lift.2]
  omega

private theorem Uniform.step {g j : Nat} {c : Quarter} {p : Pose} {Y : Finset Cell}
    (safe : deep c (prev p) = true) (enough : g ≤ 2*Y.card+j)
    (right : Uniform g c (undo p false) (restore (prev p) false Y) (j+1))
    (left : prev p ∈ Y ∨ Uniform g c (undo p true) (restore (prev p) true Y) (j+1)) :
    Uniform g c p Y j := by
  intro d k X lift
  apply Cost.step
  · rw [lift.2]; omega
  · rw [prior,undo_slide]
    exact right _ _ _ (restore_lift safe lift _)
  · rw [prior,undo_slide,mark_at safe lift]
    exact left.imp_right fun h => h _ _ _ (restore_lift safe lift _)

/-- Only sites in the deep quadrant may be queried by a certificate.
The test may stop when the universal growth bound covers all prefixes. -/
def tree (g : Nat) (c : Quarter) : Nat → Pose → Nat → Nat → Nat → Bool
  | 0, _, _, n, j => decide (g+6 ≤ 2*n+j)
  | h+1, p, m, n, j =>
    if g+6 ≤ 2*n+j then true else
    if inside (prev p) = true ∧ deep c (prev p) = true ∧ g ≤ 2*n+j then
      let r := revise (prev p) false m n
      let l := revise (prev p) true m n
      tree g c h (undo p false) r.1 r.2 (j+1) &&
        (bit m (prev p) || tree g c h (undo p true) l.1 l.2 (j+1))
    else false

theorem tree_sound {g h m n j : Nat} {c : Quarter} {p : Pose}
    (count : (cells m).card = n) (pass : tree g c h p m n j = true) :
    Uniform g c p (cells m) j := by
  induction h generalizing p m n j with
  | zero =>
    rw [tree,decide_eq_true_eq] at pass
    apply Uniform.large
    rwa [count]
  | succ h ih =>
    rw [tree] at pass
    split at pass
    · rename_i high
      apply Uniform.large
      rwa [count]
    · split at pass
      · rename_i gate
        have branch (b : Bool)
            (ok : tree g c h (undo p b) (revise (prev p) b m n).1
              (revise (prev p) b m n).2 (j+1) = true) :
            Uniform g c (undo p b) (restore (prev p) b (cells m)) (j+1) := by
          obtain ⟨eq,num⟩ := revise_spec gate.1 b count
          rw [← eq]
          exact ih num ok
        simp only [Bool.and_eq_true,Bool.or_eq_true] at pass
        apply Uniform.step gate.2.1 (by rw [count]; exact gate.2.2) (branch false pass.1)
        exact pass.2.imp in_cells.mpr (branch true)
      · cases pass

end RectXY.Startup
