import RectXYEdge.All
import RectXYStartup.Cost

/-!
Only a translated 18 by 12 window is queried by the predecessor
trees. A sparse mask represents the colors in that window, while
the separate counter records the total demand on the whole lattice.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix
open RectXY.Startup (Cost)
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

def Slice (δ : Cell) (X : Finset Cell) (m : Nat) :=
  ∀ z, window z = true → (plus δ z ∈ X ↔ bit m z = true)

variable {u v m n g i : Nat} {δ z : Cell} {X : Finset Cell} {p : Pose}

private theorem fits {q : Cell} (hq : window q = true) : inside q = true := by
  simp only [window,inside,decide_eq_true_eq] at hq ⊢
  omega

theorem Slice.paint (h : Slice δ X m) {q : Cell} (hq : inside q = true) (b : Bool) (n : Nat) :
    Slice δ (restore (plus δ q) b X) (revise q b m n).1 := by
  intro z hz
  have eq := (revise_spec hq b (m:=m) rfl).1
  have same : (revise q b m n).1 = (revise q b m (cells m).card).1 := by
    unfold revise
    split <;> rfl
  have inj : plus δ z = plus δ q ↔ z = q := by
    simp only [plus,Prod.ext_iff]
    omega
  rw [same,← in_cells,eq]
  cases b <;> simp only [restore,Bool.false_eq_true,if_false,if_true,Finset.mem_insert,
    Finset.mem_erase,ne_eq,inj,h z hz,in_cells]

theorem Slice.adjust (h : Slice δ X m) {q : Cell} (hq : window q = true)
    (size : X.card = n + i) (pos : 0 < n) (b : Bool) :
    (restore (plus δ q) b X).card = (revise q b m n).2 + i := by
  cases old : bit m q with
  | false =>
    have no : plus δ q ∉ X := fun e => Bool.false_ne_true (old.symm.trans ((h _ hq).mp e))
    cases b <;> simp [restore,revise,old,Finset.erase_eq_of_not_mem no,
      Finset.card_insert_of_not_mem no,size]
    omega
  | true =>
    have yes := (h _ hq).mpr old
    have erased := Finset.card_erase_add_one yes
    cases b <;> simp [restore,revise,old,Finset.card_insert_of_mem yes,size]
    omega

noncomputable def gateDemand (u v : Nat) :=
  Optimal.need (gate u v nw) (track u v nw) (terminal u v nw)

theorem Tables.front (t : Tables) (u v : Nat) :
    Slice (drift u v nw) (gateDemand u v) frontMask := by
  intro q hq
  have miss : history (plus (drift u v nw) q) (gate u v nw) (track u v nw) = [] := by
    by_contra hit
    rw [gate,track,history_slide] at hit
    have a := straight nw _ _ hit
    simp only [wall,window,decide_eq_true_eq,minus,plus] at a hq
    omega
  rw [gateDemand,Optimal.need_mem,miss]
  exact t.aligned u v q hq

private theorem step_cost {g j : Nat} {p : Pose} {X : Finset Cell}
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

private theorem prior (p : Pose) (v : Cell) :
    prev (slide v p) = plus v (prev p) := by
  simp only [prev,slide,minus,plus,Prod.ext_iff]
  omega

private theorem undo_slide (p : Pose) (v : Cell) (b : Bool) :
    undo (slide v p) b = slide v (undo p b) := Prod.ext (prior p v) rfl



def tree (goal : Nat) : Nat → Pose → Nat → Nat → Nat → Bool
  | 0, _, _, n, j => decide (goal+6 ≤ 2*n+j)
  | h+1, p, m, n, j =>
    if goal+6 ≤ 2*n+j then true
    else if window (prev p) = true ∧ 0 < n ∧ goal ≤ 2*n+j then
      let r := revise (prev p) false m n
      let l := revise (prev p) true m n
      tree goal h (undo p false) r.1 r.2 (j+1) &&
        (bit m (prev p) || tree goal h (undo p true) l.1 l.2 (j+1))
    else false

theorem tree_sound {h j : Nat} (view : Slice δ X m) (size : X.card = n + i)
    (yes : tree g h p m n j = true) :
    Cost (g+2*i) (slide δ p) X j := by
  induction h generalizing p m n j X with
  | zero =>
    rw [tree,decide_eq_true_eq] at yes
    apply Cost.large
    omega
  | succ h ih =>
    rw [tree] at yes
    split at yes
    · apply Cost.large
      omega
    · split at yes
      · rename_i valid
        have branch (b : Bool)
            (ok : tree g h (undo p b) (revise (prev p) b m n).1
              (revise (prev p) b m n).2 (j+1) = true) :
            Cost (g+2*i) (undo (slide δ p) b) (restore (prev (slide δ p)) b X) (j+1) := by
          rw [undo_slide,prior]
          exact ih (view.paint (fits valid.1) b n) (view.adjust valid.1 size valid.2.1 b) ok
        rw [Bool.and_eq_true,Bool.or_eq_true] at yes
        apply step_cost (by omega) (branch false yes.1)
        rcases yes.2 with marked|ok
        · left
          rw [prior]
          exact (view _ valid.1).mpr marked
        · exact Or.inr (branch true ok)
      · cases yes

#print axioms Tables.front
#print axioms tree_sound
end RectXY.Period.Edge
