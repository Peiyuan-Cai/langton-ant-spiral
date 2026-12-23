import Suffix.Laps
import Suffix.Coupling

/-!
A finite backward sweep. The seed replay uses the same unbounded dynamics
as the main theorem. A successful sweep checks the lower bound at every
offset, starting at zero and including the endpoint.
-/
namespace Suffix
open Ant Corner SmallSeed.Buffer
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap

/-- Set the bit at q to b and adjust the running cardinality. -/
def revise (q : Cell) (b : Bool) (m n : Nat) : Nat × Nat :=
  if bit m q = b then (m,n) else (toggle m q, if b then n+1 else n-1)

theorem revise_spec {q : Cell} (insideQ : inside q = true) (b : Bool) {m n : Nat}
    (count : (cells m).card = n) :
    cells (revise q b m n).1 = restore q b (cells m) ∧
    (cells (revise q b m n).1).card = (revise q b m n).2 := by
  have eq : cells (revise q b m n).1 = restore q b (cells m) := by
    ext z
    rw [in_cells]
    cases old : bit m q <;> cases b <;> by_cases e : z = q
    all_goals first
      | subst z; simp [revise,restore,old,in_cells,toggle_bit _ insideQ,Corner.flip]
      | simp [revise,restore,old,e,Ne.symm e,in_cells,toggle_bit _ insideQ,Corner.flip]
  refine ⟨eq,?_⟩
  rw [eq]
  cases old : bit m q with
  | false =>
    have absent : q ∉ cells m := by simp [in_cells,old]
    cases b <;> simp [restore,revise,old,Finset.erase_eq_of_not_mem absent,
      Finset.card_insert_of_not_mem absent,count]
  | true =>
    have mem : q ∈ cells m := in_cells.mpr old
    have card := Finset.card_erase_add_one mem
    cases b <;> simp [restore,revise,old,Finset.card_insert_of_mem mem,count]
    omega

def Certified (t m n : Nat) : Prop := Required t (cells m) ∧ (cells m).card = n

/-- The position of the predecessor is independent of the preceding turn. -/
def prev (p : Pose) := minus p.2 p.1

theorem Bound.step {p : Pose} {X : Finset Cell} {j : Nat}
    (cost : 1462 ≤ 2 * X.card + j)
    (right : Bound (undo p false) (restore (prev p) false X) (j+1))
    (left : prev p ∈ X ∨ Bound (undo p true) (restore (prev p) true X) (j+1)) :
    Bound p X j := by
  intro A u s h
  cases u with
  | zero =>
    have present : X.card ≤ A.card := h.card
    omega
  | succ u =>
    cases g : colors (run A u) (pose (run A u)).1 with
    | false =>
      have enough := right A u s (h.retreat g).1
      omega
    | true =>
      obtain ⟨back,white⟩ := h.retreat g
      have enough := left.resolve_left (white rfl) A u s back
      omega

/-- If the previous site is required black, the last turn can only have
been R. Otherwise check both R and L. Forgetting white requirements
allows more histories and cannot raise the certified minimum. -/
def explore : Nat → Pose → Nat → Nat → Nat → Bool
  | 0, _, _, n, j => decide (1468 ≤ 2*n + j)
  | d+1, p, m, n, j =>
    if 1468 ≤ 2*n + j then true else
    if inside (prev p) = true ∧ 1462 ≤ 2*n + j then
      let r := revise (prev p) false m n
      let l := revise (prev p) true m n
      explore d (undo p false) r.1 r.2 (j+1) &&
        (bit m (prev p) || explore d (undo p true) l.1 l.2 (j+1))
    else false

theorem explore_sound {d : Nat} {p : Pose} {m n j : Nat}
    (count : (cells m).card = n) (pass : explore d p m n j = true) :
    Bound p (cells m) j := by
  induction d generalizing p m n j with
  | zero =>
    rw [explore,decide_eq_true_eq] at pass
    apply Bound.of_large
    rwa [count]
  | succ d ih =>
    rw [explore] at pass
    split at pass
    · rename_i high
      apply Bound.of_large
      rwa [count]
    · split at pass
      · rename_i gate
        have branch (b : Bool)
            (ok : explore d (undo p b) (revise (prev p) b m n).1
              (revise (prev p) b m n).2 (j+1) = true) :
            Bound (undo p b) (restore (prev p) b (cells m)) (j+1) := by
          obtain ⟨eq,num⟩ := revise_spec gate.1 b count
          rw [← eq]
          exact ih num ok
        simp only [Bool.and_eq_true,Bool.or_eq_true] at pass
        apply Bound.step (by rw [count]; exact gate.2) (branch false pass.1)
        exact pass.2.imp in_cells.mpr (branch true)
      · cases pass

/-- For a reference phase where 734 required cells are already known
there is no need to enumerate predecessors. -/
theorem Strong.large {t : Nat} {X : Finset Cell}
    (req : Required t X) (count : 734 ≤ X.card) : Strong t :=
  ⟨X,req,by omega,Bound.of_large (by omega)⟩

/-- A successful test with at most sixteen backward turns, starting at
a reference phase. Covers all startup lengths, including zero. -/
theorem Strong.of_test {t m n : Nat} {p : Pose}
    (pos : pose (run seed t) = p) (h : Certified t m n)
    (count : 731 ≤ n) (pass : explore 16 p m n 0 = true) : Strong t := by
  refine ⟨cells m,h.1,by rw [h.2]; exact count,?_⟩
  rw [pos]
  exact explore_sound h.2 pass

/-- Sweep through one known reference word in reverse order. At each
position verify both the local black count and the bound for all possible
startup histories. The endpoint of each checked word has at least 734
required black cells, so no local search is needed at the endpoint. -/
def backwards : Pose → Word → Nat → Nat → Option (Nat × Nat)
  | _, [], m, n => if 734 ≤ n then some (m,n) else none
  | p, b :: w, m, n =>
    match backwards (advance p b) w m n with
    | none => none
    | some (u,v) =>
      let r := revise p.1 b u v
      if inside p.1 = true ∧ 731 ≤ r.2 ∧ explore 16 p r.1 r.2 0 = true then some r else none

theorem backwards_sound {p : Pose} {w : Word} {t m n : Nat} {r : Nat × Nat}
    (trace : Trace t p w) (valid : Certified (t+w.length) m n)
    (ok : backwards p w m n = some r) :
    Certified t r.1 r.2 ∧ ∀ j ≤ w.length, Strong (t+j) := by
  induction w generalizing p t r with
  | nil =>
    rw [backwards] at ok
    split at ok
    · rename_i bound
      obtain rfl := Option.some.inj ok
      refine ⟨valid,?_⟩
      intro j hj
      have e : j = 0 := by simpa using hj
      subst j
      exact Strong.large valid.1 (valid.2.symm ▸ bound)
    · cases ok
  | cons b w ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at valid
    rw [backwards] at ok
    cases tail : backwards (advance p b) w m n with
    | none => rw [tail] at ok; cases ok
    | some pair =>
      obtain ⟨u,v⟩ := pair
      obtain ⟨⟨required,count⟩,later⟩ := ih trace.tail valid tail
      rw [tail] at ok
      change (if inside p.1 = true ∧ 731 ≤ (revise p.1 b u v).2 ∧
        explore 16 p (revise p.1 b u v).1 (revise p.1 b u v).2 0 = true
        then some (revise p.1 b u v) else none) = some r at ok
      split at ok
      · rename_i bounds
        obtain rfl := Option.some.inj ok
        obtain ⟨eq,number⟩ := revise_spec bounds.1 b count
        have first : Required t (cells (revise p.1 b u v).1) := by
          rw [eq]
          exact (trace.previous required).1
        refine ⟨⟨first,number⟩,?_⟩
        intro j hj
        cases j with
        | zero => exact Strong.of_test trace.head.1 ⟨first,number⟩ bounds.2.1 bounds.2.2
        | succ j =>
          rw [Nat.add_succ,← Nat.succ_add]
          exact later j (Nat.le_of_succ_le_succ hj)
      · cases ok

end Suffix
