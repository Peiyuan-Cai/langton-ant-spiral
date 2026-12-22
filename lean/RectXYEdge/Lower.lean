import RectXYEdge.Startup

/-!
Apply the local and global startup bounds to arbitrary physical
trajectories. Agreement of infinite turns fixes the demanded colors
after one rigid alignment at the synchronization pose.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
open Suffix (restore)
open RectXY.Optimal (Seen Same Precise stage)
open RectXY.Startup (Cost)
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

variable {X Y Z : Finset Cell} {s : Start} {p : Pose} {u v t T : Nat}

private theorem previous {b : Bool} (loc : pose (run Y t) = s.frame p)
    (read : colors (run Y t) (s.tr p.1) = b) (next : Precise Y (t+1) s Z) :
    Precise Y t s (restore p.1 b Z) := by
  intro z
  by_cases here : p.1 = z
  · subst z
    have hit : Seen Y t s p.1 := ⟨0,congrArg Prod.fst loc⟩
    cases b <;> simp [restore,hit,read]
  · have visits : Seen Y t s z ↔ Seen Y (t+1) s z := by
      constructor
      · rintro ⟨i,h⟩
        cases i with
        | zero =>
          rw [Nat.add_zero,loc] at h
          exact False.elim (here (s.inj h))
        | succ i =>
          rw [show t+(i+1)=t+1+i by omega] at h
          exact ⟨i,h⟩
      · rintro ⟨i,h⟩
        exact ⟨i+1,by rw [show t+(i+1)=t+1+i by omega]; exact h⟩
    have col : colors (run Y (t+1)) (s.tr z) = colors (run Y t) (s.tr z) := by
      have flip := (one_step (run Y t) (b:=colors (run Y t) (pose (run Y t)).1) rfl).2.2
      have ne : (s.frame p).1 ≠ s.tr z := fun h => here (s.inj h)
      rw [run,flip,loc,Corner.flip,if_neg ne]
    rw [visits,← col,← next]
    cases b <;> simp [restore,Ne.symm here]

private theorem backward_trace {w : Word} (trace : Reads Y s t p w)
    (ends : Precise Y (t+w.length) s Z) (j : Nat) (hj : j ≤ w.length) :
    Precise Y (t+j) s (stage p w Z j) := by
  induction w generalizing p t j with
  | nil =>
    have e : j = 0 := by simpa using hj
    subst j
    exact ends
  | cons b w ih =>
    have tail : Reads Y s (t+1) (advance p b) w := by
      intro i hi
      have h := trace (i+1) (by simp [hi])
      rw [Nat.add_succ,← Nat.succ_add] at h
      exact h
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at ends
    cases j with
    | zero =>
      have loc : pose (run Y t) = s.frame p := (trace 0 (by simp)).1
      have now : letter b = turn (run Y t) := Option.some.inj (trace 0 (by simp)).2
      have read := (one_step (run Y t) (b:=colors (run Y t) (pose (run Y t)).1) rfl).1
      have inj : ∀ a b : Bool, letter a = letter b → a = b := by decide +kernel
      rw [loc] at read
      have eq : colors (run Y t) (s.tr p.1) = b := inj _ _ (now.trans read).symm
      exact previous loc eq (ih tail ends 0 (Nat.zero_le _))
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih tail ends j (Nat.le_of_succ_le_succ hj)

theorem phase_exact (b : Tables) (h : Link Y s t u v) {j : Nat}
    (hj : j ≤ (circuit u v).length) : Precise Y (t+j) s (phase u v j) := by
  have f := b.feasible u v
  obtain ⟨letters,later⟩ := h.next f
  exact backward_trace letters (later.precise f.next) j hj

theorem price (b : Tables) (u v : Nat) {j : Nat} (hj : j < (circuit u v).length) :
    Cost (950+32*(u+v)) (stop (start u v nw) ((circuit u v).take j)) (phase u v j) 0 := by
  by_cases early : j ≤ B.length
  · rw [split,List.take_append_of_le_length early]
    exact (b.local_tree u v).2.2 j early
  · apply Cost.large
    have h := b.after hj.le (by omega)
    omega

theorem startup (b : Tables) (h : Link Y s t u v) {j : Nat}
    (same : Same X T Y (t+j)) : 950 + 32*(u+v) ≤ 2*X.card+T := by
  induction j using Nat.strong_induction_on generalizing t u v with
  | h j ih =>
    have f := b.feasible u v
    by_cases early : j < (circuit u v).length
    · have exactSet := phase_exact b h early.le
      have loc := ((h.next f).1 j early).1
      obtain ⟨r,covers⟩ := exactSet.covered loc same
      exact price b u v early X T r covers
    · let k := j-(circuit u v).length
      have small : k < j := by unfold k; rw [duration] at early ⊢; omega
      have eq : t+j = t+(circuit u v).length+k := by unfold k; omega
      rw [eq] at same
      have next := ih k small (h.next f).2 same
      omega

theorem entrance_price (b : Tables) (h : Link Y s t u v)
    (same : Same X T Y t) : 969 + 32*(u+v) ≤ 2*X.card+T := by
  obtain ⟨r,covers⟩ := (h.precise (b.feasible u v)).covered h.1 same
  exact (b.local_tree u v).2.1 X T r covers

#print axioms startup
#print axioms entrance_price
end RectXY.Period.Edge
