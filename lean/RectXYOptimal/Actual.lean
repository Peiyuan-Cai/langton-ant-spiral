import RectXYOptimal.Lifetime
import RectXYOptimal.Model

/-! Connecting finite backward sweeps to infinite trajectories. -/
namespace RectXY.Optimal
open Ant Corner SmallSeed Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V grid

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

variable {Y Z : Finset Cell} {s : Start} {t x y : Nat} {p : Pose}

theorem seen_iff (h : Joined Y s t x y) (z : Cell) :
    Seen Y t s z ↔ ∃ i, T i (back x y z) ≠ [] := by
  constructor
  · rintro ⟨i,atSite⟩
    obtain ⟨n,j,e,hj⟩ := time_covers x y (Nat.le_add_right t i)
    rw [e,(h.forever n j hj).1] at atSite
    have eq : (stop (target (x+n) (y+n)) ((word (x+n) (y+n)).take j)).1 = z := s.inj atSite
    refine ⟨n,?_⟩
    rw [← history_later,← eq]
    exact read_at _ _ _ hj
  · rintro ⟨i,hit⟩
    rw [← history_later] at hit
    obtain ⟨j,hj,visit⟩ := visit_of_history hit
    have ge : t ≤ time t x y i+j := by have := time_ge t x y i; omega
    obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le ge
    refine ⟨m,?_⟩
    rw [← eq,(h.forever i j hj).1,Start.frame,visit]

theorem at_start (h : Joined Y s t x y) : Precise Y t s (Family.marks x y) := by
  intro z
  rw [seen_iff h]
  have col (hit : ∃ i, T i (back x y z) ≠ []) :
      colors (run Y t) (s.tr z) = true ↔ z ∈ Family.marks x y := by
    rw [h.2 z hit,← Buffer.reference_color,Family.marks_spec]
    change decide (physical (back x y z) ∈ seed) = true ↔ back x y z ∈ grid
    rw [decide_eq_true_eq,seed_iff]
  constructor
  · intro hz
    obtain ⟨i,hit⟩ := (live_marks hz).2
    rw [Nat.zero_add] at hit
    exact ⟨(col ⟨i,hit⟩).mpr hz,i,hit⟩
  · exact fun h => (col h.2).mp h.1

theorem at_lap (h : Joined Y s t x y) (n : Nat) :
    Precise Y (time t x y n) s (Family.marks (x+n) (y+n)) := at_start (h.later n)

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

private theorem backward {w : Word} (trace : Reads Y s t p w)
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

theorem at_phase (h : Joined Y s t x y) (n j : Nat) (hj : j ≤ (word (x+n) (y+n)).length) :
    Precise Y (time t x y n+j) s
      (stage (target (x+n) (y+n)) (word (x+n) (y+n)) (Family.marks (x+n+1) (y+n+1)) j) := by
  have later := at_lap h (n+1)
  rw [time,Nat.add_succ,Nat.add_succ] at later
  exact backward (h.forever n) later j hj

end RectXY.Optimal
