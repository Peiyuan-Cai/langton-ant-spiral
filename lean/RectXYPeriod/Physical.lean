import RectXYPeriod.Minima
import RectXYPeriod.Realize

/-!
Turn suffixes can be compared without an assumed spatial alignment.
The actual ant realizes its exact future demand, and every ant with
the same infinite turn sequence covers a rigid copy of that demand.
-/
namespace RectXY.Period
open Ant Corner Quarter SmallSeed
open Suffix (restore)
open RectXY.Optimal (Same Seen Precise stage)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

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

theorem duration (u v : Nat) :
    (circuit u v).length = 1464 + 64*(u+v) := by
  simp only [circuit,part,track,slots,List.length_append,span]
  have hn : block nw = B := rfl
  have hw : block sw = B := rfl
  have hs : block se = B := rfl
  have he : block ne = A := rfl
  rw [hn,hw,hs,he,lengths_letters.1,lengths_letters.2.1]
  omega

private theorem complete (h : Link Y s t u v) (f : Feasible u v) (k : Nat)
    (hu : 8 ≤ u+k) (hv : 8 ≤ v+k) : Precise Y t s (marks u v) := by
  induction k generalizing u v t with
  | zero =>
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ u by omega)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le (show 8 ≤ v by omega)
    rw [Nat.add_comm 8 x,Nat.add_comm 8 y] at h ⊢
    rw [regular_marks]
    exact Optimal.at_start h.regular
  | succ k ih =>
    obtain ⟨path,later⟩ := h.next f
    have exactEnd := ih later f.next (by omega) (by omega)
    rw [backward]
    exact backward_trace path exactEnd 0 (Nat.zero_le _)

theorem Link.precise (h : Link Y s t u v) (f : Feasible u v) :
    Precise Y t s (marks u v) := complete h f 8 (by omega) (by omega)

theorem Link.phasewise (h : Link Y s t u v) (f : Feasible u v) {j : Nat}
    (hj : j < (circuit u v).length) :
    (∃ W : Finset Cell, W.card = (phase u v j).card ∧ Same W 0 Y (t+j)) ∧
    (∀ X T, Same X T Y (t+j) → (phase u v j).card ≤ (run X T).black.card) := by
  obtain ⟨path,later⟩ := h.next f
  have exactSet := backward_trace path (later.precise f.next) j hj.le
  have loc := (path j hj).1
  constructor
  · obtain ⟨W,count,matching⟩ := exactSet.attain loc
    exact ⟨W,count,fun i => by rw [Nat.zero_add]; exact matching i⟩
  · intro X T same
    obtain ⟨_,present⟩ := exactSet.covered loc same
    exact present.card

theorem Link.lower (h : Link Y s t u v) (f : Feasible u v)
    (e : ∀ i, Estimates (u+i) (v+i)) {j : Nat} (same : Same X T Y (t+j)) :
    475 + 16*(u+v) ≤ (run X T).black.card := by
  induction j using Nat.strong_induction_on generalizing t u v with
  | h j ih =>
    by_cases early : j < (circuit u v).length
    · exact ((e 0).all f j early.le).trans ((h.phasewise f early).2 X T same)
    · let r := j - (circuit u v).length
      have less : r < j := by unfold r; rw [duration] at early ⊢; omega
      have eq : t+j = t+(circuit u v).length+r := by unfold r; omega
      rw [eq] at same
      have shifted (i : Nat) : Estimates (u+1+i) (v+1+i) := by
        rw [Nat.add_right_comm u 1 i,Nat.add_right_comm v 1 i]
        exact e (i+1)
      have a := ih r less (h.next f).2 f.next shifted same
      omega

theorem Link.attain (h : Link Y s t u v) (f : Feasible u v) (e : Estimates u v) :
    ∃ W : Finset Cell, W.card = 475 + 16*(u+v) ∧ Same W 0 Y (t+89) := by
  obtain ⟨W,k,m⟩ := (h.phasewise f (j:=89) (by rw [duration]; omega)).1
  rw [phase_first u v (j:=89) (by rw [lengths_letters.1]; omega)] at k
  exact ⟨W,k.trans e.exact89,m⟩

#print axioms Link.lower
#print axioms Link.attain
end RectXY.Period
