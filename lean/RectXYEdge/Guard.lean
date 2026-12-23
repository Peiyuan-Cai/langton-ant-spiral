import RectXYSigned

/-!
A guard contains only sites which are never read. To exhibit one,
miss its sites for one lap and send them into the next guard. Only
the pair (2,2) has a self-loop.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

def Invisible (u v g : Nat) := ∀ z, bit g z = true → ¬ active u v z

variable {u v g m d : Nat}

theorem miss_of_test (h : allAt (fun z => !(bit g z)) (start u v nw) (circuit u v) = true)
    {z : Cell} (hz : bit g z = true) : reads u v z = [] := by
  by_contra hit
  have bad : (!bit g z) = true := checked h z (by simpa only [reads] using hit)
  simp [hz] at bad

theorem anchor
    (avoid : allAt (fun z => !(bit g z)) (start 2 2 nw) (circuit 2 2) = true)
    (closed : ∀ z, bit g z = true → bit g (fold .y (fold .x z)) = true) : Invisible 2 2 g := by
  rintro z hz ⟨i,hit⟩
  induction i generalizing z with
  | zero => exact hit (miss_of_test avoid hz)
  | succ i ih =>
    rw [sequence,after_one] at hit
    exact ih _ (closed z hz) hit

theorem descend (known : Invisible (cap u) (cap v) g)
    (map : ∀ z, bit d z = true → bit g (project u v z) = true) : Invisible u v d := by
  rintro z hz ⟨i,hit⟩
  rw [sequence,reduce] at hit
  exact known _ (map z hz) ⟨i,hit⟩

theorem guard_earlier (h : Invisible (u+1) (v+1) g)
    (miss : allAt (fun z => !(bit g z)) (start u v nw) (circuit u v) = true) :
    Invisible u v g := by
  rintro z hz ⟨i,hit⟩
  cases i with
  | zero => exact hit (miss_of_test miss hz)
  | succ i =>
    rw [shift] at hit
    exact h z hz ⟨i,hit⟩

theorem inclusion {L : List Cell} {g d n : Nat} {P : Cell → Cell}
    (check : L.all inside = true ∧ pack L = (d,n) ∧
      L.all (fun z => bit g (P z)) = true) :
    ∀ z, bit d z = true → bit g (P z) = true := by
  intro z hz
  have eq := (pack_spec L check.1).1 z
  rw [check.2.1] at eq
  exact List.all_eq_true.mp check.2.2 z (eq.mp hz)

private theorem agreed {u v : Nat} {z : Cell} {f : Nat → Bool}
    (h : Compatible (sequence u v z) f) (hit : active u v z) (yes : f 0 = true) :
    z ∈ marks u v := by
  rw [marked]
  obtain ⟨i,hi⟩ := hit
  induction i generalizing u v f with
  | zero =>
    have e := h 0
    rw [one]
    change accepts (f 0) (f 1) (reads u v z) at e
    change reads u v z ≠ [] at hi
    cases eq : reads u v z with
    | nil => contradiction
    | cons b w =>
      rw [eq] at e
      exact e.1.symm.trans yes
  | succ i ih =>
    have e := h 0
    rw [one]
    change accepts (f 0) (f 1) (reads u v z) at e
    cases eq : reads u v z with
    | nil =>
      rw [eq] at e
      rw [shift] at hi
      exact ih (later_compatible h) (Eq.trans (Eq.symm e) yes) hi
    | cons b w =>
      rw [eq] at e
      exact e.1.symm.trans yes

theorem extend {C : Board}
    (path : Legal (start u v nw) (circuit u v) C (bit (m ||| d)))
    (actual : Suffix.cells m = marks (u+1) (v+1))
    (guard : Invisible (u+1) (v+1) d)
    (good : Feasible (u+1) (v+1)) : Feasible u v := by
  intro z
  have aligned : ∃ f, Compatible (sequence (u+1) (v+1) z) f ∧ f 0 = bit (m ||| d) z := by
    by_cases active0 : active (u+1) (v+1) z
    · obtain ⟨f,hf⟩ := good z
      refine ⟨f,hf,Bool.eq_iff_iff.mpr ?_⟩
      rw [bit_union,or_iff_left (fun hz => guard z hz active0),← Suffix.in_cells,actual]
      exact ⟨agreed hf active0,fun hz => compatible_first hf ((marked _ _ _).mp hz)⟩
    · refine ⟨fun _ => bit (m ||| d) z,?_,rfl⟩
      intro i
      have empty : sequence (u+1) (v+1) z i = [] := by
        by_contra hit
        exact active0 ⟨i,hit⟩
      rw [empty,accepts]
  obtain ⟨f,hf,eq⟩ := aligned
  let F : Nat → Bool := fun i => match i with | 0 => C z | n+1 => f n
  refine ⟨F,?_⟩
  intro i
  cases i with
  | zero =>
    change accepts (C z) (f 0) (reads u v z)
    rw [eq,reads]
    exact path z
  | succ i =>
    rw [shift]
    exact hf i

#print axioms extend
end RectXY.Period.Edge
