import SmallSeed.Bridge

/-!
A conditional lower bound for a prescribed turn prefix.

Any other finite seed, started at the normalized pose, with all the same
turns through time n-1, must contain each black cell read by then. This
is a restriction on a single prefix, not a universal lower bound.
-/
namespace SmallSeed
open Ant Corner Buffer
set_option maxHeartbeats 2000000

theorem same_read (a b : State) (h : turn a = turn b) :
    colors a (pose a).1 = colors b (pose b).1 := by
  have inj : ∀ x y : Bool, letter x = letter y → x = y := by decide +kernel
  have ha := (one_step a (b:=colors a (pose a).1) rfl).1
  have hb := (one_step b (b:=colors b (pose b).1) rfl).1
  exact inj _ _ (ha.symm.trans (h.trans hb))

/-- The prefix fixes every pose. Every color difference persists at the
same site, since both ants toggle exactly the same cell on each step. -/
private theorem alignment {A B : Finset Cell} {n : Nat}
    (same : ∀ j < n, turn (run A j) = turn (run B j)) (t : Nat) (ht : t ≤ n) :
    pose (run A t) = pose (run B t) ∧ ∀ z,
      (colors (run A t) z = colors (run B t) z ↔
       colors (run A 0) z = colors (run B 0) z) := by
  induction t with
  | zero => exact ⟨rfl,fun _ => Iff.rfl⟩
  | succ t ih =>
    obtain ⟨at_t,diff⟩ := ih (by omega)
    have h := same_read _ _ (same t ht)
    obtain ⟨_,p,c⟩ := one_step _ h
    obtain ⟨_,q,d⟩ := one_step (run B t) (b:=colors (run B t) (pose (run B t)).1) rfl
    constructor
    · rw [run,run,p,q,at_t]
    · intro z
      rw [show run A (t+1) = step (run A t) from rfl,
          show run B (t+1) = step (run B t) from rfl,c,d,at_t,← diff z]
      by_cases at_z : (pose (run B t)).1 = z <;> simp [Corner.flip,at_z]

/-- For a prefix that exhausts the pending initial marks, the candidate
is inclusion-minimal among all boards realizing that prefix. -/
theorem Checks.prefix_subset {d : Data} (h : Checks d)
    {n : Nat} {p : Pose} {m : Nat}
    (pass : drive n d.start.beginPose d.before d.before = some (p,m,0))
    {B : Finset Cell} (same : ∀ j < n, turn (run d.board j) = turn (run B j)) :
    d.board ⊆ B := by
  intro x hx
  have mem : x ∈ d.board := hx
  unfold Data.board at hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have occupied : bit d.before z = true := by
    rw [← h.encoded,(pack_spec _ h.fits).1]
    exact List.mem_toFinset.mp hz
  have hit := (drive_sound pass h.initial).2 _ occupied
  rw [Nat.zero_add] at hit
  rcases hit with impossible | ⟨j,hj,visit⟩
  · simp [Buffer.bit] at impossible
  · obtain ⟨align,diff⟩ := alignment same j (Nat.le_of_lt hj)
    have read := same_read _ _ (same j hj)
    rw [← align,visit] at read
    have eq := (diff _).mp read
    simp only [colors,run] at eq
    apply of_decide_eq_true
    rw [← eq]
    exact decide_eq_true mem

theorem Checks.prefix_bound {d : Data} (h : Checks d)
    {n : Nat} {p : Pose} {m : Nat}
    (pass : drive n d.start.beginPose d.before d.before = some (p,m,0))
    {B : Finset Cell} (same : ∀ j < n, turn (run d.board j) = turn (run B j)) :
    d.input.length ≤ B.card := by
  rw [← h.card]
  exact Finset.card_le_card (h.prefix_subset pass same)

end SmallSeed
