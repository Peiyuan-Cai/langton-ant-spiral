import Suffix.Required
import Suffix.Growth

/-!
Synchronization at arbitrary times.

A pose and a set of required black cells are a necessary condition on the
actual state. We deliberately forget all required white cells. Consequently
a certificate for every state satisfying that condition is also a certificate
for every state synchronized to the given suffix.
-/
namespace Suffix
open Ant Corner SmallSeed
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap

/-- The state of A after u steps, expressed in a coordinate system s,
has the specified pose p and contains the marked black cells X. -/
def Covers (A : Finset Cell) (u : Nat) (s : Start) (p : Pose) (X : Finset Cell) : Prop :=
  pose (run A u) = s.frame p ∧ ∀ z ∈ X, colors (run A u) (s.tr z) = true

/-- A lower bound on the initial cost of any path through this condition,
including j steps that have already been traced backwards. -/
def Bound (p : Pose) (X : Finset Cell) (j : Nat) : Prop :=
  ∀ (A : Finset Cell) (u : Nat) (s : Start), Covers A u s p X →
    1462 ≤ 2 * A.card + u + j

def Strong (t : Nat) : Prop :=
  ∃ X : Finset Cell, Required t X ∧ 731 ≤ X.card ∧ Bound (pose (run seed t)) X 0

theorem Covers.card {A X : Finset Cell} {u : Nat} {s : Start} {p : Pose}
    (h : Covers A u s p X) : X.card ≤ (run A u).black.card := by
  let mapSite := fun z => physical (s.tr z)
  have inj : Function.Injective mapSite := fun _ _ e => s.inj (physical_inj e)
  rw [← Finset.card_image_of_injective X inj]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
  exact of_decide_eq_true (h.2 z hz)

/-- Once the cost reaches 1468, the global growth bound handles the
entire earlier history at once. -/
theorem Bound.of_large {p : Pose} {X : Finset Cell} {j : Nat}
    (big : 1468 ≤ 2 * X.card + j) : Bound p X j := by
  intro A t s h
  have present := h.card
  have growth := Growth.black_growth A 0 t
  rw [Nat.zero_add,show (run A 0).black = A from rfl] at growth
  omega

private def inverseRot (r : Fin 4) (v : Cell) : Cell :=
  match r with
  | 0 => v
  | 1 => (v.2, -v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (-v.2, v.1)

private def alignment (r : Fin 4) (x z : Cell) : Start :=
  ⟨minus (inverseRot r x) z,r⟩

private theorem aligned_pos (r : Fin 4) (x z : Cell) :
    (alignment r x z).tr z = paper x := by
  have four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide +kernel
  rcases four r with rfl|rfl|rfl|rfl <;>
    simp [alignment,inverseRot,Start.tr,Start.rot,minus,paper,Prod.ext_iff] <;> omega

private theorem align (A B : State) : ∃ s : Start, pose A = s.frame (pose B) := by
  have rot : ∀ h g : Fin 4, e h = (Start.mk (0,0) (g-h)).rot (e g) := by decide +kernel
  let s := alignment (B.heading - A.heading) A.pos (paper B.pos)
  exact ⟨s,Prod.ext (aligned_pos _ _ _).symm (rot A.heading B.heading)⟩

/-- Equal suffixes preserve the pose relation. The colors agree at a
fixed transformed site after j moves iff they agreed at synchronization. -/
private theorem match_suffix {A : Finset Cell} (u t : Nat) (s : Start)
    (start : pose (run A u) = s.frame (pose (run seed t)))
    (same : ∀ i, turn (run A (u+i)) = a (t+i)) (j : Nat) :
    pose (run A (u+j)) = s.frame (pose (run seed (t+j))) ∧
    ∀ z, (colors (run A (u+j)) (s.tr z) = colors (run seed (t+j)) z ↔
      colors (run A u) (s.tr z) = colors (run seed t) z) := by
  induction j with
  | zero => exact ⟨start,fun _ => Iff.rfl⟩
  | succ j ih =>
    have read := SmallSeed.same_read (run A (u+j)) (run seed (t+j)) (same j)
    obtain ⟨_,p,c⟩ := one_step _ read
    obtain ⟨_,q,d⟩ := one_step (run seed (t+j))
      (b:=colors (run seed (t+j)) (pose (run seed (t+j))).1) rfl
    have moveA : run A (u+(j+1)) = step (run A (u+j)) := rfl
    have moveB : run seed (t+(j+1)) = step (run seed (t+j)) := rfl
    constructor
    · rw [moveA,moveB,p,q,ih.1,Start.motion]
    · intro z
      rw [moveA,moveB,c,d,ih.1,← ih.2 z]
      have pos : (s.frame (pose (run seed (t+j)))).1 = s.tr z ↔
          (pose (run seed (t+j))).1 = z := s.inj.eq_iff
      by_cases here : (pose (run seed (t+j))).1 = z <;>
        simp only [Corner.flip,pos,here,if_true,if_false,Bool.not_inj_iff]

theorem Required.covered {X : Finset Cell} {t : Nat} (req : Required t X)
    {A : Finset Cell} {u : Nat} (same : ∀ i, turn (run A (u+i)) = a (t+i)) :
    ∃ s, Covers A u s (pose (run seed t)) X := by
  obtain ⟨s,start⟩ := align (run A u) (run seed t)
  refine ⟨s,start,?_⟩
  intro z hz
  obtain ⟨black,v,hv,pos⟩ := req z hz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hv
  obtain ⟨aligned,colors_eq⟩ := match_suffix u t s start same i
  have read := SmallSeed.same_read (run A (u+i)) (run seed (t+i)) (same i)
  rw [aligned,show (s.frame (pose (run seed (t+i)))).1 =
      s.tr (pose (run seed (t+i))).1 from rfl,pos] at read
  exact ((colors_eq z).mp read).trans black

private theorem advance_undo (p : Pose) (b : Bool) : advance (undo p b) b = p := by
  cases b <;> simp [undo,advance,minus,spin,Prod.ext_iff]

private theorem undo_frame (s : Start) (p : Pose) (b : Bool) :
    undo (s.frame p) b = s.frame (undo p b) := by
  have h : advance (s.frame (undo p b)) b = s.frame p := by
    rw [Start.motion,advance_undo]
  exact (congrArg (fun q => undo q b) h).symm.trans (undo_advance _ b)

/-- For the last turn of a nonempty prefix there is just one predecessor
pose once the turn is chosen. A left turn leaves the visited site white,
so it is impossible when the current condition requires that site black. -/
theorem Covers.retreat {A X : Finset Cell} {u : Nat} {s : Start} {p : Pose}
    (h : Covers A (u+1) s p X) {b : Bool}
    (read : colors (run A u) (pose (run A u)).1 = b) :
    Covers A u s (undo p b) (restore (undo p b).1 b X) ∧
    (b = true → (undo p b).1 ∉ X) := by
  obtain ⟨_,moved,toggled⟩ := one_step _ read
  have adv : advance (pose (run A u)) b = s.frame p := moved.symm.trans h.1
  have before : pose (run A u) = s.frame (undo p b) := by
    calc
      _ = undo (advance (pose (run A u)) b) b := (undo_advance _ _).symm
      _ = undo (s.frame p) b := congrArg (fun q => undo q b) adv
      _ = _ := undo_frame _ _ _
  have atSite : colors (run A u) (s.tr (undo p b).1) = b := by
    rw [before] at read
    exact read
  have post (z : Cell) (hz : z ∈ X) :
      (if (undo p b).1 = z then !(colors (run A u) (s.tr z))
       else colors (run A u) (s.tr z)) = true := by
    have g := h.2 z hz
    have eq : (s.frame (undo p b)).1 = s.tr z ↔ (undo p b).1 = z := s.inj.eq_iff
    rw [run,toggled,before,Corner.flip] at g
    simp only [eq] at g
    exact g
  refine ⟨⟨before,?_⟩,?_⟩
  · intro z hz
    by_cases here : (undo p b).1 = z
    · subst z
      cases b with
      | false => simp [restore] at hz
      | true => exact atSite
    · have mem : z ∈ X := by
        unfold restore at hz
        split at hz
        · exact (Finset.mem_insert.mp hz).resolve_left (Ne.symm here)
        · exact (Finset.mem_erase.mp hz).2
      simpa only [if_neg here] using post z mem
  · intro left hz
    have g := post _ hz
    rw [if_pos rfl,atSite,left] at g
    contradiction

end Suffix
