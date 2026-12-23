import RectXYEdge.All

/-!
The possible last disagreements before an exact turn suffix.
This argument applies to every physical Langton ant. It does not
use the spiral grammar. A site is released if it has no later read.
-/
namespace RectXY.Period.Edge
open Ant Corner SmallSeed Suffix
open RectXY.Optimal (Same Seen Precise)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

variable {X Y : Finset Cell} {T j : Nat}

/-- Index j is the step immediately *before* synchronization. -/
def Released (Y : Finset Cell) (j : Nat) :=
  ¬ Seen Y (j+1) refStart (pose (run Y j)).1

theorem last_visit (Y : Finset Cell) (j : Nat) :
    Released Y j ↔ ∀ i, (pose (run Y (j+1+i))).1 ≠ (pose (run Y j)).1 := by
  simp only [Released,Seen,ref_tr,not_exists]

def Opposite (X : Finset Cell) (T : Nat) (Y : Finset Cell) (j : Nat) :=
  Same X (T+1) Y (j+1) ∧ turn (run X T) ≠ turn (run Y j)

noncomputable def live (Y : Finset Cell) (j : Nat) : Finset Cell := by
  classical
  exact ((run Y j).black.image paper).filter (Seen Y j refStart)

theorem live_exact (Y : Finset Cell) (j : Nat) :
    Precise Y j refStart (live Y j) := by
  classical
  intro z
  rw [live,Finset.mem_filter,Finset.mem_image,ref_tr,colors,decide_eq_true_eq]
  exact and_congr_left (fun _ =>
    ⟨fun ⟨r,hr,h⟩ => by rw [← h,from_paper]; exact hr,
      fun h => ⟨physical z,h,to_paper z⟩⟩)

def ink (Y : Finset Cell) (j : Nat) :=
  colors (run Y j) (pose (run Y j)).1

noncomputable def requiredBefore (Y : Finset Cell) (j : Nat) :=
  restore (pose (run Y j)).1 (!(ink Y j)) (live Y (j+1))

private theorem undo_site (Y : Finset Cell) (j : Nat) (b : Bool) :
    (undo (pose (run Y (j+1))) b).1 = (pose (run Y j)).1 := by
  rw [run,(one_step (run Y j) (b:=ink Y j) rfl).2.1]
  have eq := congrArg Prod.fst (undo_advance (pose (run Y j)) (ink Y j))
  exact eq

private theorem after (X : Finset Cell) (T : Nat) :
    colors (run X (T+1)) (pose (run X T)).1 = !(ink X T) := by
  rw [run,(one_step (run X T) (b:=ink X T) rfl).2.2,Corner.flip,if_pos rfl]
  rfl

private theorem follow {s : Start} {t u : Nat}
    (loc : pose (run X t) = s.frame (pose (run Y u)))
    (hit : Same X t Y u) (i : Nat) :
    pose (run X (t+i)) = s.frame (pose (run Y (u+i))) := by
  induction i with
  | zero => exact loc
  | succ i ih =>
    have read := SmallSeed.same_read _ _ (hit i)
    have moved := (one_step _ read).2.1
    have other := (one_step (run Y (u+i)) (b:=ink Y (u+i)) rfl).2.1
    change pose (step (run X (t+i))) = s.frame (pose (step (run Y (u+i))))
    simp only [moved,other,ih,Start.motion,ink]

theorem Opposite.required (h : Opposite X T Y j) :
    Released Y j ∧ (requiredBefore Y j).card ≤ (run X T).black.card := by
  let z := (pose (run Y j)).1
  have precise := live_exact Y (j+1)
  have loc : pose (run Y (j+1)) = refStart.frame (pose (run Y (j+1))) :=
    (ref_frame _).symm
  obtain ⟨s,cover⟩ := precise.covered loc h.1
  have color : ink X T = !(ink Y j) := by
    have ne : ink X T ≠ ink Y j := by
      intro eq
      have left := (one_step (run X T) (b:=ink X T) rfl).1
      have right := (one_step (run Y j) (b:=ink Y j) rfl).1
      rw [eq] at left
      exact h.2 (left.trans right.symm)
    cases a : ink X T <;> cases b : ink Y j <;>
      first | rfl | exact False.elim (ne (a.trans b.symm))
  have read : colors (run X T) (pose (run X T)).1 = !(ink Y j) := color
  have back := (cover.retreat read).1
  have pred : (pose (run X T)).1 = s.tr z := by
    have r := congrArg Prod.fst back.1
    change _ = s.tr (undo _ _).1 at r
    rw [undo_site] at r
    exact r
  refine ⟨?_,?_⟩
  · intro seen
    have visited : Seen X (T+1) s z := by
      obtain ⟨i,future⟩ := seen
      rw [ref_tr] at future
      exact ⟨i,by rw [follow cover.1 h.1]; exact congrArg s.tr future⟩
    have p := (precise.transfer cover.1 loc h.1) z
    have q := precise z
    rw [and_iff_left visited] at p
    rw [and_iff_left seen,ref_tr] at q
    have same := Bool.eq_iff_iff.mpr (p.symm.trans q)
    unfold z at pred same
    rw [← pred,after,after,color] at same
    exact (by decide +kernel : ∀ b : Bool, (!(!b)) ≠ (!b)) (ink Y j) same
  · have result := back.card
    rw [undo_site] at result
    exact result

theorem release_cost (h : Released Y j) :
    (requiredBefore Y j).card =
      (live Y (j+1)).card + (if ink Y j then 0 else 1) := by
  have absent : (pose (run Y j)).1 ∉ live Y (j+1) :=
    fun e => h (((live_exact Y (j+1)) _).mp e).2
  cases e : ink Y j <;>
    simp [requiredBefore,restore,e,absent,Finset.card_insert_of_not_mem absent]

private theorem opposite_step (p : Cell) (d : Fin 4) (b : Bool) :
    advance (p,e (d+2)) (!b) = advance (p,e d) b := by
  have direction : ∀ i : Fin 4, ∀ a : Bool, spin (!a) (e (i+2)) = spin a (e i) :=
    by decide +kernel
  simp only [advance,direction]

theorem release_witness (h : Released Y j) :
    ∃ X : Finset Cell, X.card = (requiredBefore Y j).card ∧ Opposite X 0 Y j := by
  let z := (pose (run Y j)).1
  let s : Start := ⟨z,(run Y j).heading+2⟩
  let wanted := requiredBefore Y j
  let X := wanted.image (fun q => physical (s.tr q))
  have loc : pose (run X 0) = s.frame s.beginPose :=
    (initial_pose X).trans s.start.symm
  have set (q : Cell) : colors (run X 0) (s.tr q) = true ↔ q ∈ wanted := by
    simp only [colors,run,decide_eq_true_eq,X,Finset.mem_image]
    exact ⟨fun ⟨r,hr,e⟩ => s.inj (physical_inj e) ▸ hr,fun ok => ⟨q,ok,rfl⟩⟩
  have read : colors (run X 0) (pose (run X 0)).1 = !(ink Y j) := by
    apply Bool.eq_iff_iff.mpr
    rw [loc]
    change colors _ (s.tr z) = true ↔ _
    rw [set]
    cases e : ink Y j <;> simp [wanted,requiredBefore,z,restore,e]
  obtain ⟨letterX,stepX,paint⟩ := one_step _ read
  obtain ⟨letterY,stepY,_⟩ := one_step (run Y j) (b:=ink Y j) rfl
  have pos : pose (run X 1) = s.frame (pose (run Y (j+1))) := by
    change pose (step (run X 0)) = s.frame (pose (step (run Y j)))
    rw [stepX,stepY,loc,Start.motion]
    exact congrArg s.frame (opposite_step z (run Y j).heading (ink Y j))
  refine ⟨X,Finset.card_image_of_injective _ (fun _ _ e => s.inj (physical_inj e)),?_,?_⟩
  · apply Optimal.replay pos (ref_frame _).symm
    intro q seen
    have other : z ≠ q := by rintro rfl; exact h seen
    have miss : (s.frame s.beginPose).1 ≠ s.tr q := fun e => other (s.inj e)
    have alive := live_exact Y (j+1) q
    rw [ref_tr,and_iff_left seen] at alive
    rw [run,paint,loc,Corner.flip,if_neg miss,ref_tr]
    apply Bool.eq_iff_iff.mpr
    rw [set,← alive]
    change q ∈ restore z (!(ink Y j)) (live Y (j+1)) ↔ _
    cases ink Y j <;> simp [restore,Ne.symm other]
  · rw [letterX,letterY]
    cases ink Y j <;> decide

theorem release_iff (Y : Finset Cell) (j : Nat) :
    Released Y j ↔ ∃ (X : Finset Cell) (T : Nat), Opposite X T Y j := by
  constructor
  · intro h
    obtain ⟨W,_,ok⟩ := release_witness h
    exact ⟨W,0,ok⟩
  · rintro ⟨_,_,ok⟩
    exact ok.required.1

#print axioms release_iff
#print axioms release_cost
#print axioms release_witness
end RectXY.Period.Edge
