import Suffix.Coupling
import RectXYOptimal.Demand
import RectXY

/-!
Exact synchronization at a fixed time.

After identifying two frames at their ant poses, two infinite turn
suffixes agree exactly when the initial colors agree at every site read
in the reference suffix. Erasing every other site therefore attains
the lower bound from the number of black sites with future visits.
-/
namespace RectXY.Optimal
open Ant Corner SmallSeed Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V

def Seen (Y : Finset Cell) (t : Nat) (r : Start) (z : Cell) :=
  ∃ i, (pose (run Y (t+i))).1 = r.tr z

/-- Exactly the black cells at time t that are ever read at or after t. -/
def Precise (Y : Finset Cell) (t : Nat) (r : Start) (Z : Finset Cell) :=
  ∀ z, z ∈ Z ↔ colors (run Y t) (r.tr z) = true ∧ Seen Y t r z

private def inverseRot (r : Fin 4) (v : Cell) : Cell :=
  match r with
  | 0 => v
  | 1 => (v.2, -v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (-v.2, v.1)

private def alignment (r : Fin 4) (x z : Cell) : Start :=
  ⟨minus (inverseRot r x) z,r⟩

private theorem four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide +kernel

private theorem aligned_pos (r : Fin 4) (x z : Cell) :
    (alignment r x z).tr z = paper x := by
  rcases four r with rfl|rfl|rfl|rfl <;>
    simp [alignment,inverseRot,Start.tr,Start.rot,minus,paper,Prod.ext_iff] <;> omega

private theorem align (a : State) {b : State} {r : Start} {p : Pose}
    (h : pose b = r.frame p) : ∃ s : Start, pose a = s.frame p := by
  have rot : ∀ x y d : Fin 4,
      e x = (Start.mk (0,0) (y+d-x)).rot (inverseRot d (e y)) := by decide +kernel
  have hd : p.2 = inverseRot r.heading (e b.heading) := by
    have e0 : e b.heading = r.rot p.2 := congrArg Prod.snd h
    rw [e0]
    obtain ⟨z,d⟩ := r
    rcases four d with rfl|rfl|rfl|rfl <;> simp [inverseRot,Start.rot]
  refine ⟨alignment (b.heading+r.heading-a.heading) a.pos p.1,Prod.ext (aligned_pos _ _ _).symm ?_⟩
  change e a.heading = (Start.mk (0,0) (b.heading+r.heading-a.heading)).rot p.2
  rw [hd]
  exact rot _ _ _

variable {X Y Z : Finset Cell} {u t : Nat} {s r : Start} {p : Pose}

private theorem status (ha : pose (run X u) = s.frame p) (hb : pose (run Y t) = r.frame p)
    (j : Nat) (same : ∀ i < j, turn (run X (u+i)) = turn (run Y (t+i))) :
    ∃ q, pose (run X (u+j)) = s.frame q ∧ pose (run Y (t+j)) = r.frame q ∧
    ∀ z, (colors (run X (u+j)) (s.tr z) = colors (run Y (t+j)) (r.tr z) ↔
      colors (run X u) (s.tr z) = colors (run Y t) (r.tr z)) := by
  induction j with
  | zero => exact ⟨p,ha,hb,fun _ => Iff.rfl⟩
  | succ j ih =>
    obtain ⟨q,a,b,col⟩ := ih (fun i hi => same _ (by omega))
    have read := SmallSeed.same_read _ _ (same j (by omega))
    obtain ⟨_,pa,ca⟩ := one_step _ read
    obtain ⟨_,pb,cb⟩ := one_step (run Y (t+j))
      (b:=colors (run Y (t+j)) (pose (run Y (t+j))).1) rfl
    have moveX : run X (u+(j+1)) = step (run X (u+j)) := rfl
    have moveY : run Y (t+(j+1)) = step (run Y (t+j)) := rfl
    refine ⟨advance q (colors (run Y (t+j)) (pose (run Y (t+j))).1),?_,?_,?_⟩
    · rw [moveX,pa,a,Start.motion]
    · rw [moveY,pb,b,Start.motion]
    · intro z
      rw [moveX,moveY,ca,cb,a,b,← col z]
      have h1 : (s.frame q).1 = s.tr z ↔ q.1 = z := s.inj.eq_iff
      have h2 : (r.frame q).1 = r.tr z ↔ q.1 = z := r.inj.eq_iff
      by_cases here : q.1 = z <;> simp only [Corner.flip,h1,h2,here,if_true,if_false,Bool.not_inj_iff]

private theorem agree (ha : pose (run X u) = s.frame p) (hb : pose (run Y t) = r.frame p)
    (same : ∀ i, turn (run X (u+i)) = turn (run Y (t+i))) (z : Cell) :
    (Seen X u s z ↔ Seen Y t r z) ∧
    (Seen Y t r z → colors (run X u) (s.tr z) = colors (run Y t) (r.tr z)) := by
  constructor
  · apply exists_congr
    intro i
    obtain ⟨q,a,b,_⟩ := status ha hb i (fun j _ => same j)
    rw [a,b]
    exact s.inj.eq_iff.trans r.inj.eq_iff.symm
  · rintro ⟨i,seen⟩
    obtain ⟨q,a,b,col⟩ := status ha hb i (fun j _ => same j)
    have read := SmallSeed.same_read _ _ (same i)
    rw [b] at seen
    have eq : q.1 = z := r.inj seen
    subst z
    rw [a,b] at read
    exact (col _).mp read

theorem replay (ha : pose (run X u) = s.frame p) (hb : pose (run Y t) = r.frame p)
    (matchColor : ∀ z, Seen Y t r z → colors (run X u) (s.tr z) = colors (run Y t) (r.tr z))
    (j : Nat) : turn (run X (u+j)) = turn (run Y (t+j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨q,a,b,col⟩ := status ha hb j ih
    have h := (col q.1).mpr (matchColor _ ⟨j,congrArg Prod.fst b⟩)
    have read : colors (run X (u+j)) (pose (run X (u+j))).1 =
        colors (run Y (t+j)) (pose (run Y (t+j))).1 := by rw [a,b]; exact h
    exact (one_step _ read).1.trans (one_step (run Y (t+j))
      (b:=colors (run Y (t+j)) (pose (run Y (t+j))).1) rfl).1.symm

theorem Precise.transfer (exactSet : Precise Y t r Z) (ha : pose (run X u) = s.frame p)
    (hb : pose (run Y t) = r.frame p)
    (same : ∀ i, turn (run X (u+i)) = turn (run Y (t+i))) : Precise X u s Z := by
  intro z
  obtain ⟨vis,col⟩ := agree ha hb same z
  rw [exactSet,vis]
  exact and_congr_left (fun seen => by rw [col seen])

theorem Precise.covered (exactSet : Precise Y t r Z) (hb : pose (run Y t) = r.frame p)
    (same : ∀ i, turn (run X (u+i)) = turn (run Y (t+i))) :
    ∃ s, Covers X u s p Z := by
  obtain ⟨s,ha⟩ := align (run X u) hb
  have precise := exactSet.transfer ha hb same
  exact ⟨s,ha,fun z hz => ((precise z).mp hz).1⟩

theorem Precise.attain (exactSet : Precise Y t r Z) (hb : pose (run Y t) = r.frame p) :
    ∃ W : Finset Cell, W.card = Z.card ∧ ∀ i, turn (run W i) = turn (run Y (t+i)) := by
  obtain ⟨s,ha⟩ := align (run ∅ 0) hb
  let W := Z.image (fun z => physical (s.tr z))
  have inj : Function.Injective (fun z => physical (s.tr z)) := fun _ _ e => s.inj (physical_inj e)
  have init : pose (run W 0) = s.frame p := ha
  have matchColor (z : Cell) (seen : Seen Y t r z) :
      colors (run W 0) (s.tr z) = colors (run Y t) (r.tr z) := by
    apply Bool.eq_iff_iff.mpr
    have eq : colors (run W 0) (s.tr z) = true ↔ z ∈ Z := by
      simp only [colors,run,decide_eq_true_eq,W,Finset.mem_image]
      exact ⟨fun ⟨q,hq,e⟩ => s.inj (physical_inj e) ▸ hq,fun h => ⟨z,h,rfl⟩⟩
    rw [eq,exactSet,and_iff_left seen]
  refine ⟨W,Finset.card_image_of_injective _ inj,fun i => ?_⟩
  simpa only [Nat.zero_add] using replay init hb matchColor i

end RectXY.Optimal
