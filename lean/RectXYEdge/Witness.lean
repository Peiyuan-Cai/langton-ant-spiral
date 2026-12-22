import RectXYEdge.Lower
import RectXYEdge.Ghost

/-! The equality examples use a single right turn at the entrance
or two right turns at offset 89, with every other initial mark white. -/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
open RectXY.Optimal (Same Seen Precise)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

private def setup (s : Start) (X : Finset Cell) :=
  X.image (fun z => physical (s.tr z))

private theorem size_setup (s : Start) (X : Finset Cell) :
    (setup s X).card = X.card :=
  Finset.card_image_of_injective _ (fun _ _ h => s.inj (physical_inj h))

private def Exact (W : Finset Cell) (s : Start) (t : Nat) (p : Pose) (X : Finset Cell) :=
  pose (run W t) = s.frame p ∧ ∀ z, colors (run W t) (s.tr z) = true ↔ z ∈ X

private theorem initial (s : Start) (X : Finset Cell) :
    Exact (setup s X) s 0 s.beginPose X := by
  refine ⟨(initial_pose _).trans s.start.symm,?_⟩
  intro z
  simp only [colors,run,decide_eq_true_eq,setup,Finset.mem_image]
  exact ⟨fun ⟨q,hq,e⟩ => s.inj (physical_inj e) ▸ hq,fun h => ⟨z,h,rfl⟩⟩

private theorem Exact.right {W X : Finset Cell} {s : Start} {t : Nat} {p : Pose}
    (h : Exact W s t p X) (white : p.1 ∉ X) :
    Exact W s (t+1) (advance p false) (insert p.1 X) := by
  have read : colors (run W t) (pose (run W t)).1 = false := by
    apply Bool.eq_false_iff.mpr
    rw [h.1]
    exact mt (h.2 p.1).mp white
  obtain ⟨_,moved,toggled⟩ := one_step _ read
  constructor
  · rw [run,moved,h.1,Start.motion]
  · intro z
    rw [run,toggled,h.1,Corner.flip,Finset.mem_insert]
    have eq : (s.frame p).1 = s.tr z ↔ p.1 = z := s.inj.eq_iff
    by_cases pos : p.1 = z
    · subst z
      rw [h.1] at read
      rw [if_pos (eq.mpr rfl)]
      have e : colors (run W t) (s.tr p.1) = false := read
      rw [e]
      exact iff_of_true rfl (Or.inl rfl)
    · rw [if_neg (mt eq.mp pos),h.2,or_iff_right (Ne.symm pos)]

private theorem Exact.matching {W X Y Z : Finset Cell} {s r : Start}
    {t u : Nat} {p : Pose}
    (h : Exact W s t p X) (loc : pose (run Y u) = r.frame p) (needed : Precise Y u r Z)
    (agree : ∀ z, Seen Y u r z → (z ∈ X ↔ z ∈ Z)) : Same W t Y u := by
  apply Optimal.replay h.1 loc
  intro z hit
  apply Bool.eq_iff_iff.mpr
  rw [h.2,agree z hit,needed,and_iff_left hit]

variable {Y : Finset Cell} {s : Start} {t u v : Nat}

theorem one_right (b : Tables) (h : Link Y s t u v) :
    ∃ W : Finset Cell, W.card = 484+16*(u+v) ∧ Same W 1 Y t := by
  let δ := drift u v nw
  let q := plus δ (-8,39)
  let a : Start := ⟨q,3⟩
  let X := marks u v
  have here : q ∈ X := (b.local_tree u v).1
  have init : Exact (setup a (X.erase q)) a 0 (slide δ ((-8,39),e 3)) (X.erase q) :=
    initial a (X.erase q)
  have post := init.right (show q ∉ X.erase q by simp)
  change Exact (setup a (X.erase q)) a 1
    (advance (slide δ ((-8,39),e 3)) false) (insert q (X.erase q)) at post
  rw [advance_slide,Finset.insert_erase here] at post
  have loc : pose (run Y t) = s.frame (slide δ (advance ((-8,39),e 3) false)) := h.1
  refine ⟨setup a (X.erase q),?_,post.matching loc (h.precise (b.feasible u v)) (fun _ _ => Iff.rfl)⟩
  rw [size_setup]
  have a1 := Finset.card_erase_add_one here
  have b1 : X.card = 485+16*(u+v) := initial_count b.eight u v
  omega

private theorem second (u v : Nat) : plus (drift u v nw) q₂ ∈ phase u v 89 := by
  have e : 89 ≤ (block nw).length := by
    change 89 ≤ B.length
    rw [lengths_letters.1]; decide
  rw [phase_first _ _ e,profile,part,Optimal.stage_left e,Optimal.stage,Optimal.need_mem,
      show block nw = B from rfl,start,stop_slide,history_slide]
  have back : minus (drift u v nw) (plus (drift u v nw) q₂) = q₂ := by simp [minus,plus]
  rw [back,show entry nw 0 = origin from rfl,short.1,short.2.2]

private theorem realize {Y X : Finset Cell} {r : Start} {u m : Nat} {v : Cell}
    (loc : pose (run Y u) = r.frame (slide v pose89))
    (needed : Precise Y u r X) (count : X.card = m+1)
    (notSeen : ¬ Seen Y u r (plus v q₁)) (black : plus v q₂ ∈ X) :
    ∃ W : Finset Cell, W.card = m ∧ Same W 2 Y u := by
  let a := plus v q₁
  let b := plus v q₂
  let s : Start := ⟨b,1⟩
  change b ∈ X at black
  change ¬ Seen Y u r a at notSeen
  have white : a ∉ X := fun hz => notSeen ((needed _).mp hz).2
  have start : Exact (setup s (X.erase b)) s 0 (slide v (q₂,e 1)) (X.erase b) :=
    initial s (X.erase b)
  have once := start.right (show b ∉ X.erase b from Finset.not_mem_erase b X)
  change Exact (setup s (X.erase b)) s 1 (advance (slide v (q₂,e 1)) false) (insert b (X.erase b)) at once
  rw [advance_slide,Finset.insert_erase black] at once
  change Exact (setup s (X.erase b)) s 1 (slide v (q₁,e 2)) X at once
  have twice := once.right white
  change Exact (setup s (X.erase b)) s 2 (advance (slide v (q₁,e 2)) false) (insert a X) at twice
  rw [advance_slide] at twice
  change Exact (setup s (X.erase b)) s 2 (slide v pose89) (insert a X) at twice
  refine ⟨setup s (X.erase b),?_,twice.matching loc needed ?_⟩
  · rw [size_setup]
    have size := Finset.card_erase_add_one black
    omega
  · intro z hit
    have ne : z ≠ a := by rintro rfl; exact notSeen hit
    rw [Finset.mem_insert,or_iff_right ne]

theorem two_rights (b : Tables) (h : Link Y s t u v) :
    ∃ W : Finset Cell, W.card = 474+16*(u+v) ∧ Same W 2 Y (t+89) := by
  have early89 : 89 < (circuit u v).length := by rw [duration]; omega
  have loc : pose (run Y (t+89)) = s.frame (slide (drift u v nw) pose89) := by
    rw [((h.next (b.feasible u v)).1 _ early89).1,early,start,stop_slide,
        show entry nw 0 = origin from rfl,short.1]
  have req := phase_exact b h early89.le
  refine realize loc req ?_ (unseen b h) (second u v)
  rw [(b.only early89.le).mpr (Or.inl rfl)]
  omega

#print axioms one_right
#print axioms two_rights
end RectXY.Period.Edge
