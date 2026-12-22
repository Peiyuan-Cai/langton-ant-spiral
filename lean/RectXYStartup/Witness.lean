import RectXYStartup.Lower

/-!
Equality cases for the startup bounds. The two additional moves for
offset 89 touch only two sites in the northwest corner. The last of
these stays invisible after synchronization, by the guard already
certified for the square witness and the ordered visit comparison.
-/
namespace RectXY.Startup
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix RectXY.Optimal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local irreducible] seed lap word A B V grid referenceMask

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

/-- One R restores the lap-start mark immediately south of the entrance. -/
theorem one_right {Y : Finset Cell} {r : Start} {t x y : Nat} (h : Joined Y r t x y) :
    ∃ W : Finset Cell, W.card = 740+16*(x+y) ∧ Same W 1 Y t := by
  let v := delta x y nw
  let q := plus v (-8,39)
  let s : Start := ⟨q,3⟩
  let X := Family.marks x y
  have base : (-8,39) ∈ cells referenceMask := by
    rw [in_cells]
    unfold referenceMask
    decide +kernel
  have here : q ∈ X :=
    (mark_at (q:=(-8,39)) (c:=nw) (by decide) (enlarge x y)).mpr base
  have start : Exact (setup s (X.erase q)) s 0 (slide v ((-8,39),e 3)) (X.erase q) :=
    initial s (X.erase q)
  have post := start.right (show q ∉ X.erase q by simp)
  change Exact (setup s (X.erase q)) s 1 (advance (slide v ((-8,39),e 3)) false) (insert q (X.erase q)) at post
  rw [advance_slide,Finset.insert_erase here] at post
  have loc : pose (run Y t) = r.frame (slide v (advance ((-8,39),e 3) false)) := by
    rw [h.1,launch,pos_base]
    rfl
  refine ⟨setup s (X.erase q),?_,post.matching loc (at_start h) (fun _ _ => Iff.rfl)⟩
  rw [size_setup]
  have a := Finset.card_erase_add_one here
  have b : X.card = 741+16*(x+y) := Family.marks_count _ _
  omega

private def q1 : Cell := (-16,38)
private def q2 : Cell := (-16,39)
private def p89 : Pose := ((-17,38),e 3)

private theorem early (x y : Nat) : (word x y).take 89 = B.take 89 := by
  have b : 89 ≤ B.length := by rw [lengths_letters.1]; decide
  have c : 89 ≤ (side nw (index x y nw)).length := by
    rw [side,List.length_append]
    exact b.trans (Nat.le_add_right _ _)
  have b0 : 89 ≤ (block nw).length := b
  rw [parts,List.take_append_of_le_length c,side,List.take_append_of_le_length b0]
  rfl

private theorem short :
    stop origin (B.take 89) = p89 ∧ history q1 origin (B.take 89) = [true,false,true] := by
  rw [measured.1]
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
private theorem base_data :
    T 0 q1 = [true,false,true] ∧
    history q2 p89 (B.drop 89) = [true,false] := by
  rw [T,reconstructed,measured.1,show entry nw 0 = origin from rfl]
  decide +kernel

private theorem second {x y : Nat} : plus (delta x y nw) q2 ∈ demand x y 89 := by
  have m : q2 ∈ demand 0 0 89 := by
    have len : 89 ≤ (block nw).length := by change 89 ≤ B.length; rw [lengths_letters.1]; decide
    have side_len : 89 ≤ (side nw (index 0 0 nw)).length := by
      rw [side,List.length_append]
      exact len.trans (Nat.le_add_right _ _)
    rw [demand,parts,stage_left side_len,side,stage_left len,stage,need_mem,
        show block nw = B from rfl,show target 0 0 = origin from rfl,short.1,base_data.2]
  exact (mark_at (q:=q2) (c:=nw) (by decide)
    ((lap_bound x y).2 89 (by rw [lengths_letters.1]; decide))).mpr m

private theorem projected (x y : Nat) :
    back x y (plus (delta x y nw) q1) = q1 :=
  (translated (q:=q1) (c:=nw) (by decide) _).mp rfl

private theorem no_later (i : Nat) : T (i+1) q1 = [] := by
  rw [comparison]
  exact PhaseRR.verified.miss i (f q1) (by decide +kernel)

private theorem empty_tail (x y : Nat) :
    history (plus (delta x y nw) q1) (stop (target x y) ((word x y).take 89))
      ((word x y).drop 89) = [] := by
  let z := plus (delta x y nw) q1
  have initial_part : history z (target x y) ((word x y).take 89) = [true,false,true] := by
    rw [early,launch,pos_base,history_slide]
    have e : minus (delta x y nw) z = q1 := (deep_probe x y nw z q1 (by decide)).mpr (projected x y)
    rw [e]
    exact short.2
  have both := history_join z (target x y) ((word x y).take 89) ((word x y).drop 89)
  rw [List.take_append_drop,history_project,initial_part,show back x y z = q1 from projected x y,
      base_data.1] at both
  exact List.append_cancel_left (as:=[true,false,true]) (by rw [List.append_nil]; exact both.symm)

private theorem unseen {Y : Finset Cell} {r : Start} {t x y : Nat}
    (h : Joined Y r t x y) : ¬ Seen Y (t+89) r (plus (delta x y nw) q1) := by
  let z := plus (delta x y nw) q1
  rintro ⟨i,read⟩
  obtain ⟨n,j,e,hj⟩ := time_covers x y (show t ≤ t+89+i by omega)
  rw [e,(h.forever n j hj).1] at read
  have eq : (stop (target (x+n) (y+n)) ((word (x+n) (y+n)).take j)).1 = z := r.inj read
  cases n with
  | zero =>
    rw [time] at e
    have ji : j = 89+i := by omega
    rw [ji,List.take_add,stop_join] at eq
    change j < (word x y).length at hj
    have hi : i < ((word x y).drop 89).length := by rw [List.length_drop]; omega
    have seen := read_at (stop (target x y) ((word x y).take 89)) ((word x y).drop 89) i hi
    exact seen ((congrArg (fun a => history a (stop (target x y) ((word x y).take 89))
      ((word x y).drop 89)) eq).trans (empty_tail x y))
  | succ n =>
    have seen := read_at (target (x+(n+1)) (y+(n+1))) (word (x+(n+1)) (y+(n+1))) j hj
    rw [eq,history_later,show back x y z = q1 from projected x y] at seen
    exact seen (no_later n)

private theorem realize {Y X : Finset Cell} {r : Start} {u m : Nat} {v : Cell}
    (loc : pose (run Y u) = r.frame (slide v p89))
    (needed : Precise Y u r X) (count : X.card = m+1)
    (notSeen : ¬ Seen Y u r (plus v q1)) (black : plus v q2 ∈ X) :
    ∃ W : Finset Cell, W.card = m ∧ Same W 2 Y u := by
  let a := plus v q1
  let b := plus v q2
  let s : Start := ⟨b,1⟩
  change b ∈ X at black
  change ¬ Seen Y u r a at notSeen
  have white : a ∉ X := fun hz => notSeen ((needed _).mp hz).2
  have start : Exact (setup s (X.erase b)) s 0 (slide v (q2,e 1)) (X.erase b) :=
    initial s (X.erase b)
  have once := start.right (show b ∉ X.erase b from Finset.not_mem_erase b X)
  change Exact (setup s (X.erase b)) s 1 (advance (slide v (q2,e 1)) false) (insert b (X.erase b)) at once
  rw [advance_slide,Finset.insert_erase black] at once
  change Exact (setup s (X.erase b)) s 1 (slide v (q1,e 2)) X at once
  have twice := once.right white
  change Exact (setup s (X.erase b)) s 2 (advance (slide v (q1,e 2)) false) (insert a X) at twice
  rw [advance_slide] at twice
  change Exact (setup s (X.erase b)) s 2 (slide v p89) (insert a X) at twice
  refine ⟨setup s (X.erase b),?_,twice.matching loc needed ?_⟩
  · rw [size_setup]
    have size := Finset.card_erase_add_one black
    omega
  · intro z hit
    have ne : z ≠ a := by rintro rfl; exact notSeen hit
    rw [Finset.mem_insert,or_iff_right ne]

/-- Two right turns reach the cheapest phase with one additional black
cell. That cell is invisible to the entire remaining turn sequence. -/
theorem two_rights {Y : Finset Cell} {r : Start} {t x y : Nat} (h : Joined Y r t x y) :
    ∃ W : Finset Cell, W.card = 730+16*(x+y) ∧ Same W 2 Y (t+89) := by
  let v := delta x y nw
  have loc : pose (run Y (t+89)) = r.frame (slide v p89) := by
    have pos : pose (run Y (t+89)) =
        r.frame (stop (target x y) ((word x y).take 89)) :=
      (h.forever 0 89 (by rw [duration]; omega)).1
    rw [pos,early,launch,pos_base,stop_slide]
    exact congrArg (fun p => r.frame (slide v p)) short.1
  have needed : Precise Y (t+89) r (demand x y 89) := by
    simpa only [demand,time,Nat.add_zero] using Optimal.at_phase h 0 89 (by rw [duration]; omega)
  refine realize loc needed ?_ (unseen h) (second (x:=x) (y:=y))
  rw [count89]
  omega

#print axioms one_right
#print axioms two_rights

end RectXY.Startup
