import SmallSeed.Bridge

/-!
Anisotropic spirals indexed by the two absolute enlargement counts x,y.
The first side is vertical and uses y connectors in addition to the
eleven in the original zeroth lap. Both parameters increase by one per
lap. Neither parameter is constrained to be the larger one.
-/
namespace RectXY
open Ant Corner SmallSeed SmallSeed.Buffer

theorem rewind_xy (n : Nat) (z : Cell) :
    rewind n z = (shrink^[n] z.1,shrink^[n] z.2) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [rewind,ih]; rfl

theorem lower_axis (x : Int) (hx : x < -2) (n : Nat) (y : Int) :
    shrink^[n] y = x ↔ y = x - 2*(n : Int) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Corner.preimages]
    omega

theorem upper_axis (x : Int) (hx : 1 < x) (n : Nat) (y : Int) :
    shrink^[n] y = x ↔ y = x + 2*(n : Int) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,Corner.preimages]
    omega

/-- Off the central strip a specified point has a unique inverse image. -/
theorem outer_inverse {x : Int} (h : x < -2 ∨ 1 < x) (n : Nat) (y : Int) :
    shrink^[n] y = x ↔ y = if x < 0 then x - 2*(n : Int) else x + 2*(n : Int) := by
  rcases h with lo|hi
  · rw [if_pos (by omega),lower_axis _ lo]
  · rw [if_neg (by omega),upper_axis _ hi]

/-- Project a lattice site to the original base lap. -/
def back (x y : Nat) (z : Cell) : Cell := (shrink^[x] z.1,shrink^[y] z.2)

theorem back_xy (x y : Nat) (z : Cell) :
    back x y z = (shrink^[x] z.1,shrink^[y] z.2) := rfl

theorem back_next (x y : Nat) (z : Cell) :
    back (x+1) (y+1) z = f (back x y z) := by
  rw [back,Function.iterate_succ_apply',Function.iterate_succ_apply']
  rfl

/-- The ant starts the lap facing north. -/
def target (x y : Nat) : Pose := ((-8-2*(x : Int),40+2*(y : Int)),(0,1))

def word (x y : Nat) : Word :=
  side .nw y ++ side .sw x ++ side .se y ++ side .ne x

def Safe (x y m : Nat) : Prop :=
  ∀ z, (∃ i : Nat, T i (back x y z) ≠ []) → bit m z = bit referenceMask (back x y z)

/-- One inverse image per side of the cut for which the sign is valid. -/
private def parents (x : Int) : List Int :=
  if x < -2 then [x-2] else if x ≤ 1 then [x-2,x+2] else [x+2]

private def axis : Nat → Int → List Int
  | 0, x => [x]
  | n+1, x => (axis n x).flatMap parents

/-- All lattice preimages, without any clipping to the certificate buffer. -/
def preimages (x y : Nat) (z : Cell) : List Cell :=
  (axis x z.1).flatMap fun u => (axis y z.2).map fun v => (u,v)

private theorem parents_spec (x y : Int) : y ∈ parents x ↔ shrink y = x := by
  rw [Corner.preimages]
  unfold parents
  split
  · simp; omega
  · split <;> simp <;> omega

private theorem axis_spec (n : Nat) (x y : Int) :
    y ∈ axis n x ↔ shrink^[n] y = x := by
  induction n generalizing y with
  | zero => simp [axis]
  | succ n ih =>
    simp only [axis,List.mem_flatMap,parents_spec,ih,Function.iterate_succ_apply]
    exact ⟨fun ⟨a,h,e⟩ => e.symm ▸ h,fun h => ⟨shrink y,h,rfl⟩⟩

theorem preimages_spec (x y : Nat) (z q : Cell) :
    q ∈ preimages x y z ↔ back x y q = z := by
  rw [back_xy,Prod.ext_iff]
  simp only [preimages,List.mem_flatMap,List.mem_map,axis_spec]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨hx,hy⟩
  · exact fun h => ⟨q.1,h.1,q.2,h.2,rfl⟩

/-- The mask m is the actual board after the prefix. The mask r is the
full preimage of the original 741 cells. The mask u covers differences
and c is an invariant set containing their projected images. -/
structure Checks (x y m r u c : Nat) : Prop where
  sound : (sites r).all (fun z => bit referenceMask (back x y z)) = true
  complete : (sites referenceMask).all (fun z => (preimages x y z).all (bit r)) = true
  united : m ||| u = r ||| u
  projected : (sites u).all (fun z => bit c (back x y z)) = true
  closed : (sites c).all (fun z => bit c (f z)) = true
  clear : allAt (fun z => !(bit c z)) origin firstData = true

attribute [local irreducible] referenceMask seed lap firstData

theorem Checks.expected {x y m r u c : Nat} (h : Checks x y m r u c) (z : Cell) :
    bit r z = bit referenceMask (back x y z) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro mem
    exact List.all_eq_true.mp h.sound z ((sites_spec _ _).mpr mem)
  · intro mem
    have hit := List.all_eq_true.mp h.complete _ ((sites_spec _ _).mpr mem)
    exact List.all_eq_true.mp hit z ((preimages_spec _ _ _ _).mpr rfl)

theorem Checks.missed {x y m r u c : Nat} (h : Checks x y m r u c)
    (i : Nat) (q : Cell) (hq : bit c q = true) : T i q = [] := by
  induction i generalizing q with
  | zero =>
    rw [T,reconstructed,show entry .nw 0 = origin from rfl]
    apply Classical.byContradiction
    intro visited
    have miss := checked h.clear q visited
    rw [hq] at miss
    contradiction
  | succ i ih =>
    rw [comparison]
    exact ih _ (List.all_eq_true.mp h.closed q ((sites_spec _ _).mpr hq))

/-- The finite certificate implies agreement on the entire future read set. -/
theorem safe_of_checks {x y m r u c : Nat} (h : Checks x y m r u c) :
    Safe x y m := by
  rintro z ⟨i,read⟩
  have untouched : bit u z ≠ true := by
    intro mem
    have inside := List.all_eq_true.mp h.projected z ((sites_spec _ _).mpr mem)
    exact read (h.missed _ _ inside)
  rw [← h.expected z]
  apply Bool.eq_iff_iff.mpr
  have eq := bit_union m u z
  rw [h.united,bit_union] at eq
  simpa only [untouched,Bool.false_eq_true,or_false] using eq.symm

#print axioms safe_of_checks

end RectXY
