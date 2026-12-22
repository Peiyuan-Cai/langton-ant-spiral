import RectXYOptimal.Demand
import RectXY
import Suffix.Masks

/-!
Finite data for lap zero. The scan reconstructs the required sets by
moving backwards. Only the four corner blocks need a phase-by-phase
check. The ends of the lanes have enough marks for the gain estimate.
-/
namespace RectXY.Optimal
open Ant Corner SmallSeed SmallSeed.Buffer Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap A B V grid referenceMask start1

def Clear (X : Finset Cell) : Prop :=
  (∀ z ∈ X, ¬ ((-2 ≤ z.1 ∧ z.1 ≤ 1) ∧ (-2 ≤ z.2 ∧ z.2 ≤ 1))) ∧
  (X.filter fun z => -2 ≤ z.1 ∧ z.1 ≤ 1).card = 16 ∧
  (X.filter fun z => -2 ≤ z.2 ∧ z.2 ≤ 1).card = 16

def Base (c : Quarter) (X : Finset Cell) : Prop :=
  let Y := need (beginRun c 0) (lane c 0) X
  732 ≤ X.card ∧ Clear Y ∧ Good 731 (entry c 0) (block c) Y

def End (c : Quarter) (X : Finset Cell) := need (entry c 0) (side c 0) X

/-- Test only the 516 sites in each central strip of the buffer. -/
private def site (swap : Bool) (n : Nat) : Cell :=
  let v : Int := (n%4 : Nat)
  let w : Int := (n/4 : Nat)
  if swap then (w-64,v-2) else (v-2,w-64)

private def strip (m : Nat) (swap : Bool) :=
  ((List.range 516).map (site swap)).filter (bit m)

private def axis (swap : Bool) (z : Cell) := if swap then z.2 else z.1

private theorem strip_spec (m : Nat) (swap : Bool) (z : Cell) :
    z ∈ strip m swap ↔ z ∈ cells m ∧ (-2 ≤ axis swap z ∧ axis swap z ≤ 1) := by
  simp only [strip,List.mem_filter,List.mem_map,List.mem_range,in_cells]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hit⟩
    refine ⟨hit,?_⟩
    cases swap <;> simp [axis,site] <;> omega
  · rintro ⟨hit,within⟩
    have h : inside z = true := by rw [bit,Bool.and_eq_true] at hit; exact hit.1
    have b : z.1.natAbs ≤ 64 ∧ z.2.natAbs ≤ 64 := of_decide_eq_true h
    refine ⟨?_,hit⟩
    cases swap with
    | false =>
      change -2 ≤ z.1 ∧ z.1 ≤ 1 at within
      refine ⟨(z.2+64).toNat*4+(z.1+2).toNat,by omega,?_⟩
      simp only [site,Bool.false_eq_true,if_false]
      simp only [Prod.ext_iff]
      omega
    | true =>
      change -2 ≤ z.2 ∧ z.2 ≤ 1 at within
      refine ⟨(z.1+64).toNat*4+(z.2+2).toNat,by omega,?_⟩
      simp only [site,if_true]
      simp only [Prod.ext_iff]
      omega

private theorem strip_size (m : Nat) (swap : Bool) :
    ((cells m).filter fun z => -2 ≤ axis swap z ∧ axis swap z ≤ 1).card =
      (strip m swap).length := by
  have inj : Function.Injective (site swap) := by
    intro i j e
    cases swap <;> simp only [site,Bool.false_eq_true,if_false,if_true,Prod.mk.injEq] at e <;> omega
  have eq : (cells m).filter (fun z => -2 ≤ axis swap z ∧ axis swap z ≤ 1) =
      (strip m swap).toFinset := by
    ext z
    rw [Finset.mem_filter,List.mem_toFinset,strip_spec]
  rw [eq]
  exact List.toFinset_card_of_nodup (show (strip m swap).Nodup from (List.nodup_range.map inj).filter _)

private def okMask (m : Nat) : Bool :=
  let xs := strip m false
  (xs.all fun z => decide (¬ (-2 ≤ z.2 ∧ z.2 ≤ 1))) &&
    (xs.length == 16) && ((strip m true).length == 16)

private theorem ok_mask {m : Nat} (h : okMask m = true) : Clear (cells m) := by
  simp only [okMask,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨?_,(strip_size m false).trans h.1.2,(strip_size m true).trans h.2⟩
  intro z hz both
  have mem := (strip_spec m false z).mpr ⟨hz,both.1⟩
  exact (of_decide_eq_true (List.all_eq_true.mp h.1.1 _ mem)) both.2


private def scan : Pose → Word → Nat → Nat → Option (Nat × Nat)
  | _, [], m, n => if 731 ≤ n then some (m,n) else none
  | p, b :: w, m, n =>
    match scan (advance p b) w m n with
    | none => none
    | some (u,v) =>
      let r := revise p.1 b u v
      if inside p.1 = true ∧ 731 ≤ r.2 then some r else none

private theorem scan_sound {p : Pose} {w : Word} {m n : Nat} {r : Nat × Nat}
    (count : (cells m).card = n) (h : scan p w m n = some r) :
    cells r.1 = need p w (cells m) ∧ (cells r.1).card = r.2 ∧ Good 731 p w (cells m) := by
  induction w generalizing p r with
  | nil =>
    rw [scan] at h
    split at h
    · rename_i enough
      obtain rfl := Option.some.inj h
      refine ⟨rfl,count,?_⟩
      intro j hj
      have e : j = 0 := by simpa using hj
      subst j
      exact count.symm ▸ enough
    · cases h
  | cons b w ih =>
    rw [scan] at h
    cases tail : scan (advance p b) w m n with
    | none => rw [tail] at h; cases h
    | some pair =>
      obtain ⟨u,v⟩ := pair
      obtain ⟨eq,cnt,good⟩ := ih tail
      rw [tail] at h
      change (if inside p.1 = true ∧ 731 ≤ (revise p.1 b u v).2
        then some (revise p.1 b u v) else none) = some r at h
      split at h
      · rename_i bounds
        obtain rfl := Option.some.inj h
        obtain ⟨rev,num⟩ := revise_spec bounds.1 b cnt
        rw [eq] at rev
        refine ⟨rev,num,?_⟩
        intro j hj
        cases j with
        | zero =>
          change 731 ≤ (restore p.1 b (need (advance p b) w (cells m))).card
          rw [← rev,num]
          exact bounds.2
        | succ j => exact good j (Nat.le_of_succ_le_succ hj)
      · cases h

private def sample : Quarter → Word
  | .ne => longData
  | _ => shortData

private def path (c : Quarter) := copies laneData (count c 0)

private def round (c : Quarter) (m n : Nat) : Option (Nat × Nat) :=
  if 732 ≤ n then
    match scan (stop (entry c 0) (sample c)) (path c) m n with
    | none => none
    | some (b,u) =>
      if okMask b then scan (entry c 0) (sample c) b u else none
  else none

private theorem round_sound {c : Quarter} {m n : Nat} {r : Nat × Nat}
    (count : (cells m).card = n) (h : round c m n = some r) :
    Base c (cells m) ∧ cells r.1 = End c (cells m) ∧ (cells r.1).card = r.2 := by
  have e : sample c = block c := by
    cases c <;> simp [sample,block,measured.1,measured.2.1]
  have l : path c = lane c 0 := by rw [path,lane,measured.2.2]
  rw [round,e,l,← beginRun] at h
  split at h
  · rename_i enough
    cases tail : scan (beginRun c 0) (lane c 0) m n with
    | none => rw [tail] at h; cases h
    | some pair =>
      obtain ⟨b,u⟩ := pair
      obtain ⟨eq,cnt,_⟩ := scan_sound count tail
      rw [tail] at h
      change (if okMask b then scan (entry c 0) (block c) b u else none) = some r at h
      split at h
      · rename_i ok
        obtain ⟨eq2,cnt2,good⟩ := scan_sound cnt h
        have qual := ok_mask ok
        rw [eq] at eq2 good qual
        refine ⟨⟨by omega,qual,good⟩,?_,cnt2⟩
        rw [End,side,need_append]
        exact eq2
      · cases h
  · cases h

def checkAll : List Quarter → Nat → Nat → Bool
  | [], _, _ => true
  | c::cs, m, n =>
    match round c m n with
    | none => false
    | some (b,u) => checkAll cs b u

def Chain : List Quarter → Finset Cell → Prop
  | [], _ => True
  | c::cs, X => Base c X ∧ Chain cs (End c X)

theorem all_sound {cs : List Quarter} {m n : Nat}
    (count : (cells m).card = n) (h : checkAll cs m n = true) : Chain cs (cells m) := by
  induction cs generalizing m n with
  | nil => exact True.intro
  | cons c cs ih =>
    rw [checkAll] at h
    cases pass : round c m n with
    | none => rw [pass] at h; cases h
    | some pair =>
      obtain ⟨b,u⟩ := pair
      obtain ⟨first,eq,cnt⟩ := round_sound count pass
      rw [pass] at h
      exact ⟨first,eq ▸ ih cnt h⟩


end RectXY.Optimal
