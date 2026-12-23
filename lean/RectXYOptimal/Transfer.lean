import RectXYFamily
import RectXYOptimal.Base

/-!
Comparison at individual phases of a corner. On a corner, the
enlargement is a translation. During a lane it can duplicate sites.
The whole lane has the correct projected history at every site, and
the gain bound handles all phases strictly inside it.
-/
namespace RectXY.Optimal
open Ant Corner Quarter SmallSeed
set_option Elab.async false
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap word A B V grid

def index (x y : Nat) : Quarter → Nat
  | nw | se => y
  | sw | ne => x

private def offset (x y : Nat) : Quarter → Cell
  | nw => (2*((y : Int)-x),0)
  | sw => (0,2*((x : Int)-y))
  | se => (2*((x : Int)-y),0)
  | ne => (0,2*((y : Int)-x))

def pos (x y : Nat) (c : Quarter) : Pose :=
  slide (offset x y c) (entry c (index x y c))

theorem launch (x y : Nat) : target x y = pos x y nw := by
  simp only [target,pos,offset,entry,index,slide,plus,Prod.mk.injEq,eq_self_iff_true,and_true,true_and]
  omega

theorem join (x y : Nat) (c : Quarter) :
    stop (pos x y c) (side c (index x y c)) =
      pos (if c = ne then x+1 else x) (if c = ne then y+1 else y) (nextQ c) := by
  rw [pos,stop_slide,side_end]
  cases c <;>
    simp only [pos,offset,index,endRun,entry,slide,plus,nextQ,Prod.mk.injEq,eq_self_iff_true,and_true,true_and,
      reduceCtorEq,if_false,if_true] <;> omega

/-- A pair of point maps induce identical histories whenever their
preimages of every visited point coincide. -/
private theorem same_probe {a b : Cell} {p : Pose} {w : Word} {test : Cell → Bool}
    (h : Within test p w) (equiv : ∀ q, test q = true → (a = q ↔ b = q)) :
    history a p w = history b p w := by
  by_cases eq : a = b
  · rw [eq]
  have first : history a p w = [] := by
    by_contra seen
    exact eq ((equiv a (h _ seen)).mp rfl).symm
  have last : history b p w = [] := by
    by_contra seen
    exact eq ((equiv b (h _ seen)).mpr rfl)
  rw [first,last]

private theorem run_zero (c : Quarter) (n : Nat) (z : Cell) :
    runList c n z = runList c 0 (rewind n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [run_match]; exact ih _

private theorem lane_history (d k : Nat) (c : Quarter) (z : Cell) :
    history z (stop (pos d k c) (block c)) (lane c (index d k c)) =
    history (back d k z) (beginRun c 0) (lane c 0) := by
  rw [pos,stop_slide,history_slide]
  change runList c (index d k c) (minus (offset d k c) z) = _
  rw [run_zero]
  apply same_probe (run_bound c 0 (count c 0))
  intro q h
  rw [rewind_xy,back_xy,Prod.ext_iff,Prod.ext_iff]
  cases c with
  | nw =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.1) (by omega),if_pos (show q.1 < 0 by omega)]
    omega
  | sw =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.2) (by omega),if_pos (show q.2 < 0 by omega)]
    omega
  | se =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.1) (by omega),if_neg (show ¬ q.1 < 0 by omega)]
    omega
  | ne =>
    simp only [half,decide_eq_true_eq] at h
    simp only [index,minus,offset,Int.sub_zero,
      outer_inverse (x:=q.2) (by omega),if_neg (show ¬ q.2 < 0 by omega)]
    omega

def delta (d k : Nat) : Quarter → Cell
  | nw => (-(2*(d : Int)),2*(k : Int))
  | sw => (-(2*(d : Int)),-(2*(k : Int)))
  | se => (2*(d : Int),-(2*(k : Int)))
  | ne => (2*(d : Int),2*(k : Int))

theorem pos_base (d k : Nat) (c : Quarter) :
    pos d k c = slide (delta d k c) (entry c 0) := by
  cases c <;> simp only [pos,offset,index,entry,slide,plus,delta,Prod.mk.injEq,eq_self_iff_true,
    and_true,true_and] <;> omega

theorem deep_probe (d k : Nat) (c : Quarter) (z q : Cell) (h : deep c q = true) :
    minus (delta d k c) z = q ↔ back d k z = q := by
  have hx : q.1 < -2 ∨ 1 < q.1 := by
    cases c <;> simp only [deep,decide_eq_true_eq] at h <;> omega
  have hy : q.2 < -2 ∨ 1 < q.2 := by
    cases c <;> simp only [deep,decide_eq_true_eq] at h <;> omega
  simp only [back_xy,Prod.ext_iff,minus,outer_inverse hx,outer_inverse hy]
  cases c <;> simp only [deep,decide_eq_true_eq,delta] at h ⊢ <;> split_ifs <;> omega

theorem within_tail (c : Quarter) (j : Nat) :
    Within (deep c) (stop (entry c 0) ((block c).take j)) ((block c).drop j) := by
  intro z seen
  apply (neighbors c 0).1
  have h := history_join z (entry c 0) ((block c).take j) ((block c).drop j)
  rw [List.take_append_drop] at h
  rw [h]
  intro bad
  exact seen (List.append_eq_nil_iff.mp bad).2

private def Proj (d k : Nat) (X Y : Finset Cell) := ∀ z, z ∈ X ↔ back d k z ∈ Y

def Lift (d k : Nat) (X Y : Finset Cell) :=
  (∀ z, z ∈ X ↔ back d k z ∈ Y) ∧ X.card = Y.card + 16*(d+k)

private theorem project_need {d k : Nat} {X Y : Finset Cell} {p q : Pose} {w r : Word}
    (proj : Proj d k X Y)
    (hist : ∀ z, history z p w = history (back d k z) q r) :
    Proj d k (need p w X) (need q r Y) := by
  intro z
  rw [need_mem,need_mem,hist]
  cases history (back d k z) q r with
  | nil => exact proj z
  | cons _ _ => exact Iff.rfl

private theorem clear_need {Y : Finset Cell} {c : Quarter} {p : Pose} {w : Word}
    (clear : Clear Y) (safe : Within (deep c) p w) : Clear (need p w Y) := by
  have eq (z : Cell) (near : (-2 ≤ z.1 ∧ z.1 ≤ 1) ∨ (-2 ≤ z.2 ∧ z.2 ≤ 1)) :
      z ∈ need p w Y ↔ z ∈ Y := by
    have empty : history z p w = [] := by
      by_contra seen
      have h := safe z seen
      cases c <;> simp only [deep,decide_eq_true_eq] at h <;> omega
    rw [need_mem,empty]
  refine ⟨?_,?_,?_⟩
  · intro z hz near
    exact clear.1 z ((eq z (.inl near.1)).mp hz) near
  · rw [← clear.2.1]
    congr 1
    ext z
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_left (fun h => eq z (.inl h))
  · rw [← clear.2.2]
    congr 1
    ext z
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_left (fun h => eq z (.inr h))

private theorem corner_lift {d k : Nat} {X Y : Finset Cell}
    (proj : Proj d k X Y) (clear : Clear Y) (c : Quarter) (j : Nat) :
    Lift d k (stage (pos d k c) (block c) X j) (stage (entry c 0) (block c) Y j) := by
  unfold stage
  rw [pos_base,stop_slide]
  have safe := within_tail c j
  have new := clear_need clear safe
  have link := project_need (p:=slide (delta d k c) (stop (entry c 0) ((block c).take j)))
      (w:=(block c).drop j) proj
      (fun z => (history_slide _ _ _ _).trans (same_probe safe (deep_probe d k c z)))
  refine ⟨link,?_⟩
  rw [Family.expansion_count link new.1,new.2.1,new.2.2]
  omega

theorem side_bound {d k : Nat} {c : Quarter} {X Y : Finset Cell}
    (lift : Lift d k X Y) (base : Base c Y)
    (valid : Valid (pos d k c) (side c (index d k c)) X) :
    Good (731 + 16*(d+k)) (pos d k c) (side c (index d k c)) X ∧
    Lift d k (need (pos d k c) (side c (index d k c)) X) (End c Y) ∧
    ∀ j ≤ (block c).length,
      Lift d k (stage (pos d k c) (side c (index d k c)) X j) (stage (entry c 0) (side c 0) Y j) := by
  obtain ⟨enough,clear,good⟩ := base
  obtain ⟨proj,size⟩ := lift
  have link := project_need proj (lane_history d k c)
  have exact_at := corner_lift link clear c
  rw [side] at valid ⊢
  refine ⟨Good.append ?_ ?_,?_,?_⟩
  · intro j hj
    rw [(exact_at j).2]
    have a := good j hj
    omega
  · intro j hj
    exact Nat.le_trans (by omega : 731+16*(d+k) ≤ X.card-1) (valid.split.2.lane.2 j hj)
  · rw [End,side,need_append,need_append]
    exact exact_at 0
  · intro j hj
    rw [side,stage_left hj,stage_left hj]
    exact exact_at j

end RectXY.Optimal
