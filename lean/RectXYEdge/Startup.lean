import RectXYEdge.Local
import RectXYEdge.Phases

/-!
One translated local tree covers every corner phase for which
the global growth bound does not suffice. Only the price and the
finite local view enter the tree.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix
open RectXY.Optimal (need stage)
open RectXY.Startup (Cost)
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

def warm : Nat → Pose → Word → Option Nat
  | i,p,[] =>
    if tree 950 16 p frontMask (demandCount nw i) 0 then some frontMask else none
  | i,p,b::w =>
    match warm (i+1) (advance p b) w with
    | none => none
    | some m =>
      let a := (revise p.1 b m 0).1
      if inside p.1 && tree 950 16 p a (demandCount nw i) 0 then some a else none

def ready (w : Word) : Bool :=
  match warm 0 origin w with
  | none => false
  | some m => bit m (-8,39) && tree 969 16 origin m 485 0

theorem warm_sound {w : Word} {p : Pose} {i n m : Nat} {δ : Cell} {X : Finset Cell}
    (view : Slice δ X frontMask) (ok : warm i p w = some m) :
    Slice δ (need (slide δ p) w X) m ∧
    ∀ j ≤ w.length,
    let Y := stage (slide δ p) w X j
    Y.card = demandCount nw (i+j) + n →
    Cost (950+2*n) (stop (slide δ p) (w.take j)) Y 0 := by
  induction w generalizing p i m with
  | nil =>
    rw [warm] at ok
    split at ok
    · rename_i pass
      obtain rfl := Option.some.inj ok
      refine ⟨view,?_⟩
      intro j hj
      have eq : j = 0 := by simpa using hj
      subst j
      exact fun size => tree_sound view size pass
    · contradiction
  | cons b w ih =>
    rw [warm] at ok
    cases h : warm (i+1) (advance p b) w with
    | none => rw [h] at ok; contradiction
    | some a =>
      obtain ⟨seen,lower⟩ := ih h
      rw [h] at ok
      change (if inside p.1 && tree 950 16 p (revise p.1 b a 0).1 (demandCount nw i) 0
        then some (revise p.1 b a 0).1 else none) = some m at ok
      split at ok
      · rename_i good
        rw [Bool.and_eq_true] at good
        obtain rfl := Option.some.inj ok
        have local0 : Slice δ (need (slide δ p) (b::w) X) (revise p.1 b a 0).1 := by
          rw [need,advance_slide]
          exact seen.paint good.1 b 0
        refine ⟨local0,?_⟩
        intro j hj
        cases j with
        | zero =>
          exact fun size => tree_sound local0 size good.2
        | succ j =>
          simp only [stage,List.take_succ_cons,List.drop_succ_cons,stop,advance_slide,
            Nat.add_succ,← Nat.succ_add]
          exact lower j (Nat.le_of_succ_le_succ hj)
      · contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000000 in
theorem tested : ready B = true := by
  rw [measured.1]
  decide +kernel

theorem Tables.local_tree (t : Tables) (u v : Nat) :
    (plus (drift u v nw) (-8,39) ∈ marks u v) ∧
    Cost (969+32*(u+v)) (start u v nw) (marks u v) 0 ∧
    ∀ j ≤ B.length, Cost (950+32*(u+v))
      (stop (start u v nw) (B.take j)) (phase u v j) 0 := by
  have check := tested
  rw [ready] at check
  cases h : warm 0 origin B with
  | none => rw [h] at check; contradiction
  | some m =>
    rw [h] at check
    change (bit m (-8,39) && tree 969 16 origin m 485 0) = true at check
    rw [Bool.and_eq_true] at check
    obtain ⟨view,price⟩ := warm_sound (n:=16*(u+v)) (t.front u v) h
    have identity (j : Nat) (hj : j ≤ B.length) :
        phase u v j = stage (slide (drift u v nw) origin) B (gateDemand u v) j := by
      have hz : j ≤ (block nw).length := hj
      rw [phase_first _ _ hj,profile,part,Optimal.stage_left hz,corner_end]
      rfl
    have at0 : need (slide (drift u v nw) origin) B (gateDemand u v) = marks u v :=
      (identity 0 (Nat.zero_le _)).symm.trans
        ((phase_first _ _ (Nat.zero_le _)).trans (initial_profile _ _))
    rw [at0] at view
    refine ⟨(view _ (by decide : window (-8,39) = true)).mpr check.1,?_,?_⟩
    · rw [show 969+32*(u+v)=969+2*(16*(u+v)) by omega]
      exact tree_sound view (initial_count t.eight u v) check.2
    · intro j hj
      rw [identity j hj,show 950+32*(u+v)=950+2*(16*(u+v)) by omega]
      apply price j hj
      rw [← identity j hj,phase_first _ _ hj,t.chart u v nw j hj,Nat.zero_add]

#print axioms Tables.local_tree
end RectXY.Period.Edge
