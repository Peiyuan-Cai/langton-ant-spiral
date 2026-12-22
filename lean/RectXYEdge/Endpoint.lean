import RectXYEdge.Combine

/-!
The known regular masks supply the anchor M(2,2). At the nearby
endpoints M(2,3), M(3,2), M(1,3), M(3,1), one extra fold suffices.
Only inclusion is checked numerically. Equality then follows from
the certified cardinalities.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer Suffix
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V reads marks Family.marks referenceMask

def push (a : Axis) (n : Nat) (z : Cell) :=
  let δ := if signed a z < 0 then -2*(n : Int) else 2*(n : Int)
  match a with
  | .x => (z.1+δ,z.2)
  | .y => (z.1,z.2+δ)

private theorem arithmetic (x c : Int) (n : Nat) :
    let t := x + (if x-c < 0 then -2*((n+1 : Nat) : Int) else 2*((n+1 : Nat) : Int))
    (if t-c < 0 then t+2 else t-2) =
      x + (if x-c < 0 then -2*(n : Int) else 2*(n : Int)) := by
  dsimp only
  by_cases h : x-c < 0
  · simp only [if_pos h,Int.ofNat_succ]
    split <;> omega
  · simp only [if_neg h,Int.ofNat_succ]
    split <;> omega

private theorem right (a : Axis) (n : Nat) (z : Cell) :
    (fold a)^[n] (push a n z) = z := by
  induction n with
  | zero => cases a <;> simp [push]
  | succ n ih =>
    have e : fold a (push a (n+1) z) = push a n z := by
      cases a with
      | x => exact Prod.ext (arithmetic z.1 (if z.2 < 0 then -8 else 9) n) rfl
      | y => exact Prod.ext rfl (arithmetic z.2 (if z.1 < 0 then 10 else -8) n)
    rw [Function.iterate_succ_apply,e,ih]

def outer (z : Cell) := push .x 6 (push .y 6 z)

theorem recover (z : Cell) : project 8 8 (outer z) = z := by
  change (fold .y)^[6] ((fold .x)^[6] (push .x 6 (push .y 6 z))) = z
  rw [right,right]

structure Ready (u v m : Nat) : Prop where
  good : Feasible u v
  mark : cells m = marks u v
  total : (cells m).card = 485 + 16*(u+v)
  strips : ∀ a, axis u v a = 2 → count a (cells m) = 16

variable {u v m t n : Nat} {L : List Cell}

theorem Verified.ready (h : Verified u v m) : Ready u v m where
  good := h.feasible
  mark := h.exactMask
  total := by
    rw [h.exactMask,← initial_profile]
    exact (h.rated nw 0 (Nat.zero_le _)).2.2.1 rfl rfl
  strips a ha := by
    rw [h.exactMask,← initial_profile]
    exact h.uniform a ha nw 0 (Nat.zero_le _)

theorem listed (ok : L.all inside = true) (h : pack L = (m,n)) :
    (cells m).card = n := by
  obtain ⟨eq,cnt⟩ := pack_spec L ok
  rw [h] at eq cnt
  have same : cells m = L.toFinset := by
    ext z
    rw [in_cells,List.mem_toFinset]
    exact eq z
  rw [same]
  exact cnt.symm

theorem ready22 (h : L.all inside = true ∧ pack L = (m,549) ∧
    L.all (fun z => bit referenceMask (outer z)) = true) : Ready 2 2 m := by
  have size := listed h.1 h.2.1
  have sub : cells m ⊆ marks 2 2 := by
    intro z hz
    have hit := inclusion (L:=L) (P:=outer) h z (in_cells.mp hz)
    have base : outer z ∈ marks 8 8 := by
      have e : marks 8 8 = Family.marks 0 0 := regular_marks 0 0
      rw [e,Family.marks_spec]
      rw [← reference_color] at hit
      exact (seed_iff _).mp (of_decide_eq_true hit)
    have p := (marks_reduce 8 8 (outer z)).mp base
    rw [recover] at p
    exact p
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [entrance (by decide) (by decide),size])
  refine ⟨feasible (by decide) (by decide),eq,size,?_⟩
  intro a ha
  rw [eq]
  have e := enlarged (u:=2) (v:=2) (a:=a) (by omega)
  have h0 := congrArg Finset.card e
  rw [expand_size,entrance (by omega) (by omega),entrance (by decide) (by decide)] at h0
  cases a <;> simp only [dx,dy] at h0 <;> omega

theorem Ready.fixed (h : Ready (u+1) (v+1) m) (small : u < 2 ∧ v < 2) :
    Endpoint u v m := by
  refine ⟨h.good,h.mark,h.total,?_⟩
  have hu : u ≠ 2 := by omega
  have hv : v ≠ 2 := by omega
  simp [census,test,hu,hv,expected]

theorem Ready.extended {a : Axis} (h : Ready u v m) (size : axis u v a = 2)
    (proof : L.all inside = true ∧ pack L = (t,485+16*(u+v)+16) ∧
      L.all (fun z => bit m (fold a z)) = true) :
    let p := u+dx a
    let q := v+dy a
    Feasible p q ∧ cells t = marks p q ∧
    (cells t).card = 485+16*(u+v)+16 ∧ count a (cells t) = 16 := by
  have sub : cells t ⊆ expand a (cells m) := by
    intro z hz
    rw [expand_spec,in_cells]
    exact inclusion (L:=L) (P:=fold a) proof z (in_cells.mp hz)
  have total := listed proof.1 proof.2.1
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [expand_size,h.total,h.strips a size,total])
  have le : 2 ≤ axis u v a := size.ge
  refine ⟨?_,by rw [eq,h.mark,enlarged le],total,by rw [eq,expand_count,h.strips a size]⟩
  intro z
  have e : sequence (u+dx a) (v+dy a) z = sequence u v (fold a z) :=
    funext (fun i => later le i z)
  rw [e]
  exact h.good _

theorem Ready.horizontal (h : Ready 2 (v+1) m)
    (proof : L.all inside = true ∧ pack L = (t,485+16*(2+(v+1))+16) ∧
      L.all (fun z => bit m (fold .x z)) = true) : Endpoint 2 v t := by
  obtain ⟨f,eq,total,strip⟩ := h.extended (a:=.x) rfl proof
  refine ⟨f,eq,?_,?_⟩
  · unfold limit; omega
  · simpa only [census,test,if_true,expected,true_or,count] using strip

theorem Ready.vertical (h : Ready (u+1) 2 m) (small : u < 2)
    (proof : L.all inside = true ∧ pack L = (t,485+16*(u+1+2)+16) ∧
      L.all (fun z => bit m (fold .y z)) = true) : Endpoint u 2 t := by
  obtain ⟨f,eq,total,strip⟩ := h.extended (a:=.y) rfl proof
  refine ⟨f,eq,?_,?_⟩
  · unfold limit; omega
  · have small' : u ≠ 2 := by omega
    simpa only [census,test,if_true,if_false,small',expected,or_true,count] using strip

#print axioms ready22
#print axioms Ready.vertical
end RectXY.Period.Edge
