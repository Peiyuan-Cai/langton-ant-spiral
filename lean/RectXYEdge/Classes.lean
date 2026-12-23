import RectXYDistinct.Equivalence
import RectXYEdge.All

/-!
The signed family has the same suffix classes as its regular part.
One polynomial phase applies even to the eight laps before the
ordinary anchor. Within each class, every admissible circuit begins
at an explicit time in a single minimally extended representative.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
open RectXY.Optimal (Same)
set_option Elab.async false
set_option maxHeartbeats 1600000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

/-- A clock for signed starting pairs, with its zero at (-8,-8). -/
def clock (u v : Nat) := 700*(u+v) + 16*((u+v)*(u+v))

theorem clock_next (u v : Nat) :
    clock (u+1) (v+1) = clock u v + (circuit u v).length := by
  rw [clock,clock,duration,show u+1+(v+1)=u+v+2 by omega]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem clock_shift (u v : Nat) :
    clock (u+8) (v+8) = 15296 + RectXY.phase u v := by
  rw [clock,RectXY.phase,show u+8+(v+8)=u+v+16 by omega]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

variable {X Y : Finset Cell} {s r : Start} {t T u v x y a b : Nat}

theorem scheduled (ok : Tables) (h : Link X s t u v) (i : Nat) :
    ∃ q, Link X s q (u+i) (v+i) ∧ q + clock u v = t + clock (u+i) (v+i) := by
  induction i with
  | zero => exact ⟨t,h,rfl⟩
  | succ i ih =>
    obtain ⟨j,g,eq⟩ := ih
    rw [show u+(i+1) = u+i+1 by omega,show v+(i+1) = v+i+1 by omega]
    refine ⟨_,(g.next (ok.feasible _ _)).2,?_⟩
    rw [clock_next]
    omega

theorem checkpoint (ok : Tables) (u v : Nat) :
    ∃ q, Joined (board u v) (frame u v) q u v ∧
         q + clock u v = 15296 + RectXY.phase u v := by
  obtain ⟨q,g,eq⟩ := scheduled ok (linked u v) 8
  rw [Nat.zero_add,clock_shift] at eq
  exact ⟨q,g.regular,eq⟩

theorem coincide (ok : Tables) (h : Link X s t u v) (g : Link Y r T u v) :
    Same X t Y T := by
  intro i
  induction i using Nat.strong_induction_on generalizing t T u v with
  | h i ih =>
    obtain ⟨l,hl⟩ := h.next (ok.feasible _ _)
    obtain ⟨m,hm⟩ := g.next (ok.feasible _ _)
    by_cases early : i < (circuit u v).length
    · exact Option.some.inj ((l i early).2.symm.trans (m i early).2)
    · let j := i-(circuit u v).length
      have small : j < i := by unfold j; rw [duration] at early ⊢; omega
      have result := ih j small hl hm
      rwa [show t+(circuit u v).length+j=t+i by unfold j; omega,
           show T+(circuit u v).length+j=T+i by unfold j; omega] at result

private theorem advance_to (ok : Tables) (le : u ≤ x)
    (eq : (u : Int)-v = (x : Int)-y) :
    ∃ t, Same (board u v) t (board x y) 0 ∧ t+clock u v = clock x y := by
  obtain ⟨j,g,p⟩ := scheduled ok (linked u v) (x-u)
  rw [show u+(x-u)=x by omega,show v+(x-u)=y by omega] at g p
  exact ⟨j,coincide ok g (linked x y),p.trans (Nat.zero_add _)⟩

private theorem forward (ok : Tables) (le : u ≤ x)
    (eq : (u : Int)-v = (x : Int)-y)
    (pos : a+clock u v = b+clock x y) :
    Same (board u v) a (board x y) b := by
  obtain ⟨j,g,p⟩ := advance_to ok le eq
  intro i
  have hit := g (b+i)
  rwa [Nat.zero_add,show j+(b+i)=a+i by omega] at hit

theorem aligned_iff (ok : Tables) :
    Same (board u v) a (board x y) b ↔
      (u : Int)-v = (x : Int)-y ∧ a+clock u v = b+clock x y := by
  constructor
  · intro h
    obtain ⟨i,g,timeX⟩ := checkpoint ok u v
    obtain ⟨j,k,timeY⟩ := checkpoint ok x y
    obtain ⟨shape,phaseEq⟩ := rigidity g k h
    exact ⟨shape,by omega⟩
  · rintro ⟨shape,pos⟩
    rcases Nat.le_total u x with le|le
    · exact forward ok le shape pos
    · exact fun i => (forward ok le shape.symm pos.symm i).symm

theorem common_iff (ok : Tables) (u v x y : Nat) :
    CommonTail (board u v) (board x y) ↔ (u : Int)-v = (x : Int)-y := by
  obtain ⟨_,first,_⟩ := checkpoint ok u v
  obtain ⟨_,second,_⟩ := checkpoint ok x y
  exact first.common_iff second

/-- The least extended signed pair in the class of d. -/
def base : Int → Nat × Nat
  | .ofNat n => (n,0)
  | .negSucc n => (0,n+1)

theorem base_sum (d : Int) : (base d).1 + (base d).2 = d.natAbs := by
  cases d with
  | ofNat n => exact Nat.add_zero n
  | negSucc n => exact Nat.zero_add (n+1)

theorem base_diff (d : Int) : ((base d).1 : Int) - (base d).2 = d := by
  cases d with
  | ofNat n => exact Int.sub_zero n
  | negSucc n => rfl

theorem base_le {d : Int} (e : (u : Int)-v = d) :
    (base d).1 ≤ u ∧ (base d).2 ≤ v := by
  have diff := base_diff d
  cases d <;> simp only [base] at diff ⊢ <;> omega

/-- A time T at which all remaining turns agree with *some* phase
of *some* signed target of given difference. -/
def Target (d : Int) (X : Finset Cell) (T : Nat) : Prop :=
  ∃ u v j : Nat, (u : Int)-v = d ∧ Same X T (board u v) j

noncomputable def representative (d : Int) := board (base d).1 (base d).2

variable {d e : Int}

theorem canonical (ok : Tables) :
    Target d X T ↔ ∃ j, Same X T (representative d) j := by
  constructor
  · rintro ⟨u,v,j,diff,same⟩
    obtain ⟨t,first,_⟩ := advance_to ok (base_le diff).1 ((base_diff d).trans diff.symm)
    refine ⟨t+j,fun i => ?_⟩
    rw [representative,Nat.add_assoc]
    exact (same i).trans (by simpa only [Nat.zero_add] using (first (j+i)).symm)
  · rintro ⟨j,same⟩
    exact ⟨_,_,j,base_diff d,same⟩

theorem of_joined (ok : Tables) (h : Joined X s t u v) :
    Target ((u : Int)-v) X t := by
  obtain ⟨j,g,_⟩ := checkpoint ok u v
  exact ⟨u,v,j,rfl,h.agree g⟩

theorem classify (ok : Tables) (h : Target d X t) (g : Target e Y T) :
    CommonTail X Y ↔ d = e := by
  obtain ⟨i,left⟩ := (canonical ok).mp h
  obtain ⟨j,right⟩ := (canonical ok).mp g
  have hx : CommonTail X (representative d) := ⟨t,i,left⟩
  have hy : CommonTail Y (representative e) := ⟨T,j,right⟩
  constructor
  · intro both
    have connected := (hx.symm.trans both).trans hy
    have eq := (common_iff ok (base d).1 (base d).2 (base e).1 (base e).2).mp connected
    rwa [base_diff,base_diff] at eq
  · rintro rfl
    exact hx.trans hy.symm

#print axioms aligned_iff
#print axioms canonical
#print axioms classify
end RectXY.Period.Edge
