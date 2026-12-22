import RectXYEdge.Sweep
import RectXYEdge.Guard

/-!
Assemble the four local sweeps. The terminal demand and an independent
invisible surplus describe the complete endpoint of the legal walk.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer Suffix
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

private theorem concat {c d e : Bool} {w r : Word}
    (first : accepts c d w) (second : accepts d e r) :
    accepts c e (w ++ r) := by
  induction w generalizing c with
  | nil => rw [accepts] at first; rwa [List.nil_append,first]
  | cons b w ih => exact ⟨first.1,ih first.2⟩

private theorem joined {C D E : Board} {w r : Word} {p : Pose}
    (a : Legal p w C D) (b : Legal (stop p w) r D E) : Legal p (w ++ r) C E := by
  intro z
  rw [history_join]
  exact concat (a z) (b z)

variable {u v m : Nat}

private theorem census_axis {a : Axis} (h : u+v < 4) (ha : axis u v a = 2)
    (X : Finset Cell) : census u v X = count a X := by
  cases a with
  | x => change u = 2 at ha; simp only [census,test,ha,if_true,count]
  | y =>
    change v = 2 at ha
    have hu : u ≠ 2 := by omega
    simp only [census,test,ha,hu,if_true,if_false,count]

def limit (u v : Nat) := 485+16*(u+1+(v+1))
def expected (u v : Nat) := if u = 2 ∨ v = 2 then 16 else 0

structure Endpoint (u v m : Nat) : Prop where
  good : Feasible (u+1) (v+1)
  mark : cells m = marks (u+1) (v+1)
  total : (cells m).card = limit u v
  strip : census u v (cells m) = expected u v

def window (z : Cell) : Bool := decide
  (-23 ≤ z.1 ∧ z.1 ≤ -6 ∧ 36 ≤ z.2 ∧ z.2 ≤ 47)

def sample (i : Nat) : Cell := (((i%18 : Nat) : Int)-23, ((i/18 : Nat) : Int)+36)

def seenTest (u v m : Nat) : Bool :=
  (List.range 216).all fun i =>
    bit m (plus (drift u v nw) (sample i)) == bit frontMask (sample i)

def Aligned (u v : Nat) : Prop :=
  ∀ z, window z = true →
    (plus (drift u v nw) z ∈ terminal u v nw ↔ bit frontMask z = true)

private theorem at_window {u v m : Nat} (site : cells m = terminal u v nw)
    (test : seenTest u v m = true) : Aligned u v := by
  intro z hz
  rw [window,decide_eq_true_eq] at hz
  let i := (z.2-36).toNat * 18 + (z.1+23).toNat
  have h : i < 216 := by unfold i; omega
  have e : sample i = z := by
    simp only [sample,i,Prod.ext_iff]
    omega
  have eq := List.all_eq_true.mp test i (List.mem_range.mpr h)
  rw [e,beq_iff_eq] at eq
  rw [← site,in_cells,eq]

def Chart (u v : Nat) :=
  ∀ c j, j ≤ (block c).length → (profile u v c j).card = demandCount c j + 16*(u+v)

structure Details (u v : Nat) : Prop where
  chart : Chart u v
  aligned : Aligned u v

structure Verified (u v m : Nat) : Prop extends Base u v, Details u v where
  exactMask : cells m = marks u v

structure Measured (u v m d : Nat) (b : Acc) : Prop extends Details u v where
  exactMask : cells b.mask = marks u v
  legal : Legal (start u v nw) (circuit u v) (bit b.ink) (bit (m ||| d))
  ratings : ∀ c i, i ≤ (block c).length →
    Rating u v c i (profile u v c i).card (census u v (profile u v c i))


theorem assemble {d : Nat} {b₀ b₁ b₂ b₃ : Acc}
    (end0 : Endpoint u v m)
    (a : sideTest u v nw b₁ = some b₀)
    (b : sideTest u v sw b₂ = some b₁)
    (c : sideTest u v se b₃ = some b₂)
    (e : sideTest u v ne ⟨m ||| d,m,limit u v,expected u v⟩ = some b₃)
    (sampled : seenTest u v b₁.mask = true) : Measured u v m d b₀ := by
  obtain ⟨k₃,m₃,l₃,q₃⟩ := side_sound (u:=u) (v:=v) (c:=ne)
    (d:=⟨m ||| d,m,limit u v,expected u v⟩) (a:=b₃) ⟨end0.total,end0.strip⟩ end0.mark e
  obtain ⟨k₂,m₂,l₂,q₂⟩ := side_sound (u:=u) (v:=v) (c:=se) (d:=b₃) (a:=b₂) k₃ m₃ c
  obtain ⟨k₁,m₁,l₁,q₁⟩ := side_sound (u:=u) (v:=v) (c:=sw) (d:=b₂) (a:=b₁) k₂ m₂ b
  obtain ⟨_,m₀,l₀,q₀⟩ := side_sound (u:=u) (v:=v) (c:=nw) (d:=b₁) (a:=b₀) k₁ m₁ a
  have ok : Legal (start u v nw) (circuit u v) (bit b₀.ink) (bit (m ||| d)) := by
    rw [circuit]
    refine joined l₀ ?_
    rw [join]
    change Legal (start u v sw) _ _ _
    refine joined l₁ ?_
    rw [join]
    change Legal (start u v se) _ _ _
    refine joined l₂ ?_
    rw [join]
    exact l₃
  have rates (c : Quarter) (i : Nat) (hi : i ≤ (block c).length) :
      Rating u v c i (profile u v c i).card (census u v (profile u v c i)) := by
    cases c
    · exact q₀ i hi
    · exact q₁ i hi
    · exact q₂ i hi
    · exact q₃ i hi
  refine ⟨⟨fun c j hj => (rates c j hj).2,at_window (u:=u) (v:=v) (m:=b₁.mask) m₁ sampled⟩,?_,ok,rates⟩
  rw [← initial_profile]
  exact m₀

theorem combine {d : Nat} {b₀ b₁ b₂ b₃ : Acc}
    (small : u+v < 4) (end0 : Endpoint u v m) (invisible : Invisible (u+1) (v+1) d)
    (a : sideTest u v nw b₁ = some b₀)
    (b : sideTest u v sw b₂ = some b₁)
    (c : sideTest u v se b₃ = some b₂)
    (e : sideTest u v ne ⟨m ||| d,m,limit u v,expected u v⟩ = some b₃)
    (sampled : seenTest u v b₁.mask = true) : Verified u v b₀.mask := by
  have t := assemble (u:=u) (v:=v) (m:=m) (d:=d) end0 a b c e sampled
  refine ⟨⟨extend t.legal end0.mark invisible end0.good,
    fun c i h => (t.ratings c i h).1.1,?_⟩,t.toDetails,t.exactMask⟩
  intro axis0 grow c i h
  rw [← census_axis small grow]
  exact (t.ratings c i h).1.2 (by cases axis0 <;> simp only [axis] at grow <;> omega)

#print axioms combine
end RectXY.Period.Edge
