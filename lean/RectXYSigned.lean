import RectXYPeriod.Physical

/-!
Verified sharp immediate minima for signed rectangles down to
x,y = -6, with no additional large finite evaluation. Here u=x+8
and v=y+8. The smaller offsets -8 and -7 are covered separately
by the finite executable argument in bounds/rect_period.py.
-/
namespace RectXY.Period
open Ant Corner Quarter SmallSeed
open RectXY.Optimal (Same)
set_option Elab.async false
set_option maxHeartbeats 1400000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

def Aperiodic (X : Finset Cell) :=
  ∀ T P : Nat, 0 < P → ∃ t ≥ T, turn (run X t) ≠ turn (run X (t+P))

def No104 (X : Finset Cell) :=
  ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run X (T+j)))

private theorem suffix {X Y : Finset Cell} {j : Nat}
    (same : Same X 0 Y j) (ap : Aperiodic Y) : Aperiodic X := by
  intro T P pos
  obtain ⟨t,ht,ne⟩ := ap (T+j) P pos
  refine ⟨t-j,by omega,?_⟩
  have eq (i : Nat) : turn (run X i) = turn (run Y (j+i)) := by
    simpa only [Nat.zero_add] using same i
  rw [eq,eq,show j+(t-j)=t by omega,show j+(t-j+P)=t+P by omega]
  exact ne

/-- A canonical entrance, its least expensive phase, and the uniform
lower bound at every phase. In the lower bound the matching ant may
have any pose and any finite preliminary history. -/
def Sharp (u v : Nat) : Prop :=
  (board u v).card = 485 + 16*(u+v) ∧
  (∃ t, Joined (board u v) (frame u v) t u v) ∧
  (∀ X T, Same X T (board u v) 0 → 485 + 16*(u+v) ≤ (run X T).black.card) ∧
  (∀ X T j, Same X T (board u v) j → 475 + 16*(u+v) ≤ (run X T).black.card) ∧
  (∃ X : Finset Cell, X.card = 475 + 16*(u+v) ∧ Same X 0 (board u v) 89 ∧ Aperiodic X ∧ No104 X)

theorem of_estimates {u v : Nat} (f : Feasible u v)
    (e : ∀ i, Estimates (u+i) (v+i)) : Sharp u v := by
  have entrance0 : (marks u v).card = 485 + 16*(u+v) := (e 0).initial_size
  have h := linked u v
  refine ⟨(board_size u v).trans entrance0,reaches f,?_,?_,?_⟩
  · intro X T same
    obtain ⟨_,covers⟩ := (h.precise f).covered h.1 same
    rw [← entrance0]
    exact covers.card
  · intro X T j same
    apply h.lower f e (j:=j)
    rwa [Nat.zero_add]
  · obtain ⟨X,count,hit⟩ := h.attain f (e 0)
    obtain ⟨t,hub⟩ := reaches f
    have ap := suffix hit hub.nonperiodic
    refine ⟨X,count,hit,ap,?_⟩
    rintro ⟨T,r,_,all⟩
    obtain ⟨j,bad⟩ := fails_of_mismatch (B₀:=X) (fun i => ap i 104 (by decide)) T r
    exact bad (all j)

theorem sharp {u v : Nat} (hu : 2 ≤ u) (hv : 2 ≤ v) : Sharp u v :=
  of_estimates (feasible hu hv) (fun _ => estimates (by omega) (by omega))

theorem example539 :
    ∃ X : Finset Cell, X.card = 539 ∧ Same X 0 (board 2 2) 89 ∧ Aperiodic X ∧ No104 X :=
  (sharp (u:=2) (v:=2) (by decide) (by decide)).2.2.2.2

#check sharp
#check example539
#print axioms sharp
#print axioms example539
end RectXY.Period
