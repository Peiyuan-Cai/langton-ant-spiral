import RectXYPeriod.Basic

/-!
The horizontal cut uses distinct abscissas on the top and bottom.
The vertical cut likewise uses distinct ordinates on the left and
right. This permits three connectors in a slot in the smaller walk.
-/
namespace RectXY.Period
open Ant Corner Quarter
set_option Elab.async false
set_option maxHeartbeats 2500000

def signed : Axis → Cell → Int
  | .x, z => z.1 - (if z.2 < 0 then -8 else 9)
  | .y, z => z.2 - (if z.1 < 0 then 10 else -8)

def low : Axis → Quarter → Bool
  | .x, nw | .x, sw | .y, sw | .y, se => true
  | _, _ => false

def near (a : Axis) (c : Quarter) (z : Cell) : Prop :=
  if low a c then signed a z < 0 else 0 ≤ signed a z

def far (a : Axis) (c : Quarter) (z : Cell) : Prop :=
  if low a c then signed a z ≤ -3 else 2 ≤ signed a z

def fold (a : Axis) (z : Cell) : Cell :=
  match a with
  | .x => (if signed a z < 0 then z.1+2 else z.1-2, z.2)
  | .y => (z.1, if signed a z < 0 then z.2+2 else z.2-2)

theorem on_side {a : Axis} {c : Quarter} {z : Cell} (h : near a c z) :
    fold a z = minus (move a c) z := by
  cases a <;> cases c <;> simp only [near,fold,move,low,minus,Prod.mk.injEq,
    Bool.false_eq_true,if_false,if_true,eq_self_iff_true,and_true,true_and] at * <;>
    split <;> omega

theorem other {a : Axis} {c : Quarter} (h : lengthens a c) (z : Cell) :
    near a (nextQ c) z ↔ ¬ near a c z := by
  cases a <;> cases c <;> simp [lengthens,nextQ,near,low] at *

/-- At a site clear of the four-column or four-row strip, the inverse
image is a singleton in the prescribed direction. -/
theorem unique {a : Axis} {c : Quarter} {q : Cell} (h : far a c q) (z : Cell) :
    fold a z = q ↔ minus (move a c) z = q := by
  cases a <;> cases c <;>
    simp only [far,low,fold,minus,move,Prod.ext_iff,Bool.false_eq_true,if_false,if_true,
      signed] at h ⊢ <;> split_ifs at * <;> omega

/-- A canonical right inverse for either folded coordinate. -/
def sectionAt (a : Axis) (z : Cell) : Cell :=
  match a with
  | .x => (if signed a z < 0 then z.1-2 else z.1+2, z.2)
  | .y => (z.1, if signed a z < 0 then z.2-2 else z.2+2)

private theorem scalar (x k : Int) :
    let t := if x-k < 0 then x-2 else x+2
    (if t-k < 0 then t+2 else t-2) = x := by
  dsimp only
  split_ifs <;> omega

theorem surjective (a : Axis) : Function.Surjective (fold a) := by
  intro q
  refine ⟨sectionAt a q,?_⟩
  cases a with
  | x => exact Prod.ext (scalar q.1 (if q.2 < 0 then -8 else 9)) rfl
  | y => exact Prod.ext rfl (scalar q.2 (if q.1 < 0 then 10 else -8))

/-- A finite set supports all preimages of any single site. -/
theorem alternatives (a : Axis) (q z : Cell) (h : fold a z = q) :
    z = plus (move a sw) q ∨ z = plus (move a ne) q := by
  cases a <;> simp only [fold,move,plus,Prod.ext_iff] at * <;> split at h <;> omega

theorem same {a : Axis} {c : Quarter} {p : Pose} {w : Word}
    (h : ∀ q, history q p w ≠ [] → far a c q) (z : Cell) :
    history z (slide (move a c) p) w = history (fold a z) p w := by
  rw [history_slide]
  by_cases left : history (minus (move a c) z) p w = []
  · rw [left]
    by_contra ne
    have eq := (unique (h _ (Ne.symm ne)) z).mp rfl
    exact ne ((congrArg (fun q => history q p w) eq).symm.trans left).symm
  · rw [(unique (h _ left) z).mpr rfl]

#print axioms unique
#print axioms same

end RectXY.Period
