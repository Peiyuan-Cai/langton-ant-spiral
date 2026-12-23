import RectXYEdge.Transfer
import Suffix.Backward

/-!
Backward scan of a prescribed finite prefix. In addition to an
actual board it keeps only the demanded black sites and two exact
counts, total and in the strip of the axis that can grow.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer Suffix
open RectXY.Optimal (need stage)
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

def test (u v : Nat) (z : Cell) :=
  if u = 2 then strip .x z else if v = 2 then strip .y z else false

def census (u v : Nat) (X : Finset Cell) :=
  (X.filter fun z => test u v z = true).card

structure Acc where
  ink : Nat
  mask : Nat
  size : Nat
  band : Nat
  deriving DecidableEq

def Accurate (u v : Nat) (a : Acc) :=
  (cells a.mask).card = a.size ∧ census u v (cells a.mask) = a.band

def update (u v : Nat) (q : Cell) (b : Bool) (a : Acc) : Acc :=
  let r := revise q b a.mask a.size
  let k := if test u v q then (revise q b a.mask a.band).2 else a.band
  ⟨toggle a.ink q,r.1,r.2,k⟩

variable {u v i : Nat} {q : Cell} {b : Bool} {a d : Acc}

private theorem filtered (u v : Nat) (q : Cell) (b : Bool) (X : Finset Cell) :
    (restore q b X).filter (fun z => test u v z = true) =
      let F := X.filter (fun z => test u v z = true)
      if test u v q then restore q b F else F := by
  ext z
  cases b <;> by_cases e : z = q <;> cases h : test u v q <;>
    simp [restore,e,h,Finset.mem_filter]

private theorem census_update (h : Accurate u v a) (q : Cell) (b : Bool) :
    census u v (restore q b (cells a.mask)) = (update u v q b a).band := by
  let F := (cells a.mask).filter (fun z => test u v z = true)
  have cnt : F.card = a.band := h.2
  unfold census
  rw [filtered]
  change (if test u v q then restore q b F else F).card = _
  cases e : test u v q with
  | false => simpa [update,e] using cnt
  | true =>
    have mem : q ∈ F ↔ bit a.mask q = true := by simp [F,Finset.mem_filter,e,in_cells]
    cases old : bit a.mask q with
    | false =>
      have missing : q ∉ F := fun h => by rw [old] at mem; exact Bool.false_ne_true (mem.mp h)
      cases b <;> simp [restore,update,revise,old,e,Finset.erase_eq_of_not_mem missing,
        Finset.card_insert_of_not_mem missing,cnt]
    | true =>
      have present := mem.mpr old
      have card := Finset.card_erase_add_one present
      cases b <;> simp [restore,update,revise,old,e,Finset.card_insert_of_mem present,cnt]
      omega

theorem update_sound (h : Accurate u v a) (whereQ : inside q = true)
    (ok : bit a.ink q ≠ b) :
    Accurate u v (update u v q b a) ∧
    cells (update u v q b a).mask = restore q b (cells a.mask) ∧
    bit (update u v q b a).ink q = b ∧
    Corner.flip (bit (update u v q b a).ink) q = bit a.ink := by
  obtain ⟨eq,cnt⟩ := revise_spec whereQ b h.1
  have same : cells (update u v q b a).mask = restore q b (cells a.mask) := eq
  refine ⟨⟨cnt,by rw [same]; exact census_update h _ _⟩,same,?_,?_⟩
  · rw [update,toggle_bit _ whereQ]
    cases g : bit a.ink q <;> cases b <;> simp [g,Corner.flip] at ok ⊢
  · rw [update,toggle_bit _ whereQ]
    funext z
    by_cases here : q = z <;> simp [Corner.flip,here]

#print axioms update_sound
end RectXY.Period.Edge
