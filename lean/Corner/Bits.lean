import Corner.Walk

/-!
A finite evaluator for Appendix B. A natural number codes colors in
[-50,50]², with the exterior white. Evaluating a step outside this window
fails. The soundness theorem below concerns colors on the entire lattice.
There is no finite window restriction on the infinite ant.
-/
namespace Corner.Bits
open Ant

def inside (q : Cell) : Bool := decide (q.1.natAbs ≤ 50 ∧ q.2.natAbs ≤ 50)
def idx (q : Cell) : Nat := (q.2+50).toNat * 101 + (q.1+50).toNat
def bit (m : Nat) : Board := fun q => inside q && m.testBit (idx q)
def put (m : Nat) (q : Cell) := m ||| 2 ^ idx q
def toggle (m : Nat) (q : Cell) := m ^^^ 2 ^ idx q

private theorem distinct {q z : Cell} (h : inside q = true) (g : inside z = true) :
    idx q = idx z ↔ q = z := by
  simp only [inside,decide_eq_true_eq] at h g
  simp only [idx,Prod.ext_iff]
  omega

/-- Inserting a black square is ordinary union with its singleton. -/
theorem put_bit (m : Nat) {q : Cell} (h : inside q = true) (z : Cell) :
    bit (put m q) z = true ↔ z = q ∨ bit m z = true := by
  cases g : inside z with
  | false =>
    have nz : z ≠ q := fun e => by subst z; rw [h] at g; contradiction
    simp [bit,g,nz]
  | true =>
    simp only [bit,put,g,Bool.true_and,Nat.testBit_or,Nat.testBit_two_pow,distinct h g,
      Bool.or_eq_true,decide_eq_true_eq]
    rw [or_comm,eq_comm (a:=q)]

/-- A numerical toggle complements the color only at the indicated site. -/
theorem toggle_bit (m : Nat) {q : Cell} (h : inside q = true) :
    bit (toggle m q) = flip (bit m) q := by
  funext z
  cases g : inside z with
  | false =>
    have nz : q ≠ z := fun e => by subst z; rw [h] at g; contradiction
    simp [bit,g,nz,flip]
  | true =>
    simp only [bit,toggle,flip,g,Bool.true_and,Nat.testBit_xor,Nat.testBit_two_pow,
      distinct h g]
    by_cases e : q = z <;> simp [e]

/-- Bitwise union represents set union at every lattice site. -/
theorem bit_union (m n : Nat) (q : Cell) :
    bit (m ||| n) q = true ↔ bit m q = true ∨ bit n q = true := by
  cases g : inside q <;> simp [bit,g]

def pack : List Cell → Nat × Nat
  | [] => (0,0)
  | q :: qs =>
    let m := pack qs
    (put m.1 q, if bit m.1 q then m.2 else m.2 + 1)

/-- The mask records exactly the listed sites. Its accompanying counter
counts distinct sites even when many different paths reach the same point. -/
theorem pack_spec (qs : List Cell) (ok : qs.all inside = true) :
    (∀ z, bit (pack qs).1 z = true ↔ z ∈ qs) ∧ (pack qs).2 = qs.toFinset.card := by
  induction qs with
  | nil => simp [pack,bit]
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨mem,num⟩ := ih ok.2
    constructor
    · intro z
      simp only [pack,put_bit _ ok.1,mem,List.mem_cons]
    · simp only [pack,List.toFinset_cons,mem,num]
      by_cases h : q ∈ qs
      · rw [if_pos h,Finset.card_insert_of_mem (List.mem_toFinset.mpr h)]
      · rw [if_neg h,Finset.card_insert_of_not_mem (by simpa only [List.mem_toFinset])]

/-- The first component is the first n actual turns, in chronological
order. No part of that word is an input. -/
def simulate : Nat → Pose → Nat → Option (Word × Nat)
  | 0, _, m => some ([],m)
  | n+1, p, m =>
    if inside p.1 then
      let b := bit m p.1
      match simulate n (advance p b) (toggle m p.1) with
      | none => none
      | some (w,r) => some (b::w,r)
    else none

/-- A successful simulation gives valid visit lists and the correct
final color even at every unvisited site. Combined with execute this
checks any recorded finite segment against Challenge.lean. -/
theorem simulate_sound {n : Nat} {p : Pose} {m r : Nat} {w : Word}
    (pass : simulate n p m = some (w,r)) :
    w.length = n ∧ Legal p w (bit m) (bit r) := by
  induction n generalizing p m w with
  | zero =>
    simp only [simulate,Option.some.injEq,Prod.mk.injEq] at pass
    obtain ⟨rfl,rfl⟩ := pass
    exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [simulate] at pass
    split at pass
    · rename_i hp
      cases e : simulate n (advance p (bit m p.1)) (toggle m p.1) with
      | none => simp only [e] at pass; contradiction
      | some a =>
        obtain ⟨u,s⟩ := a
        simp only [e,Option.some.injEq,Prod.mk.injEq] at pass
        obtain ⟨rfl,rfl⟩ := pass
        obtain ⟨len,ok⟩ := ih e
        rw [toggle_bit _ hp] at ok
        exact ⟨congrArg Nat.succ len, (legal_cons ..).mpr ⟨rfl,ok⟩⟩
    · contradiction

#print axioms put_bit
#print axioms toggle_bit
#print axioms bit_union
#print axioms pack_spec
#print axioms simulate_sound
end Corner.Bits
