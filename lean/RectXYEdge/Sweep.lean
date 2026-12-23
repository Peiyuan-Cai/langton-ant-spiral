import RectXYEdge.Acc
import RectXYEdge.Pattern

/-!
Certify one side. A successful reverse sweep certifies legality on
the whole word. Exact scores and strip counts are required only on
the corner block, including its terminal offset.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed.Buffer Suffix
open RectXY.Optimal (need stage)
set_option Elab.async false
set_option maxHeartbeats 1700000
attribute [local irreducible] seed lap word A B V reads marks Family.marks

def demandCount (c : Quarter) (j : Nat) := ((table c) >>> (10*j)) % 1024

def Rating (u v : Nat) (c : Quarter) (i n k : Nat) :=
  (Score u v c i n ∧ (u = 2 ∨ v = 2 → k = 16)) ∧ n = demandCount c i + 16*(u+v)

def approved (u v : Nat) (c : Quarter) (i lim : Nat) (s : Acc) :=
  if i ≤ lim then
    (decide (Score u v c i s.size) && decide (u = 2 ∨ v = 2 → s.band = 16)) &&
    decide (s.size = demandCount c i + 16*(u+v))
  else true

private theorem rating {u v i lim : Nat} {c : Quarter} {s : Acc}
    (known : Accurate u v s) (h : approved u v c i lim s = true) (le : i ≤ lim) :
    Rating u v c i (cells s.mask).card (census u v (cells s.mask)) := by
  rw [known.1,known.2]
  simpa only [approved,if_pos le,Bool.and_eq_true,decide_eq_true_eq,Rating] using h

def scan (u v : Nat) (c : Quarter) (lim : Nat) (d : Acc) :
    Nat → Pose → Word → Option Acc
  | i, _, [] => if approved u v c i lim d then some d else none
  | i, p, b::w =>
    match scan u v c lim d (i+1) (advance p b) w with
    | none => none
    | some s =>
      let a := update u v p.1 b s
      if inside p.1 && (bit s.ink p.1 != b) && approved u v c i lim a then some a else none

def Passed (u v : Nat) (c : Quarter) (lim : Nat) (d : Acc)
    (i : Nat) (p : Pose) (w : Word) (a : Acc) :=
  Accurate u v a ∧
  cells a.mask = need p w (cells d.mask) ∧
  Legal p w (bit a.ink) (bit d.ink) ∧
  ∀ j ≤ w.length, i+j ≤ lim →
    let X := stage p w (cells d.mask) j
    Rating u v c (i+j) X.card (census u v X)

theorem scan_sound {u v i lim : Nat} {c : Quarter} {d a : Acc} {p : Pose} {w : Word}
    (known : Accurate u v d) (e : scan u v c lim d i p w = some a) :
    Passed u v c lim d i p w a := by
  induction w generalizing i p a with
  | nil =>
    rw [scan] at e
    split at e
    · rename_i ok
      obtain rfl := Option.some.inj e
      refine ⟨known,rfl,fun _ => rfl,?_⟩
      intro j hj
      have j0 : j = 0 := by simpa using hj
      subst j
      exact rating known ok
    · contradiction
  | cons b w ih =>
    rw [scan] at e
    cases h : scan u v c lim d (i+1) (advance p b) w with
    | none => rw [h] at e; contradiction
    | some s =>
      obtain ⟨size,eq,legal,cost⟩ := ih h
      rw [h] at e
      change (if inside p.1 && (bit s.ink p.1 != b) &&
        approved u v c i lim (update u v p.1 b s) then some (update u v p.1 b s)
        else none) = some a at e
      split at e
      · rename_i yes
        rw [Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne] at yes
        obtain rfl := Option.some.inj e
        obtain ⟨prior,mem,read,back⟩ := update_sound size yes.1.1 yes.1.2
        rw [eq] at mem
        refine ⟨prior,mem,(legal_cons ..).mpr ⟨read,by rw [back]; exact legal⟩,?_⟩
        intro j hj
        cases j with
        | zero =>
          intro le
          have ok := rating prior yes.2 le
          rw [mem] at ok
          exact ok
        | succ j =>
          rw [Nat.add_succ,← Nat.succ_add]
          exact cost j (Nat.le_of_succ_le_succ hj)
      · contradiction

def sideTest (u v : Nat) (c : Quarter) (d : Acc) :=
  scan u v c (block c).length d 0 (start u v c) (part u v c)

theorem side_sound {u v : Nat} {c : Quarter} {d a : Acc}
    (known : Accurate u v d) (terminalSet : cells d.mask = terminal u v c)
    (e : sideTest u v c d = some a) :
    Accurate u v a ∧ cells a.mask = preceding u v c (terminal u v c) ∧
    Legal (start u v c) (part u v c) (bit a.ink) (bit d.ink) ∧
    ∀ j ≤ (block c).length,
      let X := profile u v c j
      Rating u v c j X.card (census u v X) := by
  obtain ⟨ok,eq,legal,score⟩ := scan_sound known e
  rw [terminalSet] at eq score
  refine ⟨ok,eq,legal,?_⟩
  intro j hj
  have le : j ≤ (part u v c).length := by
    rw [part,List.length_append]
    omega
  have h := score j le (by omega)
  rw [Nat.zero_add] at h
  exact h

#print axioms side_sound
end RectXY.Period.Edge
