import Corner.Main

/-!
A uniform bound for all ant runs, independent of the spiral. Every segment
of n turns has R - 3 L ≤ 6, hence creates at most (n+6)/2 black cells net.

A finite table is a certificate for a potential function on suffixes.
Each of its 40 transitions is checked below. No assumptions about the
algorithm that produced the table or about exact language recognition
are needed.
-/
namespace Suffix.Growth
open Ant Corner
set_option maxHeartbeats 2000000

def readBit (X : Finset Cell) (t : Nat) :=
  colors (run X t) (pose (run X t)).1

/-- Turn counts in the half-open interval [t,t+n). -/
def rights (X : Finset Cell) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rights X t n + if readBit X (t+n) then 0 else 1

def lefts (X : Finset Cell) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => lefts X t n + if readBit X (t+n) then 1 else 0

private def Reads (X : Finset Cell) (t : Nat) : Word → Prop
  | [] => True
  | b :: w => readBit X t = b ∧ Reads X (t+1) w

private theorem Reads.legal {X : Finset Cell} {t : Nat} {w : Word}
    (h : Reads X t w) :
    Legal (pose (run X t)) w (colors (run X t)) (colors (run X (t+w.length))) := by
  induction w generalizing t with
  | nil => intro z; exact rfl
  | cons b w ih =>
    rw [Reads] at h
    have next := ih h.2
    obtain ⟨_,moved,toggled⟩ := one_step (run X t) (b:=b) h.1
    rw [show run X (t+1) = step (run X t) from rfl,moved,toggled] at next
    rw [legal_cons,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ⟨h.1,next⟩

private theorem Reads.extend {X : Finset Cell} {t : Nat} {w : Word}
    (h : Reads X t w) : Reads X t (w ++ [readBit X (t+w.length)]) := by
  induction w generalizing t with
  | nil => simp [Reads]
  | cons b w ih =>
    rw [Reads] at h
    rw [List.cons_append,Reads,List.length_cons,show t+(w.length+1) = t+1+w.length by omega]
    exact ⟨h.1,ih h.2⟩

private def Ending (X : Finset Cell) (t : Nat) (w : Word) : Prop :=
  ∃ u, Reads X u w ∧ u + w.length = t

private theorem Ending.trim {X : Finset Cell} {t : Nat} {w : Word}
    (h : Ending X t w) (n : Nat) : Ending X t (w.drop n) := by
  induction w generalizing n with
  | nil => simpa using h
  | cons b w ih =>
    cases n with
    | zero => exact h
    | succ n =>
      obtain ⟨u,read,eq⟩ := h
      rw [Reads] at read
      rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at eq
      exact ih ⟨u+1,read.2,eq⟩ n

private theorem Ending.extend {X : Finset Cell} {t : Nat} {w : Word}
    (h : Ending X t w) : Ending X (t+1) (w ++ [readBit X t]) := by
  obtain ⟨u,read,rfl⟩ := h
  exact ⟨u,read.extend,by simp [Nat.add_assoc]⟩

/-- A relative path that reads its start twice with the same bit cannot
appear on an actual run. A slide removes the absolute position. -/
private theorem Ending.impossible {X : Finset Cell} {t : Nat} {w : Word}
    (h : Ending X t w) (b : Bool)
    (bad : ∀ d : Fin 4, history (0,0) ((0,0),e d) w = [b,b]) : False := by
  obtain ⟨u,read,_⟩ := h
  have centered (z : Cell) (d : Fin 4) : history z (z,e d) w = [b,b] := by
    have s := history_slide z ((0,0),e d) w z
    simp [slide,plus,minus] at s
    exact s.trans (bad d)
  have check := read.legal (pose (run X u)).1
  have his : history (pose (run X u)).1 (pose (run X u)) w = [b,b] :=
    centered _ (run X u).heading
  rw [his,accepts,accepts] at check
  have ne := check.2.1
  rw [check.1] at ne
  cases b <;> contradiction

private def bad1 := encode "RRRRR"
private def bad2 := encode "LRRRL"
private def bad3 := encode "RLRRRRLRRRRLR"

private structure Node where
  word : Word
  cap : Int
  right : Fin 20
  left : Fin 20

/-- Proper prefixes of the three forbidden factors, with potentials. -/
private def node : Fin 20 → Node
  | 0 => ⟨encode "",0,2,1⟩
  | 1 => ⟨encode "L",0,3,1⟩
  | 2 => ⟨encode "R",1,5,4⟩
  | 3 => ⟨encode "LR",1,6,4⟩
  | 4 => ⟨encode "RL",1,7,1⟩
  | 5 => ⟨encode "RR",2,8,4⟩
  | 6 => ⟨encode "LRR",2,9,4⟩
  | 7 => ⟨encode "RLR",2,10,4⟩
  | 8 => ⟨encode "RRR",3,11,4⟩
  | 9 => ⟨encode "LRRR",3,11,0⟩
  | 10 => ⟨encode "RLRR",3,12,4⟩
  | 11 => ⟨encode "RRRR",4,0,4⟩
  | 12 => ⟨encode "RLRRR",4,13,0⟩
  | 13 => ⟨encode "RLRRRR",5,0,14⟩
  | 14 => ⟨encode "RLRRRRL",2,15,1⟩
  | 15 => ⟨encode "RLRRRRLR",3,16,4⟩
  | 16 => ⟨encode "RLRRRRLRR",4,17,4⟩
  | 17 => ⟨encode "RLRRRRLRRR",5,18,0⟩
  | 18 => ⟨encode "RLRRRRLRRRR",6,0,19⟩
  | _ => ⟨encode "RLRRRRLRRRRL",3,0,1⟩

private def next (i : Fin 20) (b : Bool) :=
  if b then (node i).left else (node i).right

private def lastPart (w v : Word) := w.drop (w.length - v.length)

private def increment (b : Bool) : Int := if b then -3 else 1

/-- Every transition either creates a forbidden factor or preserves
the suffix and the upper bound on the accumulated weight. -/
private theorem transitions : ∀ i : Fin 20, ∀ b : Bool,
    let w := (node i).word ++ [b]
    let j := next i b
    lastPart w bad1 = bad1 ∨ lastPart w bad2 = bad2 ∨ lastPart w bad3 = bad3 ∨
    (lastPart w (node j).word = (node j).word ∧
      (node i).cap + increment b ≤ (node j).cap) := by decide +kernel

private theorem Ending.last_part {X : Finset Cell} {t : Nat} {w v : Word}
    (h : Ending X t w) (eq : lastPart w v = v) : Ending X t v := by
  have g : Ending X t (lastPart w v) := h.trim (w.length - v.length)
  rwa [eq] at g

private theorem bounded (X : Finset Cell) (t n : Nat) :
    ∃ i : Fin 20, Ending X (t+n) (node i).word ∧
      (rights X t n : Int) - 3 * (lefts X t n : Int) ≤ (node i).cap := by
  induction n with
  | zero => exact ⟨0,⟨t,True.intro,rfl⟩,by change (0 : Int) - 3*0 ≤ (node 0).cap; decide +kernel⟩
  | succ n ih =>
    obtain ⟨i,endAt,weight⟩ := ih
    have now := endAt.extend
    rcases transitions i (readBit X (t+n)) with h|h|h|⟨suffix,cap⟩
    · exact ((now.last_part h).impossible false (by decide +kernel)).elim
    · exact ((now.last_part h).impossible true (by decide +kernel)).elim
    · exact ((now.last_part h).impossible false (by decide +kernel)).elim
    · refine ⟨next i (readBit X (t+n)),now.last_part suffix,?_⟩
      rw [rights,lefts]
      unfold increment at cap
      cases b : readBit X (t+n) <;> simp [b] at cap ⊢ <;> omega

/-- The number of right turns minus three times the number of left turns
on any finite interval is at most six. -/
theorem turn_bound (X : Finset Cell) (t n : Nat) :
    (rights X t n : Int) - 3 * (lefts X t n : Int) ≤ 6 := by
  have top : ∀ i : Fin 20, (node i).cap ≤ 6 := by decide +kernel
  obtain ⟨i,_,weight⟩ := bounded X t n
  exact weight.trans (top i)

private theorem change_card (X : Finset Cell) (t : Nat) :
    2 * ((run X (t+1)).black.card : Int) =
    2 * ((run X t).black.card : Int) + 1 + increment (readBit X t) := by
  have eq : readBit X t = decide ((run X t).pos ∈ (run X t).black) := by
    simp [readBit,colors,pose]
  rw [eq,show run X (t+1) = step (run X t) from rfl]
  by_cases black : (run X t).pos ∈ (run X t).black
  · have g := Finset.card_erase_add_one black
    simp [step,black,increment]
    omega
  · simp [step,black,increment,Finset.card_insert_of_not_mem black]
    omega

private theorem telescope (X : Finset Cell) (t n : Nat) :
    2 * ((run X (t+n)).black.card : Int) =
    2 * ((run X t).black.card : Int) + n +
    ((rights X t n : Int) - 3 * (lefts X t n : Int)) := by
  induction n with
  | zero => simp [rights,lefts]
  | succ n ih =>
    have step := change_card X (t+n)
    rw [Nat.add_succ,rights,lefts]
    unfold increment at step
    cases b : readBit X (t+n) <;> simp [b] at step ⊢ <;> omega

/-- The bound applies to the actual finite black set of the ant. -/
theorem black_growth (X : Finset Cell) (t n : Nat) :
    2 * (run X (t+n)).black.card ≤ 2 * (run X t).black.card + n + 6 := by
  have e := telescope X t n
  have b := turn_bound X t n
  omega

#print axioms turn_bound
#print axioms black_growth

end Suffix.Growth
