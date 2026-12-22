import RectXYDistinct.Marker

/-!
Reading the two rectangle parameters from a northeast corner.
The next two runs of V have lengths 9+x and 11+(y+1).
An offset-15 test separates each V from the following B.
-/
namespace RectXY.Marker
open Ant Corner
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] A B V lap seed
variable {u : Nat → Char} {t x y : Nat}

private def arm (n : Nat) := B ++ copies V n
def lead (x y : Nat) := arm (11+y) ++ (arm (9+x) ++ arm (9+y))
private def last (x _y : Nat) := A ++ copies V (9+x)

private theorem divide (x y : Nat) : word x y = lead x y ++ last x y := by
  simp only [word,side,block,lane,count,baseCount,lead,last,arm,List.append_assoc]

private theorem before (body : Says u t (lead x y))
    (top : Says u (t+(lead x y).length) A) : Quiet u t (lead x y).length := by
  rw [lead] at body
  obtain ⟨west,other⟩ := body.split
  obtain ⟨south,east⟩ := other.split
  rw [lead,List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc] at top
  rw [lead,List.length_append,List.length_append]
  unfold arm at west south east
  have a := side_quiet (by omega) (Or.inl rfl) west south.split.1
  have b := side_quiet (by omega) (Or.inl rfl) south east.split.1
  have c := side_quiet (by omega) (Or.inr rfl) east top
  exact a.join (b.join c)

/-- A start of A must be exactly the start of the last side. The first
B of the following lap supplies the lookahead near the lap boundary. -/
theorem locate (current : Says u t (word x y))
    (next : Says u (t+(word x y).length) (word (x+1) (y+1))) {j : Nat}
    (hj : j < (word x y).length) (hit : Says u (t+j) A) :
    j = (lead x y).length := by
  rw [divide] at current
  obtain ⟨body,top⟩ := current.split
  rw [last] at top
  obtain ⟨corner,north⟩ := top.split
  have early := before body corner
  rw [divide x y,divide (x+1) (y+1),last,List.length_append,List.length_append,
    ← Nat.add_assoc,← Nat.add_assoc] at next
  have following : Says u
      (t+(lead x y).length+A.length+(copies V (9+x)).length) B := by
    have h := next.split.1
    rw [lead,arm] at h
    exact h.split.1.split.1
  have late := line (Or.inl rfl) north following
  rw [divide,last,List.length_append,List.length_append] at hj
  have lo : (lead x y).length ≤ j := by
    by_contra no
    exact early _ (by omega) hit
  by_cases mid : j < (lead x y).length + A.length
  · have found := only_start corner (first (by omega) north)
      (j:=j-(lead x y).length) (by omega)
      (by rwa [show t+(lead x y).length+(j-(lead x y).length) = t+j by omega])
    omega
  · exfalso
    exact late (j-((lead x y).length+A.length)) (by omega)
      (by rwa [show t+(lead x y).length+A.length+(j-((lead x y).length+A.length)) = t+j
        by omega])

/-- The word beginning at A and extending through the first two B blocks
of the next lap. -/
def signature (x y : Nat) : Word :=
  A ++ ((copies V (9+x) ++ B) ++ (copies V (11+(y+1)) ++ B))

theorem found (current : Says u t (word x y))
    (next : Says u (t+(word x y).length) (word (x+1) (y+1))) :
    Says u (t+(lead x y).length) (signature x y) := by
  have both := current.append next
  have split : word x y ++ word (x+1) (y+1) = lead x y ++
      (signature x y ++ (copies V (9+(x+1)) ++ arm (9+(y+1)) ++ last (x+1) (y+1))) := by
    rw [divide,divide (x+1) (y+1)]
    simp only [lead,last,arm,signature,List.append_assoc]
  rw [split] at both
  exact both.split.2.split.1

private theorem differ (b : Says u t B) (v : Says u t V) : False := by
  have e := (v 15 (by rw [lengths_letters.2.2.1]; decide)).trans
    (b 15 (by rw [lengths_letters.1]; decide)).symm
  rw [lengths_letters.2.2.2.2.2.1,lengths_letters.2.2.2.2.2.2] at e
  contradiction

private theorem count_equal {p q : Nat} (left : Says u t (copies V p ++ B))
    (right : Says u t (copies V q ++ B)) : p = q := by
  induction p generalizing t q with
  | zero =>
    cases q with
    | zero => rfl
    | succ q =>
      rw [copies,List.append_assoc] at right
      exact (differ left right.split.1).elim
  | succ p ih =>
    rw [copies,List.append_assoc] at left
    cases q with
    | zero => exact (differ right left.split.1).elim
    | succ q =>
      rw [copies,List.append_assoc] at right
      exact congrArg Nat.succ (ih left.split.2 right.split.2)

/-- The two runs together determine both absolute enlargement counts. -/
theorem decode {x2 y2 : Nat} (left : Says u t (signature x y))
    (right : Says u t (signature x2 y2)) : x = x2 ∧ y = y2 := by
  rw [signature] at left right
  obtain ⟨a1,a2⟩ := left.split.2.split
  obtain ⟨a,b⟩ := right.split.2.split
  have north := count_equal a1 a
  rw [north] at a2
  have west := count_equal a2 b
  omega

#print axioms locate
#print axioms decode

end RectXY.Marker
