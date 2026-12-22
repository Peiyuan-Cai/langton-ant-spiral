import Isolation.Weight

/-!
An entry gives a suffix of turns and a bound on future score.
A finite decision tree checks both possible next turns. A clash
names one impossible cell history. A stop names a successor bound.
An extension checks the case where the interval ends here and both
cases for the next step.
-/
namespace Isolation
open Ant Corner

def letters (s : String) : Word := s.toList.map fun c => c == 'L'

structure Entry where
  tag : Word
  cap : Nat

inductive Code (n : Nat) where
  | clash (site : Cell)
  | stop (index : Fin n)
  | extend (right left : Code n)

def endingWith (w v : Word) : Word := w.drop (w.length - v.length)

variable {N : Nat} (entries : Fin N → Entry)

def inspectTree (p : Entry) (w : Word) : Code N → Bool
  | .clash z => !(alternating (history z north (p.tag ++ w)))
  | .stop i =>
    let q := entries i
    (endingWith (p.tag ++ w) q.tag == q.tag) &&
      decide ((Data.mk p.tag w).score + (q.cap : Int) ≤ (p.cap : Int))
  | .extend r l =>
    decide ((Data.mk p.tag w).score ≤ (p.cap : Int)) &&
      inspectTree p (w ++ [false]) r && inspectTree p (w ++ [true]) l

def Checked (codes : Fin N → Code N × Code N) (i : Fin N) : Prop :=
  inspectTree entries (entries i) [false] (codes i).1 = true ∧
  inspectTree entries (entries i) [true] (codes i).2 = true

end Isolation
