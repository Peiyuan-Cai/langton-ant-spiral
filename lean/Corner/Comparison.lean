import Corner.Clearance

/-!
Lemma 2. Select a single quarter by the new site z. We may ask
about f(z) in a different quarter. Only the slide forward is used
to exclude old visits. Both ends of the same run are never aligned
simultaneously.
-/
namespace Corner
open Ant Quarter

private theorem successive (c : Quarter) : c ≠ nextQ c := by cases c <;> decide

private theorem absent {c : Quarter} {p : Pose} {w : Word} {z : Cell}
    (bound : Within (deep c) p w) (other : quarter z ≠ c) :
    history z p w = [] := by
  by_contra h
  exact other (same_quarter c c z (bound z h)).1

private theorem absent_old {c : Quarter} {p : Pose} {w : Word} {z : Cell}
    (bound : Within (deep c) p w) (other : quarter z ≠ c) :
    history (f z) p w = [] := by
  by_contra h
  have e := (same_quarter c (quarter z) _ (bound (f z) h)).2
  rw [land] at e
  exact other e

/-- The chosen corner agrees term for term. The other three have
empty lists on both drawings. -/
theorem corner_match (c : Quarter) (k : Nat) (z : Cell) :
    cornerList c (k+1) z = cornerList c k (f z) := by
  by_cases h : quarter z = c
  · rw [middle,partner,h]
  · exact (absent (neighbors c (k+1)).1 h).trans (absent_old (neighbors c k).1 h).symm

/-- Neither of the two remote runs can contribute a visit in either
comparison, even for a partner across a cut. -/
theorem far_runs (c : Quarter) (k : Nat) (z : Cell)
    (u : quarter z ≠ c) (v : quarter z ≠ nextQ c) :
    runList c (k+1) z = [] ∧ runList c k (f z) = [] := by
  constructor
  · apply Classical.byContradiction
    intro h
    unfold runList lane at h
    have b := run_bound c (k+1) (count c (k+1)) z h
    exact ((stays c (quarter z) z b).1.elim u v)
  · apply Classical.byContradiction
    intro h
    unfold runList lane at h
    have b := run_bound c k (count c k) (f z) h
    have e := (stays c (quarter z) _ b).2
    rw [land] at e
    exact e.elim u v

/-- For an outgoing run, the unmatched last connector is near the
next corner. For an incoming run, the unmatched first connector is
near the previous one. The other two runs give empty lists. -/
theorem run_match (c : Quarter) (k : Nat) (z : Cell) :
    runList c (k+1) z = runList c k (f z) := by
  by_cases out : quarter z = c
  · have h : quarter z ≠ nextQ c := out.symm ▸ successive c
    rw [outgoing,absent (neighbors c (k+1)).2.2 h,List.append_nil,partner,out]
  by_cases inc : quarter z = nextQ c
  · rw [incoming,absent (neighbors c (k+1)).2.1 out,List.nil_append,partner,inc]
  obtain ⟨h,g⟩ := far_runs c k z out inc
  exact h.trans g.symm

/-- Lemma 2, equation (3), for every site and every proposed lap.
Combining in original order preserves repeated visits, overlaps,
empty lists and the split at the northwest corner. -/
theorem comparison (k : Nat) (z : Cell) : T (k+1) z = T k (f z) := by
  simp only [chronological,pairList,corner_match,run_match]

/-- A version containing the letters L and R of the printed paper. -/
theorem lemma2 (k : Nat) (z : Cell) :
    (T (k+1) z).map letter = (T k (f z)).map letter :=
  congrArg (List.map letter) (comparison k z)

#print axioms corner_match
#print axioms far_runs
#print axioms run_match
#print axioms comparison
#print axioms lemma2
end Corner
