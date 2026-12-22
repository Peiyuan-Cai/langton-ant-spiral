import RectXY.Geometry

/-!
A finite join forces every subsequent turn and pose. The proof
compares a single rectangular lap with the original base lap, transfers
the colors of sites that can be read later, and repeats.
-/
namespace RectXY
open Ant Corner SmallSeed SmallSeed.Buffer
set_option Elab.async false
set_option maxHeartbeats 1200000
attribute [local irreducible] seed lap word referenceMask D

private def active (z : Cell) := ∃ i, T i z ≠ []

private theorem earlier {z : Cell} (h : active (f z)) : active z := by
  obtain ⟨i,hit⟩ := h
  exact ⟨i+1,by rwa [comparison]⟩

/-- At a site with a later read, the original lap's extra cells
cannot interfere with the inherited color. -/
private theorem next_color (z : Cell) (h : active (f z)) :
    color 1 z = bit referenceMask (f z) := by
  obtain ⟨i,hit⟩ := h
  have ordinary : z ∉ D := by
    intro hz
    have miss := lemma3 i z hz
    rw [comparison] at miss
    exact hit miss
  rw [((cases_iff 0).mp (follows 0).union).copy z ordinary]
  change colors (run seed 0) (f z) = _
  rw [reference_color]

private def view (X : Finset Cell) (s : Start) (t : Nat) : Board :=
  fun z => colors (run X t) (s.tr z)

/-- A chronological realization of the given word, including every
intermediate pose and the letter at each step. -/
def Reads (X : Finset Cell) (s : Start) (t : Nat) (p : Pose) (w : Word) : Prop :=
  ∀ j < w.length, pose (run X (t+j)) = s.frame (stop p (w.take j)) ∧
    (w.map letter)[j]? = some (turn (run X (t+j)))

/-- The framed version of Corner.execute. This also checks the actual
colors after the word, ready to start a new lap. -/
private theorem realize {X : Finset Cell} {s : Start} {t : Nat} {p : Pose}
    {w : Word} {d : Board} (loc : pose (run X t) = s.frame p)
    (ok : Legal p w (view X s t) d) :
    pose (run X (t+w.length)) = s.frame (stop p w) ∧
      view X s (t+w.length) = d ∧ Reads X s t p w := by
  induction w generalizing p t with
  | nil => exact ⟨loc,funext ok,fun j h => by simp at h⟩
  | cons b w ih =>
    obtain ⟨read,tail⟩ := (legal_cons ..).mp ok
    have now : colors (run X t) (pose (run X t)).1 = b := by
      rw [loc]
      exact read
    obtain ⟨letterNow,moved,toggled⟩ := one_step _ now
    have pos : pose (run X (t+1)) = s.frame (advance p b) := by
      rw [run,moved,loc,Start.motion]
    have board : view X s (t+1) = Corner.flip (view X s t) p.1 := by
      funext z
      have eq : (s.frame p).1 = s.tr z ↔ p.1 = z := s.inj.eq_iff
      simp only [view,run,toggled,loc,Corner.flip,eq]
    rw [← board] at tail
    obtain ⟨finish,colorsEnd,letters⟩ := ih pos tail
    have e : t+(b::w).length = t+1+w.length := by rw [List.length_cons]; omega
    refine ⟨by rw [e]; exact finish,by rw [e]; exact colorsEnd,?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨loc,congrArg some letterNow.symm⟩
    | succ j =>
      rw [show t+(j+1) = t+1+j by omega]
      exact letters _ (Nat.lt_of_succ_lt_succ hj)

/-- The actual board agrees with the projected base colors on all
sites that will ever be visited after the join. -/
def Joined (X : Finset Cell) (s : Start) (t x y : Nat) : Prop :=
  pose (run X t) = s.frame (target x y) ∧
  ∀ z, (∃ i, T i (back x y z) ≠ []) →
    colors (run X t) (s.tr z) = bit referenceMask (back x y z)

theorem joined_of_fit {X : Finset Cell} {s : Start} {t x y m : Nat}
    (fit : Fits X s t (target x y) m) (safe : Safe x y m) :
    Joined X s t x y :=
  ⟨fit.1,fun z read => (fit.2 z).trans (safe z read)⟩

theorem Joined.next {X : Finset Cell} {s : Start} {t x y : Nat}
    (h : Joined X s t x y) :
    Reads X s t (target x y) (word x y) ∧
    Joined X s (t+(word x y).length) (x+1) (y+1) := by
  classical
  let result : Board := fun z =>
    if active (back x y z) then color 1 (back x y z) else view X s t z
  have legal : Legal (target x y) (word x y) (view X s t) result := by
    intro z
    rw [history_project]
    by_cases read : active (back x y z)
    · have first : view X s t z = color 0 (back x y z) := by
        change colors (run X t) (s.tr z) = colors (run seed 0) (back x y z)
        rw [reference_color,h.2 z read]
      rw [first,show result z = color 1 (back x y z) by simp only [result,read,if_true]]
      exact (follows 0).localReads _
    · have empty : T 0 (back x y z) = [] := by
        by_contra hit
        exact read ⟨0,hit⟩
      rw [empty,accepts]
      simp only [result,read,if_false]
  obtain ⟨pos,ending,reads⟩ := realize h.1 legal
  rw [finish] at pos
  refine ⟨reads,pos,?_⟩
  intro z hit
  rw [back_next] at hit ⊢
  change view X s (t+(word x y).length) z = _
  rw [ending,← next_color _ hit]
  exact if_pos (earlier hit)

def time (t x y : Nat) : Nat → Nat
  | 0 => t
  | n+1 => time t x y n + (word (x+n) (y+n)).length

theorem time_ge (t x y n : Nat) : t+n ≤ time t x y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [time,duration]; omega

theorem Joined.later {X : Finset Cell} {s : Start} {t x y : Nat}
    (joined : Joined X s t x y) (n : Nat) :
    Joined X s (time t x y n) (x+n) (y+n) := by
  induction n with
  | zero => exact joined
  | succ n ih =>
    rw [time,Nat.add_succ,Nat.add_succ]
    exact ih.next.2

theorem Joined.forever {X : Finset Cell} {s : Start} {t x y : Nat}
    (joined : Joined X s t x y) (n : Nat) :
    Reads X s (time t x y n) (target (x+n) (y+n)) (word (x+n) (y+n)) :=
  (joined.later n).next.1

theorem forever {X : Finset Cell} {s : Start} {t x y m : Nat}
    (fit : Fits X s t (target x y) m) (safe : Safe x y m) (n : Nat) :
    Reads X s (time t x y n) (target (x+n) (y+n)) (word (x+n) (y+n)) :=
  (joined_of_fit fit safe).forever n

#print axioms Joined.next
#print axioms Joined.forever

end RectXY
