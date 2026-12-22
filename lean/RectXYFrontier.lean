import RectXYDistinct.Marker

/-!
No empty connector slot between two corner blocks is possible.

The last sixteen turns of either corner followed by the first
twenty-five of either corner read the same cell at offsets zero and
forty, with no read there in between. Both turns are R. This finite
obstruction is independent of the ant's pose or earlier history.
-/
namespace RectXY.Frontier
open Ant Corner
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] seed lap word A B V

def stream (X : Finset Cell) (t : Nat) := turn (run X t)

private theorem legal {X : Finset Cell} {t : Nat} {w : Word}
    (h : Says (stream X) t w) :
    Legal (pose (run X t)) w (colors (run X t)) (colors (run X (t+w.length))) := by
  induction w generalizing t with
  | nil => intro z; exact rfl
  | cons b w ih =>
    have next : Says (stream X) (t+1) w := by
      intro j hj
      have step := h (j+1) (by simp [hj])
      rw [show t+(j+1)=t+1+j by omega] at step
      exact step
    have more := ih next
    have head : letter b = turn (run X t) := Option.some.inj (h 0 (by simp))
    have col := (one_step (run X t) (b:=colors (run X t) (pose (run X t)).1) rfl).1
    have inj : ∀ a b : Bool, letter a = letter b → a = b := by decide +kernel
    have now := inj _ _ (head.trans col).symm
    obtain ⟨_,moved,toggled⟩ := one_step _ now
    rw [show run X (t+1) = step (run X t) from rfl,moved,toggled] at more
    rw [legal_cons,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact ⟨now,more⟩

def obstruction := encode "RLLRLRRRRLLLLRLRRRRLRLLLLRRRRLRRRRLRLLRRR"

theorem impossible (X : Finset Cell) (t : Nat) :
    ¬ Says (stream X) t obstruction := by
  intro h
  have bad : ∀ d : Fin 4, history (0,0) ((0,0),e d) obstruction = [false,false] := by
    decide +kernel
  have centered (z : Cell) (d : Fin 4) : history z (z,e d) obstruction = [false,false] := by
    have eq := history_slide z ((0,0),e d) obstruction z
    simp [slide,plus,minus] at eq
    exact eq.trans (bad d)
  have check := legal h (pose (run X t)).1
  have his : history (pose (run X t)).1 (pose (run X t)) obstruction = [false,false] :=
    centered _ (run X t).heading
  rw [his,accepts,accepts] at check
  have ne := check.2.1
  rw [check.1] at ne
  contradiction

theorem no_adjacent (X : Finset Cell) (t : Nat) {u v : Word}
    (a : u = B ∨ u = A) (b : v = B ∨ v = A) : ¬ Says (stream X) t (u ++ v) := by
  intro h
  let n := u.length - 16
  have eq : u.drop n ++ v.take 25 = obstruction := by
    unfold n
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
      simp only [measured.1,measured.2.1] <;> decide +kernel
  have split : u ++ v = u.take n ++ (obstruction ++ v.drop 25) := by
    rw [← eq,List.append_assoc,List.take_append_drop,← List.append_assoc,List.take_append_drop]
  rw [split] at h
  exact impossible X _ h.split.2.split.1

/-- Horizontal slots have h copies. The east has v and the west v+2. -/
def grammar (h v : Nat) : Word :=
  (B ++ copies V (v+2)) ++ ((B ++ copies V h) ++ ((B ++ copies V v) ++ (A ++ copies V h)))

theorem positive {X : Finset Cell} {t h v : Nat} (runLap : Says (stream X) t (grammar h v)) :
    0 < h ∧ 0 < v := by
  rw [grammar] at runLap
  have afterWest := runLap.split.2
  constructor
  · by_contra small
    have zero : h = 0 := by omega
    rw [zero,copies,List.append_nil] at afterWest
    exact no_adjacent X _ (Or.inl rfl) (Or.inl rfl)
      (afterWest.split.1.append afterWest.split.2.split.1.split.1)
  · by_contra small
    have zero : v = 0 := by omega
    have afterSouth := afterWest.split.2
    rw [zero,copies,List.append_nil] at afterSouth
    exact no_adjacent X _ (Or.inl rfl) (Or.inr rfl)
      (afterSouth.split.1.append afterSouth.split.2.split.1)

/-- Signed parameters x,y correspond to h=x+9 and v=y+9.
This restriction is specific to the given corner-connector grammar. -/
theorem signed_bound {X : Finset Cell} {t : Nat} (x y : Int)
    (runLap : Says (stream X) t (grammar (x+9).toNat (y+9).toNat)) :
    -8 ≤ x ∧ -8 ≤ y := by
  have h := positive runLap
  omega

#check no_adjacent
#check signed_bound
#print axioms signed_bound

end RectXY.Frontier
