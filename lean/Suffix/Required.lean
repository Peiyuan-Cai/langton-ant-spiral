import SmallSeed.Prefix

/-!
Necessary conditions for synchronization. A required set consists of
black cells with a future read, including the next read. The set may
omit some of these cells, giving a weaker but still sound condition.
-/
namespace Suffix
open Ant Corner SmallSeed
set_option maxHeartbeats 2000000
attribute [local irreducible] seed lap

/-- All these sites are black now and will be read in the future. -/
def Required (t : Nat) (X : Finset Cell) : Prop :=
  ∀ z ∈ X, colors (run seed t) z = true ∧
    ∃ j ≥ t, (pose (run seed j)).1 = z

/-- Actual visits and turns on the indicated word. -/
def Trace (t : Nat) (p : Pose) (w : Word) : Prop :=
  ∀ j < w.length, pose (run seed (t+j)) = stop p (w.take j) ∧
    (w.map letter)[j]? = some (a (t+j))

theorem lap_trace (k : Nat) : Trace (clock k) (entry Quarter.nw k) (lap k) := walk k

theorem Trace.head {t : Nat} {p : Pose} {b : Bool} {w : Word}
    (h : Trace t p (b::w)) :
    pose (run seed t) = p ∧ colors (run seed t) p.1 = b := by
  have h0 := h 0 (by simp)
  have at0 : pose (run seed t) = p := h0.1
  have read : letter b = turn (run seed t) := Option.some.inj h0.2
  have eq := (one_step (run seed t) (b:=colors (run seed t) (pose (run seed t)).1) rfl).1
  have inj : ∀ a b : Bool, letter a = letter b → a = b := by decide +kernel
  rw [at0] at eq
  exact ⟨at0,inj _ _ ((read.trans eq).symm)⟩

theorem Trace.tail {t : Nat} {p : Pose} {b : Bool} {w : Word}
    (h : Trace t p (b::w)) : Trace (t+1) (advance p b) w := by
  intro j hj
  have g := h (j+1) (by simp [hj])
  rw [Nat.add_succ,← Nat.succ_add] at g
  exact g

/-- Restoring one previous step inserts the read site on a left turn,
and removes it on a right turn. -/
def restore (q : Cell) (b : Bool) (X : Finset Cell) : Finset Cell :=
  if b then insert q X else X.erase q

def gain (b : Bool) : Int := if b then -1 else 1

theorem Trace.previous {t : Nat} {p : Pose} {b : Bool} {w : Word}
    (h : Trace t p (b::w)) {X : Finset Cell} (req : Required (t+1) X) :
    Required t (restore p.1 b X) ∧
    (X.card : Int) ≤ ((restore p.1 b X).card : Int) + gain b := by
  obtain ⟨at0,read⟩ := h.head
  have stepCol : colors (run seed (t+1)) = Corner.flip (colors (run seed t)) p.1 := by
    rw [run]
    have r := (one_step (run seed t) (b:=colors (run seed t) (pose (run seed t)).1) rfl).2.2
    rwa [at0] at r
  have others (z : Cell) (neq : z ≠ p.1) (hz : z ∈ X) :
      colors (run seed t) z = true ∧ ∃ j ≥ t, (pose (run seed j)).1 = z := by
    obtain ⟨col,j,hj,hpos⟩ := req z hz
    rw [stepCol,Corner.flip,if_neg (Ne.symm neq)] at col
    exact ⟨col,j,by omega,hpos⟩
  cases b with
  | false =>
    simp only [restore,gain,Bool.false_eq_true,if_false]
    constructor
    · intro z hz
      exact others z (Finset.mem_erase.mp hz).1 (Finset.mem_erase.mp hz).2
    · by_cases mem : p.1 ∈ X
      · have hcard := Finset.card_erase_add_one mem
        omega
      · rw [Finset.erase_eq_of_not_mem mem]
        omega
  | true =>
    simp only [restore,gain,if_true]
    have absent : p.1 ∉ X := by
      intro hz
      have col := (req _ hz).1
      simp [stepCol,Corner.flip,read] at col
    constructor
    · intro z hz
      by_cases eq : z = p.1
      · rw [eq]
        exact ⟨read,t,Nat.le_refl t,by rw [at0]⟩
      · exact others z eq ((Finset.mem_insert.mp hz).resolve_left eq)
    · rw [Finset.card_insert_of_not_mem absent]
      omega

end Suffix
