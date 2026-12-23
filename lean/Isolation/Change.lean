import Isolation.Frame

/-!
Two consecutive pieces of a legal walk. A visit fixes the colour before
that visit and its opposite afterwards. Outside both pieces the colours
are unknown but must stay unchanged.
-/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 2000000

structure Data where
  earlier : Word
  block : Word

def Data.atStart (d : Data) : Pose := stop north d.earlier
def Data.past (d : Data) (z : Cell) : Word := history z north d.earlier
def Data.now (d : Data) (z : Cell) : Word := history z d.atStart d.block

def Data.fits (d : Data) (a b : Board) : Prop :=
  ∀ z, ∃ c, accepts c (a z) (d.past z) ∧ accepts (a z) (b z) (d.now z)

private def finalBit : Word → Option Bool
  | [] => none
  | [b] => some (!b)
  | _ :: c :: l => finalBit (c::l)

private theorem finalBit_spec {a b c : Bool} {w : Word}
    (h : accepts a b w) (eq : finalBit w = some c) : b = c := by
  induction w generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    rw [accepts] at h
    cases xs with
    | nil =>
      simp [finalBit] at eq
      rw [accepts] at h
      rw [← h.2,h.1,eq,Bool.not_not]
    | cons y ys =>
      rw [finalBit] at eq
      exact ih h.2 eq

def Data.init (d : Data) (z : Cell) : Option Bool :=
  match d.now z with
  | [] => finalBit (d.past z)
  | c::_ => some c

def Data.done (d : Data) (z : Cell) : Option Bool :=
  match d.now z with
  | [] => finalBit (d.past z)
  | c::w => finalBit (c::w)

def sites : Pose → Word → List Cell
  | _,[] => []
  | p,x::w => p.1 :: sites (advance p x) w

private theorem hit {z : Cell} {p : Pose} {w : Word}
    (h : history z p w ≠ []) : z ∈ sites p w := by
  induction w generalizing p with
  | nil => contradiction
  | cons x w ih =>
    rw [sites, List.mem_cons]
    by_cases e : p.1 = z
    · exact Or.inl e.symm
    · rw [history,if_neg e] at h
      exact Or.inr (ih h)

def Data.zone (d : Data) :=
  (sites d.atStart d.block).flatMap (fun p => p :: adjacent p)

variable {d : Data} {a b : Board}

theorem Data.fits.init_forced (h : d.fits a b) {z : Cell} {c : Bool}
    (hc : d.init z = some c) : a z = c := by
  obtain ⟨_,old,new⟩ := h z
  unfold Data.init at hc
  cases e : d.now z with
  | nil =>
    rw [e] at hc
    exact finalBit_spec old hc
  | cons x xs =>
    rw [e,accepts] at new
    simpa [e,new.1] using hc

theorem Data.fits.done_forced (h : d.fits a b) {z : Cell} {c : Bool}
    (hc : d.done z = some c) : b z = c := by
  obtain ⟨_,old,new⟩ := h z
  unfold Data.done at hc
  cases e : d.now z with
  | nil =>
    rw [e] at hc
    rw [e,accepts] at new
    exact new.symm.trans (finalBit_spec old hc)
  | cons x xs =>
    rw [e] at hc new
    exact finalBit_spec new hc

theorem Data.fits.changed (h : d.fits a b) {z : Cell} (ne : a z ≠ b z) :
    d.init z = some (a z) ∧ z ∈ sites d.atStart d.block := by
  obtain ⟨_,_,new⟩ := h z
  cases e : d.now z with
  | nil =>
    rw [e,accepts] at new
    exact False.elim (ne new)
  | cons x xs =>
    rw [e,accepts] at new
    have e' : d.now z ≠ [] := by simp [e]
    exact ⟨by simp [Data.init,e,new.1],hit e'⟩

def Data.mayGain (d : Data) (z : Cell) : Bool :=
  (d.done z != some false) &&
  (adjacent z).all (fun q => d.done q != some true) &&
  ((d.init z == some false) || (adjacent z).any (fun q => d.init q == some true))

def Data.mustLose (d : Data) (z : Cell) : Bool :=
  (d.init z == some true) &&
  (adjacent z).all (fun q => d.init q == some false) &&
  ((d.done z == some false) || (adjacent z).any (fun q => d.done q == some true))

theorem Data.fits.gain (h : d.fits a b) {z : Cell} (prev : ¬ lone a z)
    (next : lone b z) : z ∈ d.zone ∧ d.mayGain z = true := by
  have main : z ∈ d.zone ∧ (d.init z = some false ∨ ∃ q ∈ adjacent z, d.init q = some true) := by
    cases hz : a z with
    | false =>
      obtain ⟨eq,mem⟩ := h.changed (z:=z) (by rw [hz,next.1]; decide)
      exact ⟨List.mem_flatMap.mpr ⟨z,mem,by simp⟩, Or.inl (eq.trans (by rw [hz]))⟩
    | true =>
      obtain ⟨q,adj,hq⟩ : ∃ q ∈ adjacent z, a q = true := by
        by_contra none
        apply prev
        exact ⟨hz,fun q aq => Bool.eq_false_iff.mpr (fun e => none ⟨q,aq,e⟩)⟩
      obtain ⟨eq,mem⟩ := h.changed (z:=q) (by rw [hq,next.2 q adj]; decide)
      exact ⟨List.mem_flatMap.mpr ⟨q,mem,List.mem_cons.mpr (Or.inr (symmetric adj))⟩,
        Or.inr ⟨q,adj,eq.trans (by rw [hq])⟩⟩
  refine ⟨main.1,?_⟩
  simp only [Data.mayGain,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    bne_iff_ne,beq_iff_eq]
  refine ⟨⟨?_,?_⟩,main.2⟩
  · intro f
    have bad := h.done_forced f
    rw [next.1] at bad
    contradiction
  · intro q adj t
    have bad := h.done_forced t
    rw [next.2 q adj] at bad
    contradiction

theorem Data.fits.loss (h : d.fits a b) {z : Cell}
    (lost : d.mustLose z = true) : lone a z ∧ ¬ lone b z := by
  simp only [Data.mustLose,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.any_eq_true,
    beq_iff_eq] at lost
  obtain ⟨⟨eq,all⟩,blocked⟩ := lost
  refine ⟨⟨h.init_forced eq,fun q adj => h.init_forced (all q adj)⟩,?_⟩
  intro next
  rcases blocked with f|⟨q,adj,t⟩
  · have bad := h.done_forced f
    rw [next.1] at bad
    contradiction
  · have bad := h.done_forced t
    rw [next.2 q adj] at bad
    contradiction

end Isolation
