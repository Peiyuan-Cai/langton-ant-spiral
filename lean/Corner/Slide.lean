import Corner.Walk

/-! Motions used in §§2–4. A slide translates the position and preserves
the heading. A match from the end uses a genuine backwards step. -/
namespace Corner
open Ant

def plus (d z : Cell) : Cell := (z.1+d.1, z.2+d.2)
def minus (d z : Cell) : Cell := (z.1-d.1, z.2-d.2)
def slide (d : Cell) (p : Pose) : Pose := (plus d p.1,p.2)
def left (v : Cell) : Cell := (-v.2,v.1)
def rotated (p : Pose) : Pose := (left p.1,left p.2)

/-- To undo the last step, subtract the arrival vector and reverse the turn. -/
def undo (p : Pose) (b : Bool) : Pose := (minus p.2 p.1,spin (!b) p.2)

/-- Undoing a step recovers both the preceding position and its incoming heading. -/
theorem undo_advance (p : Pose) (b : Bool) : undo (advance p b) b = p := by
  cases b <;> simp [undo,advance,minus,spin,Prod.ext_iff] <;> omega

/-- Two copies of the same turn list with a common final pose also
have a common initial pose. Thus all their steps match from the end. -/
theorem trace_back (w : Word) {p r : Pose} (h : stop p w = stop r w) : p = r := by
  induction w generalizing p r with
  | nil => exact h
  | cons b w ih =>
    have e := ih (p:=advance p b) (r:=advance r b) h
    simpa only [undo_advance] using congrArg (fun s => undo s b) e

/-- Slides may be applied in either order. -/
theorem slide_order (d e : Cell) (p : Pose) :
    slide d (slide e p) = slide e (slide d p) := by
  simp only [slide,plus,Prod.mk.injEq,eq_self_iff_true,and_true]
  constructor <;> omega

/-- The same slide moves every intermediate pose of a prescribed walk. -/
theorem advance_slide (d : Cell) (p : Pose) (b : Bool) :
    advance (slide d p) b = slide d (advance p b) := by
  simp only [slide,plus,advance,Prod.mk.injEq,eq_self_iff_true,and_true]
  constructor <;> omega

/-- Any turn list, including each prefix, has the translated endpoint. -/
theorem stop_slide (d : Cell) (p : Pose) (w : Word) :
    stop (slide d p) w = slide d (stop p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [stop,advance_slide,ih,stop]

/-- After a slide, the time-ordered list at z is the old list at z−d. -/
theorem history_slide (d : Cell) (p : Pose) (w : Word) (z : Cell) :
    history z (slide d p) w = history (minus d z) p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have e : (slide d p).1 = z ↔ p.1 = minus d z := by
      simp only [slide,plus,minus,Prod.ext_iff]
      omega
    simp only [history,e,advance_slide,ih]

private theorem advance_rotate (p : Pose) (b : Bool) :
    advance (rotated p) b = rotated (advance p b) := by
  cases b <;> simp [advance,rotated,left,spin] <;> omega

/-- Entering a block with the drawing rotated a quarter-turn rotates
the entire walk, since the identity holds for every prefix. -/
theorem stop_rotate (p : Pose) (w : Word) :
    stop (rotated p) w = rotated (stop p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => rw [stop,advance_rotate,ih,stop]

/-- The same correspondence holds for the list of visits to each rotated site. -/
theorem history_rotate (q : Cell) (p : Pose) (w : Word) :
    history (left q) (rotated p) w = history q p w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have e : (rotated p).1 = left q ↔ p.1 = q := by
      simp only [rotated,left,Prod.ext_iff]
      omega
    simp only [history,e,advance_rotate,ih]

inductive Quarter where
  | nw | sw | se | ne
  deriving DecidableEq, Repr

open Quarter
def nextQ : Quarter → Quarter
  | nw => sw
  | sw => se
  | se => ne
  | ne => nw

def shift : Quarter → Cell
  | nw => (-2,2)
  | sw => (-2,-2)
  | se => (2,-2)
  | ne => (2,2)

def quarter (z : Cell) : Quarter :=
  if z.1 < 0 then (if z.2 < 0 then sw else nw) else (if z.2 < 0 then se else ne)
def shrink (x : Int) := if x < 0 then x+2 else x-2
def f (z : Cell) : Cell := (shrink z.1,shrink z.2)
def E (S : Set Cell) : Set Cell := {z | f z ∈ S}

/-- The four partner formulas of §3 use the signs of the square on the
new board. At a cut the nonnegative coordinate uses the positive side. -/
theorem partner (z : Cell) : f z = minus (shift (quarter z)) z := by
  simp only [f,shrink,quarter,minus,Prod.mk.injEq]
  split <;> split <;> simp [shift]

/-- The slide sends the partner to the selected square even if they are
in different quarters. -/
theorem land (z : Cell) : plus (shift (quarter z)) (f z) = z := by
  rw [partner]
  simp [plus,minus]

/-- The enlarged black set is obtained by sliding an entire copy into
each quarter and retaining the part in that quarter. -/
theorem enlarge (S : Set Cell) (z : Cell) :
    z ∈ E S ↔ ∃ q ∈ S, plus (shift (quarter z)) q = z := by
  constructor
  · exact fun h => ⟨f z,h,land z⟩
  · rintro ⟨q,h,e⟩
    have eq : f z = q := by
      rw [partner]
      simp only [minus,plus,Prod.ext_iff] at e ⊢
      omega
    exact (show f z ∈ S from eq.symm ▸ h)

/-- One old coordinate x can be copied to x+2 on the positive side
and x−2 on the negative side, with the displayed exact conditions. -/
theorem preimages (x y : Int) :
    shrink y = x ↔ (-2 ≤ x ∧ y = x+2) ∨ (x ≤ 1 ∧ y = x-2) := by
  unfold shrink
  split <;> omega

/-- Precisely the four columns and rows −2,−1,0,1 have two copies. -/
theorem duplicated (x : Int) :
    (shrink (x-2) = x ∧ shrink (x+2) = x) ↔ -2 ≤ x ∧ x ≤ 1 := by
  rw [preimages,preimages]
  omega

#print axioms undo_advance
#print axioms trace_back
#print axioms slide_order
#print axioms advance_slide
#print axioms stop_slide
#print axioms history_slide
#print axioms stop_rotate
#print axioms history_rotate
#print axioms partner
#print axioms land
#print axioms enlarge
#print axioms preimages
#print axioms duplicated
end Corner
