import Corner.Slide

/-!
Isolated black sites and a change of frame. A frame fixes the position
and incoming direction of an earlier step, with relative north pointing
along that direction. All neighbourhoods are on the full square lattice.
-/
namespace Isolation
open Ant Corner
set_option maxHeartbeats 2000000

def adjacent (p : Cell) : List Cell :=
  [(p.1, p.2+1), (p.1+1, p.2), (p.1, p.2-1), (p.1-1, p.2)]

def islands (B : Finset Cell) : Finset Cell :=
  B.filter fun p => (adjacent p).all (fun q => decide (q ∉ B)) = true

theorem islands_le (B : Finset Cell) : (islands B).card ≤ B.card :=
  Finset.card_filter_le _ _

theorem symmetric {a b : Cell} (h : a ∈ adjacent b) : b ∈ adjacent a := by
  simp [adjacent,Prod.ext_iff] at *
  omega

abbrev north : Pose := ((0,0),(0,1))

def rot : Fin 4 → Cell → Cell
  | 0, z => z
  | 1, z => left (left (left z))
  | 2, z => left (left z)
  | _, z => left z

def world (s : State) (z : Cell) : Cell := plus s.pos (rot s.heading z)

theorem inj (s : State) : Function.Injective (world s) := by
  intro p q h
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s.heading with h'|h'|h'|h' <;>
    simp [world,h',rot,plus,left,Prod.ext_iff] at * <;> omega

theorem onto (s : State) (q : Cell) : ∃ z, world s z = q := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s.heading with h'|h'|h'|h'
  · exact ⟨minus s.pos q,by simp [world,h',rot,plus,minus]⟩
  · exact ⟨left (minus s.pos q),by simp [world,h',rot,plus,minus,left]⟩
  · exact ⟨rot 2 (minus s.pos q),by simp [world,h',rot,plus,minus,left]⟩
  · exact ⟨rot 1 (minus s.pos q),by simp [world,h',rot,plus,minus,left]⟩

private theorem same_neighbours (s : State) (p q : Cell) :
    world s q ∈ adjacent (world s p) ↔ q ∈ adjacent p := by
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s.heading with h|h|h|h <;>
    simp [world,h,rot,plus,left,adjacent,Prod.ext_iff] <;> omega

def view (s : State) (B : Finset Cell) : Board := fun z => decide (world s z ∈ B)

def lone (c : Board) (z : Cell) : Prop :=
  c z = true ∧ ∀ q ∈ adjacent z, c q = false

theorem island_iff (s : State) (B : Finset Cell) (z : Cell) :
    world s z ∈ islands B ↔ lone (view s B) z := by
  simp only [islands,Finset.mem_filter,List.all_eq_true,decide_eq_true_eq,
    lone,view,decide_eq_false_iff_not]
  constructor
  · exact fun ⟨hz,h⟩ => ⟨hz,fun q hq => h (world s q) ((same_neighbours s z q).mpr hq)⟩
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro p hp
    obtain ⟨q,rfl⟩ := onto s p
    exact h q ((same_neighbours s z q).mp hp)

theorem history_frame (s : State) (z : Cell) (w : Word) :
    history (paper (world s z)) (pose s) w = history z north w := by
  let d := paper s.pos
  have a : paper (world s z) = plus d (rot s.heading z) := by
    simp [world,d,plus,paper,Prod.ext_iff]
    omega
  have b : pose s = slide d ((0,0),e s.heading) := by simp [pose,slide,d,plus]
  rw [a,b,history_slide]
  have c (q : Cell) : minus d (plus d q) = q := by simp [minus,plus]
  rw [c]
  have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases4 s.heading with h|h|h|h <;> rw [h]
  · rfl
  · change history (left (left (left z))) (rotated (rotated (rotated north))) w = _
    rw [history_rotate,history_rotate,history_rotate]
  · change history (left (left z)) (rotated (rotated north)) w = _
    rw [history_rotate,history_rotate]
  · change history (left z) (rotated north) w = _
    rw [history_rotate]

end Isolation
