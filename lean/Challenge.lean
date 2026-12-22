import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Erase

/-!
# The highway conjecture for Langton's ant: statement only

Line-by-line transcription of `PROBLEM.md`.  Nothing is proved here.
East increases `x`, north increases `y`; headings 0,1,2,3 = north, east, south, west.
-/

namespace Ant

/-- A cell of the lattice ℤ². -/
abbrev Cell := ℤ × ℤ

/-- A state `S_t = (B_t, p_t, h_t)`: finite black set, head position, heading. -/
structure State where
  black : Finset Cell
  pos : Cell
  heading : Fin 4

/-- Unit vectors: `e₀ = (0,1)` north, `e₁ = (1,0)` east, `e₂ = (0,-1)` south, `e₃ = (-1,0)` west. -/
def e : Fin 4 → Cell
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, 0)

/-- The letter of an update: `'L'` on a black cell, `'R'` on a white cell. -/
def turn (s : State) : Char := if s.pos ∈ s.black then 'L' else 'R'

/-- One update: `h' = h + 1 - 2b (mod 4)`, `B' = B △ {p}`, `p' = p + e_{h'}`. -/
def step (s : State) : State :=
  let h' : Fin 4 := if s.pos ∈ s.black then s.heading - 1 else s.heading + 1
  { black := if s.pos ∈ s.black then s.black.erase s.pos else insert s.pos s.black
    pos := (s.pos.1 + (e h').1, s.pos.2 + (e h').2)
    heading := h' }

/-- `run B₀ t` is the state `S_t` before update `t`, from `p₀ = (0,0)`, `h₀` = north. -/
def run (B₀ : Finset Cell) : ℕ → State
  | 0 => ⟨B₀, (0, 0), 0⟩
  | t + 1 => step (run B₀ t)

/-- The fixed word `w`, indexed from 0 to 103. -/
def w : List Char :=
  "LLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLRLRLLRRRRLLRLLRRRRLLRRRR".toList

/-- **Highway conjecture.**  For every finite initial black set there are `T` and `r < 104`
such that the turn at every time `T + j` is `w[(r + j) mod 104]`. -/
def HighwayConjecture : Prop :=
  ∀ B₀ : Finset Cell, ∃ T r : ℕ, r < 104 ∧
    ∀ j : ℕ, w[(r + j) % 104]? = some (turn (run B₀ (T + j)))

end Ant
