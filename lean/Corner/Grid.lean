import Corner.Walk

/-! Appendix A. The literal rows below reproduce the starting board. -/
namespace Corner
open Ant

-- BEGIN GRID
def rows : List String := [
  "................XX..XX........................................................",
  "...........XX..X..XXXXX.......................................................",
  "......XX..X..X..X...XX.X..............................................XX......",
  ".....X..X..X...X...X.X.XX..............................................XX.....",
  "....XXX...X...XX..XX.X.X.X..........................................X.XX.X....",
  "....X.XXXXX..X...X...XX..XX........................................XX.X..X....",
  "................XX..XXX..X.X......XX..XX..XX..XX..XX..XX..XX..XX..X.X.X.X.....",
  "......XXXXXX...X...X..X.X..XX.X.XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX.XX.X.......",
  ".......X.XXXXX....XX..XX...X.X.X..XX..XX..XX..XX..XX..XX..XX..XX...XX.XX.X....",
  "........X........X...X.X..X..XX....................................XX.....X...",
  ".........X..........XX.X.X...XXX...................................X......X...",
  ".........X.........X........X......................................X..........",
  "........XXX...........XXX..X..................................................",
  "........XXX..........X..X.X...............................................X...",
  ".........X..............XX.................................................X..",
  ".........X.............X...................................................X..",
  "........XXX...................................................................",
  "........XXX...................................................................",
  ".........X.................................................................X..",
  ".........X................................................................X.X.",
  "........XXX.................................................................X.",
  "........XXX.............................................................X..X..",
  ".........X...............................................................X....",
  ".........X............................................................X..XX.X.",
  "........XXX............................................................X...X.X",
  "........XXX.........................................................X..XX....X",
  ".........X...........................................................X...X..X.",
  ".........X........................................................X..XX..XX.X.",
  "........XXX........................................................X...X...XXX",
  "........XXX.....................................................X..XX..XXXXXXX",
  ".........X.......................................................X...XXXX...X.",
  ".........X....................................................X..X.XXX...XXX..",
  "........XXX....................................................XXX....X...X...",
  "........XXX....................................................X...X...XXX....",
  ".........X......................................................X...X...X.....",
  ".........X.......................................................X...XXX......",
  "........XXX.......................................................X...X.......",
  "........XXX........................................................XXX........",
  ".........X.........................................................XX.........",
  ".........X.........................................................XX.........",
  "........XXX........................................................XXX........",
  "........XXX........................................................XXX........",
  ".........X..........................................................X.........",
  ".........X..........................................................X.........",
  "........XXX........................................................XXX........",
  "........XXX........................................................XXX........",
  ".........X..........................................................X.........",
  ".........X..........................................................X.........",
  "........XXX........................................................XXX........",
  "........XXX........................................................XXX........",
  ".........X..........................................................X.........",
  ".........X..........................................................X.........",
  "........XXX........................................................XXX........",
  "........XXX........................................................XXX........",
  ".........XX.........................................................X.........",
  ".........XX.........................................................X.........",
  "........XXX........................................................XXX........",
  ".......X...X.......................................................XXX........",
  "......XXX...X.......................................................X.........",
  ".....X...X...X......................................................X.........",
  "....XXX...X...X....................................................XXX........",
  "...X...X....XXX....................................................XXX........",
  "..XXX...XXX.X..X....................................................X.........",
  ".X...XXXX...X.......................................................X.........",
  "XXXXXXX..XX..X.....................................................XXX........",
  "XXX...X...X........................................................XXX........",
  ".X.XX..XX..X........................................................X.........",
  ".X..X...X...........................................................X.........",
  "X....XX..X.........................................................XXX........",
  "X.X...X............................................................XXX........",
  ".X.XX..X..............................................X.............X.........",
  "....X...............................................XX..............X.........",
  "..X..X..X..........................................X.X..X..........XXX........",
  ".X......X.........................................X..XXX...........XXX........",
  ".X.X...XX........................................X........X.........X.........",
  "..X.XX.XX...XX..XX..XX..XX..XX..XX..XX..XX..XXXXX...X.X.XX..........X.........",
  ".....X.XX.XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX..X..X.X...X........X........",
  "...X.X.X.X..XX..XX..XX..XX..XX..XX..XX..XX..XX..X.X...XX..XX....XXXXX.X.......",
  "..X..X.XX........................................XX..X.X..X...X...XXXXXX......",
  "..X.XX.X..........................................X.X..XXX..XX................",
  "...XX..............................................XX..XX...X...X..XXXXX.X....",
  "....XX..............................................X.X.X.XX..XX...X...XXX....",
  ".....................................................XX.X.X...X...X..X..X.....",
  "......................................................X.XX...X..X..X..XX......",
  ".......................................................XXXXX..X..XX...........",
  "........................................................XX..XX................"]
-- END GRID

def marked (i j : Nat) : Bool :=
  (((rows[i]?).bind fun r => r.toList[j]?) == some 'X')
def square (i j : Nat) : Cell := ((j : Int)-38, 46-(i : Int))
def scanRow (i : Nat) : List Cell :=
  ((List.range 78).filter (marked i)).map (square i)
def grid : List Cell := (List.range 86).flatMap scanRow
def S₀ := grid.toFinset
def seed := S₀.image physical

/-- Every entry is listed at its precise coordinate, counted from zero. -/
theorem scan_spec (q : Cell) (i : Nat) : q ∈ scanRow i ↔
    ∃ j : Nat, j < 78 ∧ marked i j = true ∧ square i j = q := by
  simp only [scanRow,List.mem_map,List.mem_filter,List.mem_range,and_assoc]

/-- Exact characterization of the printed black squares in paper coordinates. -/
theorem grid_spec (q : Cell) : q ∈ grid ↔
    ∃ i : Nat, i < 86 ∧ ∃ j : Nat, j < 78 ∧ marked i j = true ∧ square i j = q := by
  simp only [grid,List.mem_flatMap,List.mem_range,scan_spec]

/-- No two entries of the scan describe the same square. -/
theorem grid_distinct : grid.Nodup := by
  rw [grid,List.nodup_flatMap]
  constructor
  · intro i _
    apply List.Nodup.map _ (List.nodup_range.filter _)
    intro a b e
    simp only [square,Prod.mk.injEq] at e
    omega
  · refine List.Pairwise.imp ?_ (List.nodup_range (n:=86))
    intro i l ne
    apply List.disjoint_left.mpr
    intro q qi ql
    obtain ⟨j,_,_,rfl⟩ := (scan_spec q i).mp qi
    obtain ⟨k,_,_,e⟩ := (scan_spec _ l).mp ql
    simp only [square,Prod.mk.injEq] at e
    omega

/-- A square on the page is initially black in Challenge.lean exactly
when its translate is one of the black cells of the input. -/
theorem seed_iff (q : Cell) : physical q ∈ seed ↔ q ∈ grid := by
  rw [seed,Finset.mem_image]
  simp only [physical_inj.eq_iff,S₀,List.mem_toFinset,exists_eq_right]

/-- Every printed cell, including every period, agrees with the actual board. -/
theorem cell_iff (i j : Nat) (hi : i < 86) (hj : j < 78) :
    physical (square i j) ∈ seed ↔ marked i j = true := by
  rw [seed_iff,grid_spec]
  constructor
  · rintro ⟨a,_,b,_,v,h⟩
    simp only [square,Prod.mk.injEq] at h
    have : a = i := by omega
    have : b = j := by omega
    rwa [‹a = i›,‹b = j›] at v
  · exact fun v => ⟨i,hi,j,hj,v,rfl⟩

/-- Every square beyond the 78 by 86 printed rectangle starts white. -/
theorem exterior (q : Cell)
    (h : q.1 < -38 ∨ 39 < q.1 ∨ q.2 < -39 ∨ 46 < q.2) :
    physical q ∉ seed := by
  rw [seed_iff,grid_spec]
  rintro ⟨i,hi,j,hj,_,rfl⟩
  unfold square at h
  omega

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 40000000

/-- The dimensions and allowed characters are exactly those of Appendix A. -/
theorem dimensions : rows.length = 86 ∧
    rows.all (fun r => r.toList.length == 78 && r.toList.all fun c => c == '.' || c == 'X')
    = true := by decide +kernel


/- Number the characters in each row once. This equality keeps the literal
definition of the grid above, while bounding the cost of rechecking it. -/
def numbered (i : Nat) : List Cell :=
  let r := (rows[i]?).getD ""
  ((r.toList.zipIdx.filter fun p => p.1 == 'X').map Prod.snd).map (square i)
def enumerated := (List.range 86).flatMap numbered

/-- Numbering the characters and filtering the marks yields exactly the
same ordered list as looking up each printed cell individually. -/
theorem enumerate_eq : grid = enumerated := by
  unfold grid enumerated
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hit : i < rows.length := by rw [dimensions.1]; exact List.mem_range.mp hi
  let r := rows[i]
  have h : rows[i]? = some r := List.getElem?_eq_getElem hit
  have valid := List.all_eq_true.mp dimensions.2 r (List.getElem_mem hit)
  rw [Bool.and_eq_true] at valid
  have len : r.toList.length = 78 := eq_of_beq valid.1
  have rr : List.range 78 = r.toList.zipIdx.map Prod.snd := by
    rw [List.zipIdx_map_snd,len,List.range_eq_range']
  simp only [scanRow,numbered,h,Option.getD_some,rr,List.filter_map]
  apply congrArg (List.map (square i))
  apply congrArg (List.map Prod.snd)
  apply List.filter_congr
  intro p hp
  have he := List.mem_zipIdx_iff_getElem?.mp hp
  simp only [Function.comp_apply,marked,h]
  change (r.toList[p.2]? == some 'X') = _
  rw [he]
  rfl

#print axioms enumerate_eq

/-- The scan of the grid encounters 741 marks. -/
theorem marks_count : grid.length = 741 := by
  rw [enumerate_eq]
  decide +kernel

/-- Both before and after translation these are 741 distinct lattice sites. -/
theorem cardinality : S₀.card = 741 ∧ seed.card = 741 := by
  have h := (List.toFinset_card_of_nodup grid_distinct).trans marks_count
  exact ⟨h, (Finset.card_image_of_injective _ physical_inj).trans h⟩

/-- Row 7, column 31 is white. Its physical position is (0,0).
The initial state has exactly the required heading. -/
theorem marked_start : square 6 30 = origin.1 ∧ physical origin.1 = (0,0) ∧
    (0,0) ∉ seed ∧ run seed 0 = ⟨seed,(0,0),0⟩ := by
  refine ⟨rfl,rfl,?_,rfl⟩
  change physical (square 6 30) ∉ seed
  rw [cell_iff 6 30 (by decide) (by decide)]
  decide +kernel

#print axioms scan_spec
#print axioms grid_spec
#print axioms grid_distinct
#print axioms seed_iff
#print axioms cell_iff
#print axioms exterior
#print axioms dimensions
#print axioms marks_count
#print axioms cardinality
#print axioms marked_start
end Corner
