import RectXYEdge.Case22
import RectXYEdge.Witness
import RectXYEdge.Earliest
import RectXYEdge.Release

/-!
Sharp costs over the signed rectangle grammar, with natural
parameters u=x+8 and v=y+8. This covers the entire admissible range,
including either or both of the offsets -8 and -7.

These are synchronization results. They impose no finite bound on
how many turns may precede synchronization, and do not assert that
all non-highway ants follow this grammar.
-/
namespace RectXY.Period.Edge
open Ant Corner Quarter SmallSeed
open RectXY.Optimal (Same)
set_option Elab.async false
set_option maxHeartbeats 1800000
attribute [local irreducible] seed lap word A B V reads marks Family.marks frontMask table

theorem tables : Tables where
  center := details22
  edge u v hu hv small := by
    have eu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    have ev : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases eu with rfl|rfl|rfl <;> rcases ev with rfl|rfl|rfl
    · exact ⟨_,verified00⟩
    · exact ⟨_,verified01⟩
    · exact ⟨_,verified02⟩
    · exact ⟨_,verified10⟩
    · exact ⟨_,verified11⟩
    · exact ⟨_,verified12⟩
    · exact ⟨_,verified20⟩
    · exact ⟨_,verified21⟩
    · omega

/-- Canonical board, eventual join, sharp entrance minimum and sharp
minimum over every subsequent phase, including an aperiodic witness. -/
theorem sharp (u v : Nat) : Sharp u v := all_of_eight tables.eight u v

private theorem local_best (u v j : Nat) (hj : j < (circuit u v).length) :
    (∃ X : Finset Cell, X.card = 475 + 16*(u+v) ∧ Same X 0 (board u v) j) ↔
      j = 89 ∨ j = 108 := by
  have p := (linked u v).phasewise (tables.feasible u v) hj
  rw [Nat.zero_add] at p
  rw [← tables.only hj.le]
  constructor
  · rintro ⟨X,count,hit⟩
    have hi := p.2 X 0 hit
    rw [show (run X 0).black = X from rfl,count] at hi
    have lo := (estimates_all tables.eight u v).all (tables.feasible u v) j hj.le
    exact Nat.le_antisymm hi lo
  · intro cost
    obtain ⟨W,count,hit⟩ := p.1
    exact ⟨W,count.trans cost,hit⟩

/-- Among all offsets including later laps, the complete list of
immediate minimizers. -/
theorem best_offsets (u v j : Nat) :
    (∃ X : Finset Cell, X.card = 475 + 16*(u+v) ∧ Same X 0 (board u v) j) ↔
      j = 89 ∨ j = 108 := by
  by_cases early : j < (circuit u v).length
  · exact local_best u v j early
  have f := tables.feasible u v
  have n := ((linked u v).next f).2
  let k := j-(circuit u v).length
  have e : j = 0 + (circuit u v).length + k := by unfold k; omega
  constructor
  · rintro ⟨X,count,hit⟩
    rw [e] at hit
    have lo := n.lower f.next (fun _ => estimates_all tables.eight _ _) hit
    rw [show (run X 0).black = X from rfl,count] at lo
    omega
  · rw [duration] at early
    omega

/-- Any phase of any remaining lap may be used as the target. -/
theorem startup_sharp (u v : Nat) :
    (∀ X T j, Same X T (board u v) j → 950+32*(u+v) ≤ 2*X.card + T) ∧
    (∀ X T j, T ≤ 2 → Same X T (board u v) j → 474+16*(u+v) ≤ X.card) ∧
    (∃ W : Finset Cell, W.card = 474+16*(u+v) ∧ Same W 2 (board u v) 89) := by
  have bound (X : Finset Cell) (T j : Nat) (h : Same X T (board u v) j) :
      950+32*(u+v) ≤ 2*X.card + T := by
    apply startup tables (linked u v) (j:=j)
    rwa [Nat.zero_add]
  refine ⟨bound,?_,two_rights tables (linked u v)⟩
  intro X T j ht h
  have := bound _ _ _ h
  omega

/-- If synchronization is required at the entrance, one right turn
attains the least possible startup score. -/
theorem entrance_sharp (u v : Nat) :
    (∀ X T, Same X T (board u v) 0 → 969+32*(u+v) ≤ 2*X.card + T) ∧
    (∀ X T, T ≤ 1 → Same X T (board u v) 0 → 484+16*(u+v) ≤ X.card) ∧
    (∃ W : Finset Cell, W.card = 484+16*(u+v) ∧ Same W 1 (board u v) 0) := by
  have bound := fun X T => entrance_price (X:=X) (T:=T) tables (linked u v)
  refine ⟨bound,?_,one_right tables (linked u v)⟩
  intro X T ht h
  have := bound _ _ h
  omega

theorem example475 :
    ∃ X : Finset Cell, X.card = 475 ∧ Same X 0 (board 0 0) 89 ∧ Aperiodic X ∧ No104 X :=
  (sharp 0 0).2.2.2.2

theorem example474 :
    ∃ X : Finset Cell, X.card = 474 ∧ Same X 2 (board 0 0) 89 ∧ Aperiodic X ∧ No104 X := by
  obtain ⟨X,size,hit⟩ := (startup_sharp 0 0).2.2
  obtain ⟨t,hub⟩ := (sharp 0 0).2.1
  have ap : Aperiodic X := by
    intro T P pos
    obtain ⟨j,hj,ne⟩ := hub.nonperiodic (T+89) P pos
    refine ⟨2+(j-89),by omega,?_⟩
    rw [Nat.add_assoc 2 _ P,hit (j-89),hit (j-89+P),show 89+(j-89)=j by omega,
      show 89+(j-89+P)=j+P by omega]
    exact ne
  refine ⟨X,size,hit,ap,?_⟩
  rintro ⟨T,r,_,all⟩
  obtain ⟨j,bad⟩ := fails_of_mismatch (B₀:=X) (fun i => ap i 104 (by decide)) T r
  exact bad (all j)

/-- Exact phase test before or after the ordinary anchor. -/
theorem same_iff (u v x y a b : Nat) :
    Same (board u v) a (board x y) b ↔
      (u : Int)-v = (x : Int)-y ∧ a+clock u v = b+clock x y :=
  aligned_iff tables

theorem suffix_index {X Y : Finset Cell} {t T : Nat} {d e : Int}
    (h : Target d X t) (k : Target e Y T) :
    CommonTail X Y ↔ d = e := classify tables h k

/-- The class includes every phase of every admissible signed board
with the specified difference, including arbitrarily large boards. -/
theorem class_cost (d : Int) :
    (∀ X T, Target d X T →
      475+16*d.natAbs ≤ (run X T).black.card ∧ 950+32*d.natAbs ≤ 2*X.card+T) ∧
    (∃ X : Finset Cell, X.card = 475+16*d.natAbs ∧ Target d X 0) ∧
    (∃ X : Finset Cell, X.card = 474+16*d.natAbs ∧ Target d X 2) := by
  rw [← base_sum d]
  have data := sharp (base d).1 (base d).2
  have costs := startup_sharp (base d).1 (base d).2
  refine ⟨?_,?_,?_⟩
  · intro X T h
    obtain ⟨j,hj⟩ := (canonical tables).mp h
    exact ⟨data.2.2.2.1 X T j hj,costs.1 X T j hj⟩
  · obtain ⟨X,hx,hj,_⟩ := data.2.2.2.2
    exact ⟨X,hx,(canonical tables).mpr ⟨89,hj⟩⟩
  · obtain ⟨X,hx,hj⟩ := costs.2.2
    exact ⟨X,hx,(canonical tables).mpr ⟨89,hj⟩⟩

/-- All offsets and starting pairs that attain the immediate minimum
in a fixed class. -/
theorem class_best {d : Int} {u v : Nat} (h : (u : Int)-v = d) (j : Nat) :
    (∃ X : Finset Cell, X.card = 475+16*d.natAbs ∧ Same X 0 (board u v) j) ↔
      u = (base d).1 ∧ v = (base d).2 ∧ (j = 89 ∨ j = 108) := by
  rw [← base_sum d]
  constructor
  · rintro ⟨X,count,hit⟩
    have lo := (sharp u v).2.2.2.1 X 0 j hit
    rw [show (run X 0).black = X from rfl,count] at lo
    have small := base_le h
    have ux : u = (base d).1 := by omega
    have vy : v = (base d).2 := by omega
    exact ⟨ux,vy,(best_offsets u v j).mp ⟨X,by rw [count,ux,vy],hit⟩⟩
  · rintro ⟨rfl,rfl,hj⟩
    exact (best_offsets _ _ j).mpr hj

#print axioms same_iff
#print axioms suffix_index
#print axioms class_cost
#print axioms class_best

/-- A clock equation plus a finite suffix comparison
up to an already verified ordinary join. -/
theorem startup_test {X : Finset Cell} {s : Start} {t x y : Nat}
    (h : Joined X s t x y) (d : Int) (T : Nat) :
    Target d X T ↔
      d = (x : Int)-y ∧
      ∃ j, T + clock (x+8) (y+8) = j + t + baseClock d ∧
        ∀ i, T+i < t → turn (run X (T+i)) = turn (run (representative d) (j+i)) :=
  finite_test tables h

/-- An equality example with exactly two preliminary turns.
Even a different signed target cannot synchronize any earlier. -/
theorem class_witness (d : Int) :
    ∃ X : Finset Cell, X.card = 474+16*d.natAbs ∧ Earliest d X 2 := by
  obtain ⟨X,size,hit⟩ := (class_cost d).2.2
  refine ⟨X,size,hit,?_⟩
  intro U short e earlier
  have eq := (suffix_index hit earlier).mp (CommonTail.refl X)
  subst e
  have price := ((class_cost d).1 X U earlier).2
  omega

/-- Every released site permits a last disagreement, with a sharp
population bound just before that disagreement. -/
theorem first_release (d : Int) (j : Nat) :
    let Y := representative d
    Released Y j ↔
      (∃ X : Finset Cell, X.card = (requiredBefore Y j).card ∧
        Earliest d X 1 ∧ Same X 1 Y (j+1)) ∧
      (∀ X T, Earliest d X (T+1) → Same X (T+1) Y (j+1) →
        (requiredBefore Y j).card ≤ (run X T).black.card) := by
  dsimp only
  constructor
  · intro released
    obtain ⟨W,count,same,ne⟩ := release_witness released
    refine ⟨⟨W,count,(earliest_iff tables same).mpr ne,same⟩,?_⟩
    intro X T first eq
    have bad : Opposite X T (representative d) j :=
      ⟨eq,(earliest_iff tables eq).mp first⟩
    exact bad.required.2
  · rintro ⟨⟨X,_,first,same⟩,_⟩
    have bad : Opposite X 0 (representative d) j :=
      ⟨same,(earliest_iff (T:=0) tables same).mp first⟩
    exact bad.required.1

theorem necessary_release {d : Int} {X : Finset Cell} {j T : Nat}
    (first : Earliest d X (T+1)) (same : Same X (T+1) (representative d) (j+1)) :
    Released (representative d) j :=
  (release_iff _ _).mpr ⟨X,T,same,(earliest_iff tables same).mp first⟩

#print axioms startup_test
#print axioms class_witness
#print axioms first_release
#print axioms necessary_release

#check sharp
#check best_offsets
#check startup_sharp
#check entrance_sharp
#print axioms sharp
#print axioms best_offsets
#print axioms startup_sharp
#print axioms entrance_sharp
#print axioms example475
#print axioms example474
end RectXY.Period.Edge
