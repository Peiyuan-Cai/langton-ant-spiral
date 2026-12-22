import RectXYStartup.Cost

/-!
Scan the four base sides backward, certifying every predecessor tree
at each corner phase. The terminal counts also give sufficient margin
for all interior phases of every enlarged lane.
-/
namespace RectXY.Startup
open Ant Corner Quarter SmallSeed SmallSeed.Buffer Suffix RectXY.Optimal
set_option Elab.async false
set_option maxHeartbeats 1500000
attribute [local irreducible] seed lap word A B V grid start1 referenceMask

def All (c : Quarter) (p : Pose) (w : Word) (Y : Finset Cell) :=
  735 ≤ Y.card ∧ ∀ j ≤ w.length, Uniform 1462 c (stop p (w.take j)) (stage p w Y j) 0

private def scan (c : Quarter) : Pose → Word → Nat → Nat → Option (Nat × Nat)
  | _, [], m, n => if 735 ≤ n then some (m,n) else none
  | p, b :: w, m, n =>
    match scan c (advance p b) w m n with
    | none => none
    | some (u,v) =>
      let r := revise p.1 b u v
      if inside p.1 = true ∧ tree 1462 c 16 p r.1 r.2 0 = true then some r else none

private theorem scan_sound {c : Quarter} {p : Pose} {w : Word} {m n : Nat} {r : Nat × Nat}
    (count : (cells m).card = n) (h : scan c p w m n = some r) :
    cells r.1 = need p w (cells m) ∧ (cells r.1).card = r.2 ∧ All c p w (cells m) := by
  induction w generalizing p r with
  | nil =>
    rw [scan] at h
    split at h
    · rename_i enough
      obtain rfl := Option.some.inj h
      refine ⟨rfl,count,by omega,?_⟩
      intro j hj
      have e : j = 0 := by simpa using hj
      subst j
      intro d k X lift
      apply Cost.large
      have size : X.card = (cells m).card + 16*(d+k) := lift.2
      omega
    · cases h
  | cons b w ih =>
    rw [scan] at h
    cases tail : scan c (advance p b) w m n with
    | none => rw [tail] at h; cases h
    | some pair =>
      obtain ⟨u,v⟩ := pair
      obtain ⟨eq,cnt,big,good⟩ := ih tail
      rw [tail] at h
      change (if inside p.1 = true ∧ tree 1462 c 16 p (revise p.1 b u v).1 (revise p.1 b u v).2 0 = true
        then some (revise p.1 b u v) else none) = some r at h
      split at h
      · rename_i bounds
        obtain rfl := Option.some.inj h
        obtain ⟨rev,num⟩ := revise_spec bounds.1 b cnt
        rw [eq] at rev
        refine ⟨rev,num,big,?_⟩
        intro j hj
        cases j with
        | zero =>
          have ok := tree_sound num bounds.2
          rw [rev] at ok
          exact ok
        | succ j => exact good j (Nat.le_of_succ_le_succ hj)
      · cases h

private def sample : Quarter → Word
  | .ne => longData
  | _ => shortData

private def path (c : Quarter) := sample c ++ copies laneData (count c 0)

private def check : List Quarter → Nat → Nat → Bool
  | [], _, _ => true
  | c::cs, m, n =>
    match scan c (entry c 0) (path c) m n with
    | none => false
    | some (b,u) => check cs b u

def Sequence : List Quarter → Finset Cell → Prop
  | [], _ => True
  | c::cs, X => All c (entry c 0) (side c 0) X ∧ Sequence cs (End c X)

private theorem all_sound {cs : List Quarter} {m n : Nat}
    (count : (cells m).card = n) (h : check cs m n = true) : Sequence cs (cells m) := by
  induction cs generalizing m n with
  | nil => exact True.intro
  | cons c cs ih =>
    have eq : path c = side c 0 := by
      cases c <;> simp [path,sample,side,block,lane,measured.1,measured.2.1,measured.2.2]
    rw [check,eq] at h
    cases pass : scan c (entry c 0) (side c 0) m n with
    | none => rw [pass] at h; cases h
    | some pair =>
      obtain ⟨b,u⟩ := pair
      obtain ⟨result,cnt,ok⟩ := scan_sound count pass
      rw [pass] at h
      change cells b = End c (cells m) at result
      refine ⟨ok,?_⟩
      rw [← result]
      exact ih cnt h

set_option maxHeartbeats 500000000
set_option maxRecDepth 100000

private theorem confirmed :
    check [.ne,.se,.sw,.nw] start1 773 = true := by decide +kernel

theorem tested : Sequence [.ne,.se,.sw,.nw] (Family.marks 1 1) := by
  rw [← set1]
  exact all_sound size1 confirmed

#print axioms tested

end RectXY.Startup
