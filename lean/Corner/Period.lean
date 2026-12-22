import Corner.Induction

/-! Page 10. Locate the two offsets on a single lap, then subdivide
the 32P-step gap. -/
namespace Corner
open Ant Quarter

attribute [local irreducible] B V A record seed lap a

/-- Consecutive runs of the same connector concatenate by addition. -/
theorem split_run (u : Word) (m n : Nat) :
    copies u (m+n) = copies u m ++ copies u n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => simp only [Nat.succ_add,copies,ih,List.append_assoc]

def beforeLast (k P : Nat) := B ++ copies V ((11+k)-P)
def restLap (k : Nat) :=
  copies V (9+k) ++ (B ++ copies V (9+k)) ++ (A ++ copies V (9+k))

/-- Split just before the last P copies in the west, then at the
southwest corner. No later occurrence of B is needed. -/
theorem split_lap (k P : Nat) (h : P ≤ 11+k) :
    lap k = beforeLast k P ++ copies V P ++ B ++ restLap k := by
  have e : copies V (11+k) = copies V ((11+k)-P) ++ copies V P := by
    rw [← split_run,Nat.sub_add_cancel h]
  rw [lap,four,e,beforeLast,restLap]
  simp only [List.append_assoc]

private theorem sixteenth (k : Nat) (u v w : Word) (e : lap k = u ++ v ++ w)
    (h : 15 < v.length) :
    (v.map letter)[15]? = some (a (clock k + u.length + 15)) := by
  have span' : u.length + 15 < (lap k).length := by
    rw [e,List.length_append,List.length_append]
    omega
  have here := (walk k (u.length+15) span').2
  rw [e,List.getElem?_map,List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,← Nat.add_assoc] at here
  rw [List.getElem?_map]
  exact here

def firstL (k P : Nat) := clock k + (beforeLast k P).length + 15

/-- The two zero-based offsets 15 on page 10 both lie in this lap.
The first is in V and the second in B, exactly 32P steps later. -/
theorem endpoints (k P : Nat) (p : 0 < P) (h : P ≤ 11+k) :
    clock k ≤ firstL k P ∧ firstL k P + 32*P < clock (k+1) ∧
    a (firstL k P) = 'L' ∧ a (firstL k P + 32*P) = 'R' := by
  have e := split_lap k P h
  obtain ⟨b,_,v,_,_,l,r⟩ := lengths_letters
  have front : lap k = beforeLast k P ++ V ++ (copies V (P-1) ++ B ++ restLap k) := by
    have split : copies V P = V ++ copies V (P-1) := by
      cases P with
      | zero => omega
      | succ n => rfl
    rw [e,split]
    simp only [List.append_assoc]
  have leftAt := sixteenth k _ V _ front (by omega)
  have rightAt := sixteenth k _ B _ e (by omega)
  rw [r,List.length_append,span] at rightAt
  rw [l] at leftAt
  unfold firstL
  refine ⟨by omega,?_,(Option.some.inj leftAt).symm,?_⟩
  · rw [tick,e,List.length_append,List.length_append,List.length_append,span,b]
    omega
  · rw [show clock k + (beforeLast k P).length + 15 + 32*P =
        clock k + ((beforeLast k P).length + 32*P) + 15 by omega]
    exact (Option.some.inj rightAt).symm

/-- If the endpoint letters differ then at least one consecutive
pair in this list of equally spaced marks differs. -/
theorem intervals (u : Nat → Char) (s P n : Nat) (h : u s ≠ u (s+n*P)) :
    ∃ i : Nat, i < n ∧ u (s+i*P) ≠ u (s+i*P+P) := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    by_cases g : u s = u (s+n*P)
    · refine ⟨n,Nat.lt_succ_self _,?_⟩
      rw [Nat.succ_mul,← Nat.add_assoc] at h
      exact fun e => h (g.trans e)
    · obtain ⟨i,hi,m⟩ := ih g
      exact ⟨i,Nat.lt_succ_of_lt hi,m⟩

/-- On every sufficiently late lap one of the 32 intervals of
length P witnesses a mismatch, and both ends are in that lap. -/
theorem within_lap (k P : Nat) (p : 0 < P) (h : P ≤ 11+k) :
    ∃ t : Nat, clock k ≤ t ∧ t+P < clock (k+1) ∧ a t ≠ a (t+P) := by
  obtain ⟨lo,hi,l,r⟩ := endpoints k P p h
  have diff : a (firstL k P) ≠ a (firstL k P+32*P) := by rw [l,r]; decide
  obtain ⟨i,b,g⟩ := intervals a (firstL k P) P 32 diff
  have e := Nat.mul_le_mul_right P (show i+1 ≤ 32 from b)
  rw [Nat.succ_mul] at e
  exact ⟨firstL k P+i*P,by omega,by omega,g⟩

/-- For every T ≥ 0 and P > 0 there is a t ≥ T with a(t) ≠ a(t+P). -/
theorem aperiodic (T P : Nat) (p : 0 < P) :
    ∃ t : Nat, T ≤ t ∧ a t ≠ a (t+P) := by
  obtain ⟨t,lo,_,neq⟩ := within_lap (T+P) P p (by omega)
  have h := time_ge (T+P)
  exact ⟨t,by omega,neq⟩

#print axioms split_run
#print axioms split_lap
#print axioms endpoints
#print axioms intervals
#print axioms within_lap
#print axioms aperiodic
end Corner
