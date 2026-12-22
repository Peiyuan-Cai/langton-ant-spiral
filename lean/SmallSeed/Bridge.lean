import SmallSeed.Buffer

/-!
A certificate for finite seeds that merge with Gundersen's spiral.

The prefix evaluator and one-step algebra follow Benjamin Gundersen's work.
The closed set and coupling argument adapt Ryo Morihara's Spiral385x17542.
Both upstream codes are MIT-licensed. See the accompanying notices.

The data below are arbitrary. The generic proof uses no closed seed computation.
The reference proof and its exact definition of `Ant.run` are imported above.
-/
namespace SmallSeed
open Ant Corner Buffer Corner.Quarter
set_option maxHeartbeats 2000000
attribute [local irreducible] referenceMask seed lap firstData

/-- Initial pose in the paper's coordinates. North, east, south, west are 0,1,2,3. -/
structure Start where
  point : Cell
  heading : Fin 4

namespace Start

def beginPose (s : Start) : Pose := (s.point, e s.heading)

/-- Counterclockwise quarter turns send the initial direction to north. -/
def rot (s : Start) (v : Cell) : Cell :=
  match s.heading with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)

/-- In Corner's coordinates the physical origin is (-8,40). -/
def tr (s : Start) (z : Cell) : Cell :=
  let v := s.rot (z.1 - s.point.1, z.2 - s.point.2)
  (v.1 - 8, v.2 + 40)

def frame (s : Start) (p : Pose) : Pose := (s.tr p.1, s.rot p.2)

private theorem four : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide +kernel

theorem inj (s : Start) : Function.Injective s.tr := by
  intro p q h
  rcases s with ⟨z,d⟩
  rcases four d with rfl | rfl | rfl | rfl <;>
    simp [tr,rot,Prod.mk.injEq] at h <;> apply Prod.ext <;> omega

theorem motion (s : Start) (p : Pose) (b : Bool) :
    advance (s.frame p) b = s.frame (advance p b) := by
  rcases s with ⟨z,d⟩
  rcases four d with rfl | rfl | rfl | rfl <;> cases b <;>
    simp [advance,frame,tr,rot,spin,Prod.ext_iff] <;> omega

theorem start (s : Start) : s.frame s.beginPose = origin := by
  rcases s with ⟨z,d⟩
  rcases four d with rfl | rfl | rfl | rfl <;>
    simp [beginPose,e,frame,tr,rot,origin]

end Start

/-- Clear a pending mark the first time its site is read. This auxiliary
accounting does not affect colors or positions. -/
def seen (u : Nat) (q : Cell) := if bit u q then toggle u q else u

theorem keep_or_hit {u : Nat} {q z : Cell} (hq : inside q = true) (hz : bit u z = true) :
    bit (seen u q) z = true ∨ q = z := by
  by_cases e : q = z
  · exact Or.inr e
  · left
    unfold seen
    split
    · rw [toggle_bit _ hq]
      simp [Corner.flip,e,hz]
    · exact hz

/-- Return none on any out-of-bounds read. A successful result is
interpreted on the full infinite lattice by `drive_sound`. -/
def drive : Nat → Pose → Nat → Nat → Option (Pose × Nat × Nat)
  | 0, p, m, u => some (p,m,u)
  | n+1, p, m, u => if inside p.1 then
      drive n (advance p (bit m p.1)) (toggle m p.1) (seen u p.1) else none

/-- Split the kernel work into short replays. Each boundary must match the
complete pose, black set and pending marks of the next segment. -/
theorem chain {n k : Nat} {p q r : Pose} {m b c u v w : Nat}
    (left : drive n p m u = some (q,b,v)) (right : drive k q b v = some (r,c,w)) :
    drive (n+k) p m u = some (r,c,w) := by
  induction n generalizing p m u with
  | zero =>
    rw [drive,Option.some.injEq,Prod.mk.injEq] at left
    obtain ⟨rfl,rest⟩ := left
    rw [Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    rw [Nat.zero_add]
    exact right
  | succ n ih =>
    rw [drive] at left
    split at left
    · rename_i hp
      rw [Nat.succ_add,drive,if_pos hp]
      exact ih left
    · cases left

/-- Reference start. With this normalization the paper frame stays fixed. -/
def refStart : Start := ⟨(-8,40),0⟩

@[simp] theorem ref_tr (z : Cell) : refStart.tr z = z := by
  simp [refStart,Start.tr,Start.rot,Prod.ext_iff]

@[simp] theorem ref_frame (p : Pose) : refStart.frame p = p := by
  rw [Start.frame,ref_tr]
  rfl

/-- Reduce a visit on lap j+k to a visit on lap j. -/
def rewind : Nat → Cell → Cell
  | 0, z => z
  | k+1, z => rewind k (f z)

theorem compare_many (j k : Nat) (z : Cell) :
    T (j+k) z = T j (rewind k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,comparison,ih,rewind]

private theorem clock_mono {i j : Nat} (h : i ≤ j) : clock i ≤ clock j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tick]; omega

/-- Data in the paper's frame. `input` contains all and only the black cells. -/
structure Data where
  input : List Cell
  start : Start
  delay : Nat
  before : Nat
  after : Nat
  unread : Nat
  lapNo : Nat
  arrival : Pose
  refEnd : Nat
  defects : Nat
  guard : Nat

def Data.board (d : Data) : Finset Cell :=
  d.input.toFinset.image (fun z => physical (d.start.tr z))

/-- The two states are compared at reference lap k. The discrepancy mask may
overapproximate their differences. Only its k-step image must lie in the closed
guard, which must avoid all of lap 0. This allows sites read before lap k. -/
structure Checks (d : Data) : Prop where
  fits : d.input.all inside = true
  encoded : (pack d.input).1 = d.before
  distinct : (pack d.input).2 = d.input.length
  replay : drive d.delay d.start.beginPose d.before d.before = some (d.arrival, d.after, d.unread)
  refReplay : drive (clock d.lapNo) origin referenceMask 0 = some (d.arrival, d.refEnd, 0)
  united : d.after ||| d.defects = d.refEnd ||| d.defects
  projected : (sites d.defects).all (fun z => bit d.guard (rewind d.lapNo z)) = true
  closed : (sites d.guard).all (fun z => bit d.guard (f z)) = true
  clear : allAt (fun z => !(bit d.guard z)) origin firstData = true

variable {d : Data}

theorem Checks.card (h : Checks d) : d.board.card = d.input.length := by
  have i : Function.Injective (fun z => physical (d.start.tr z)) :=
    fun _ _ g => d.start.inj (physical_inj g)
  exact (Finset.card_image_of_injective _ i).trans
    ((pack_spec _ h.fits).2.symm.trans h.distinct)

def Fits (b : Finset Cell) (s : Start) (t : Nat) (p : Pose) (m : Nat) :=
  pose (run b t) = s.frame p ∧ ∀ z, colors (run b t) (s.tr z) = bit m z

theorem ref_initial : Fits seed refStart 0 origin referenceMask := by
  refine ⟨(initial_pose _).trans (ref_frame _).symm,?_⟩
  intro z
  rw [ref_tr,reference_color]

theorem Checks.initial (h : Checks d) : Fits d.board d.start 0 d.start.beginPose d.before := by
  refine ⟨(initial_pose _).trans d.start.start.symm,?_⟩
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [colors,run,decide_eq_true_eq,Data.board,Finset.mem_image,List.mem_toFinset]
  rw [← h.encoded,(pack_spec _ h.fits).1]
  constructor
  · rintro ⟨q,hq,eq⟩
    exact d.start.inj (physical_inj eq) ▸ hq
  · exact fun hz => ⟨z,hz,rfl⟩

theorem Checks.origin_color (h : Checks d) :
    decide ((0,0) ∈ d.board) = bit d.before d.start.point := by
  have eq : d.start.tr d.start.point = origin.1 := congrArg Prod.fst d.start.start
  have col := h.initial.2 d.start.point
  rw [eq] at col
  exact col

theorem drive_sound {B₀ : Finset Cell} {s : Start} {n : Nat} {p q : Pose} {m b u v : Nat}
    (pass : drive n p m u = some (q,b,v))
    {t : Nat} (fits : Fits B₀ s t p m) :
    Fits B₀ s (t+n) q b ∧ ∀ z, bit u z = true →
      bit v z = true ∨ ∃ j < t+n, (pose (run B₀ j)).1 = s.tr z := by
  induction n generalizing t p m u with
  | zero =>
    rw [drive,Option.some.injEq,Prod.mk.injEq] at pass
    obtain ⟨rfl,rest⟩ := pass
    rw [Prod.mk.injEq] at rest
    obtain ⟨rfl,rfl⟩ := rest
    exact ⟨fits,fun _ hz => Or.inl hz⟩
  | succ n ih =>
    rw [drive] at pass
    split at pass
    · rename_i hp
      have first : colors (run B₀ t) (pose (run B₀ t)).1 = bit m p.1 := by
        rw [fits.1]
        exact fits.2 _
      obtain ⟨_,hpos,hcol⟩ := one_step _ first
      have moved : Fits B₀ s (t+1) (advance p (bit m p.1)) (toggle m p.1) := by
        constructor
        · rw [run,hpos,fits.1,Start.motion]
        · intro z
          rw [run,hcol,fits.1,toggle_bit _ hp]
          have eq : (s.frame p).1 = s.tr z ↔ p.1 = z := s.inj.eq_iff
          simp only [Corner.flip,eq,fits.2]
      obtain ⟨ok,remaining⟩ := ih pass moved
      rw [Nat.add_succ,← Nat.succ_add]
      refine ⟨ok,?_⟩
      intro z hz
      rcases keep_or_hit hp hz with old | hit
      · exact remaining z old
      · refine Or.inr ⟨t,by omega,?_⟩
        rw [fits.1,← hit]
        rfl
    · cases pass

theorem Checks.joined (h : Checks d) :
    Fits d.board d.start d.delay d.arrival d.after := by
  simpa only [Nat.zero_add] using (drive_sound h.replay h.initial).1

theorem Checks.reference (h : Checks d) :
    Fits seed refStart (clock d.lapNo) d.arrival d.refEnd := by
  simpa only [Nat.zero_add] using (drive_sound h.refReplay ref_initial).1

/-- Each iteration of f reduces the lap index by one. -/
theorem Checks.miss (h : Checks d) (k : Nat) (z : Cell)
    (b : bit d.guard z = true) : T k z = [] := by
  induction k generalizing z with
  | zero =>
    rw [T,reconstructed,show entry nw 0 = origin from rfl]
    apply Classical.byContradiction
    intro ne
    have g := checked h.clear z ne
    rw [b] at g
    contradiction
  | succ k ih =>
    rw [comparison]
    exact ih _ (List.all_eq_true.mp h.closed z ((sites_spec _ _).mpr b))

private theorem readHere (p : Pose) (u : Word) (j : Nat) (hj : j < u.length) :
    history (stop p (u.take j)).1 p u ≠ [] := by
  induction u generalizing p j with
  | nil => simp at hj
  | cons b u ih =>
    cases j with
    | zero => simp [history,stop]
    | succ j =>
      simp only [List.take_succ_cons,stop,history]
      split
      · exact List.cons_ne_nil _ _
      · exact ih _ j (Nat.lt_of_succ_lt_succ hj)

/-- Discrepancies may be hit on early laps, but none is hit after synchronization. -/
theorem Checks.safe (h : Checks d) (t : Nat) :
    bit d.defects (pose (run seed (clock d.lapNo+t))).1 ≠ true := by
  obtain ⟨i,j,eq,hj⟩ := covers (clock d.lapNo+t)
  have ge : d.lapNo ≤ i := by
    by_contra lt
    have mono := clock_mono (show i+1 ≤ d.lapNo by omega)
    rw [tick] at mono
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ge
  have never (z : Cell) (b : bit d.defects z = true) : T i z = [] := by
    rw [hr,Nat.add_comm,compare_many]
    exact h.miss r _ (List.all_eq_true.mp h.projected z ((sites_spec _ _).mpr b))
  rw [eq,(walk i j hj).1]
  intro b
  exact readHere _ _ _ hj (never _ b)

/-- Equality at all times from the join, after a single fixed pose transformation.
The agreement of colors holds on the *whole* lattice off the discrepancy mask. -/
def Agree (d : Data) (t : Nat) : Prop :=
  pose (run d.board (d.delay+t)) = d.start.frame (pose (run seed (clock d.lapNo+t))) ∧
  ∀ z, bit d.defects z ≠ true →
    colors (run d.board (d.delay+t)) (d.start.tr z) = colors (run seed (clock d.lapNo+t)) z

theorem Checks.merge (h : Checks d) : Agree d 0 := by
  constructor
  · rw [Nat.add_zero,Nat.add_zero,h.joined.1,h.reference.1,ref_frame]
  · intro z hz
    have rz := h.reference.2 z
    rw [ref_tr] at rz
    rw [Nat.add_zero,Nat.add_zero,h.joined.2,rz]
    apply Bool.eq_iff_iff.mpr
    have e := bit_union d.after d.defects z
    rw [h.united,bit_union] at e
    exact ⟨fun g => (e.mpr (Or.inl g)).resolve_right hz,
      fun g => (e.mp (Or.inl g)).resolve_right hz⟩

theorem Checks.next (h : Checks d) (t : Nat) (g : Agree d t) :
    turn (run d.board (d.delay+t)) = turn (run seed (clock d.lapNo+t)) ∧
    Agree d (t+1) := by
  have here : colors (run d.board (d.delay+t)) (pose (run d.board (d.delay+t))).1 =
      colors (run seed (clock d.lapNo+t)) (pose (run seed (clock d.lapNo+t))).1 := by
    rw [g.1]
    exact g.2 _ (h.safe t)
  obtain ⟨a,b,c⟩ := one_step _ here
  obtain ⟨u,v,w⟩ := one_step (run seed (clock d.lapNo+t))
    (b:=colors (run seed (clock d.lapNo+t)) (pose (run seed (clock d.lapNo+t))).1) rfl
  have moveA : run d.board (d.delay+(t+1)) = step (run d.board (d.delay+t)) := rfl
  have moveR : run seed (clock d.lapNo+(t+1)) = step (run seed (clock d.lapNo+t)) := rfl
  refine ⟨a.trans u.symm,?_,?_⟩
  · rw [moveA,moveR,v,b,g.1,Start.motion]
  · intro z hz
    rw [moveA,moveR,c,w,g.1]
    have eq : (d.start.frame (pose (run seed (clock d.lapNo+t)))).1 = d.start.tr z ↔
        (pose (run seed (clock d.lapNo+t))).1 = z := d.start.inj.eq_iff
    simp only [Corner.flip,eq,g.2 z hz]

theorem Checks.sync (h : Checks d) (t : Nat) : Agree d t := by
  induction t with
  | zero => exact h.merge
  | succ t ih => exact (h.next t ih).2

theorem Checks.turns (h : Checks d) (t : Nat) :
    turn (run d.board (d.delay+t)) = turn (run seed (clock d.lapNo+t)) :=
  (h.next t (h.sync t)).1

theorem Checks.nonperiodic (h : Checks d) (T P : Nat) (hp : 0 < P) :
    ∃ t ≥ T, turn (run d.board t) ≠ turn (run d.board (t+P)) := by
  obtain ⟨s,hs,ne⟩ := Ant.theorem1.2.2.2 (clock d.lapNo + T) P hp
  let t := s - clock d.lapNo
  have join : clock d.lapNo + t = s := by unfold t; omega
  refine ⟨d.delay+t,by omega,?_⟩
  rw [Nat.add_assoc,h.turns,h.turns,← Nat.add_assoc,join]
  exact ne

/-- Exactly the fixed-board negation from Challenge.lean. -/
theorem Checks.not_highway (h : Checks d) :
    ¬ ∃ T r : Nat, r < 104 ∧ ∀ j : Nat, w[(r+j)%104]? = some (turn (run d.board (T+j))) := by
  rintro ⟨T,r,_,all⟩
  obtain ⟨j,ne⟩ := fails_of_mismatch (B₀:=d.board)
    (fun t => h.nonperiodic t 104 (by decide)) T r
  exact ne (all j)

end SmallSeed
