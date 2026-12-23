import RectXY
import SmallSeed.Fast

/-!
Connect the checked finite run to the unbounded rectangular proof.
The Data.refEnd field here is the preimage of the 741 reference marks.
-/
namespace RectXY
open Ant Corner SmallSeed SmallSeed.Buffer

structure Certificate (d : Data) (x : Nat) : Prop where
  fits : d.input.all inside = true
  encoded : (pack d.input).1 = d.before
  distinct : (pack d.input).2 = d.input.length
  replay : drive d.delay d.start.beginPose d.before d.before =
    some (d.arrival, d.after, d.unread)
  correct : d.arrival = target x d.lapNo
  guard : RectXY.Checks x d.lapNo d.after d.refEnd d.defects d.guard

variable {d : Data} {x : Nat}

theorem Certificate.card (h : Certificate d x) : d.board.card = d.input.length := by
  have i : Function.Injective (fun z => physical (d.start.tr z)) :=
    fun _ _ g => d.start.inj (physical_inj g)
  exact (Finset.card_image_of_injective _ i).trans
    ((pack_spec _ h.fits).2.symm.trans h.distinct)

theorem Certificate.initial (h : Certificate d x) :
    Fits d.board d.start 0 d.start.beginPose d.before := by
  refine ⟨(initial_pose _).trans d.start.start.symm,?_⟩
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [colors,run,decide_eq_true_eq,Data.board,Finset.mem_image,List.mem_toFinset]
  rw [← h.encoded,(pack_spec _ h.fits).1]
  constructor
  · rintro ⟨q,hq,eq⟩
    exact d.start.inj (physical_inj eq) ▸ hq
  · exact fun hz => ⟨z,hz,rfl⟩

theorem Certificate.origin_color (h : Certificate d x) :
    decide ((0,0) ∈ d.board) = bit d.before d.start.point := by
  have eq : d.start.tr d.start.point = origin.1 := congrArg Prod.fst d.start.start
  have col := h.initial.2 d.start.point
  rw [eq] at col
  exact col

theorem Certificate.joined (h : Certificate d x) :
    Joined d.board d.start d.delay x d.lapNo := by
  have fit := (drive_sound h.replay h.initial).1
  rw [Nat.zero_add,h.correct] at fit
  exact joined_of_fit fit (safe_of_checks h.guard)

#print axioms Certificate.joined
end RectXY
