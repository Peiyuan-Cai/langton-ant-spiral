import Suffix.Phase89

/-!
A second equality case. Erase the black cell (-16,39) and start there,
facing east. The two extra right turns lead to the phase-89 pose, with
one additional black site (-16,38) lying outside all subsequent reads.
Only six more sites are needed in the guard after projecting that site.
-/
namespace SmallSeed.PhaseRR
open Ant Corner Buffer
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

def candidate : Data :=
  let d := Phase89.candidate
  { d with
    input := d.input.erase (-16,39)
    start := ⟨(-16,39),1⟩
    delay := 2401
    before := toggle d.before (-16,39)
    after := put d.after (-16,38)
    defects := put d.defects (-16,38)
    guard := d.guard ||| (pack [(-14,36),(-12,34),(-10,32),(-8,30),(-6,28),(-4,26)]).1 }

theorem verified : Checks candidate where
  fits := by decide +kernel
  encoded := by decide +kernel
  distinct := by decide +kernel
  replay := by decide +kernel
  refReplay := Phase89.verified.refReplay
  united := by decide +kernel
  projected := by decide +kernel
  closed := by decide +kernel
  clear := by decide +kernel

theorem cardinality : candidate.board.card = 730 := verified.card

theorem synchronized (t : Nat) :
    turn (run candidate.board (2401 + t)) = turn (run seed (2488 + t)) :=
  verified.turns t

end SmallSeed.PhaseRR
