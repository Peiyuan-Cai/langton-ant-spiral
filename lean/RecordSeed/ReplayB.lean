import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-17, 17), (0, -1)) ant0Board ant0Pending =
    some (((-3, -17), (0, -1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=10496) (d:=2)
  decide +kernel

theorem ant5 : drive 2048 ((-33, -19), (0, 1)) ant4Board ant4Pending =
    some (((-27, 3), (0, -1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=5836) (d:=0)
  decide +kernel

theorem ant11 : drive 2048 ((39, 33), (0, -1)) ant10Board ant10Pending =
    some (((31, -33), (0, -1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=12616) (d:=2)
  decide +kernel

theorem ref2 : drive 2048 ((32, -32), (0, -1)) ref1Board ref1Pending =
    some (((-30, -34), (0, -1)), ref2Board, ref2Pending) := by
  apply Fast.sound (p:=4224) (d:=2)
  decide +kernel

end RecordSeed
