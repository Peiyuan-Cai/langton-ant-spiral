import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-15, 15), (0, 1)) ant0Board ant0Pending =
    some (((17, -13), (0, -1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=10240) (d:=0)
  decide +kernel

theorem ant5 : drive 2048 ((-23, 3), (0, 1)) ant4Board ant4Pending =
    some (((5, 33), (0, 1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=8684) (d:=0)
  decide +kernel

theorem ant11 : drive 2048 ((15, 37), (0, -1)) ant10Board ant10Pending =
    some (((31, -5), (0, 1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=13108) (d:=2)
  decide +kernel

theorem ref1 : drive 440 ((38, 32), (0, -1)) ref0Board ref0Pending =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=12486) (d:=2)
  decide +kernel

end RecordSeed
