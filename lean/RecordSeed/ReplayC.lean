import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((19, -9), (0, 1)) ant1Board ant1Pending =
    some (((-15, -19), (0, 1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=7178) (d:=0)
  decide +kernel

theorem ant6 : drive 2048 ((-15, -11), (0, -1)) ant5Board ant5Pending =
    some (((1, 35), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=6886) (d:=2)
  decide +kernel

theorem ant12 : drive 2048 ((-31, 39), (0, -1)) ant11Board ant11Pending =
    some (((23, 43), (0, 1)), ant12Board, ant12Pending) := by
  apply Fast.sound (p:=13320) (d:=2)
  decide +kernel

theorem ref2 : drive 1008 ((32, -32), (0, -1)) ref1Board ref1Pending =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=4224) (d:=2)
  decide +kernel

end RecordSeed
