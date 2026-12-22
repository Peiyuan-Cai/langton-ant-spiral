import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-1, 21), (0, 1)) ant1Board ant1Pending =
    some (((9, 3), (0, 1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=11028) (d:=0)
  decide +kernel

theorem ant6 : drive 2048 ((7, -9), (0, 1)) ant5Board ant5Pending =
    some (((-23, 11), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=7166) (d:=0)
  decide +kernel

theorem ant8 : drive 658 ((24, -8), (0, -1)) ant7Board ant7Pending =
    some (((-7, 29), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=7312) (d:=2)
  decide +kernel

end RecordSeed
