import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((4, 1), (1, 0)) ant1Board ant1Pending =
    some (((10, 23), (1, 0)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=8453) (d:=1)
  decide +kernel

theorem ant8 : drive 2048 ((-24, 15), (1, 0)) ant7Board ant7Pending =
    some (((-26, 27), (1, 0)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=10231) (d:=1)
  decide +kernel

theorem ant5 : drive 470 ((-12, 9), (1, 0)) ant4Board ant4Pending =
    some (((-3, -20), (-1, 0)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=9469) (d:=1)
  decide +kernel

end RecordSeed
