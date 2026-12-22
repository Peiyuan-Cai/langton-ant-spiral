import FlatSeed.Input

namespace FlatSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-14, 7), (1, 0)) ant1Board ant1Pending =
    some (((16, -21), (1, 0)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=9209) (d:=1)
  decide +kernel

theorem ant8 : drive 2048 ((-14, 37), (1, 0)) ant7Board ant7Pending =
    some (((-12, 27), (-1, 0)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=13079) (d:=1)
  decide +kernel

theorem ant4 : drive 1198 ((24, 21), (1, 0)) ant3Board ant3Pending =
    some (((-3, -16), (-1, 0)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=11053) (d:=1)
  decide +kernel

end FlatSeed
