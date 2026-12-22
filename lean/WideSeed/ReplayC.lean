import WideSeed.Input

namespace WideSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((21, 25), (0, 1)) ant1Board ant1Pending =
    some (((1, 5), (0, -1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=11566) (d:=0)
  decide +kernel

theorem ant6 : drive 2048 ((-25, 3), (0, 1)) ant5Board ant5Pending =
    some (((19, 3), (0, -1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=8682) (d:=0)
  decide +kernel

theorem ant8 : drive 1826 ((-15, 19), (0, 1)) ant7Board ant7Pending =
    some (((26, -8), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=10756) (d:=0)
  decide +kernel

end WideSeed
