import WideSeed.Input

namespace WideSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-9, 9), (0, -1)) ant0Board ant0Pending =
    some (((21, 25), (0, 1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=9472) (d:=2)
  decide +kernel

theorem ant5 : drive 2048 ((-11, -5), (0, -1)) ant4Board ant4Pending =
    some (((-25, 3), (0, 1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=7664) (d:=2)
  decide +kernel

theorem ant11 : drive 2048 ((3, -29), (0, -1)) ant10Board ant10Pending =
    some (((-37, -19), (0, 1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=4582) (d:=2)
  decide +kernel

end WideSeed
