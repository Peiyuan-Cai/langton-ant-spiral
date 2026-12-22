import TallSeed.Input

namespace TallSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-7, 21), (0, 1)) ant0Board ant0Pending =
    some (((15, -19), (0, 1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=11022) (d:=0)
  decide +kernel

theorem ant5 : drive 2048 ((-9, 33), (0, 1)) ant4Board ant4Pending =
    some (((13, -9), (0, 1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=12568) (d:=0)
  decide +kernel

theorem ant11 : drive 2048 ((27, -39), (0, -1)) ant10Board ant10Pending =
    some (((-37, -33), (0, -1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=3316) (d:=2)
  decide +kernel

end TallSeed
