import NarrowSeed.Input

namespace NarrowSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-8, 8), (0, -1)) ant0Board ant0Pending =
    some (((-14, 20), (0, -1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=9344) (d:=2)
  decide +kernel

theorem ant5 : drive 2048 ((-28, -22), (0, 1)) ant4Board ant4Pending =
    some (((-14, 2), (0, 1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=5454) (d:=0)
  decide +kernel

theorem ant7 : drive 1523 ((-1, -24), (-1, 0)) ant6Board ant6Pending =
    some (((-22, 42), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=5223) (d:=3)
  decide +kernel

end NarrowSeed
