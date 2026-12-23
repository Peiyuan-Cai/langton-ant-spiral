import DeepSeed.Input

namespace DeepSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-2, -13), (1, 0)) ant0Board ant0Pending =
    some (((8, 9), (1, 0)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=6641) (d:=1)
  decide +kernel

theorem ant7 : drive 2048 ((-8, -7), (-1, 0)) ant6Board ant6Pending =
    some (((0, -23), (1, 0)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=7409) (d:=3)
  decide +kernel

theorem ant4 : drive 1802 ((24, -23), (-1, 0)) ant3Board ant3Pending =
    some (((-3, -18), (-1, 0)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=5377) (d:=3)
  decide +kernel

end DeepSeed
