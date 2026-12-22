import DeepSeed.Input

namespace DeepSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-18, -15), (-1, 0)) ant2Board ant2Pending =
    some (((24, -23), (-1, 0)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=6367) (d:=3)
  decide +kernel

theorem ant9 : drive 2048 ((-6, -25), (1, 0)) ant8Board ant8Pending =
    some (((-26, -27), (1, 0)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=5089) (d:=1)
  decide +kernel

theorem ant5 : drive 246 ((-3, -18), (-1, 0)) ant4Board ant4Pending =
    some (((10, -25), (1, 0)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=5995) (d:=3)
  decide +kernel

end DeepSeed
