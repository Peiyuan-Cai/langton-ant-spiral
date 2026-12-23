import EastSeed.Input

namespace EastSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-2, 17), (1, 0)) ant2Board ant2Pending =
    some (((-10, 3), (1, 0)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=10511) (d:=1)
  decide +kernel

theorem ant9 : drive 2048 ((-22, -25), (1, 0)) ant8Board ant8Pending =
    some (((-38, -21), (-1, 0)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=5073) (d:=1)
  decide +kernel

theorem ant5 : drive 940 ((14, 1), (-1, 0)) ant4Board ant4Pending =
    some (((-20, -5), (-1, 0)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=8463) (d:=3)
  decide +kernel

end EastSeed
