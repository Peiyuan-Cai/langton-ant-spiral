import EastSeed.Input

namespace EastSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-2, -7), (-1, 0)) ant1Board ant1Pending =
    some (((-2, 17), (1, 0)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=7415) (d:=3)
  decide +kernel

theorem ant8 : drive 2048 ((-18, -25), (-1, 0)) ant7Board ant7Pending =
    some (((-22, -25), (1, 0)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=5077) (d:=3)
  decide +kernel

theorem ant4 : drive 1108 ((-10, 3), (1, 0)) ant3Board ant3Pending =
    some (((14, 1), (-1, 0)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=8697) (d:=1)
  decide +kernel

end EastSeed
