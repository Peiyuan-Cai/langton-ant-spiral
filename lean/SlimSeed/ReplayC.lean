import SlimSeed.Input

namespace SlimSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-12, 18), (0, -1)) ant1Board ant1Pending =
    some (((-6, -6), (0, -1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=10630) (d:=2)
  decide +kernel

theorem ant8 : drive 2048 ((-20, -12), (0, 1)) ant7Board ant7Pending =
    some (((-22, 16), (0, 1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=6752) (d:=0)
  decide +kernel

theorem ant7 : drive 1641 ((6, -17), (1, 0)) ant6Board ant6Pending =
    some (((-20, -12), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=6133) (d:=1)
  decide +kernel

end SlimSeed
