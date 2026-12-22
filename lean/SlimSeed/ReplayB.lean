import SlimSeed.Input

namespace SlimSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-10, 4), (0, -1)) ant0Board ant0Pending =
    some (((-12, 18), (0, -1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=8826) (d:=2)
  decide +kernel

theorem ant5 : drive 2048 ((-12, -22), (0, 1)) ant4Board ant4Pending =
    some (((-16, -10), (0, -1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=5470) (d:=0)
  decide +kernel

theorem ant11 : drive 2048 ((4, 40), (0, 1)) ant10Board ant10Pending =
    some (((34, 20), (0, 1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=13484) (d:=0)
  decide +kernel

end SlimSeed
