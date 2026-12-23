import NarrowSeed.Input

namespace NarrowSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-20, 32), (0, -1)) ant2Board ant2Pending =
    some (((-16, 8), (0, 1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=12428) (d:=2)
  decide +kernel

theorem ant9 : drive 2048 ((-10, 32), (0, -1)) ant8Board ant8Pending =
    some (((18, 38), (0, 1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=12438) (d:=2)
  decide +kernel

theorem ant6 : drive 525 ((-14, 2), (0, 1)) ant5Board ant5Pending =
    some (((-1, -24), (-1, 0)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=8564) (d:=0)
  decide +kernel

end NarrowSeed
