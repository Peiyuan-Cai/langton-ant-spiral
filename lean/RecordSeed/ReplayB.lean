import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-4, -7), (1, 0)) ant0Board ant0Pending =
    some (((4, 1), (1, 0)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=7413) (d:=1)
  decide +kernel

theorem ant7 : drive 2048 ((-22, 9), (-1, 0)) ant6Board ant6Pending =
    some (((-24, 15), (1, 0)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=9459) (d:=3)
  decide +kernel

theorem ant6 : drive 1578 ((-3, -20), (-1, 0)) ant5Board ant5Pending =
    some (((-22, 9), (-1, 0)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=5737) (d:=3)
  decide +kernel

end RecordSeed
