import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-7, 11), (0, 1)) ant0Board ant0Pending =
    some (((-1, 21), (0, 1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=9732) (d:=0)
  decide +kernel

theorem ant5 : drive 2048 ((27, 33), (0, -1)) ant4Board ant4Pending =
    some (((7, -9), (0, 1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=12604) (d:=2)
  decide +kernel

theorem ant7 : drive 1390 ((-23, 11), (0, 1)) ant6Board ant6Pending =
    some (((24, -8), (0, -1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=9716) (d:=0)
  decide +kernel

end RecordSeed
