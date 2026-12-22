import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((-19, 11), (0, -1)) ant0Board ant0Pending =
    some (((19, -9), (0, 1)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=9720) (d:=2)
  decide +kernel

theorem ant5 : drive 2048 ((-15, -25), (0, -1)) ant4Board ant4Pending =
    some (((-15, -11), (0, -1)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=5080) (d:=2)
  decide +kernel

theorem ant11 : drive 2048 ((-31, -17), (0, 1)) ant10Board ant10Pending =
    some (((-31, 39), (0, -1)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=6096) (d:=0)
  decide +kernel

theorem ant10 : drive 1446 ((28, -4), (0, -1)) ant9Board ant9Pending =
    some (((-31, -17), (0, 1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=7832) (d:=2)
  decide +kernel

end RecordSeed
