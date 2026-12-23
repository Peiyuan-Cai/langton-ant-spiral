import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-4, -7), (1, 0)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8467) (d:=1)
  decide +kernel

theorem ant4 : drive 2048 ((-18, 21), (1, 0)) ant3Board ant3Pending =
    some (((-12, 9), (1, 0)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=11011) (d:=1)
  decide +kernel

theorem ant10 : drive 2048 ((-20, 43), (1, 0)) ant9Board ant9Pending =
    some (((12, 39), (-1, 0)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=13847) (d:=1)
  decide +kernel

end RecordSeed
