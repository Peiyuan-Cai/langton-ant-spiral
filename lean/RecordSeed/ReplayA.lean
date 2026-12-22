import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-7, 11), (0, 1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8468) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((15, 5), (0, 1)) ant3Board ant3Pending =
    some (((27, 33), (0, -1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=8980) (d:=0)
  decide +kernel

theorem ant10 : drive 2048 ((17, 37), (0, 1)) ant9Board ant9Pending =
    some (((37, 17), (0, 1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=13110) (d:=0)
  decide +kernel

end RecordSeed
