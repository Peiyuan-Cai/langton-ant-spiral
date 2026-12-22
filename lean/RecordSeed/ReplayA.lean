import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-15, 15), (0, 1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8728) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((-19, 3), (0, -1)) ant3Board ant3Pending =
    some (((-23, 3), (0, 1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=8688) (d:=2)
  decide +kernel

theorem ant10 : drive 2048 ((-27, -3), (0, 1)) ant9Board ant9Pending =
    some (((15, 37), (0, -1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=7906) (d:=0)
  decide +kernel

theorem ant12 : drive 758 ((31, -5), (0, 1)) ant11Board ant11Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=7706) (d:=0)
  decide +kernel

end RecordSeed
