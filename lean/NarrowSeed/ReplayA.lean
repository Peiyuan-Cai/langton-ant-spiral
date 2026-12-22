import NarrowSeed.Input

namespace NarrowSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-8, 8), (0, -1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8598) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((-16, 8), (0, 1)) ant3Board ant3Pending =
    some (((-28, -22), (0, 1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=9336) (d:=0)
  decide +kernel

theorem ant10 : drive 2048 ((18, 38), (0, 1)) ant9Board ant9Pending =
    some (((24, 14), (0, 1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=13240) (d:=0)
  decide +kernel

end NarrowSeed
