import SlimSeed.Input

namespace SlimSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-10, 4), (0, -1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8596) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((-18, -24), (0, -1)) ant3Board ant3Pending =
    some (((-12, -22), (0, 1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=5206) (d:=2)
  decide +kernel

theorem ant10 : drive 2048 ((-32, 44), (0, 1)) ant9Board ant9Pending =
    some (((4, 40), (0, 1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=13964) (d:=0)
  decide +kernel

end SlimSeed
