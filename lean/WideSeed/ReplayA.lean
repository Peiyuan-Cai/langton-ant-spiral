import WideSeed.Input

namespace WideSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-9, 9), (0, -1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=8470) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((19, -27), (0, -1)) ant3Board ant3Pending =
    some (((-11, -5), (0, -1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=4856) (d:=2)
  decide +kernel

theorem ant10 : drive 2048 ((35, 17), (0, 1)) ant9Board ant9Pending =
    some (((3, -29), (0, -1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=10548) (d:=0)
  decide +kernel

end WideSeed
