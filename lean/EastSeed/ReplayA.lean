import EastSeed.Input

namespace EastSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((14, 9), (1, 0)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=7949) (d:=1)
  decide +kernel

theorem ant6 : drive 2048 ((-20, -5), (-1, 0)) ant5Board ant5Pending =
    some (((-28, -25), (1, 0)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=7655) (d:=3)
  decide +kernel

theorem ant10 : drive 2048 ((-38, -21), (-1, 0)) ant9Board ant9Pending =
    some (((-30, 9), (-1, 0)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=5573) (d:=3)
  decide +kernel

end EastSeed
