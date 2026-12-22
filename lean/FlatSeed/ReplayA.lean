import FlatSeed.Input

namespace FlatSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((8, -13), (-1, 0)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=7951) (d:=1)
  decide +kernel

theorem ant6 : drive 2048 ((10, 25), (1, 0)) ant5Board ant5Pending =
    some (((-10, 25), (-1, 0)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=11555) (d:=1)
  decide +kernel

theorem ant10 : drive 2048 ((8, 35), (-1, 0)) ant9Board ant9Pending =
    some (((36, 29), (-1, 0)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=12843) (d:=3)
  decide +kernel

end FlatSeed
