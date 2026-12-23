import EastSeed.Input

namespace EastSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((14, 9), (1, 0)) ant0Board ant0Pending =
    some (((-2, -7), (-1, 0)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=9495) (d:=1)
  decide +kernel

theorem ant7 : drive 2048 ((-28, -25), (1, 0)) ant6Board ant6Pending =
    some (((-18, -25), (-1, 0)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=5067) (d:=1)
  decide +kernel

theorem ant11 : drive 1921 ((-30, 9), (-1, 0)) ant10Board ant10Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=9451) (d:=3)
  decide +kernel

end EastSeed
