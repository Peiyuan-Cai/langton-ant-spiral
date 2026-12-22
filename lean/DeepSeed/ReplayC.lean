import DeepSeed.Input

namespace DeepSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((8, 9), (1, 0)) ant1Board ant1Pending =
    some (((-18, -15), (-1, 0)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=9489) (d:=1)
  decide +kernel

theorem ant8 : drive 2048 ((0, -23), (1, 0)) ant7Board ant7Pending =
    some (((-6, -25), (1, 0)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=5353) (d:=1)
  decide +kernel

theorem ant11 : drive 1789 ((-30, -7), (1, 0)) ant10Board ant10Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=7387) (d:=1)
  decide +kernel

end DeepSeed
