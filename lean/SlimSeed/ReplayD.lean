import SlimSeed.Input

namespace SlimSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-6, -6), (0, -1)) ant2Board ant2Pending =
    some (((-18, -24), (0, -1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=7540) (d:=2)
  decide +kernel

theorem ant9 : drive 2048 ((-22, 16), (0, 1)) ant8Board ant8Pending =
    some (((-32, 44), (0, 1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=10362) (d:=0)
  decide +kernel

theorem ant12 : drive 516 ((34, 20), (0, 1)) ant11Board ant11Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=10934) (d:=0)
  decide +kernel

theorem ant6 : drive 407 ((-16, -10), (0, -1)) ant5Board ant5Pending =
    some (((6, -17), (1, 0)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=7014) (d:=2)
  decide +kernel

end SlimSeed
