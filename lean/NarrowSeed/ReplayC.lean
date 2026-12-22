import NarrowSeed.Input

namespace NarrowSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-14, 20), (0, -1)) ant1Board ant1Pending =
    some (((-20, 32), (0, -1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=10886) (d:=2)
  decide +kernel

theorem ant8 : drive 2048 ((-22, 42), (0, 1)) ant7Board ant7Pending =
    some (((-10, 32), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=13716) (d:=0)
  decide +kernel

theorem ant11 : drive 560 ((24, 14), (0, 1)) ant10Board ant10Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=10150) (d:=0)
  decide +kernel

end NarrowSeed
