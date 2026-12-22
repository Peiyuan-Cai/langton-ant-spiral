import TallSeed.Input

namespace TallSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((15, -19), (0, 1)) ant1Board ant1Pending =
    some (((7, -17), (0, 1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=5884) (d:=0)
  decide +kernel

theorem ant6 : drive 2048 ((13, -9), (0, 1)) ant5Board ant5Pending =
    some (((-31, -31), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=7172) (d:=0)
  decide +kernel

theorem ant12 : drive 1670 ((-37, -33), (0, -1)) ant11Board ant11Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=4026) (d:=2)
  decide +kernel

end TallSeed
