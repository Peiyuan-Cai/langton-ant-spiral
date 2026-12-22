import FlatSeed.Input

namespace FlatSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((16, -21), (1, 0)) ant2Board ant2Pending =
    some (((24, 21), (1, 0)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=5627) (d:=1)
  decide +kernel

theorem ant9 : drive 2048 ((-12, 27), (-1, 0)) ant8Board ant8Pending =
    some (((8, 35), (-1, 0)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=11791) (d:=3)
  decide +kernel

theorem ant12 : drive 877 ((34, -19), (1, 0)) ant11Board ant11Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=5903) (d:=1)
  decide +kernel

theorem ant5 : drive 850 ((-3, -16), (-1, 0)) ant4Board ant4Pending =
    some (((10, 25), (1, 0)), ant5Board, ant5Pending) := by
  apply Fast.sound (p:=6253) (d:=3)
  decide +kernel

end FlatSeed
