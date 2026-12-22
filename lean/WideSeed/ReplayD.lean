import WideSeed.Input

namespace WideSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((1, 5), (0, -1)) ant2Board ant2Pending =
    some (((19, -27), (0, -1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=8966) (d:=2)
  decide +kernel

theorem ant7 : drive 2048 ((19, 3), (0, -1)) ant6Board ant6Pending =
    some (((-15, 19), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=8726) (d:=2)
  decide +kernel

theorem ant12 : drive 1690 ((-37, -19), (0, 1)) ant11Board ant11Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=5832) (d:=0)
  decide +kernel

theorem ant9 : drive 222 ((26, -8), (0, -1)) ant8Board ant8Pending =
    some (((35, 17), (0, 1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=7314) (d:=2)
  decide +kernel

end WideSeed
