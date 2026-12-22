import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((23, -25), (0, 1)) ant1Board ant1Pending =
    some (((-25, -23), (0, 1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=5118) (d:=0)
  decide +kernel

theorem ant6 : drive 2048 ((-11, -3), (0, -1)) ant5Board ant5Pending =
    some (((15, 35), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=7922) (d:=2)
  decide +kernel

theorem ant12 : drive 2048 ((33, 39), (0, 1)) ant11Board ant11Pending =
    some (((33, -35), (0, -1)), ant12Board, ant12Pending) := by
  apply Fast.sound (p:=13384) (d:=0)
  decide +kernel

theorem ant13 : drive 1038 ((33, -35), (0, -1)) ant12Board ant12Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=3838) (d:=2)
  decide +kernel

end RecordSeed
