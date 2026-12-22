import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((17, -19), (0, 1)) ant2Board ant2Pending =
    some (((-19, 3), (0, -1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=5886) (d:=0)
  decide +kernel

theorem ant7 : drive 2048 ((25, -15), (0, 1)) ant6Board ant6Pending =
    some (((-11, -27), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=6410) (d:=0)
  decide +kernel

theorem ant9 : drive 1274 ((26, -6), (0, -1)) ant8Board ant8Pending =
    some (((-27, -3), (0, 1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=7572) (d:=2)
  decide +kernel

theorem ant8 : drive 774 ((-11, -27), (0, 1)) ant7Board ant7Pending =
    some (((26, -6), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=4826) (d:=0)
  decide +kernel

end RecordSeed
