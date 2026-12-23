import TallSeed.Input

namespace TallSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((7, -17), (0, 1)) ant2Board ant2Pending =
    some (((-9, 37), (0, 1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=6134) (d:=0)
  decide +kernel

theorem ant7 : drive 2048 ((-31, -31), (0, 1)) ant6Board ant6Pending =
    some (((-25, 31), (0, -1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=4290) (d:=0)
  decide +kernel

theorem ant8 : drive 1558 ((-25, 31), (0, -1)) ant7Board ant7Pending =
    some (((26, -4), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=12294) (d:=2)
  decide +kernel

theorem ant9 : drive 490 ((26, -4), (0, -1)) ant8Board ant8Pending =
    some (((15, 37), (0, -1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=7830) (d:=2)
  decide +kernel

end TallSeed
