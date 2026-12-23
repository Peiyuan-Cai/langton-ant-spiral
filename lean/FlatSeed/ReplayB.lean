import FlatSeed.Input

namespace FlatSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 2048 ((8, -13), (-1, 0)) ant0Board ant0Pending =
    some (((-14, 7), (1, 0)), ant1Board, ant1Pending) := by
  apply Fast.sound (p:=6651) (d:=3)
  decide +kernel

theorem ant7 : drive 2048 ((-10, 25), (-1, 0)) ant6Board ant6Pending =
    some (((-14, 37), (1, 0)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=11535) (d:=3)
  decide +kernel

theorem ant11 : drive 2048 ((36, 29), (-1, 0)) ant10Board ant10Pending =
    some (((34, -19), (1, 0)), ant11Board, ant11Pending) := by
  apply Fast.sound (p:=12097) (d:=3)
  decide +kernel

end FlatSeed
