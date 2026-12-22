import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((-3, -17), (0, -1)) ant1Board ant1Pending =
    some (((-23, 11), (0, -1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=6124) (d:=2)
  decide +kernel

theorem ant6 : drive 2048 ((-27, 3), (0, -1)) ant5Board ant5Pending =
    some (((35, 21), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=8680) (d:=2)
  decide +kernel

theorem ant12 : drive 2048 ((31, -33), (0, -1)) ant11Board ant11Pending =
    some (((-31, -37), (0, -1)), ant12Board, ant12Pending) := by
  apply Fast.sound (p:=4094) (d:=2)
  decide +kernel

theorem ant9 : drive 1758 ((-19, -5), (0, -1)) ant8Board ant8Pending =
    some (((30, -2), (0, -1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=7656) (d:=2)
  decide +kernel

theorem ant10 : drive 290 ((30, -2), (0, -1)) ant9Board ant9Pending =
    some (((39, 33), (0, -1)), ant10Board, ant10Pending) := by
  apply Fast.sound (p:=8092) (d:=2)
  decide +kernel

end RecordSeed
