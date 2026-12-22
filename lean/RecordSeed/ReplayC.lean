import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 2048 ((17, -13), (0, -1)) ant1Board ant1Pending =
    some (((17, -19), (0, 1)), ant2Board, ant2Pending) := by
  apply Fast.sound (p:=6660) (d:=2)
  decide +kernel

theorem ant6 : drive 2048 ((5, 33), (0, 1)) ant5Board ant5Pending =
    some (((25, -15), (0, 1)), ant6Board, ant6Pending) := by
  apply Fast.sound (p:=12582) (d:=0)
  decide +kernel

theorem ref0 : drive 2048 origin Buffer.referenceMask 0 =
    some (((38, 32), (0, -1)), ref0Board, ref0Pending) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

end RecordSeed
