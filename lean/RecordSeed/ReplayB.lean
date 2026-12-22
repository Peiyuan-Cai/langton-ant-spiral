import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant1 : drive 4096 ((7, -11), (0, 1)) ant0Board ant0Pending =
    some (((15, 31), (0, -1)), ant1Board, ant1Pending) := by decide +kernel

theorem ref0 : drive 4096 origin Buffer.referenceMask 0 =
    some (((32, -32), (0, -1)), ref0Board, ref0Pending) := by decide +kernel

end RecordSeed
