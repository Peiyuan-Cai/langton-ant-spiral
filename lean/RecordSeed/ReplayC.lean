import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant2 : drive 4096 ((15, 31), (0, -1)) ant1Board ant1Pending =
    some (((-19, -11), (0, 1)), ant2Board, ant2Pending) := by decide +kernel

theorem ref1 : drive 3752 ((32, -32), (0, -1)) ref0Board ref0Pending =
    some (candidate.arrival, candidate.refEnd, 0) := by decide +kernel

theorem ant5 : drive 914 ((30, -2), (0, -1)) ant4Board ant4Pending =
    some (((-5, 41), (0, 1)), ant5Board, ant5Pending) := by decide +kernel

end RecordSeed
