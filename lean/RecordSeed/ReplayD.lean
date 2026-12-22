import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 4096 ((-19, -11), (0, 1)) ant2Board ant2Pending =
    some (((27, -21), (0, -1)), ant3Board, ant3Pending) := by decide +kernel

theorem ant4 : drive 3182 ((27, -21), (0, -1)) ant3Board ant3Pending =
    some (((30, -2), (0, -1)), ant4Board, ant4Pending) := by decide +kernel

theorem ant7 : drive 1410 ((7, -35), (0, 1)) ant6Board ant6Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by decide +kernel

end RecordSeed
