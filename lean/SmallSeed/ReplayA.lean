import SmallSeed.Input

namespace SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 4096 candidate.start.beginPose candidate.before candidate.before =
    some (((21, -17), (0, 1)), ant0Board, ant0Pending) := by decide +kernel

theorem ant6 : drive 4096 ((15, 41), (0, 1)) ant5Board ant5Pending =
    some (((-13, -33), (0, 1)), ant6Board, ant6Pending) := by decide +kernel

end SmallSeed
