import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant0 : drive 2048 candidate.start.beginPose candidate.before candidate.before =
    some (((-17, 17), (0, -1)), ant0Board, ant0Pending) := by
  apply Fast.sound (p:=9248) (d:=0)
  decide +kernel

theorem ant4 : drive 2048 ((1, 15), (0, -1)) ant3Board ant3Pending =
    some (((-33, -19), (0, 1)), ant4Board, ant4Pending) := by
  apply Fast.sound (p:=10256) (d:=2)
  decide +kernel

theorem ant8 : drive 2048 ((27, -37), (0, -1)) ant7Board ant7Pending =
    some (((-19, -5), (0, -1)), ant8Board, ant8Pending) := by
  apply Fast.sound (p:=3574) (d:=2)
  decide +kernel

theorem ref1 : drive 2048 ((38, 32), (0, -1)) ref0Board ref0Pending =
    some (((32, -32), (0, -1)), ref1Board, ref1Pending) := by
  apply Fast.sound (p:=12486) (d:=2)
  decide +kernel

end RecordSeed
