import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-25, -23), (0, 1)) ant2Board ant2Pending =
    some (((17, 13), (0, 1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=5328) (d:=0)
  decide +kernel

theorem ant7 : drive 2048 ((15, 35), (0, 1)) ant6Board ant6Pending =
    some (((27, 5), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=12850) (d:=0)
  decide +kernel

theorem ref0 : drive 2048 origin Buffer.referenceMask 0 =
    some (((38, 32), (0, -1)), ref0Board, ref0Pending) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

theorem ref2 : drive 1008 ((32, -32), (0, -1)) ref1Board ref1Pending =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=4224) (d:=2)
  decide +kernel

theorem ant9 : drive 766 ((-5, -29), (0, 1)) ant8Board ant8Pending =
    some (((28, -4), (0, -1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=4574) (d:=0)
  decide +kernel

end RecordSeed
