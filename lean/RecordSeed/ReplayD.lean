import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-15, -19), (0, 1)) ant2Board ant2Pending =
    some (((29, 13), (0, 1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=5854) (d:=0)
  decide +kernel

theorem ant7 : drive 2048 ((1, 35), (0, 1)) ant6Board ant6Pending =
    some (((21, 5), (0, 1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=12836) (d:=0)
  decide +kernel

theorem ref0 : drive 2048 origin Buffer.referenceMask 0 =
    some (((38, 32), (0, -1)), ref0Board, ref0Pending) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

theorem ant9 : drive 602 ((11, -25), (0, -1)) ant8Board ant8Pending =
    some (((28, -4), (0, -1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=5106) (d:=2)
  decide +kernel

theorem ant13 : drive 278 ((23, 43), (0, 1)) ant12Board ant12Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=13890) (d:=0)
  decide +kernel

end RecordSeed
