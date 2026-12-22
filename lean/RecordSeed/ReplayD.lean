import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((9, 3), (0, 1)) ant2Board ant2Pending =
    some (((15, 5), (0, 1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=8716) (d:=0)
  decide +kernel

theorem ant9 : drive 2048 ((-7, 29), (0, -1)) ant8Board ant8Pending =
    some (((17, 37), (0, 1)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=12054) (d:=2)
  decide +kernel

theorem ant11 : drive 498 ((37, 17), (0, 1)) ant10Board ant10Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=10550) (d:=0)
  decide +kernel

theorem ref0 : drive 0 origin Buffer.referenceMask 0 =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

end RecordSeed
