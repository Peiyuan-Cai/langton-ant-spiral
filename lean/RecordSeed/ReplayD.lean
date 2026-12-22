import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((10, 23), (1, 0)) ant2Board ant2Pending =
    some (((-18, 21), (1, 0)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=11297) (d:=1)
  decide +kernel

theorem ant9 : drive 2048 ((-26, 27), (1, 0)) ant8Board ant8Pending =
    some (((-20, 43), (1, 0)), ant9Board, ant9Pending) := by
  apply Fast.sound (p:=11777) (d:=1)
  decide +kernel

theorem ant11 : drive 157 ((12, 39), (-1, 0)) ant10Board ant10Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=13363) (d:=3)
  decide +kernel

theorem ref0 : drive 0 origin Buffer.referenceMask 0 =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

end RecordSeed
