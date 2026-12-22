import RecordSeed.Input

namespace RecordSeed
open SmallSeed
open Ant Corner
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

theorem ant3 : drive 2048 ((-23, 11), (0, -1)) ant2Board ant2Pending =
    some (((1, 15), (0, -1)), ant3Board, ant3Pending) := by
  apply Fast.sound (p:=9716) (d:=2)
  decide +kernel

theorem ant7 : drive 2048 ((35, 21), (0, 1)) ant6Board ant6Pending =
    some (((27, -37), (0, -1)), ant7Board, ant7Pending) := by
  apply Fast.sound (p:=11064) (d:=0)
  decide +kernel

theorem ref0 : drive 2048 origin Buffer.referenceMask 0 =
    some (((38, 32), (0, -1)), ref0Board, ref0Pending) := by
  apply Fast.sound (p:=13472) (d:=0)
  decide +kernel

theorem ant13 : drive 1722 ((-31, -37), (0, -1)) ant12Board ant12Pending =
    some (candidate.arrival, candidate.after, candidate.unread) := by
  apply Fast.sound (p:=3516) (d:=2)
  decide +kernel

theorem ref3 : drive 1704 ((-30, -34), (0, -1)) ref2Board ref2Pending =
    some (candidate.arrival, candidate.refEnd, 0) := by
  apply Fast.sound (p:=3904) (d:=2)
  decide +kernel

end RecordSeed
