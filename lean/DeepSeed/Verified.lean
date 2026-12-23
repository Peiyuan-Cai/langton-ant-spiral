import DeepSeed.ReplayA
import DeepSeed.ReplayB
import DeepSeed.ReplayC
import DeepSeed.ReplayD

namespace DeepSeed
open Ant Corner SmallSeed
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 500000000

attribute [local irreducible] drive

theorem verified : RectXY.Certificate candidate 1 where
  fits := by decide +kernel
  encoded := by decide +kernel
  distinct := by decide +kernel
  replay := (chain ant0 (chain ant1 (chain ant2 (chain ant3 (chain ant4 (chain ant5 (chain ant6 (chain ant7 (chain ant8 (chain ant9 (chain ant10 ant11)))))))))))
  correct := by decide +kernel
  guard := {
    sound := by decide +kernel
    complete := by decide +kernel
    united := by decide +kernel
    projected := by decide +kernel
    closed := by decide +kernel
    clear := by decide +kernel }

theorem cardinality : candidate.board.card = 127 := verified.card

theorem initial_color : decide ((0,0) ∈ candidate.board) = false :=
  verified.origin_color.trans (by decide +kernel)

theorem joined : RectXY.Joined candidate.board candidate.start 22269 1 0 :=
  verified.joined

end DeepSeed
