import Corner.Observed

/-! Appendix B.3. The only numerical data used here are the two masks
already identified with the observed boards. -/
namespace Corner
open Ant Bits

set_option Elab.async false
set_option maxRecDepth 46000
set_option maxHeartbeats 100000000

/-- Check every candidate in the enlarged copy against the final mask. -/
theorem copy_check : enlargedList.all (bit afterMask) = true := by decide +kernel

/-- Count all black sites after lap 0 and those outside the enlarged
copy. At least one of the latter is black in the initial board too. -/
theorem difference_check :
    (sites afterMask).length = 873 ∧ extraList.length = 100 ∧
    extraList.any (bit initialMask) = true := by decide +kernel

#print axioms copy_check
#print axioms difference_check
end Corner
