import Corner.Observed
import Corner.Clearance

/-!
Appendix B.4. We may retain duplicates during generation and count them
only once at the end. Eighteen applications are a proposed stopping
point. A separate closure test makes this sufficient for all time.
-/
namespace Corner
open Ant Bits Quarter

def trail : Nat → Cell → List Cell
  | 0, _ => []
  | n+1, z => f z :: trail n (f z)

def batch (n : Nat) := extraList.flatMap (trail n)
def dotList := batch 18
def dots := dotList.toFinset
def dotted := bit (pack dotList).1

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

/-- Count distinct partners. Starting with f(D), verify that every
generated dot has a dotted partner. The packing window is checked. -/
theorem dot_check :
    dotList.all inside = true ∧ (pack dotList).2 = 1012 ∧
    dotList.all (fun z => dotted (f z)) = true := by decide +kernel

/-- Check every square read on the observed first lap, before the flip.
No dot is visited during a step of that lap. -/
theorem no_hit :
    allAt (fun q => !(dotted q)) origin firstData = true := by decide +kernel

#print axioms dot_check
#print axioms no_hit
end Corner
