import Lean
/-! Audit which declarations are eligible for kernel replay. No theorem
may be skipped or depend on a skipped local declaration. -/
open Lean

private def inspectTarget (target : Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := target }] {} (trustLevel := 0)
  let mut count := 0
  let mut total := 0
  let mut n := 0
  let mut names : NameSet := {}
  let mut thms := 0
  let mut compiler := 0
  let mut ax := 0
  let mut checked : Array ConstantInfo := #[]
  let mut skips : NameSet := {}
  for name in env.header.moduleNames, md in env.header.moduleData do
    unless [`Challenge, `Corner, `SmallSeed, `RecordSeed, `Suffix,
    `RectXY, `RectXYFamily, `RectXYDistinct, `TallSeed, `WideSeed, `RectResults, `NarrowSeed, `SlimSeed, `DeepSeed, `FlatSeed, `EastSeed, `Isolation, `RectXYPeriod, `RectXYSigned,
    `RectXYFrontier, `RectXYOptimal, `RectXYStartup, `RectXYEdge].any (fun p => p.isPrefixOf name) do continue
    count := count + 1
    for c in md.constants do
      total := total + 1
      if names.contains c.name then throw <| IO.userError s!"Duplicate {c.name}"
      names := names.insert c.name
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Omitted theorem {c.name}"
        skips := skips.insert c.name
        if let .axiomInfo _ := c then compiler := compiler+1
        n := n+1
        continue
      checked := checked.push c
      match c with
      | .thmInfo _ => thms := thms + 1
      | .axiomInfo _ => ax := ax + 1
      | _ => pure ()
  for c in checked do
    for d in c.getUsedConstantsAsSet do
      if skips.contains d then throw <| IO.userError s!"{c.name} depends on skipped {d}"
  if ax != 0 then throw <| IO.userError "Found a local logical axiom"
  IO.println s!"Safe axioms: {ax}. Unsafe compiler placeholders: {compiler}. No skipped theorem and no dependencies on skipped declarations."
  IO.println s!"{count} modules. {total} declarations. {total-n} safe, {thms} of them theorems. {n} partial or unsafe."

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["SmallSeed"] => inspectTarget `SmallSeed
  | ["RecordSeed"] => inspectTarget `RecordSeed
  | ["Suffix"] => inspectTarget `Suffix
  | ["TallSeed"] => inspectTarget `TallSeed
  | ["WideSeed"] => inspectTarget `WideSeed
  | ["RectResults"] => inspectTarget `RectResults
  | ["NarrowSeed"] => inspectTarget `NarrowSeed
  | ["SlimSeed"] => inspectTarget `SlimSeed
  | ["DeepSeed"] => inspectTarget `DeepSeed
  | ["FlatSeed"] => inspectTarget `FlatSeed
  | ["EastSeed"] => inspectTarget `EastSeed
  | ["Isolation"] => inspectTarget `Isolation
  | ["RectXYPeriod"] => inspectTarget `RectXYPeriod
  | ["RectXYSigned"] => inspectTarget `RectXYSigned
  | ["RectXYFrontier"] => inspectTarget `RectXYFrontier
  | ["RectXYOptimal"] => inspectTarget `RectXYOptimal
  | ["RectXYStartup"] => inspectTarget `RectXYStartup
  | ["RectXYEdge"] => inspectTarget `RectXYEdge
  | ["RectXYDistinct.Equivalence"] => inspectTarget `RectXYDistinct.Equivalence
  | _ => throw (IO.userError "Expected a supported Lean library target")
