import Lean

/-!
Replay the compiled declarations of Challenge, Corner and SmallSeed against a
fresh environment containing only their library dependencies. Run after lake build.
-/
open Lean

private def localModule (n : Name) : Bool :=
  [`Challenge, `Corner, `SmallSeed].any (fun p => p.isPrefixOf n)

private def verifyAll : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{ module := `SmallSeed }] {} (trustLevel := 0)
  let mut checked ← importModules #[
    { module := `Mathlib.Data.Finset.Card },
    { module := `Mathlib.Data.Finset.Erase },
    { module := `Mathlib.Data.Finset.Insert },
    { module := `Mathlib.Logic.Function.Iterate }] {} (trustLevel := 0)
  if checked.header.moduleNames.any localModule then
    throw (IO.userError "Local declaration imported before checking")
  let mut count := 0
  let mut modules := 0
  let mut omitted := 0
  for name in original.header.moduleNames, md in original.header.moduleData do
    unless localModule name do continue
    let mut batch := {}
    for c in md.constants do
      if c.isUnsafe || c.isPartial then
        omitted := omitted + 1
        continue
      if let .axiomInfo _ := c then
        throw (IO.userError s!"Found axiom {c.name}")
      if checked.toKernelEnv.constants.contains c.name then
        throw (IO.userError s!"Repeated declaration {c.name}")
      batch := Std.HashMap.insert batch c.name c
    IO.println s!"Replaying {name} ({batch.size} declarations)"
    (← IO.getStdout).flush
    -- Keep the checked kernel declarations across modules. Reset the
    -- elaborator cache, whose private names are unique only inside one module.
    checked := Environment.ofKernelEnv checked.toKernelEnv
    checked ← checked.replay batch
    for (n,info) in batch do
      if let some stored := checked.toKernelEnv.find? n then
        if stored.type != info.type then
          throw (IO.userError s!"Type changed after replay {n}")
      if !checked.toKernelEnv.constants.contains n then
        throw (IO.userError s!"Missing after replay {n}")
    count := count + batch.size
    modules := modules + 1
  for n in [`Ant.theorem1, `SmallSeed.verified, `SmallSeed.counterexample,
            `SmallSeed.synchronized, `SmallSeed.nonperiodic, `SmallSeed.not_highway,
            `SmallSeed.cardinality, `SmallSeed.initial_color, `SmallSeed.prefix_bound] do
    let some (.thmInfo _) := checked.toKernelEnv.find? n
      | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Checked {n}"
  IO.println s!"PASS. Replayed {count} declarations from {modules} local modules. Skipped {omitted} partial or unsafe declarations."

def main : IO Unit := verifyAll
