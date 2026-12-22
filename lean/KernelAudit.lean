import Lean

/-!
Replay a seed and all its local dependencies against a fresh environment
containing only external library dependencies. Run after building that seed.
-/
open Lean

private def localModule (n : Name) : Bool :=
  [`Challenge, `Corner, `SmallSeed, `RecordSeed, `Suffix].any (fun p => p.isPrefixOf n)

private def verifyAll (target : Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{ module := target }] {} (trustLevel := 0)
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
  let goals := if target == `Suffix then
      [`at_join, `startup_bound, `immediate_lower_bound, `immediate_upper_bound,
       `two_step_lower_bound, `two_step_upper_bound, `Growth.turn_bound, `Growth.black_growth, `growth_sharp]
    else
      [`verified, `counterexample, `synchronized, `nonperiodic, `not_highway,
       `cardinality, `initial_color, `prefix_bound]
  for n in `Ant.theorem1 :: goals.map (fun g => target ++ g) do
    let some (.thmInfo _) := checked.toKernelEnv.find? n
      | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Checked {n}"
  IO.println s!"PASS. Replayed {count} declarations from {modules} local modules. Skipped {omitted} partial or unsafe declarations."

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["SmallSeed"] => verifyAll `SmallSeed
  | ["RecordSeed"] => verifyAll `RecordSeed
  | ["Suffix"] => verifyAll `Suffix
  | _ => throw (IO.userError "Expected SmallSeed, RecordSeed or Suffix")
