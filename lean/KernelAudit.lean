import Lean

/-!
Replay a target and all its local dependencies against a fresh environment
containing only external library dependencies. Run after building that target.
-/
open Lean

private def localModule (n : Name) : Bool :=
  [`Challenge, `Corner, `SmallSeed, `RecordSeed, `Suffix,
    `RectXY, `RectXYFamily, `RectXYDistinct, `TallSeed, `WideSeed, `RectResults, `NarrowSeed, `SlimSeed, `DeepSeed, `FlatSeed, `EastSeed, `Isolation, `RectXYPeriod, `RectXYSigned,
    `RectXYFrontier, `RectXYOptimal, `RectXYStartup, `RectXYEdge].any (fun p => p.isPrefixOf n)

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
  let rectGoals : List Name := [`verified, `cardinality, `initial_color, `joined,
    `laps, `nonperiodic, `not_highway, `counterexample]
  let requested := if target == `RectXYEdge then
      [`RectXY.Period.Edge.sharp, `RectXY.Period.Edge.best_offsets,
       `RectXY.Period.Edge.startup_sharp, `RectXY.Period.Edge.entrance_sharp,
       `RectXY.Period.Edge.example475, `RectXY.Period.Edge.example474,
       `RectXY.Period.Edge.same_iff, `RectXY.Period.Edge.suffix_index,
       `RectXY.Period.Edge.class_cost, `RectXY.Period.Edge.class_best,
       `RectXY.Period.Edge.startup_test, `RectXY.Period.Edge.class_witness,
       `RectXY.Period.Edge.first_release, `RectXY.Period.Edge.necessary_release]
    else if target == `RectXYDistinct.Equivalence then
      [`RectXY.Joined.match_iff, `RectXY.Joined.common_iff]
    else if target == `RectXYSigned then
      [`RectXY.Period.sharp, `RectXY.Period.example539]
    else if target == `RectXYPeriod then
      [`RectXY.Period.as_grammar, `RectXY.Period.initial, `RectXY.Period.next,
       `RectXY.Period.reduce, `RectXY.Period.after_one, `RectXY.Period.onto]
    else if target == `Isolation then
      [`Isolation.interval, `Isolation.growth, `Isolation.population,
       `Isolation.sharp, `Isolation.bounds, `Isolation.checked]
    else if target == `RectXYFrontier then
      [`RectXY.Frontier.no_adjacent, `RectXY.Frontier.positive, `RectXY.Frontier.signed_bound]
    else if target == `RectXYStartup then
      [`RectXY.Startup.sharp, `RectXY.Startup.boundary_sharp,
       `RectXY.Optimal.sharp, `RectXY.Optimal.boundary]
    else if target == `RectXYOptimal then
      [`RectXY.Optimal.minimum, `RectXY.Optimal.at_join, `RectXY.Optimal.any_phase,
       `RectXY.Optimal.sharp, `RectXY.Optimal.boundary]
    else if target == `RectResults then
      [`RectResults.infinite_family, `RectResults.different_rectangles,
       `RectResults.no_reference_suffix, `RectResults.no_square_suffix, `RectResults.explicit,
       `RectXY.Family.family, `RectXY.Family.cardinality, `RectXY.distinct,
       `RectXY.rigidity, `RectXY.history_project, `RectXY.Joined.forever] ++
        (rectGoals.map fun g => `TallSeed ++ g) ++ (rectGoals.map fun g => `WideSeed ++ g)
    else if target == `TallSeed || target == `WideSeed || target == `FlatSeed || target == `EastSeed || target == `NarrowSeed || target == `SlimSeed || target == `DeepSeed then
      rectGoals.map fun g => target ++ g
    else `Ant.theorem1 :: goals.map (fun g => target ++ g)
  for n in requested do
    let some (.thmInfo _) := checked.toKernelEnv.find? n
      | throw (IO.userError s!"Missing theorem {n}")
    IO.println s!"Checked {n}"
  IO.println s!"PASS. Replayed {count} declarations from {modules} local modules. Skipped {omitted} partial or unsafe declarations."

def main (args : List String) : IO Unit :=
  match args with
  | [] | ["SmallSeed"] => verifyAll `SmallSeed
  | ["RecordSeed"] => verifyAll `RecordSeed
  | ["Suffix"] => verifyAll `Suffix
  | ["TallSeed"] => verifyAll `TallSeed
  | ["WideSeed"] => verifyAll `WideSeed
  | ["RectResults"] => verifyAll `RectResults
  | ["NarrowSeed"] => verifyAll `NarrowSeed
  | ["SlimSeed"] => verifyAll `SlimSeed
  | ["DeepSeed"] => verifyAll `DeepSeed
  | ["FlatSeed"] => verifyAll `FlatSeed
  | ["EastSeed"] => verifyAll `EastSeed
  | ["Isolation"] => verifyAll `Isolation
  | ["RectXYPeriod"] => verifyAll `RectXYPeriod
  | ["RectXYSigned"] => verifyAll `RectXYSigned
  | ["RectXYFrontier"] => verifyAll `RectXYFrontier
  | ["RectXYOptimal"] => verifyAll `RectXYOptimal
  | ["RectXYStartup"] => verifyAll `RectXYStartup
  | ["RectXYEdge"] => verifyAll `RectXYEdge
  | ["RectXYDistinct.Equivalence"] => verifyAll `RectXYDistinct.Equivalence
  | _ => throw (IO.userError "Expected a supported Lean library target")
