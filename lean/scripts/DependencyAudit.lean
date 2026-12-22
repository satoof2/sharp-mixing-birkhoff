import BirkhoffMix
import Lean

/- Declaration-body audit. Legacy imports deliberately load private proof bodies.
Run with `lake env lean scripts/DependencyAudit.lean`. A forbidden path is a failure. -/
open Lean Elab Command
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut failed := false
  for root in #[`BirkhoffMix.Audit.continuous, `BirkhoffMix.Audit.standard_window,
      `BirkhoffMix.Audit.discrete, `BirkhoffMix.Iterated.discrete_unconditional] do
    for forbidden in #[`FunctionalInequalities.KLS.BKL, `BirkhoffMix.WindowBKL] do
      let mut queue : Array (Name × List Name) := #[(root, [root])]
      let mut seen : NameSet := {}
      let mut index := 0
      let mut found := false
      let mut missing := 0
      while index < queue.size && !found do
        let (name, path) := queue[index]!
        index := index + 1
        if seen.contains name then continue
        seen := seen.insert name
        let owner := match env.getModuleIdxFor? name with
          | some i => env.header.moduleNames[i.toNat]!
          | none => env.header.mainModule
        if forbidden.isPrefixOf name || forbidden.isPrefixOf owner then
          logInfo m!"FORBIDDEN_PATH {root}: {path.reverse}"
          found := true
          failed := true
          continue
        match env.find? name with
        | none => missing := missing + 1
        | some ci =>
          if ci.isTheorem && (ci.value? (allowOpaque := true)).isNone then
            missing := missing + 1
          for dep in ci.getUsedConstantsAsSet.toList do
            if !seen.contains dep then queue := queue.push (dep, dep :: path)
      logInfo m!"DEPENDENCY_RESULT root={root} forbidden={forbidden} found={found} visited={seen.size} unresolved={missing}"
      if missing > 0 then failed := true
  if failed then throwError "Standard independence audit failed; see paths/unresolved counts above"
