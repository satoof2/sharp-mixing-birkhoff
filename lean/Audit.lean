import BirkhoffMix
import Lean

/- Legacy import mode includes private proof dependencies for the root audit. -/
open Lean Elab Command in
run_cmd do
  let imports := (← getEnv).header.moduleNames
  unless imports.contains `BirkhoffMix.Audit do
    throwError "The root must import the standard aggregate"
  if imports.contains `BirkhoffMix.WindowBKL then
    throwError "WindowBKL must be built separately"

#audit_birkhoff_public
