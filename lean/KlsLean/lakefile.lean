import Lake
open Lake DSL System

package KlsLean

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"

private def revision := "1f4d307125998f556ae6c74025b68625a74fadf8"
private def patchedTree := "2da01ae1c905610a841a4d2fb9fe431d70041ae7"
private def checkout : FilePath := ".lake" / patchedTree
private def sources : FilePath := checkout / "formalization"

-- The upstream package pins Lean 4.35 and a TauCeti fork. Prepare its proof
-- sources only, then let Lake compile the transitive imports against our pins.
target prepareSources pkg : Unit := Job.async do
  let dir := pkg.dir / checkout
  let git := fun args => captureProc {cmd := "git", args, cwd := some dir}
  IO.FS.createDirAll dir
  let lock ← IO.FS.Handle.mk (dir / "prepare.lock") .append
  lock.lock
  try
    unless ← (dir / ".git").isDir do
      discard <| git #["init", "-q"]
    unless ← (dir / "formalization").isDir do
      discard <| git #["fetch", "--no-tags", "--depth=1",
        "https://github.com/human-ai-mathematics/kls-lean.git", revision]
      discard <| git #["checkout", "-q", "--detach", revision]
    unless (← git #["rev-parse", "HEAD"]) == revision do
      error "Unexpected KLS revision in {dir}"
    let patch ← IO.FS.readFile (pkg.dir / "lean436.patch")
    -- An interrupted build can leave the unpatched upstream checkout.
    if (← git #["write-tree"]) == (← git #["rev-parse", "HEAD^{tree}"]) then
      proc {cmd := "git", args := #["apply", "--index", "-"], cwd := some dir}
        (input? := some patch)
    else
      -- Catch a local patch edit even if the previous tree is still cached.
      proc {cmd := "git", args := #["apply", "--index", "--reverse", "--check", "-"],
            cwd := some dir} (input? := some patch)
    unless (← git #["write-tree"]) == patchedTree do
      error "Unexpected KLS source tree in {dir}"
    discard <| git #["diff", "--quiet"]
  finally
    lock.unlock

lean_lib BrownianMotion where
  needs := #[prepareSources]
  srcDir := sources / "vendor" / "BrownianMotion"
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, 3⟩]

lean_lib LevyStochCalc where
  needs := #[prepareSources]
  srcDir := sources / "vendor" / "LevyStochCalc"
  leanOptions := #[⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, 3⟩]

lean_lib FunctionalInequalities where
  needs := #[prepareSources]
  srcDir := sources

@[default_target]
lean_lib KlsLean where
  needs := #[prepareSources]
