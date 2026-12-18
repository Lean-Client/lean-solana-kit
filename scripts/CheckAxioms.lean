import Program
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

-- Program and the project's other modules share one Lake library output directory.
-- Inspect declarations by module, independent of namespaces and syntax.
run_elab do
  let env ← getEnv
  let some root := (← findOLean `Program).parent | throwError "missing Program output directory"
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless root.components.isPrefixOf (← findOLean mod).components do continue
    for c in data.constants do
      unless c.isTheorem || c matches .axiomInfo _ do continue
      -- Generated equation lemmas are checked too, but cannot supply a missing source theorem.
      if c.isTheorem && (← findDeclarationRanges? c.name).isSome then count := count + 1
      let axs ← collectAxioms c.name
      logInfo m!"'{c.name}' depends on axioms: {axs.toList}"
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          logError m!"{mod}: '{c.name}' depends on unsupported axiom '{ax}'"
  if count == 0 then
    throwError "no project theorem in Program or its imports"
