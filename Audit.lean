import Lean
import EqualUnions

/-! Check every theorem in the library, including private lemmas. -/
open Lean Elab Command

/-- Inspect declarations in every imported module under the given prefix.
A shared traversal visits each transitive dependency only once. -/
def ProofAudit.checkModules (prefixName : Name) : CommandElabM Unit := do
  let env ← getEnv
  let header := env.header
  let mut state : CollectAxioms.State := {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules := 0
  let mut checked := 0
  for name in header.moduleNames, data in header.moduleData do
    unless prefixName.isPrefixOf name do continue
    modules := modules + 1
    for decl in data.constants do
      if let .axiomInfo _ := decl then
        throwError "Unexpected axiom {decl.name}"
      if let .thmInfo _ := decl then
        let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
        state := next
        for ax in state.axioms do
          unless allowed.contains ax do
            throwError "{decl.name} uses {ax}"
        checked := checked + 1
  if checked == 0 then throwError "No declarations found"
  logInfo m!"Checked {checked} theorem declarations in {modules} module(s) under {prefixName}."
  logInfo m!"Axioms used: {state.axioms}"

run_cmd ProofAudit.checkModules `EqualUnions
