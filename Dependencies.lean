-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean

/-! Restrict the source imports, list the direct dependency
edges between local declarations, and check the transitive axiom sets. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names : NameSet := {}
  let mut modules := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Manuscript).isPrefixOf mod then
      modules := modules.push mod
      for ci in data.constants do
        if ci.isAxiom then throwError "Local axiom: {ci.name}"
        names := names.insert ci.name
  if names.isEmpty then throwError "No project declarations found"
  logInfo m!"Local modules {modules}"
  for n in names do
    let some ci := env.find? n | throwError "Missing declaration: {n}"
    let deps := ci.getUsedConstantsAsSet.toList.filter (fun d => names.contains d)
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless [`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} of {n}"
    logInfo m!"{n} -> {deps}, transitive axioms {axs}"
