module

public meta import Lean

public meta section

/-! Build-time inspection only: this module supplies no mathematical axiom or
proof rule. The command rejects additional transitive axioms in every compiled
Bruck declaration, including declarations outside the final theorem's closure. -/
open Lean Elab Command

elab "#audit_bruck_axioms" : command => do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Quot.sound]
  let mut checked : Nat := 0
  for (name, ci) in env.constants.toList do
    let moduleName := (← findModuleOf? name).getD .anonymous
    if moduleName == `Bruck || moduleName.toString.startsWith "Bruck." ||
        name.toString.startsWith "Bruck." then
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial project declaration: {name}"
      match ci with
      | .axiomInfo _ => throwError "Project axiom declaration: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      checked := checked + 1
  if checked == 0 then
    throwError "Axiom audit found no Bruck declarations"
  logInfo m!"Axiom allowlist passed for {checked} Bruck declarations: propext, Quot.sound"
