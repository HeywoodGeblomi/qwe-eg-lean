module
public import Lean
import all Lean.Util.CollectAxioms

open Lean

/-- Audit every compiled declaration in the given modules, including private
    and generated declarations. Arguments before "--" are roots to import;
    arguments after "--" are the modules to audit.
    Shares one traversal cache across declarations to avoid repeated walks. -/
public def main (args : List String) : IO UInt32 := do
  let roots := args.takeWhile (· != "--")
  let mods := (args.dropWhile (· != "--")).drop 1
  if roots.isEmpty || mods.isEmpty then
    IO.eprintln "full axiom audit failed: no modules specified"
    return 1
  initSearchPath (← findSysroot)
  let env ← importModules (roots.toArray.map fun m => { module := m.toName }) {}
  let allowed : List Name := ["propext".toName, "Classical.choice".toName, "Quot.sound".toName]
  let exported := exportedAxiomsExt.getState env
  let mut cache : CollectAxioms.State := {}
  let mut checked := 0
  let mut bad := 0
  for m in mods do
    let some idx := env.getModuleIdx? m.toName
      | IO.eprintln s!"full axiom audit failed: module {m} is not imported by the default targets"
        return 1
    let data := env.header.moduleData[idx.toNat]!
    for c in data.constNames do
      if (env.find? c).isNone then
        IO.eprintln s!"full axiom audit failed: cannot read declaration {c} in {m}"
        return 1
      let (axs, next) := (CollectAxioms.collectAndGet exported.find? c).run env |>.run cache
      cache := next
      checked := checked + 1
      let disallowed := axs.filter fun a => !allowed.contains a
      unless disallowed.isEmpty do
        IO.eprintln s!"{m}: {c} depends on nonstandard axioms: {disallowed}"
        bad := bad + 1
  if checked == 0 then
    IO.eprintln "full axiom audit failed: no declarations checked"
    return 1
  if bad != 0 then
    IO.eprintln s!"full axiom audit failed: {bad} declaration(s) use nonstandard axioms"
    return 1
  IO.println s!"full axiom audit ok ({checked} declarations in {mods.length} modules; only propext, Classical.choice, Quot.sound)"
  return 0
