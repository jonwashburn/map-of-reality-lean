import Lean

open Lean

/-!
Per-module axiom auditor for `map-of-reality-lean`.

Usage:
  lake env lean --run scripts/audit_module.lean MapOfReality.Quantum.Q0005

Imports the precompiled module `.olean`, inspects every constant declared
directly inside that module, collects its transitive axiom dependencies via
`Lean.CollectAxioms.collect`, and fails with non-zero exit status if ANY
constant depends on an axiom outside `{propext, Classical.choice, Quot.sound}`.
-/

def allowedAxioms : NameSet :=
  NameSet.empty.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

def main (args : List String) : IO UInt32 := do
  let [modStr] := args
    | IO.eprintln "usage: audit_module.lean <Module.Name>"
      return 2
  initSearchPath (← findSysroot)
  let modName := modStr.toName
  let env ← importModules #[{ module := modName }] {}
  let some modIdx := env.getModuleIdx? modName
    | IO.eprintln s!"error: module {modName} not found in imported environment"
      return 2
  let modData := env.header.moduleData[modIdx.toNat]!
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut unionAxioms : NameSet := {}
  let mut badList : Array (Name × List Name) := #[]

  for cname in modData.constNames do
    if let some cinfo := env.find? cname then
      constants := constants + 1
      match cinfo with
      | .thmInfo _ => theorems := theorems + 1
      | _ => pure ()
      let (_, st) := (CollectAxioms.collect cname).run env {}
      let mut bad : List Name := []
      for ax in st.axioms do
        unionAxioms := unionAxioms.insert ax
        if !allowedAxioms.contains ax then
          bad := ax :: bad
      if !bad.isEmpty then
        badList := badList.push (cname, bad.reverse)

  let axNames := (unionAxioms.toList.map (fun n => s!"\"{n}\"")).mergeSort (· < ·)
  let axJson := "[" ++ String.intercalate ", " axNames ++ "]"
  IO.println s!"\{\"module\": \"{modName}\", \"constants\": {constants}, \"theorems\": {theorems}, \"outside_allowed\": {badList.size}, \"axioms\": {axJson}}"
  if badList.size > 0 then
    for (cname, bad) in badList[:min badList.size 20] do
      IO.eprintln s!"DISALLOWED AXIOM in {cname}: {bad}"
    return 1
  return 0
