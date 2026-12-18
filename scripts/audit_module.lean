import Lean

open Lean

/-!
Per-module soundness and axiom auditor for `map-of-reality-lean`.

Usage:
  lake env lean --run scripts/audit_module.lean MapOfReality.Quantum.Q0005

Imports the compiled module `.olean` with environment extensions loaded
(`loadExts := true`), inspects every constant declared in that module, and fails
with non-zero exit status if:
  * the module declares zero constants or any declared constant is missing;
  * any constant depends on an axiom outside `{propext, Classical.choice, Quot.sound}`
    (catching `sorryAx`, custom axioms, `Lean.ofReduceBool`, and `Lean.trustCompiler`);
  * any constant is an `axiom` or `opaque` declaration;
  * any constant is marked `unsafe` or `partial`;
  * any constant carries an `@[implemented_by ...]` or `@[extern ...]` override.
-/

def allowedAxioms : NameSet :=
  NameSet.empty.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

def main (args : List String) : IO UInt32 := do
  let [modStr] := args
    | IO.eprintln "usage: audit_module.lean <Module.Name>"
      return 2
  initSearchPath (← findSysroot)
  let modName := modStr.toName
  let env ← importModules #[{ module := modName }] {} (loadExts := true)
  let some modIdx := env.getModuleIdx? modName
    | IO.eprintln s!"error: module {modName} not found in imported environment"
      return 2
  let modData := env.header.moduleData[modIdx.toNat]!
  let isSafeUnsafeRec (cname : Name) : Bool :=
    match cname with
    | .str parent "_unsafe_rec" =>
      match env.find? parent with
      | some (.defnInfo v) => v.safety == .safe
      | _ => false
    | _ => false
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  let mut unionAxioms : NameSet := {}
  let mut badAxioms : Array (Name × List Name) := #[]
  let mut badDecls : Array String := #[]

  for cname in modData.constNames do
    match env.find? cname with
    | none =>
      badDecls := badDecls.push s!"MISSING_CONST {cname}"
    | some cinfo =>
      constants := constants + 1
      match cinfo with
      | .thmInfo _ => theorems := theorems + 1
      | .opaqueInfo _ => badDecls := badDecls.push s!"OPAQUE {cname}"
      | .axiomInfo _ => badDecls := badDecls.push s!"AXIOM_DECL {cname}"
      | _ => pure ()
      if cinfo.isUnsafe then
        badDecls := badDecls.push s!"UNSAFE {cname}"
      if cinfo.isPartial && !isSafeUnsafeRec cname then
        badDecls := badDecls.push s!"PARTIAL {cname}"
      if (Compiler.getImplementedBy? env cname).isSome then
        badDecls := badDecls.push s!"IMPLEMENTED_BY {cname}"
      if isExtern env cname then
        badDecls := badDecls.push s!"EXTERN {cname}"
      let (_, st) := (CollectAxioms.collect cname).run env {}
      let mut bad : List Name := []
      for ax in st.axioms do
        unionAxioms := unionAxioms.insert ax
        if !allowedAxioms.contains ax then
          bad := ax :: bad
      if !bad.isEmpty then
        badAxioms := badAxioms.push (cname, bad.reverse)

  if constants == 0 then
    badDecls := badDecls.push "EMPTY_MODULE"

  let axNames := (unionAxioms.toList.map (fun n => s!"\"{n}\"")).mergeSort (· < ·)
  let axJson := "[" ++ String.intercalate ", " axNames ++ "]"
  let totalBad := badAxioms.size + badDecls.size
  IO.println s!"\{\"module\": \"{modName}\", \"constants\": {constants}, \"theorems\": {theorems}, \"outside_allowed\": {badAxioms.size}, \"bad_decls\": {badDecls.size}, \"axioms\": {axJson}}"
  if totalBad > 0 then
    for (cname, bad) in badAxioms[:min badAxioms.size 20] do
      IO.eprintln s!"DISALLOWED AXIOM in {cname}: {bad}"
    for msg in badDecls[:min badDecls.size 20] do
      IO.eprintln s!"DISALLOWED DECL: {msg}"
    return 1
  return 0
