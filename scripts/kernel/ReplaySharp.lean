import Lean

/- Reconstruct the closed public proof-term slice and kernel-check every new declaration.
   Only four kinds can enter. No assumptions or unchecked insertions are supported. -/
open Lean
namespace ExportReplay

abbrev ReadM := ReaderT ByteArray (StateT Nat IO)
@[inline] def byte : ReadM Nat := do
  let p ← get
  let b ← read
  if p ≥ b.size then throw <| IO.userError "Truncated data"
  set (p+1)
  return (b.get! p).toNat
@[inline] def word : ReadM Nat := do
  let p ← get
  let b ← read
  if p+4 > b.size then throw <| IO.userError "Truncated index"
  set (p+4)
  return (b.get! p).toNat + 256 * ((b.get! (p+1)).toNat +
    256 * ((b.get! (p+2)).toNat + 256 * (b.get! (p+3)).toNat))
def text : ReadM String := do
  let n ← word
  let p ← get
  let b ← read
  if p+n > b.size then throw <| IO.userError "Truncated string"
  set (p+n)
  let some str := String.fromUTF8? (b.extract p (p+n)) | throw <| IO.userError "Invalid string"
  return str
def natural : ReadM Nat := do
  let some n := (← text).toNat? | throw <| IO.userError "Bad natural number"
  return n
@[inline] def refAt {α : Type} (a : Array α) : ReadM α := do
  let i ← word
  if h : i < a.size then return a[i]
  throw <| IO.userError s!"Bad reference {i} of {a.size}"
def refs {α : Type} (a : Array α) : ReadM (List α) := do
  let n ← word
  let mut xs := []
  for _ in [:n] do xs := (← refAt a)::xs
  return xs.reverse

def names : ReadM (Array Name) := do
  let n ← word
  let mut a := (Array.emptyWithCapacity (n+1)).push Name.anonymous
  for _ in [:n] do
    let tag ← byte
    let p ← refAt a
    match tag with
    | 0 => a := a.push (.str p (← text))
    | 1 => a := a.push (.num p (← natural))
    | _ => throw <| IO.userError "Unrecognized name"
  return a

def levels (ns : Array Name) : ReadM (Array Level) := do
  let n ← word
  let mut a := (Array.emptyWithCapacity (n+1)).push Level.zero
  for _ in [:n] do
    let v ← match ← byte with
    | 0 => pure <| Level.param (← refAt ns)
    | 1 => pure <| Level.succ (← refAt a)
    | 2 => pure <| Level.max (← refAt a) (← refAt a)
    | 3 => pure <| Level.imax (← refAt a) (← refAt a)
    | _ => throw <| IO.userError "Unrecognized level"
    a := a.push v
  return a

def binder : ReadM BinderInfo := do
  match ← byte with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw <| IO.userError "Unrecognized binder"

def exprs (ns : Array Name) (ls : Array Level) : ReadM (Array Expr) := do
  let n ← word
  let mut a : Array Expr := Array.emptyWithCapacity n
  for _ in [:n] do
    let v ← match ← byte with
    | 0 => pure <| Expr.bvar (← word)
    | 1 => pure <| Expr.sort (← refAt ls)
    | 2 => pure <| Expr.const (← refAt ns) (← refs ls)
    | 3 => pure <| Expr.app (← refAt a) (← refAt a)
    | 4 => pure <| Expr.lam (← refAt ns) (← refAt a) (← refAt a) (← binder)
    | 5 => pure <| Expr.forallE (← refAt ns) (← refAt a) (← refAt a) (← binder)
    | 6 => pure <| Expr.letE (← refAt ns) (← refAt a) (← refAt a) (← refAt a) ((← byte) != 0)
    | 7 => pure <| Expr.lit (.natVal (← natural))
    | 8 => pure <| Expr.lit (.strVal (← text))
    | 9 => pure <| Expr.proj (← refAt ns) (← word) (← refAt a)
    | _ => throw <| IO.userError "Unrecognized expression"
    a := a.push v
  return a

def declaration (ns : Array Name) (es : Array Expr) : ReadM Declaration := do
  let tag ← byte
  if tag == 3 then
    let ps ← refs ns
    let np ← word
    let nt ← word
    let mut ts := []
    for _ in [:nt] do
      let name ← refAt ns
      let type ← refAt es
      let nc ← word
      let mut cs := []
      for _ in [:nc] do
        let cname ← refAt ns
        let ctype ← refAt es
        cs := ({name := cname, type := ctype} : Constructor)::cs
      ts := ({name,type,ctors := cs.reverse} : InductiveType)::ts
    return .inductDecl ps np ts.reverse false
  let name ← refAt ns
  let levelParams ← refs ns
  let type ← refAt es
  let value ← refAt es
  let all ← refs ns
  match tag with
  | 0 => return .thmDecl {name,levelParams,type,value,all}
  | 1 =>
    let hints ← match ← byte with
    | 0 => pure ReducibilityHints.opaque
    | 1 => pure ReducibilityHints.abbrev
    | 2 => pure <| ReducibilityHints.regular (← word).toUInt32
    | _ => throw <| IO.userError "Bad hint"
    return .defnDecl {name,levelParams,type,value,all,hints,safety := .safe}
  | 2 => return .opaqueDecl {name,levelParams,type,value,all,isUnsafe := false}
  | _ => throw <| IO.userError "Unrecognized declaration"

def report (s : String) : IO Unit := do
  IO.println s!"{← IO.monoMsNow} {s}"
  (← IO.getStdout).flush

def replay (env : Environment) (ns : Array Name) (es : Array Expr) : ReadM Environment := do
  let n ← word
  report s!"Rechecking {n} declarations with trust level {env.header.trustLevel}"
  let mut checked := env.toKernelEnv
  for i in [:n] do
    let d ← declaration ns es
    if i % 100 == 0 then
      report s!"{i}/{n} next {d.getNames.headD .anonymous}"
    match checked.addDeclCore 0 0 d none with
    | .ok env' => checked := env'
    | .error ex =>
      throw <| IO.userError s!"Kernel rejected {i} {d.getNames} : {← (ex.toMessageData {}).toString}"
  report s!"Kernel accepted all {n} declarations"
  return Environment.ofKernelEnv checked

def decode {α : Type} (f : String) (m : ReadM α) : IO α := do
  let b ← IO.FS.readBinFile f
  let (a,i) ← (m.run b).run 0
  if i != b.size then throw <| IO.userError s!"Unused data in {f}"
  return a

end ExportReplay
open ExportReplay

def main : IO Unit := do
  initSearchPath (← findSysroot)
  report "Importing pinned Mathlib"
  let raw ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let env := raw.setMainModule `ReciprocalVojtaSharp
  let ns ← decode "Sharp.names" names
  let ls ← decode "Sharp.lvls" (levels ns)
  report s!"Names {ns.size}, universe levels {ls.size}"
  let es ← decode "Sharp.expr" (exprs ns ls)
  report s!"Expressions {es.size}"
  let finalEnv ← decode "Sharp.decls" (replay env ns es)
  let some (.thmInfo th) := finalEnv.toKernelEnv.find? `Arithmetic.V.SharpForm.towerCondition_5
    | throw <| IO.userError "Missing required sharp theorem"
  if th.type != mkConst `Arithmetic.V.SharpForm.TowerCondition_5 then
    throw <| IO.userError "Unexpected type"
  let mut result := finalEnv
  for nsName in [`AbcStatement,`Arithmetic,`Arithmetic.V,`Arithmetic.V.EffectiveForm,`Arithmetic.V.SharpForm] do
    result := result.registerNamespace nsName
  writeModule result "out/ReciprocalVojtaSharp.olean"
  report "Wrote kernel-checked module ReciprocalVojtaSharp"
