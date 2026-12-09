import Lean
import Protop.Internal.Core
import Protop.Internal.Logic

set_option relaxedAutoImplicit false

namespace Protop.Internal.DSL

open Lean Elab Term Meta Parser
open Protop Protop.Internal

declare_syntax_cat mbBinder
syntax ident ":" term : mbBinder

declare_syntax_cat mbTerm
syntax:max ident : mbTerm
syntax:max num : mbTerm
syntax:max "⊤" : mbTerm
syntax:max "⊥" : mbTerm
syntax:max "$(" term ")" : mbTerm
syntax:max ident "(" sepBy(mbTerm, ",") ")" : mbTerm
syntax:max "$(" term ")" "(" sepBy(mbTerm, ",") ")" : mbTerm
syntax:max "(" mbTerm ")" : mbTerm
syntax:max "(" mbTerm "," mbTerm,+ ")" : mbTerm
syntax:max "{" ident ":" term "|" mbTerm "}" : mbTerm
syntax:80 mbTerm:80 "." fieldIdx : mbTerm
syntax:70 mbTerm:70 "@" mbTerm:71 : mbTerm
syntax:51 mbTerm:51 "=" mbTerm:51 : mbTerm
syntax:51 mbTerm:51 "∈" mbTerm:51 : mbTerm
syntax:40 "¬" mbTerm:40 : mbTerm
syntax:35 mbTerm:36 "∧" mbTerm:35 : mbTerm
syntax:30 mbTerm:31 "∨" mbTerm:30 : mbTerm
syntax:25 mbTerm:26 "⇒" mbTerm:25 : mbTerm
syntax:21 mbTerm:21 "⇔" mbTerm:21 : mbTerm
syntax:10 "∀" ident ":" term "," mbTerm:10 : mbTerm
syntax:10 "∃" ident ":" term "," mbTerm:10 : mbTerm
syntax:10 "∃!" ident ":" term "," mbTerm:10 : mbTerm
syntax:10 "fun" ident ":" term "=>" mbTerm:10 : mbTerm

syntax "mb[" "⊢" mbTerm "]" : term
syntax "mb[" sepBy1(mbBinder, ",") "⊢" mbTerm "]" : term
syntax "mb_ctx[" term "⊢" mbTerm "]" : term
syntax "mb_sub{" ident ":" term "|" mbTerm "}" : term

structure MbCtx where
  ctxOb : Expr
  vars : List (Name × Expr)

private def getMorDomCod (m : Expr) : TermElabM (Expr × Expr) := do
  let ty ← whnf (← inferType m)
  let dom ← mkFreshExprMVar (mkConst ``Protop.Ob)
  let cod ← mkFreshExprMVar (mkConst ``Protop.Ob)
  let target := mkApp2 (mkConst ``Protop.Mor) dom cod
  unless ← isDefEq ty target do
    throwError "expected a Protop morphism `Mor _ _`, got {ty}"
  return (← instantiateMVars dom, ← instantiateMVars cod)

private def adaptToCtx (ctx : MbCtx) (m : Expr) : TermElabM Expr := do
  let (dom, _) ← getMorDomCod m
  if ← isDefEq dom ctx.ctxOb then
    return m
  else if ← isDefEq dom (mkConst ``Protop.Ob.top) then
    let bang ← mkAppM ``Protop.Mor.bang #[ctx.ctxOb]
    withTransparency .default <| mkAppM ``Protop.Mor.comp #[m, bang]
  else
    throwError "morphism domain mismatch: expected {ctx.ctxOb} or Ob.top, got {dom}"

private def mkCompSmart (f g : Expr) : TermElabM Expr := do
  if f.isAppOfArity ``Protop.Mor.id 1 then
    return g
  else if g.isAppOfArity ``Protop.Mor.id 1 then
    return f
  else
    mkAppM ``Protop.Mor.comp #[f, g]

private def MbCtx.extend (ctx : MbCtx) (name : Name) (tyOb : Expr) : TermElabM MbCtx := do
  let newOb ← mkAppM ``Protop.Ob.prod #[ctx.ctxOb, tyOb]
  let fstM ← mkAppOptM ``Protop.Mor.fst #[some ctx.ctxOb, some tyOb]
  let sndM ← mkAppOptM ``Protop.Mor.snd #[some ctx.ctxOb, some tyOb]
  let mut newVars : List (Name × Expr) := []
  for (vName, vMor) in ctx.vars do
    let weakened ← mkCompSmart vMor fstM
    newVars := newVars ++ [(vName, weakened)]
  return { ctxOb := newOb, vars := (name, sndM) :: newVars }

private partial def mkRightTupleOb (tys : List Expr) : TermElabM Expr := do
  match tys with
  | [] => return mkConst ``Protop.Ob.top
  | [ty] => return ty
  | ty :: rest =>
    let r ← mkRightTupleOb rest
    mkAppM ``Protop.Ob.prod #[ty, r]

private partial def mkCtxVarsForRightTuple (names : List Name) (tys : List Expr) :
    TermElabM (List (Name × Expr)) := do
  match names, tys with
  | [], [] => return []
  | [n], [ty] =>
    let idM ← mkAppOptM ``Protop.Mor.id #[some ty]
    return [(n, idM)]
  | n :: ns, ty :: rest =>
    let rOb ← mkRightTupleOb rest
    let fstM ← mkAppOptM ``Protop.Mor.fst #[some ty, some rOb]
    let sndM ← mkAppOptM ``Protop.Mor.snd #[some ty, some rOb]
    let restVars ← mkCtxVarsForRightTuple ns rest
    let mapped ← restVars.mapM fun (vName, vMor) => do
      let comp ← mkCompSmart vMor sndM
      return (vName, comp)
    return (n, fstM) :: mapped
  | _, _ => throwError "internal error: mismatched binder names and types"

private def MbCtx.fromBinders (binders : Array (Name × Expr)) : TermElabM MbCtx := do
  let mut seen : List Name := []
  for (n, _) in binders do
    if seen.contains n then
      throwError "duplicate binder name `{n}` in Protop `mb[...]` context"
    seen := n :: seen
  let names := binders.toList.map (·.1)
  let tys := binders.toList.map (·.2)
  let ctxOb ← mkRightTupleOb tys
  let vars ← mkCtxVarsForRightTuple names tys
  return { ctxOb, vars }

private partial def mkPairRight (ctx : MbCtx) (args : List Expr) : TermElabM Expr := do
  match args with
  | [] => mkAppM ``Protop.Mor.bang #[ctx.ctxOb]
  | [a] => return a
  | a :: rest =>
    let r ← mkPairRight ctx rest
    mkAppM ``Protop.Mor.pair #[a, r]

private def elabObExpr (stx : Term) : TermElabM Expr := do
  let ty ← elabTerm stx (some (mkConst ``Protop.Ob))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars ty

private def applyMbCall (ctx : MbCtx) (fnStx : Term) (args : List Expr) : TermElabM Expr := do
  if args.isEmpty then
    let fn ← elabTerm fnStx none
    synthesizeSyntheticMVarsNoPostponing
    adaptToCtx ctx fn
  else
    let tupleArg ← mkPairRight ctx args
    let (_, argOb) ← getMorDomCod tupleArg
    let codMVar ← mkFreshExprMVar (mkConst ``Protop.Ob)
    let expectedFnTy := mkApp2 (mkConst ``Protop.Mor) argOb codMVar
    let fn ← elabTerm fnStx (some expectedFnTy)
    synthesizeSyntheticMVarsNoPostponing
    withTransparency .default <| mkAppM ``Protop.Mor.comp #[fn, tupleArg]

private def mkProjMorphism (m : Expr) (idx : Nat) : TermElabM Expr := do
  let (dom, cod) ← getMorDomCod m
  let A ← mkFreshExprMVar (mkConst ``Protop.Ob)
  let B ← mkFreshExprMVar (mkConst ``Protop.Ob)
  let prodAB ← mkAppM ``Protop.Ob.prod #[A, B]
  unless ← withDefault (isDefEq cod prodAB) do
    throwError "expected product codomain `_ ×ₜ _`, got {cod}"
  let A ← instantiateMVars A
  let B ← instantiateMVars B
  let ab ← mkAppM ``Protop.Ob.prod #[A, B]
  if idx == 1 then
    let fstM ← mkAppOptM ``Protop.Mor.fst #[some A, some B]
    mkAppOptM ``Protop.Mor.comp #[some dom, some ab, some A, some fstM, some m]
  else if idx == 2 then
    let sndM ← mkAppOptM ``Protop.Mor.snd #[some A, some B]
    mkAppOptM ``Protop.Mor.comp #[some dom, some ab, some B, some sndM, some m]
  else
    throwError "Protop tuple projection only supports `.1` and `.2`, got `.{idx}`"

private partial def elabMbTerm (ctx : MbCtx) (stx : TSyntax `mbTerm) : TermElabM Expr :=
  withRef stx do
  match stx with
  | `(mbTerm| $id:ident) =>
    let name := id.getId
    match ctx.vars.find? (fun p => p.1 == name) with
    | some (_, varMor) => return varMor
    | none =>
      let m ← elabTerm id none
      synthesizeSyntheticMVarsNoPostponing
      adaptToCtx ctx m
  | `(mbTerm| $n:num) =>
    let numMor ← mkAppM ``Protop.Mor.numeral #[mkNatLit n.getNat]
    adaptToCtx ctx numMor
  | `(mbTerm| ⊤) =>
    mkAppOptM ``Protop.Internal.tt #[some ctx.ctxOb]
  | `(mbTerm| ⊥) =>
    mkAppOptM ``Protop.Internal.ff #[some ctx.ctxOb]
  | `(mbTerm| $($t:term)) =>
    let m ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    adaptToCtx ctx m
  | `(mbTerm| $f:ident ( $[$args],* )) =>
    let name := f.getId
    if (ctx.vars.find? (fun p => p.1 == name)).isSome then
      throwError "identifier `{name}` is bound in the Protop context and cannot be called with external morphism syntax `{name}(...)`; use `{name} @ ...` for internal exponential application or `$({name})(...)` to refer to an ambient Lean morphism"
    let argExprs ← args.toList.mapM (elabMbTerm ctx)
    applyMbCall ctx f argExprs
  | `(mbTerm| $($t:term) ( $[$args],* )) =>
    let argExprs ← args.toList.mapM (elabMbTerm ctx)
    applyMbCall ctx t argExprs
  | `(mbTerm| ( $a:mbTerm )) =>
    elabMbTerm ctx a
  | `(mbTerm| ( $a:mbTerm , $[$bs:mbTerm],* )) =>
    let aExpr ← elabMbTerm ctx a
    let bExprs ← bs.toList.mapM (elabMbTerm ctx)
    mkPairRight ctx (aExpr :: bExprs)
  | `(mbTerm| $e:mbTerm . $fidx:fieldIdx) =>
    let some idx := fidx.raw.isFieldIdx? | throwError "invalid field index in Protop projection"
    let m ← elabMbTerm ctx e
    mkProjMorphism m idx
  | `(mbTerm| $f:mbTerm @ $a:mbTerm) =>
    let fExpr ← elabMbTerm ctx f
    let aExpr ← elabMbTerm ctx a
    let (_, fCod) ← getMorDomCod fExpr
    let (aDom, aCod) ← getMorDomCod aExpr
    let X ← mkFreshExprMVar (mkConst ``Protop.Ob)
    let Y ← mkFreshExprMVar (mkConst ``Protop.Ob)
    let expYX ← mkAppM ``Protop.Ob.exp #[Y, X]
    unless ← withDefault (isDefEq fCod expYX) do
      throwError "expected exponential codomain `_ ^ₜ _`, got {fCod}"
    unless ← withDefault (isDefEq aCod X) do
      throwError "exponential application argument type mismatch: expected {← instantiateMVars X}, got {aCod}"
    unless ← withDefault (isDefEq aDom ctx.ctxOb) do
      throwError "exponential application domain mismatch"
    let X ← instantiateMVars X
    let Y ← instantiateMVars Y
    let expOb ← mkAppM ``Protop.Ob.exp #[Y, X]
    let p ← mkAppOptM ``Protop.Mor.pair #[some ctx.ctxOb, some expOb, some X, some fExpr, some aExpr]
    let pCod ← mkAppM ``Protop.Ob.prod #[expOb, X]
    let evalM ← mkAppOptM ``Protop.Mor.eval #[some X, some Y]
    mkAppOptM ``Protop.Mor.comp #[some ctx.ctxOb, some pCod, some Y, some evalM, some p]
  | `(mbTerm| $a:mbTerm = $b:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let bExpr ← elabMbTerm ctx b
    mkAppM ``Protop.Internal.eq #[aExpr, bExpr]
  | `(mbTerm| $a:mbTerm ∈ $s:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let sExpr ← elabMbTerm ctx s
    mkAppM ``Protop.Internal.mem #[aExpr, sExpr]
  | `(mbTerm| ¬ $a:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    mkAppM ``Protop.Internal.not #[aExpr]
  | `(mbTerm| $a:mbTerm ∧ $b:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let bExpr ← elabMbTerm ctx b
    mkAppM ``Protop.Internal.and #[aExpr, bExpr]
  | `(mbTerm| $a:mbTerm ∨ $b:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let bExpr ← elabMbTerm ctx b
    mkAppM ``Protop.Internal.or #[aExpr, bExpr]
  | `(mbTerm| $a:mbTerm ⇒ $b:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let bExpr ← elabMbTerm ctx b
    mkAppM ``Protop.Internal.imp #[aExpr, bExpr]
  | `(mbTerm| $a:mbTerm ⇔ $b:mbTerm) =>
    let aExpr ← elabMbTerm ctx a
    let bExpr ← elabMbTerm ctx b
    mkAppM ``Protop.Internal.iff #[aExpr, bExpr]
  | `(mbTerm| ∀ $x:ident : $ty:term , $body:mbTerm) =>
    let tyOb ← elabObExpr ty
    let ctx' ← ctx.extend x.getId tyOb
    let bodyExpr ← elabMbTerm ctx' body
    mkAppM ``Protop.Internal.forallₜ #[bodyExpr]
  | `(mbTerm| ∃ $x:ident : $ty:term , $body:mbTerm) =>
    let tyOb ← elabObExpr ty
    let ctx' ← ctx.extend x.getId tyOb
    let bodyExpr ← elabMbTerm ctx' body
    mkAppM ``Protop.Internal.existsₜ #[bodyExpr]
  | `(mbTerm| ∃! $x:ident : $ty:term , $body:mbTerm) =>
    let tyOb ← elabObExpr ty
    let ctx' ← ctx.extend x.getId tyOb
    let bodyExpr ← elabMbTerm ctx' body
    mkAppM ``Protop.Internal.existsUniqueₜ #[bodyExpr]
  | `(mbTerm| fun $x:ident : $ty:term => $body:mbTerm) =>
    let tyOb ← elabObExpr ty
    let ctx' ← ctx.extend x.getId tyOb
    let bodyExpr ← elabMbTerm ctx' body
    mkAppM ``Protop.Mor.curry #[bodyExpr]
  | `(mbTerm| { $x:ident : $ty:term | $body:mbTerm }) =>
    let tyOb ← elabObExpr ty
    let ctx' ← ctx.extend x.getId tyOb
    let bodyExpr ← elabMbTerm ctx' body
    let (_, bodyCod) ← getMorDomCod bodyExpr
    unless ← withDefault (isDefEq bodyCod (mkConst ``Protop.Ob.omega)) do
      throwError "set comprehension body must be a predicate (codomain `Protop.Ob.omega`), got codomain {bodyCod}; use `fun {x.getId} : ... => ...` for general functions"
    mkAppM ``Protop.Mor.curry #[bodyExpr]
  | _ => throwUnsupportedSyntax

private def elabBinder (stx : TSyntax `mbBinder) : TermElabM (Name × Expr) := do
  match stx with
  | `(mbBinder| $x:ident : $ty:term) =>
    let tyOb ← elabObExpr ty
    return (x.getId, tyOb)
  | _ => throwUnsupportedSyntax

elab_rules : term
  | `(mb[ ⊢ $body:mbTerm ]) => do
    let ctx ← MbCtx.fromBinders #[]
    elabMbTerm ctx body
  | `(mb[ $[$bs:mbBinder],* ⊢ $body:mbTerm ]) => do
    let binders ← bs.mapM elabBinder
    let ctx ← MbCtx.fromBinders binders
    elabMbTerm ctx body
  | `(mb_ctx[ $ctxStx:term ⊢ $body:mbTerm ]) => do
    let ctxOb ← elabObExpr ctxStx
    let ctx : MbCtx := { ctxOb, vars := [] }
    elabMbTerm ctx body
  | `(mb_sub{ $x:ident : $ty:term | $body:mbTerm }) => do
    let tyOb ← elabObExpr ty
    let ctx ← MbCtx.fromBinders #[(x.getId, tyOb)]
    let predExpr ← elabMbTerm ctx body
    let (_, predCod) ← getMorDomCod predExpr
    unless ← withDefault (isDefEq predCod (mkConst ``Protop.Ob.omega)) do
      throwError "comprehension subobject body must be a predicate (codomain `Protop.Ob.omega`), got codomain {predCod}"
    mkAppM ``Protop.Internal.Comp #[predExpr]

end Protop.Internal.DSL
