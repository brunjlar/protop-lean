import Lean.Elab.Tactic
import Protop.Syntax
import Protop.Combinators

set_option relaxedAutoImplicit false

namespace Protop

private theorem bool_and_left_p : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_right_p : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

theorem Ob.prod_fst_isPure {X Y : Ob} (h : (X ×ₜ Y).isPure = Bool.true) : X.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && Bool.true && X.raw.isPure && Y.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Ob.prod_snd_isPure {X Y : Ob} (h : (X ×ₜ Y).isPure = Bool.true) : Y.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && Bool.true && X.raw.isPure && Y.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Ob.fib_f_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Ob.fib f g).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Ob.fib_g_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Ob.fib f g).isPure = Bool.true) : g.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.comp_lhs_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (h : (f ∘ g).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.comp_rhs_isPure {X Y Z : Ob} {f : Y ⟶ Z} {g : X ⟶ Y}
    (h : (f ∘ g).isPure = Bool.true) : g.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.pi1_f_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Mor.pi1 f g).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.pi1_g_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Mor.pi1 f g).isPure = Bool.true) : g.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.pi2_f_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Mor.pi2 f g).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.pi2_g_isPure {X Y S : Ob} {f : X ⟶ S} {g : Y ⟶ S}
    (h : (Mor.pi2 f g).isPure = Bool.true) : g.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && f.raw.isPure && g.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.fib_f_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (h : (Mor.fib f g u v p).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && u.raw.isPure && v.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p (bool_and_left_p (bool_and_left_p (bool_and_left_p h))))

theorem Mor.fib_g_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (h : (Mor.fib f g u v p).isPure = Bool.true) : g.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && u.raw.isPure && v.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p (bool_and_left_p (bool_and_left_p h)))

theorem Mor.fib_u_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (h : (Mor.fib f g u v p).isPure = Bool.true) : u.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && u.raw.isPure && v.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p (bool_and_left_p h))

theorem Mor.fib_v_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (h : (Mor.fib f g u v p).isPure = Bool.true) : v.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && u.raw.isPure && v.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.fib_p_isPure {X Y S Z : Ob} {f : X ⟶ S} {g : Y ⟶ S} {u : Z ⟶ X} {v : Z ⟶ Y}
    {p : (f ∘ u) ≅ (g ∘ v)} (h : (Mor.fib f g u v p).isPure = Bool.true) : p.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && S.raw.isPure && Z.raw.isPure &&
      f.raw.isPure && g.raw.isPure && u.raw.isPure && v.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.pair_fst_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (h : (Mor.pair u v).isPure = Bool.true) : u.isPure = Bool.true :=
  Mor.fib_u_isPure h

theorem Mor.pair_snd_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (h : (Mor.pair u v).isPure = Bool.true) : v.isPure = Bool.true :=
  Mor.fib_v_isPure h

theorem Mor.curry_f_isPure {X Y Z : Ob} {f : Ob.fib (Mor.bang Z) (Mor.bang X) ⟶ Y}
    (h : (Mor.curry f).isPure = Bool.true) : f.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && Z.raw.isPure && f.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.natRec_z_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X}
    (h : (Mor.natRec z s).isPure = Bool.true) : z.isPure = Bool.true := by
  change (X.raw.isPure && z.raw.isPure && s.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.natRec_s_isPure {X : Ob} {z : Ob.top ⟶ X} {s : X ⟶ X}
    (h : (Mor.natRec z s).isPure = Bool.true) : s.isPure = Bool.true := by
  change (X.raw.isPure && z.raw.isPure && s.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.chi_mono_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (h : (Mor.chi mono).isPure = Bool.true) : mono.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && f.raw.isPure && mono.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.omega_mono_isPure {X Y : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    (h : (Mor.omega mono).isPure = Bool.true) : mono.isPure = Bool.true := by
  change (X.raw.isPure && Y.raw.isPure && f.raw.isPure && mono.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.im_p_isPure {E B : Ob} {p : E ⟶ B}
    (h : (Mor.im p).isPure = Bool.true) : p.isPure = Bool.true := by
  change (E.raw.isPure && B.raw.isPure && p.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

theorem Mor.imDescParam_p_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z}
    {hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))}
    (h : (Mor.imDescParam p f hResp).isPure = Bool.true) : p.isPure = Bool.true := by
  change (P.raw.isPure && E.raw.isPure && B.raw.isPure && Z.raw.isPure &&
      p.raw.isPure && f.raw.isPure && hResp.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p (bool_and_left_p h))

theorem Mor.imDescParam_f_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z}
    {hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))}
    (h : (Mor.imDescParam p f hResp).isPure = Bool.true) : f.isPure = Bool.true := by
  change (P.raw.isPure && E.raw.isPure && B.raw.isPure && Z.raw.isPure &&
      p.raw.isPure && f.raw.isPure && hResp.raw.isPure) = Bool.true at h
  exact bool_and_right_p (bool_and_left_p h)

theorem Mor.imDescParam_hResp_isPure {P E B Z : Ob} {p : E ⟶ B}
    {f : Ob.fib (Mor.bang P) (Mor.bang E) ⟶ Z}
    {hResp :
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi1 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _)) ≅
      (f ∘ Mor.fib (Mor.bang P) (Mor.bang E)
          (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Mor.pi2 p p ∘ Mor.pi2 (Mor.bang P) (Mor.bang (Ob.fib p p)))
          (Proof.term _ _))}
    (h : (Mor.imDescParam p f hResp).isPure = Bool.true) : hResp.isPure = Bool.true := by
  change (P.raw.isPure && E.raw.isPure && B.raw.isPure && Z.raw.isPure &&
      p.raw.isPure && f.raw.isPure && hResp.raw.isPure) = Bool.true at h
  exact bool_and_right_p h

namespace Purity

open Lean Meta Elab Tactic

private def parseIsPureEq? (ty : Expr) : Option (Expr × Expr) := do
  let ty := ty.consumeMData
  let some (_, lhs, rhs) := ty.eq? | none
  let rhs := rhs.consumeMData
  guard (rhs.isConstOf ``Bool.true)
  let lhs := lhs.consumeMData
  let fn := lhs.getAppFn
  match fn with
  | .const (.str _ "isPure") _ =>
    if lhs.isApp then
      some (fn, lhs.appArg!.consumeMData)
    else
      none
  | _ => none

private def mkIsPureEq (arg : Expr) : MetaM Expr := do
  let ty ← whnfR (← instantiateMVars (← inferType arg))
  let fn ←
    if ty.isConstOf ``Protop.Ob then
      pure (mkConst ``Protop.Ob.isPure)
    else if ty.isAppOf ``Protop.Mor then
      pure (mkConst ``Protop.Mor.isPure)
    else if ty.isAppOf ``Protop.Proof then
      pure (mkConst ``Protop.Proof.isPure)
    else
      throwError "prove_pure: expected Ob, Mor, or Proof, got {ty}"
  let pr ← mkAppM' fn #[arg]
  mkEq pr (mkConst ``Bool.true)

private def isPureableTy (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  return ty.isConstOf ``Protop.Ob || ty.isAppOf ``Protop.Mor || ty.isAppOf ``Protop.Proof

private partial def addPureFact (arg prf : Expr) (known : Std.HashMap Expr Expr)
    (fuel : Nat := 6) (allowUnfold : Bool := true) : MetaM (Std.HashMap Expr Expr) := do
  let arg := (← instantiateMVars arg).consumeMData
  if known.contains arg then
    return known
  let mut known := known.insert arg prf
  if fuel == 0 then
    return known
  let ty ← whnfR (← instantiateMVars (← inferType arg))
  let fuel' := fuel - 1
  if ty.isAppOf ``Protop.Proof then
    let dom := (ty.getAppArgs[0]!).consumeMData
    let cod := (ty.getAppArgs[1]!).consumeMData
    let lhs := (ty.getAppArgs[2]!).consumeMData
    let rhs := (ty.getAppArgs[3]!).consumeMData
    if !known.contains dom then
      known ← addPureFact dom (← mkAppM ``Protop.Proof.dom_isPure #[prf]) known fuel' allowUnfold
    if !known.contains cod then
      known ← addPureFact cod (← mkAppM ``Protop.Proof.cod_isPure #[prf]) known fuel' allowUnfold
    if !known.contains lhs then
      known ← addPureFact lhs (← mkAppM ``Protop.Proof.lhs_isPure #[prf]) known fuel' allowUnfold
    if !known.contains rhs then
      known ← addPureFact rhs (← mkAppM ``Protop.Proof.rhs_isPure #[prf]) known fuel' allowUnfold
  else if ty.isAppOf ``Protop.Mor then
    let dom := (ty.getAppArgs[0]!).consumeMData
    let cod := (ty.getAppArgs[1]!).consumeMData
    if !known.contains dom then
      known ← addPureFact dom (← mkAppM ``Protop.Ob.dom_isPure_of_mor #[prf]) known fuel' allowUnfold
    if !known.contains cod then
      known ← addPureFact cod (← mkAppM ``Protop.Ob.cod_isPure_of_mor #[prf]) known fuel' allowUnfold
  let fn := arg.getAppFn
  let args := arg.getAppArgs
  if fn.isConstOf ``Protop.Ob.prod && args.size == 2 then
    known ← addPureFact args[0]! (← mkAppM ``Protop.Ob.prod_fst_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[1]! (← mkAppM ``Protop.Ob.prod_snd_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Ob.exp && args.size == 2 then
    known ← addPureFact args[0]! (← mkAppM ``Protop.Ob.exp_cod_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[1]! (← mkAppM ``Protop.Ob.exp_dom_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Ob.fib && args.size == 5 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Ob.fib_f_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[4]! (← mkAppM ``Protop.Ob.fib_g_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.comp && args.size == 5 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.comp_lhs_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.comp_rhs_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.pair && args.size == 5 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.pair_fst_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.pair_snd_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.pi1 && args.size == 5 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.pi1_f_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.pi1_g_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.pi2 && args.size == 5 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.pi2_f_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.pi2_g_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.fib && args.size == 9 then
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.fib_f_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[5]! (← mkAppM ``Protop.Mor.fib_g_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[6]! (← mkAppM ``Protop.Mor.fib_u_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[7]! (← mkAppM ``Protop.Mor.fib_v_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[8]! (← mkAppM ``Protop.Mor.fib_p_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.curry && args.size == 4 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.curry_f_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.natRec && args.size == 3 then
    known ← addPureFact args[1]! (← mkAppM ``Protop.Mor.natRec_z_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[2]! (← mkAppM ``Protop.Mor.natRec_s_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.chi && args.size == 4 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.chi_mono_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.omega && args.size == 4 then
    known ← addPureFact args[3]! (← mkAppM ``Protop.Mor.omega_mono_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.im && args.size == 3 then
    known ← addPureFact args[2]! (← mkAppM ``Protop.Mor.im_p_isPure #[prf]) known fuel' allowUnfold
  else if fn.isConstOf ``Protop.Mor.imDescParam && args.size == 7 then
    known ← addPureFact args[4]! (← mkAppM ``Protop.Mor.imDescParam_p_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[5]! (← mkAppM ``Protop.Mor.imDescParam_f_isPure #[prf]) known fuel' allowUnfold
    known ← addPureFact args[6]! (← mkAppM ``Protop.Mor.imDescParam_hResp_isPure #[prf]) known fuel' allowUnfold
  else if allowUnfold && !ty.isAppOf ``Protop.Proof &&
      !fn.isConstOf ``Protop.Ob.top &&
      !fn.isConstOf ``Protop.Ob.nat &&
      !fn.isConstOf ``Protop.Ob.omega &&
      !fn.isConstOf ``Protop.Mor.id &&
      !fn.isConstOf ``Protop.Mor.bang &&
      !fn.isConstOf ``Protop.Mor.eval &&
      !fn.isConstOf ``Protop.Mor.zero &&
      !fn.isConstOf ``Protop.Mor.suc &&
      !fn.isConstOf ``Protop.Mor.true &&
      !fn.isConstOf ``Protop.Mor.fst &&
      !fn.isConstOf ``Protop.Mor.snd &&
      !fn.isConstOf ``Protop.Mor.numeral then
    try
      if let some unfolded ← Meta.unfoldDefinition? arg then
        let unfolded := unfolded.headBeta.consumeMData
        if !unfolded.isLet && unfolded != arg then
          known ← addPureFact unfolded prf known fuel' allowUnfold
    catch _ => pure ()
  return known

private def collectLocalPure : MetaM (Std.HashMap Expr Expr) := do
  let mut known : Std.HashMap Expr Expr := {}
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then
      continue
    let ldeclTy ← instantiateMVars ldecl.type
    if let some (_, arg) := parseIsPureEq? ldeclTy then
      known ← addPureFact arg (Expr.fvar ldecl.fvarId) known 32 true
  return known

private partial def solvePureExpr (known : Std.HashMap Expr Expr) (rawTarget : Expr)
    (depth : Nat := 0) : MetaM (Expr × Std.HashMap Expr Expr) := do
  if depth > 256 then
    throwError "prove_pure: recursion depth exceeded at {rawTarget}"
  let target := (← instantiateMVars rawTarget).consumeMData
  if let some prf := known.get? target then
    return (prf, known)
  let targetBeta := target.headBeta.consumeMData
  if targetBeta != target then
    if let some prf := known.get? targetBeta then
      return (prf, known.insert target prf)
    let (prf, known') ← solvePureExpr known targetBeta (depth + 1)
    return (prf, known'.insert target prf)
  match target with
  | .letE n ty val body _ =>
    if (← isPureableTy ty) then
      let (valPrf, known) ← solvePureExpr known val (depth + 1)
      let res ← withLetDecl n ty val fun xExpr => do
        let xIsPureTy ← mkIsPureEq xExpr
        withLocalDeclD (n.appendAfter "_isPure") xIsPureTy fun hxExpr => do
          let known' ← addPureFact xExpr hxExpr known 4 false
          let (bodyPrf, _) ← solvePureExpr known' (body.instantiate1 xExpr) (depth + 1)
          let bodyFun ← mkLambdaFVars #[hxExpr] bodyPrf
          mkLetFVars #[xExpr] (mkApp bodyFun valPrf)
      return (res, known.insert target res)
    else
      let res ← withLetDecl n ty val fun xExpr => do
        let (bodyPrf, _) ← solvePureExpr known (body.instantiate1 xExpr) (depth + 1)
        mkLetFVars #[xExpr] bodyPrf
      return (res, known.insert target res)
  | .fvar fvarId =>
    let ldecl ← fvarId.getDecl
    if let some val := ldecl.value? then
      let (prf, known') ← solvePureExpr known val (depth + 1)
      return (prf, known'.insert target prf)
    else
      throwError "prove_pure: unknown purity of local variable {target}"
  | .proj .. =>
    if let some reduced ← Meta.reduceProj? target then
      let (prf, known') ← solvePureExpr known reduced (depth + 1)
      return (prf, known'.insert target prf)
    else
      throwError "prove_pure: cannot reduce projection {target}"
  | _ =>
    let env ← getEnv
    let fn := target.getAppFn
    if let .fvar fnFVarId := fn then
      let ldecl ← fnFVarId.getDecl
      if let some fnVal := ldecl.value? then
        let expanded := (mkAppN fnVal target.getAppArgs).headBeta
        if expanded != target then
          let (prf, known') ← solvePureExpr known expanded (depth + 1)
          return (prf, known'.insert target prf)
    if let .const fnName _ := fn then
      let thmName := fnName.appendAfter "_isPure"
      if env.contains thmName && !target.isAppOf ``Bool.true then
        let thmConst := mkConst thmName
        let saved ← saveState
        let applied? ← do
          let (mvars, _, concl) ← forallMetaTelescope (← inferType thmConst)
          match parseIsPureEq? concl with
          | some (_, thmArg) =>
            let matched ←
              if (← withTransparency .reducible (isDefEq thmArg target)) then
                pure true
              else
                isDefEq thmArg target
            if !matched then
              restoreState saved
              pure none
            else
              let mut knownCur := known
              let mut ok := true
              for mv in mvars do
                if !(← mv.mvarId!.isAssigned) then
                  let mvTy ← instantiateMVars (← inferType mv)
                  match parseIsPureEq? mvTy with
                  | some (_, subTarget) =>
                    let (subPrf, knownNext) ← solvePureExpr knownCur subTarget (depth + 1)
                    knownCur := knownNext
                    mv.mvarId!.assign subPrf
                  | none =>
                    ok := false
                    break
              if ok then
                let res ← instantiateMVars (mkAppN thmConst mvars)
                pure (some (res, knownCur))
              else
                restoreState saved
                pure none
          | none =>
            restoreState saved
            pure none
        if let some (res, knownCur) := applied? then
          return (res, knownCur.insert target res)
      if let some unfolded ← Meta.unfoldDefinition? target then
        let unfolded := unfolded.headBeta
        if unfolded != target then
          let (prf, known') ← solvePureExpr known unfolded (depth + 1)
          return (prf, known'.insert target prf)
    throwError "prove_pure: stuck at {target}"

elab "prove_pure" : tactic => do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let goalTy ← instantiateMVars (← mvarId.getType)
    let some (_, rawTarget) := parseIsPureEq? goalTy
      | throwError "prove_pure: expected goal of form `_.isPure = true`, got {goalTy}"
    let known ← collectLocalPure
    let (prf, _) ← solvePureExpr known rawTarget
    mvarId.assign prf

end Purity

theorem Proof.pair1_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Proof.pair1 u v).isPure = Bool.true := by prove_pure

theorem Proof.pair2_isPure {Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y}
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Proof.pair2 u v).isPure = Bool.true := by prove_pure

theorem Proof.pairUnique_isPure {Z X Y : Ob} {a b : Z ⟶ (X ×ₜ Y)}
    {p₁ : (Mor.fst ∘ a) ≅ (Mor.fst ∘ b)} {p₂ : (Mor.snd ∘ a) ≅ (Mor.snd ∘ b)}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hp₁ : p₁.isPure = Bool.true) (hp₂ : p₂.isPure = Bool.true) :
    (Proof.pairUnique p₁ p₂).isPure = Bool.true := by prove_pure

theorem Proof.pairComp_isPure {W Z X Y : Ob} {u : Z ⟶ X} {v : Z ⟶ Y} {h : W ⟶ Z}
    (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (Proof.pairComp u v h).isPure = Bool.true := by prove_pure

theorem Proof.pairCong_isPure {Z X Y : Ob} {u₁ u₂ : Z ⟶ X} {v₁ v₂ : Z ⟶ Y}
    {p₁ : u₁ ≅ u₂} {p₂ : v₁ ≅ v₂}
    (hp₁ : p₁.isPure = Bool.true) (hp₂ : p₂.isPure = Bool.true) :
    (Proof.pairCong p₁ p₂).isPure = Bool.true := by prove_pure

theorem Proof.betaExp_isPure {W X Y Z : Ob} {f : (Z ×ₜ X) ⟶ Y} {u : W ⟶ Z} {v : W ⟶ X}
    (hf : f.isPure = Bool.true) (hu : u.isPure = Bool.true) (hv : v.isPure = Bool.true) :
    (Proof.betaExp f u v).isPure = Bool.true := by prove_pure

theorem Proof.toMonic_isPure {X Y T : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    {i j : T ⟶ X} {p : (f ∘ i) ≅ (f ∘ j)}
    (hm : mono.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (Proof.toMonic mono p).isPure = Bool.true := by prove_pure

theorem Proof.monoCong_isPure {X Y : Ob} {f₁ f₂ : X ⟶ Y}
    {eq : f₁ ≅ f₂} {m₁ : Mor.pi1 f₁ f₁ ≅ Mor.pi2 f₁ f₁}
    (heq : eq.isPure = Bool.true) (hm₁ : m₁.isPure = Bool.true) :
    (Proof.monoCong eq m₁).isPure = Bool.true := by prove_pure

theorem Proof.omegaOfComm_isPure {X Y Z : Ob} {f : X ⟶ Y} {mono : Mor.pi1 f f ≅ Mor.pi2 f f}
    {g : Z ⟶ Y} {p : (Mor.chi mono ∘ g) ≅ (Mor.true ∘ Mor.bang Z)}
    (hm : mono.isPure = Bool.true) (hg : g.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (Proof.omegaOfComm mono g p).isPure = Bool.true := by prove_pure

theorem Proof.chiInvariant_isPure {X Y : Ob} {f₁ f₂ : X ⟶ Y}
    {m₁ : Mor.pi1 f₁ f₁ ≅ Mor.pi2 f₁ f₁}
    {m₂ : Mor.pi1 f₂ f₂ ≅ Mor.pi2 f₂ f₂}
    {eq : f₁ ≅ f₂}
    (hm₁ : m₁.isPure = Bool.true) (hm₂ : m₂.isPure = Bool.true) (heq : eq.isPure = Bool.true) :
    (Proof.chiInvariant m₁ m₂ eq).isPure = Bool.true := by prove_pure

end Protop
