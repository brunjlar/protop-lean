import Protop.Canonicity.PointReadback
import Protop.Canonicity.FastChecks
import Protop.Internal.Colimits

set_option relaxedAutoImplicit false
set_option backward.match.sparseCases false

/-!
# Derived-Datatype Certified Executable Readback (Zero-Axiom Tier)

This module builds strictly in Lean's zero-axiom tier (`collectAxioms = []`) on top of
`Protop/Canonicity/PointReadback.lean` (`readbackPoint`) to provide ergonomic certified readers for
derived finite-product (`X ×ₜ Y`) and tagged-coproduct (`X +ₜ Y`) pure objects:

1. **General Binary Product Readback (`readbackProdPoint`, `readbackProdPointAuto`):**
   Produces `(fst : ExecPointRep X, snd : ExecPointRep Y)` paired with a pure Protop equality proof
   `pt ≅ Mor.pair fst.decode.1 snd.decode.1`.
2. **General Tagged-Coproduct Readback (`readbackCoprod`, `readbackCoprodAuto`):**
   For arbitrary pure `X Y : PureOb`, produces `CoprodReadback X Y pt` (`.left rep` or `.right rep`)
   paired with a pure Protop equality proof `pt ≅ (inl ∘ rep.decode.1)` or `pt ≅ (inr ∘ rep.decode.1)`.
   Uses a fast structural `NormVal` fast-path (`tryFastCoprod`) directly quoting `inl ∘ x` / `inr ∘ y`
   points, with a universal `coprodTag` + `Mor.omegaOf` + `readbackPoint` fallback covering every
   pure morphism into `X.1 +ₜ Y.1`.

All termination theorems and mathematical bridges to `prodPresentation` / `coprodPresentation` live
in `Protop/Canonicity/DerivedReadbackBridge.lean` (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal

-- ============================================================
-- Section 0: Small Pure Helper Lemmas (Zero Axioms)
-- ============================================================

private theorem bool_and_intro'' : ∀ {a b : Bool}, a = true → b = true → (a && b) = true
  | true, true, _, _ => rfl
  | false, _, ha, _ => Bool.noConfusion ha
  | true, false, _, hb => Bool.noConfusion hb

theorem readbackPoint_eq_pure {X : PureOb} {pt : Ob.top ⟶ X.1}
    (hp : pt.raw.isPure = true) (fuel vmFuel : Nat) :
    readbackPoint X pt fuel vmFuel = readbackPointPure X pt hp fuel vmFuel := by
  unfold readbackPoint
  rw [checkPureMorFast_true pt.wf hp]

theorem readbackNat_eq_pure {pt : Ob.top ⟶ Ob.nat}
    (hp : pt.raw.isPure = true) (fuel vmFuel : Nat) :
    readbackNat pt fuel vmFuel = readbackNatPure pt hp fuel vmFuel := by
  unfold readbackNat
  rw [checkPureMorFast_true pt.wf hp]

-- Fast purity & equality checks (fastPure*, checkPureMorFast*, fastEq*) live in FastChecks.lean.

private theorem bool_and_elim'' : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true
  | true, true, _ => ⟨rfl, rfl⟩
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h


private theorem castWfBody {envOb envOb' X Y : RawOb} {body : RawMor}
    (h : envOb = envOb') (hw : WfMor body (rawProd envOb X) Y) :
    WfMor body (rawProd envOb' X) Y := by
  cases h
  exact hw

private def castNormVal {ob₁ ob₂ : RawOb} {syn : RawMor}
    (h : ob₁ = ob₂) (v : NormVal ob₁ syn) : NormVal ob₂ syn :=
  h ▸ v

def prodPureOb (X Y : PureOb) : PureOb :=
  ⟨X.1 ×ₜ Y.1, Ob.prod_isPure X.2 Y.2⟩

def sumPureOb (X Y : PureOb) : PureOb :=
  ⟨X.1 +ₜ Y.1, coprodOb_isPure X.2 Y.2⟩

-- ============================================================
-- Section 1: General Binary Product Certified Readback
-- ============================================================

/-- Certified executable readback result for a closed point `pt : Ob.top ⟶ (X ×ₜ Y)`. -/
structure ProdPointReadback (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1)) where
  fst      : ExecPointRep X
  snd      : ExecPointRep Y
  rawProof : RawProof
  proof    : pt ≅ Mor.pair fst.decode.1 snd.decode.1
  hRaw     : proof.raw = rawProof
  hPure    : proof.isPure = true

def ProdPointReadback.toProd {X Y : PureOb} {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    (r : ProdPointReadback X Y pt) : ExecPointRep X × ExecPointRep Y :=
  (r.fst, r.snd)

def ProdPointReadback.decode {X Y : PureOb} {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    (r : ProdPointReadback X Y pt) : PureMor Ob.top (X.1 ×ₜ Y.1) :=
  ⟨Mor.pair r.fst.decode.1 r.snd.decode.1, Mor.pair_isPure r.fst.decode.2 r.snd.decode.2⟩

def readbackProdPointPure (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1)) (hp : pt.isPure = true)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (ProdPointReadback X Y pt) :=
  let P := prodPureOb X Y
  match readbackPointPure P pt hp fuel vmFuel with
  | .error e => .error e
  | .ok r =>
    let a : ExecPointRep X := r.rep.fst
    let b : ExecPointRep Y := r.rep.snd
    let haWf := a.decode.1.wf
    let hbWf := b.decode.1.wf
    let haP := a.decode.2
    let hbP := b.decode.2
    let hbXW : WfMor (Mor.bang X.1).raw X.1.raw .top := .bang X.1.wf
    let hbYW : WfMor (Mor.bang Y.1).raw Y.1.raw .top := .bang Y.1.wf
    let hbXP : (Mor.bang X.1).raw.isPure = true := Mor.bang_isPure X.2
    let hbYP : (Mor.bang Y.1).raw.isPure = true := Mor.bang_isPure Y.2
    let eqIn := reOfRawProof r.proof.raw r.proof.wf r.hPure
    let eqPi1 :=
      reTrans
        (reFib1 hbXW hbYW haWf hbWf X.2 Y.2 rfl rfl hbXP hbYP haP hbP r.rep.compat)
        (reSym (rePair1 haWf hbWf rfl X.2 Y.2 haP hbP))
    let eqPi2 :=
      reTrans
        (reFib2 hbXW hbYW haWf hbWf X.2 Y.2 rfl rfl hbXP hbYP haP hbP r.rep.compat)
        (reSym (rePair2 haWf hbWf rfl X.2 Y.2 haP hbP))
    let eqPair :=
      rePairUnique .top X.1.raw Y.1.raw X.2 Y.2 rfl
        (ExecPointRep.decode r.rep).1.wf (Mor.pair a.decode.1 b.decode.1).wf
        (ExecPointRep.decode r.rep).2 (Mor.pair_isPure haP hbP)
        eqPi1 eqPi2
    let eqFull := reTrans eqIn eqPair
    let prf := Proof.ofPureRawTyped (X := Ob.top) (Y := X.1 ×ₜ Y.1)
      (f := pt) (g := Mor.pair a.decode.1 b.decode.1) eqFull.raw eqFull.hWf eqFull.hPure
    .ok ⟨a, b, eqFull.raw, prf.1, prf.2.1, prf.2.2⟩

/-- General executable certified product readback returning `(fst, snd)` in `ExecPointRep` shapes. -/
def readbackProdPoint (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1))
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (ProdPointReadback X Y pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ => readbackProdPointPure X Y pt hp fuel vmFuel

/-- Ergonomic doubling-fuel binary product readback (`vmFuel = 0`). -/
def readbackProdPointAuto (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1))
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError (ProdPointReadback X Y pt) :=
  runDoublingFuel (fun fuel => readbackProdPoint X Y pt fuel 0) startFuel maxRounds

theorem readbackProdPoint_impure (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    (h : pt.isPure = false) (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) :
    readbackProdPoint X Y pt fuel vmFuel = .error .impureTerm := by
  unfold readbackProdPoint
  rw [checkPureMorFast_false pt.wf h]

theorem readbackProdPoint_pureEq (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)} {fuel vmFuel : Nat}
    {res : ProdPointReadback X Y pt}
    (h : readbackProdPoint X Y pt fuel vmFuel = .ok res) :
    PureEq pt res.decode.1 :=
  let _ := h
  ⟨res.proof, res.hPure⟩

theorem readbackProdPoint_verifyPureProof (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    {fuel vmFuel : Nat} {res : ProdPointReadback X Y pt}
    (h : readbackProdPoint X Y pt fuel vmFuel = .ok res) :
    verifyPureProof Ob.top.raw (X.1 ×ₜ Y.1).raw pt.raw res.decode.1.raw res.rawProof =
      some ⟨⟨res.hRaw ▸ res.proof.wf, res.hRaw ▸ res.hPure⟩⟩ := by
  let _ := h
  have hWf : WfProof res.rawProof Ob.top.raw (X.1 ×ₜ Y.1).raw pt.raw res.decode.1.raw := by
    rw [← res.hRaw]; exact res.proof.wf
  have hP : res.rawProof.isPure = true := by
    rw [← res.hRaw]; exact res.hPure
  exact verifyPureProof_complete hWf hP

theorem readbackProdPoint_nonFuel_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {r : Except ReadbackError (ProdPointReadback X Y pt)} (hr : r ≠ .error .outOfFuel)
    (h : readbackProdPoint X Y pt fuel₁ vmFuel = r) :
    readbackProdPoint X Y pt fuel₂ vmFuel = r := by
  unfold readbackProdPoint readbackProdPointPure at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    exact h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    let P := prodPureOb X Y
    cases hRb : readbackPointPure P pt hp fuel₁ vmFuel with
    | error e =>
      rw [hRb] at h
      have hNe : (Except.error e : Except ReadbackError (PointReadback P pt)) ≠ .error .outOfFuel := by
        intro hEq
        cases hEq
        rw [← h] at hr
        exact hr rfl
      have hMono : readbackPoint P pt fuel₂ vmFuel = .error e := by
        refine readbackPoint_nonFuel_mono P hle hNe ?_
        rw [readbackPoint_eq_pure hp]
        exact hRb
      rw [readbackPoint_eq_pure hp] at hMono
      rw [hMono]
      exact h
    | ok r₁ =>
      have hMono : readbackPoint P pt fuel₂ vmFuel = .ok r₁ := by
        refine readbackPoint_fuel_mono P hle ?_
        rw [readbackPoint_eq_pure hp]
        exact hRb
      rw [readbackPoint_eq_pure hp] at hMono
      rw [hRb] at h
      rw [hMono]
      exact h

theorem readbackProdPoint_fuel_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {res : ProdPointReadback X Y pt}
    (h : readbackProdPoint X Y pt fuel₁ vmFuel = .ok res) :
    readbackProdPoint X Y pt fuel₂ vmFuel = .ok res :=
  readbackProdPoint_nonFuel_mono X Y hle (by intro hc; cases hc) h

theorem readbackProdPointAuto_rounds_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    {startFuel r₁ r₂ : Nat} {res : ProdPointReadback X Y pt} (hle : r₁ ≤ r₂)
    (h : readbackProdPointAuto X Y pt startFuel r₁ = .ok res) :
    readbackProdPointAuto X Y pt startFuel r₂ = .ok res :=
  runDoublingFuel_mono (fun fuel => readbackProdPoint X Y pt fuel 0) hle h

-- ============================================================
-- Section 2: General Tagged-Sum Certified Readback (`X +ₜ Y`)
-- ============================================================

/-- Tagged disjoint-sum certified readback result for any pure `X, Y : PureOb`. -/
inductive CoprodReadback (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) : Type where
  | left  (rep : ExecPointRep X) (rawProof : RawProof)
      (proof : pt ≅ (inl (X := X.1) (Y := Y.1) ∘ rep.decode.1))
      (hRaw : proof.raw = rawProof) (hPure : proof.isPure = true)
  | right (rep : ExecPointRep Y) (rawProof : RawProof)
      (proof : pt ≅ (inr (X := X.1) (Y := Y.1) ∘ rep.decode.1))
      (hRaw : proof.raw = rawProof) (hPure : proof.isPure = true)

def CoprodReadback.toSum {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    CoprodReadback X Y pt → ExecPointRep X ⊕ ExecPointRep Y
  | .left r _ _ _ _ => .inl r
  | .right r _ _ _ _ => .inr r

def CoprodReadback.decode {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    CoprodReadback X Y pt → PureMor Ob.top (X.1 +ₜ Y.1)
  | .left r _ _ _ _ =>
    ⟨inl (X := X.1) (Y := Y.1) ∘ r.decode.1,
      Mor.comp_isPure (inl_isPure X.2 Y.2) r.decode.2⟩
  | .right r _ _ _ _ =>
    ⟨inr (X := X.1) (Y := Y.1) ∘ r.decode.1,
      Mor.comp_isPure (inr_isPure X.2 Y.2) r.decode.2⟩

def CoprodReadback.rawProof {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    CoprodReadback X Y pt → RawProof
  | .left _ rp _ _ _ => rp
  | .right _ rp _ _ _ => rp

def CoprodReadback.proof {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    (r : CoprodReadback X Y pt) : pt ≅ r.decode.1 :=
  match r with
  | .left _ _ p _ _ => p
  | .right _ _ p _ _ => p

theorem CoprodReadback.hRaw {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    (r : CoprodReadback X Y pt) → r.proof.raw = r.rawProof
  | .left _ _ _ h _ => h
  | .right _ _ _ h _ => h

theorem CoprodReadback.hPure {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    (r : CoprodReadback X Y pt) → r.proof.isPure = true
  | .left _ _ _ _ h => h
  | .right _ _ _ _ h => h

-- Structural fast-path helpers (generalizing readbackNatCoprod over arbitrary pure `X`, `Y`)

private def unFibNV {X Y S : RawOb} {f g syn : RawMor} (v : NormVal (.fib X Y S f g) syn) :
    Σ (syn₁ syn₂ : RawMor),
      PLift (WfMor syn .top (.fib X Y S f g) ∧ syn.isPure = true) ×
      NormVal X syn₁ × NormVal Y syn₂ ×
      RawEq .top X (.comp .top (.fib X Y S f g) X (.pi1 X Y S f g) syn) syn₁ ×
      RawEq .top Y (.comp .top (.fib X Y S f g) Y (.pi2 X Y S f g) syn) syn₂ :=
  match v with
  | .fib _ _ _ _ _ _ _ hWf hP v₁ v₂ p₁ p₂ _ => ⟨_, _, ⟨⟨hWf, hP⟩⟩, v₁, v₂, p₁, p₂⟩

private def unExpNV {Y X : RawOb} {syn : RawMor} (v : NormVal (.exp Y X) syn) :
    Σ (envOb : RawOb) (envSyn body : RawMor),
      NormVal envOb envSyn ×
      PLift (WfOb envOb ∧ WfMor body (rawProd envOb X) Y ∧
        syn = .comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn) :=
  match v with
  | .exp _ _ hEnv _ _ _ envVal body hWfBody _ => ⟨_, _, body, envVal, ⟨⟨hEnv, hWfBody, rfl⟩⟩⟩

private def unTopNV {syn : RawMor} (v : NormVal .top syn) :
    PLift (syn = .id .top) :=
  match v with
  | .top => ⟨rfl⟩

private theorem singleton_comp_raw_parts (X : PureOb) (r : RawMor) :
    RawMor.comp .top X.1.raw (.exp .omega X.1.raw)
        (.curry X.1.raw .omega X.1.raw (eqOp X.1).raw) r =
      RawMor.comp .top X.1.raw (.exp .omega X.1.raw) (singleton X.1).raw r := rfl

private theorem emptySet_id_raw_eq (Y : PureOb) :
    (emptySet Y.1 ∘ Mor.id (X := Ob.top)).raw =
      .comp .top .top (.exp .omega Y.1.raw)
        (.curry Y.1.raw .omega .top (ff (Γ := Ob.top ×ₜ Y.1)).raw) (.id .top) := rfl

private theorem coprod_isCoprod_isPure (X Y : PureOb) :
    (isCoprod X.1 Y.1).isPure = true := by
  have _ := singleton_isPure X.2
  have _ := emptySet_isPure Y.2
  have _ := singleton_isPure Y.2
  have _ := emptySet_isPure X.2
  have _ := @or_isPure
  dsimp only [isCoprod, isLeft, isRight]
  prove_pure

private theorem coprod_dom_isPure (X Y : PureOb) :
    (((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1))).isPure = true :=
  Ob.prod_isPure (Ob.exp_isPure Ob.omega_isPure X.2) (Ob.exp_isPure Ob.omega_isPure Y.2)

private def emptyBangToCompRaw (A B : PureOb) (bPt : PureMor Ob.top B.1) :
    RawEq .top (.exp .omega A.1.raw)
      (emptySet A.1 ∘ Mor.id (X := Ob.top)).raw
      (.comp .top B.1.raw (.exp .omega A.1.raw) (emptySet A.1 ∘ Mor.bang B.1).raw bPt.1.raw) :=
  let hEmptyWf : WfMor (emptySet A.1).raw .top (.exp .omega A.1.raw) := (emptySet A.1).wf
  let hEmptyP : (emptySet A.1).raw.isPure = true := emptySet_isPure A.2
  let hExpAP : (RawOb.exp .omega A.1.raw).isPure = true := bool_and_intro'' rfl A.2
  let hBangB : WfMor (.comp .top B.1.raw .top (.bang B.1.raw) bPt.1.raw) .top .top :=
    .comp (.bang B.1.wf) bPt.1.wf
  let hBangBP := bool_and_intro'' (bool_and_intro'' (bool_and_intro'' (bool_and_intro'' rfl B.2) rfl) B.2) bPt.2
  let tEq := reTerm (.id .top) hBangB rfl rfl hBangBP
  let step1 := reCongR hEmptyWf rfl hExpAP hEmptyP tEq
  let step2 := reSym (reAss hEmptyWf (.bang B.1.wf) bPt.1.wf rfl B.2 rfl hExpAP hEmptyP B.2 bPt.2)
  castRawEq rfl rfl (reTrans step1 step2)

private def buildGenCoprodSigmaProof (X Y : PureOb)
    (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    {ZDom : PureOb} (zPt : Ob.top ⟶ ZDom.1) (hzP : zPt.isPure = true)
    {wSyn pairSyn leftSyn rightSyn : RawMor}
    (eqPt : RawEq .top (X.1 +ₜ Y.1).raw pt.raw wSyn)
    (pCompInc : RawEq .top ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)).raw
      (.comp .top (X.1 +ₜ Y.1).raw ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)).raw
        (.pi1 ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)).raw .top .omega
          (isCoprod X.1 Y.1).raw .true) wSyn) pairSyn)
    (hPairWf : WfMor pairSyn .top (rawProd (.exp .omega X.1.raw) (.exp .omega Y.1.raw)))
    (hPairP : pairSyn.isPure = true)
    (hLeftWf : WfMor leftSyn .top (.exp .omega X.1.raw))
    (hRightWf : WfMor rightSyn .top (.exp .omega Y.1.raw))
    (hLeftP : leftSyn.isPure = true)
    (hRightP : rightSyn.isPure = true)
    (pLeft : RawEq .top (.exp .omega X.1.raw)
      (.comp .top (rawProd (.exp .omega X.1.raw) (.exp .omega Y.1.raw)) (.exp .omega X.1.raw)
        (.pi1 (.exp .omega X.1.raw) (.exp .omega Y.1.raw) .top (.bang (.exp .omega X.1.raw)) (.bang (.exp .omega Y.1.raw)))
        pairSyn) leftSyn)
    (pRight : RawEq .top (.exp .omega Y.1.raw)
      (.comp .top (rawProd (.exp .omega X.1.raw) (.exp .omega Y.1.raw)) (.exp .omega Y.1.raw)
        (.pi2 (.exp .omega X.1.raw) (.exp .omega Y.1.raw) .top (.bang (.exp .omega X.1.raw)) (.bang (.exp .omega Y.1.raw)))
        pairSyn) rightSyn)
    (σ : ZDom.1 ⟶ ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)))
    (uRaw vRaw : RawMor)
    (hU : WfMor uRaw ZDom.1.raw (.exp .omega X.1.raw))
    (hV : WfMor vRaw ZDom.1.raw (.exp .omega Y.1.raw))
    (hUP : uRaw.isPure = true)
    (hVP : vRaw.isPure = true)
    (hSigmaEq : σ.raw = rawPair ZDom.1.raw (.exp .omega X.1.raw) (.exp .omega Y.1.raw) uRaw vRaw)
    (eqL : RawEq .top (.exp .omega X.1.raw) leftSyn (.comp .top ZDom.1.raw (.exp .omega X.1.raw) uRaw zPt.raw))
    (eqR : RawEq .top (.exp .omega Y.1.raw) rightSyn (.comp .top ZDom.1.raw (.exp .omega Y.1.raw) vRaw zPt.raw)) :
    { p : (compInc (isCoprod X.1 Y.1) ∘ pt) ≅ (σ ∘ zPt) // p.isPure = true } :=
  let P := ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)).raw
  let EX := RawOb.exp .omega X.1.raw
  let EY := RawOb.exp .omega Y.1.raw
  let hEXP : EX.isPure = true := bool_and_intro'' rfl X.2
  let hEYP : EY.isPure = true := bool_and_intro'' rfl Y.2
  let hCopP : (X.1 +ₜ Y.1).raw.isPure = true := coprodOb_isPure X.2 Y.2
  let hPP : P.isPure = true := coprod_dom_isPure X Y
  let hIncWf : WfMor (compInc (isCoprod X.1 Y.1)).raw (X.1 +ₜ Y.1).raw P :=
    (compInc (isCoprod X.1 Y.1)).wf
  let hIncP : (compInc (isCoprod X.1 Y.1)).raw.isPure = true :=
    compInc_isPure (coprod_isCoprod_isPure X Y)
  let eqPtComp : RawEq .top P
      (.comp .top (X.1 +ₜ Y.1).raw P (compInc (isCoprod X.1 Y.1)).raw pt.raw) pairSyn :=
    reTrans (reCongR hIncWf hCopP hPP hIncP eqPt) pCompInc
  let pairLR := rawPair .top EX EY leftSyn rightSyn
  let hPairLRWf : WfMor pairLR .top P := rawPair_wf hLeftWf hRightWf
  let hPairLRP : pairLR.isPure = true := rawPair_isPure .top EX EY leftSyn rightSyn rfl hEXP hEYP hLeftP hRightP
  let q1 := reTrans pLeft (reSym (rePair1 hLeftWf hRightWf rfl hEXP hEYP hLeftP hRightP))
  let q2 := reTrans pRight (reSym (rePair2 hLeftWf hRightWf rfl hEXP hEYP hLeftP hRightP))
  let eqToPairLR : RawEq .top P pairSyn pairLR :=
    rePairUnique .top EX EY hEXP hEYP rfl hPairWf hPairLRWf hPairP hPairLRP q1 q2
  let eqPairCong := rePairCong .top EX EY rfl hEXP hEYP eqL eqR
  let eqPairComp := reSym (rePairComp hU hV zPt.wf rfl ZDom.2 hEXP hEYP hUP hVP hzP)
  let eqFullRaw : RawEq .top P
      (.comp .top (X.1 +ₜ Y.1).raw P (compInc (isCoprod X.1 Y.1)).raw pt.raw)
      (.comp .top ZDom.1.raw P (rawPair ZDom.1.raw EX EY uRaw vRaw) zPt.raw) :=
    reTrans (reTrans eqPtComp eqToPairLR) (reTrans eqPairCong eqPairComp)
  let hWfTyped : WfProof eqFullRaw.raw Ob.top.raw P
      (compInc (isCoprod X.1 Y.1) ∘ pt).raw (σ ∘ zPt).raw := by
    have h := eqFullRaw.hWf
    change WfProof eqFullRaw.raw Ob.top.raw P
      (.comp .top (X.1 +ₜ Y.1).raw P (compInc (isCoprod X.1 Y.1)).raw pt.raw)
      (.comp .top ZDom.1.raw P σ.raw zPt.raw)
    rw [hSigmaEq]
    exact h
  let res := Proof.ofPureRawTyped
    (X := Ob.top) (Y := (Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1))
    (f := compInc (isCoprod X.1 Y.1) ∘ pt) (g := σ ∘ zPt)
    eqFullRaw.raw hWfTyped eqFullRaw.hPure
  ⟨res.1, res.2.2⟩

private def finishGenCoprodBranch (X Y : PureOb)
    (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    {ZDom : PureOb} (zPt : Ob.top ⟶ ZDom.1) (hzP : zPt.isPure = true)
    (inj : ZDom.1 ⟶ (X.1 +ₜ Y.1))
    (hInjP : inj.isPure = true)
    (σ : ZDom.1 ⟶ ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)))
    (hCompIncInj : (compInc (isCoprod X.1 Y.1) ∘ inj) ≅ σ)
    (hCompIncInjP : hCompIncInj.isPure = true)
    (pCompIncPt : (compInc (isCoprod X.1 Y.1) ∘ pt) ≅ (σ ∘ zPt))
    (pCompIncPtP : pCompIncPt.isPure = true)
    (mk : (rawProof : RawProof) → (proof : pt ≅ (inj ∘ zPt)) →
      proof.raw = rawProof → proof.isPure = true → CoprodReadback X Y pt) :
    CoprodReadback X Y pt :=
  let hCompInj : (compInc (isCoprod X.1 Y.1) ∘ (inj ∘ zPt)) ≅ (σ ∘ zPt) :=
    Proof.sym (Proof.ass (compInc (isCoprod X.1 Y.1)) inj zPt) ⟫
    Proof.compCongL hCompIncInj zPt
  let hIncP : (compInc (isCoprod X.1 Y.1)).isPure = true :=
    compInc_isPure (coprod_isCoprod_isPure X Y)
  let hCompInjP : hCompInj.isPure = true :=
    Proof.trans_isPure
      (Proof.sym_isPure (Proof.ass_isPure hIncP hInjP hzP))
      (Proof.compCongL_isPure hCompIncInjP hzP)
  let pFull := compLiftUnique (isCoprod X.1 Y.1) (pCompIncPt ⟫ Proof.sym hCompInj)
  let hPrfP : pFull.isPure = true :=
    compLiftUnique_isPure (coprod_isCoprod_isPure X Y)
      (Proof.trans_isPure pCompIncPtP (Proof.sym_isPure hCompInjP))
  mk pFull.raw pFull rfl hPrfP

private def isTopOb : RawOb → Bool
  | .top => true
  | .nat => false
  | .omega => false
  | .exp _ _ => false
  | .fib _ _ _ _ _ => false

private theorem isTopOb_eq : {r : RawOb} → isTopOb r = true → r = .top
  | .top, _ => rfl

private def isOmegaOb : RawOb → Bool
  | .omega => true
  | .top => false
  | .nat => false
  | .exp _ _ => false
  | .fib _ _ _ _ _ => false

private theorem isOmegaOb_eq : {r : RawOb} → isOmegaOb r = true → r = .omega
  | .omega, _ => rfl

private def asComp : RawMor → Option (RawOb × RawOb × RawOb × RawMor × RawMor)
  | .comp d m c f g => some (d, m, c, f, g)
  | _ => none

private theorem asComp_eq : {r f g : RawMor} → {d m c : RawOb} →
    asComp r = some (d, m, c, f, g) → r = .comp d m c f g
  | .comp _ _ _ _ _, _, _, _, _, _, h => by cases h; rfl

private def asPi2 : RawMor → Option (RawOb × RawOb × RawOb × RawMor × RawMor)
  | .pi2 X Y S f g => some (X, Y, S, f, g)
  | _ => none

private theorem asPi2_eq : {r f g : RawMor} → {X Y S : RawOb} →
    asPi2 r = some (X, Y, S, f, g) → r = .pi2 X Y S f g
  | .pi2 _ _ _ _ _, _, _, _, _, _, h => by cases h; rfl

private def asEval : RawMor → Option (RawOb × RawOb)
  | .eval X Y => some (X, Y)
  | _ => none

private theorem asEval_eq : {r : RawMor} → {X Y : RawOb} →
    asEval r = some (X, Y) → r = .eval X Y
  | .eval _ _, _, _, h => by cases h; rfl

private def asFib : RawMor → Option (RawOb × RawOb × RawOb × RawOb × RawMor × RawMor × RawMor × RawMor × RawProof)
  | .fib X Y S G f g u v p => some (X, Y, S, G, f, g, u, v, p)
  | _ => none

private theorem asFib_eq : {r f g u v : RawMor} → {X Y S G : RawOb} → {p : RawProof} →
    asFib r = some (X, Y, S, G, f, g, u, v, p) → r = .fib X Y S G f g u v p
  | .fib _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, _, _, _, h => by cases h; rfl

private def isBangMor : RawMor → Bool
  | .bang _ => true
  | _ => false

private theorem isBangMor_eq : {r : RawMor} → isBangMor r = true → ∃ X, r = .bang X
  | .bang X, _ => ⟨X, rfl⟩

private def isIdMor : RawMor → Bool
  | .id _ => true
  | _ => false

private theorem isIdMor_eq : {r : RawMor} → isIdMor r = true → ∃ X, r = .id X
  | .id X, _ => ⟨X, rfl⟩

private def isTermPrf : RawProof → Bool
  | .term _ _ _ => true
  | _ => false

private theorem isTermPrf_eq : {p : RawProof} → isTermPrf p = true → ∃ G f g, p = .term G f g
  | .term G f g, _ => ⟨G, f, g, rfl⟩

private def matchExpEtaBody (body : RawMor) : Option RawMor :=
  match asComp body with
  | none => none
  | some (_, _, c1, lhs, rhs) =>
    match isOmegaOb c1 with
    | false => none
    | true =>
      match asPi2 rhs with
      | none => none
      | some (pX, _, pS, pf, pg) =>
        match isTopOb pX && isTopOb pS && isBangMor pf && isBangMor pg with
        | false => none
        | true =>
          match asComp lhs with
          | none => none
          | some (_, _, c2, ev, pairM) =>
            match isOmegaOb c2 with
            | false => none
            | true =>
              match asEval ev with
              | none => none
              | some (_, evY) =>
                match isOmegaOb evY with
                | false => none
                | true =>
                  match asFib pairM with
                  | none => none
                  | some (_, _, fS, _, ff, fg, u, v, compat) =>
                    match isTopOb fS && isBangMor ff && isBangMor fg && isIdMor v && isTermPrf compat with
                    | false => none
                    | true =>
                      match asComp u with
                      | none => none
                      | some (_, cMid, _, pRaw, bA) =>
                        match isTopOb cMid && isBangMor bA with
                        | true => some pRaw
                        | false => none

private theorem matchExpEtaBody_sound {A : PureOb} {body pRaw : RawMor}
    (hMatch : matchExpEtaBody body = some pRaw)
    (hWf : WfMor body (rawProd .top A.1.raw) .omega)
    (hPure : body.isPure = true) :
    ∃ (hpWf : WfMor pRaw .top (.exp .omega A.1.raw)) (hpPure : pRaw.isPure = true),
      body = .comp (rawProd .top A.1.raw) A.1.raw .omega
        (expEncodeMorExec (X := A) (Y := ⟨Ob.omega, Ob.omega_isPure⟩)
          ⟨Mor.ofRaw pRaw hpWf, hpPure⟩).1.raw
        (.pi2 .top A.1.raw .top (.bang .top) (.bang A.1.raw)) := by
  unfold matchExpEtaBody at hMatch
  cases h1 : asComp body with
  | none => rw [h1] at hMatch; cases hMatch
  | some q1 =>
    rcases q1 with ⟨d1, m1, c1, lhs, rhs⟩
    rw [h1] at hMatch; dsimp only at hMatch
    cases hc1 : isOmegaOb c1 with
    | false => rw [hc1] at hMatch; cases hMatch
    | true =>
      rw [hc1] at hMatch; dsimp only at hMatch
      cases hR : asPi2 rhs with
      | none => rw [hR] at hMatch; cases hMatch
      | some qR =>
        rcases qR with ⟨pX, pY, pS, pf, pg⟩
        rw [hR] at hMatch; dsimp only at hMatch
        cases hPiF : (isTopOb pX && isTopOb pS && isBangMor pf && isBangMor pg) with
        | false => rw [hPiF] at hMatch; cases hMatch
        | true =>
          rw [hPiF] at hMatch; dsimp only at hMatch
          cases h2 : asComp lhs with
          | none => rw [h2] at hMatch; cases hMatch
          | some q2 =>
            rcases q2 with ⟨d2, m2, c2, ev, pairM⟩
            rw [h2] at hMatch; dsimp only at hMatch
            cases hc2 : isOmegaOb c2 with
            | false => rw [hc2] at hMatch; cases hMatch
            | true =>
              rw [hc2] at hMatch; dsimp only at hMatch
              cases hEv : asEval ev with
              | none => rw [hEv] at hMatch; cases hMatch
              | some qEv =>
                rcases qEv with ⟨evX, evY⟩
                rw [hEv] at hMatch; dsimp only at hMatch
                cases hEvY : isOmegaOb evY with
                | false => rw [hEvY] at hMatch; cases hMatch
                | true =>
                  rw [hEvY] at hMatch; dsimp only at hMatch
                  cases h3 : asFib pairM with
                  | none => rw [h3] at hMatch; cases hMatch
                  | some q3 =>
                    rcases q3 with ⟨fX, fY, fS, fG, ff, fg, u, v, compat⟩
                    rw [h3] at hMatch; dsimp only at hMatch
                    cases hFF : (isTopOb fS && isBangMor ff && isBangMor fg && isIdMor v && isTermPrf compat) with
                    | false => rw [hFF] at hMatch; cases hMatch
                    | true =>
                      rw [hFF] at hMatch; dsimp only at hMatch
                      cases h4 : asComp u with
                      | none => rw [h4] at hMatch; cases hMatch
                      | some q4 =>
                        rcases q4 with ⟨cDom, cMid, cCod, pR, bA⟩
                        rw [h4] at hMatch; dsimp only at hMatch
                        cases hUF : (isTopOb cMid && isBangMor bA) with
                        | false => rw [hUF] at hMatch; cases hMatch
                        | true =>
                          rw [hUF] at hMatch; dsimp only at hMatch
                          cases hMatch
                          have hc1E := isOmegaOb_eq hc1; subst hc1E
                          have hc2E := isOmegaOb_eq hc2; subst hc2E
                          have hEvYE := isOmegaOb_eq hEvY; subst hEvYE
                          have ⟨hPi1, hPg⟩ := bool_and_elim'' hPiF
                          have ⟨hPi2, hPf⟩ := bool_and_elim'' hPi1
                          have ⟨hPX, hPS⟩ := bool_and_elim'' hPi2
                          have hPXE := isTopOb_eq hPX; subst hPXE
                          have hPSE := isTopOb_eq hPS; subst hPSE
                          rcases isBangMor_eq hPf with ⟨pBX, rfl⟩
                          rcases isBangMor_eq hPg with ⟨pBY, rfl⟩
                          have ⟨hFF1, hTerm⟩ := bool_and_elim'' hFF
                          have ⟨hFF2, hId⟩ := bool_and_elim'' hFF1
                          have ⟨hFF3, hFg⟩ := bool_and_elim'' hFF2
                          have ⟨hFS, hFf⟩ := bool_and_elim'' hFF3
                          have hFSE := isTopOb_eq hFS; subst hFSE
                          rcases isBangMor_eq hFf with ⟨bX, rfl⟩
                          rcases isBangMor_eq hFg with ⟨bY, rfl⟩
                          rcases isIdMor_eq hId with ⟨idOb, rfl⟩
                          rcases isTermPrf_eq hTerm with ⟨tG, tF, tH, rfl⟩
                          have ⟨hCM, hBA⟩ := bool_and_elim'' hUF
                          have hCME := isTopOb_eq hCM; subst hCME
                          rcases isBangMor_eq hBA with ⟨bAO, rfl⟩
                          have hR' := asPi2_eq hR; subst hR'
                          have hEv' := asEval_eq hEv; subst hEv'
                          have hU' := asComp_eq h4; subst hU'
                          have hPair' := asFib_eq h3; subst hPair'
                          have hLhs' := asComp_eq h2; subst hLhs'
                          have hBody' := asComp_eq h1; subst hBody'
                          cases hWf with
                          | comp hLhsWf hPi2Wf =>
                            cases hPi2Wf with
                            | pi2 hPB1 hPB2 =>
                              cases hPB1; cases hPB2
                              cases hLhsWf with
                              | comp hEvWf hFibWf =>
                                cases hEvWf
                                cases hFibWf with
                                | fib hFB1 hFB2 hCompP hIdWf hTermWf =>
                                  cases hFB1; cases hFB2; cases hIdWf
                                  cases hCompP with
                                  | comp hPWf hBAWf =>
                                    cases hBAWf
                                    cases hTermWf
                                    have hpPure : pRaw.isPure = true := by
                                      dsimp only [RawMor.isPure] at hPure
                                      have hLhsP := (bool_and_elim'' (bool_and_elim'' hPure).1).2
                                      have hFibP := (bool_and_elim'' hLhsP).2
                                      have hCompPP := (bool_and_elim'' (bool_and_elim'' (bool_and_elim'' hFibP).1).1).2
                                      exact (bool_and_elim'' (bool_and_elim'' hCompPP).1).2
                                    exact ⟨hPWf, hpPure, rfl⟩

private def isTopEnvNV : {r : RawOb} → {s : RawMor} → NormVal r s →
    Option (PLift (r = .top ∧ s = .id .top))
  | _, _, .top => some ⟨⟨rfl, rfl⟩⟩
  | _, _, .nat _ => none
  | _, _, .omega _ _ _ => none
  | _, _, .exp _ _ _ _ _ _ _ _ _ _ => none
  | _, _, .fib _ _ _ _ _ _ _ _ _ _ _ _ _ _ => none

private def unwrapOneExpEta (A : PureOb) {syn : RawMor}
    (v : NormVal (.exp .omega A.1.raw) syn) :
    Option (Σ (pSyn : RawMor), NormVal (.exp .omega A.1.raw) pSyn ×
      RawEq .top (.exp .omega A.1.raw) syn pSyn) :=
  match v with
  | .exp _ _ _ _ _ _ envVal body hWfBody hBodyP =>
    match isTopEnvNV envVal with
    | none => none
    | some ⟨⟨hEnvTop, hSynTop⟩⟩ =>
      match hM : matchExpEtaBody body with
      | none => none
      | some pRaw =>
        have hWfTop : WfMor body (rawProd .top A.1.raw) .omega := hEnvTop ▸ hWfBody
        have hSnd := matchExpEtaBody_sound (A := A) hM hWfTop hBodyP
        have hpWf : WfMor pRaw .top (.exp .omega A.1.raw) := hSnd.1
        have hpPure : pRaw.isPure = true := hSnd.2.1
        let omegaP : PureOb := ⟨Ob.omega, Ob.omega_isPure⟩
        let p : PureMor Ob.top (omegaP.1 ^ₜ A.1) := ⟨Mor.ofRaw pRaw hpWf, hpPure⟩
        let decP := expDecodeMorExec (X := A) (Y := omegaP) (expEncodeMorExec (X := A) (Y := omegaP) p)
        have hSynEq :
            RawMor.comp .top _ (.exp .omega A.1.raw) (.curry A.1.raw .omega _ body) _ =
            RawMor.comp .top .top (.exp .omega A.1.raw) decP.1.raw (.id .top) := by
          subst hEnvTop; subst hSynTop; rw [hSnd.2.2]; rfl
        have hExpAP : (RawOb.exp .omega A.1.raw).isPure = true := by
          change (true && A.1.raw.isPure) = true; exact A.2
        match evalNorm 1024 0 (dom := .top) (cod := .exp .omega A.1.raw) pRaw hpWf hpPure NormVal.top with
        | .error _ => none
        | .ok ⟨pSyn, v', eqEval⟩ =>
          let eqRight := reRightId decP.1.wf rfl hExpAP decP.2
          let qEta := expEtaProof (X := A) (Y := omegaP) p
          let eqEta := reOfRawProof qEta.1.raw qEta.1.wf qEta.2
          let eqStep1 : RawEq .top (.exp .omega A.1.raw)
              (RawMor.comp .top .top (.exp .omega A.1.raw) decP.1.raw (.id .top))
              pRaw := reTrans eqRight eqEta
          let eqStep2 := reTrans eqStep1 (reTrans (reSym (reRightId hpWf rfl hExpAP hpPure)) eqEval)
          some ⟨pSyn, v', castRawEq hSynEq.symm rfl eqStep2⟩

private def unwrapExpEta (A : PureOb) : Nat → {syn : RawMor} →
    NormVal (.exp .omega A.1.raw) syn →
    Σ (syn' : RawMor), NormVal (.exp .omega A.1.raw) syn' ×
      RawEq .top (.exp .omega A.1.raw) syn syn'
  | 0, syn, v =>
    ⟨syn, v, reRefl v.wfSyn rfl (bool_and_intro'' rfl A.2) v.pureSyn⟩
  | depth + 1, syn, v =>
    match unwrapOneExpEta A v with
    | none =>
      ⟨syn, v, reRefl v.wfSyn rfl (bool_and_intro'' rfl A.2) v.pureSyn⟩
    | some ⟨_, v', eq1⟩ =>
      let ⟨syn'', v'', eq2⟩ := unwrapExpEta A depth v'
      ⟨syn'', v'', reTrans eq1 eq2⟩

def tryFastCoprod (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hp : pt.isPure = true)
    (resEval : NormRes .top (X.1 +ₜ Y.1).raw pt.raw (.id .top)) :
    Option (CoprodReadback X Y pt) :=
  match resEval with
  | ⟨wSyn, val, eqRes⟩ =>
    let eqPt : RawEq .top (X.1 +ₜ Y.1).raw pt.raw wSyn :=
      reTrans (reSym (reRightId pt.wf rfl (coprodOb_isPure X.2 Y.2) hp)) eqRes
    let vFib : NormVal (.fib ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)).raw
        .top .omega (isCoprod X.1 Y.1).raw .true) wSyn := val
    let ⟨_, _, _, vPair, _, pCompInc, _⟩ := unFibNV vFib
    let ⟨leftSyn, rightSyn, ⟨⟨hPairWf, hPairP⟩⟩, vLeft, vRight, pLeft, pRight⟩ := unFibNV vPair
    let ⟨leftSyn, vLeft, eqUnwrapL⟩ := unwrapExpEta X 16 vLeft
    let ⟨rightSyn, vRight, eqUnwrapR⟩ := unwrapExpEta Y 16 vRight
    let pLeft := reTrans pLeft eqUnwrapL
    let pRight := reTrans pRight eqUnwrapR
    let ⟨envObL, envSynL, bodyL, envValL, ⟨⟨hEnvWfL, hBodyWfL, hLeftForm⟩⟩⟩ := unExpNV vLeft
    let ⟨envObR, envSynR, bodyR, envValR, ⟨⟨hEnvWfR, hBodyWfR, hRightForm⟩⟩⟩ := unExpNV vRight
    let hExpXP : (RawOb.exp .omega X.1.raw).isPure = true := bool_and_intro'' rfl X.2
    let hExpYP : (RawOb.exp .omega Y.1.raw).isPure = true := bool_and_intro'' rfl Y.2
    let tryRight : Unit → Option (CoprodReadback X Y pt) := fun () =>
      match fastEqOb hEnvWfL .top with
      | some ⟨hEnvL⟩ =>
        match fastEqMor (castWfBody hEnvL hBodyWfL) (ff (Γ := Ob.top ×ₜ X.1)).wf with
        | some ⟨hBodyL⟩ =>
          match fastEqOb hEnvWfR Y.1.wf with
          | some ⟨hEnvR⟩ =>
            match fastEqMor (castWfBody hEnvR hBodyWfR) (eqOp Y.1).wf with
            | some ⟨hBodyR⟩ =>
              let eL : NormVal .top envSynL := castNormVal hEnvL envValL
              let eR : NormVal Y.1.raw envSynR := castNormVal hEnvR envValR
              let ⟨hEnvSynL⟩ := unTopNV eL
              let qB := quoteNormValRaw Y.1.raw Y.1.wf Y.2 eR
              let b : ExecPointRep Y := qB.1
              let bPt : PureMor Ob.top Y.1 := b.decode
              let hLeftEmpty : leftSyn = (emptySet X.1 ∘ Mor.id (X := Ob.top)).raw := by
                rw [hLeftForm, hEnvL, hBodyL, hEnvSynL, emptySet_id_raw_eq X]
              let hRightSing : rightSyn =
                  .comp .top Y.1.raw (.exp .omega Y.1.raw) (Internal.singleton Y.1).raw envSynR := by
                rw [hRightForm, hEnvR, hBodyR]; rfl
              let hSingWf : WfMor (Internal.singleton Y.1).raw Y.1.raw (.exp .omega Y.1.raw) :=
                (Internal.singleton Y.1).wf
              let hSingP : (Internal.singleton Y.1).raw.isPure = true := singleton_isPure Y.2
              let eqL := castRawEq hLeftEmpty.symm rfl (emptyBangToCompRaw X Y bPt)
              let eqR := castRawEq hRightSing.symm rfl (reCongR hSingWf Y.2 hExpYP hSingP qB.2)
              let σR : Y.1 ⟶ ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)) :=
                Mor.pair (emptySet X.1 ∘ Mor.bang Y.1) (Internal.singleton Y.1)
              let hEmptyBangWf : WfMor (emptySet X.1 ∘ Mor.bang Y.1).raw Y.1.raw (.exp .omega X.1.raw) :=
                (emptySet X.1 ∘ Mor.bang Y.1).wf
              let hEmptyBangP : (emptySet X.1 ∘ Mor.bang Y.1).raw.isPure = true :=
                Mor.comp_isPure (emptySet_isPure X.2) (Mor.bang_isPure Y.2)
              let pSigma := buildGenCoprodSigmaProof X Y pt bPt.1 bPt.2 eqPt pCompInc hPairWf hPairP
                vLeft.wfSyn vRight.wfSyn vLeft.pureSyn vRight.pureSyn pLeft pRight
                σR (emptySet X.1 ∘ Mor.bang Y.1).raw (Internal.singleton Y.1).raw
                hEmptyBangWf hSingWf hEmptyBangP hSingP rfl eqL eqR
              some (finishGenCoprodBranch X Y pt bPt.1 bPt.2 (inr (X := X.1) (Y := Y.1))
                (inr_isPure X.2 Y.2) σR (compIncInr (X := X.1) (Y := Y.1))
                (compIncInr_isPure X.2 Y.2) pSigma.1 pSigma.2
                (fun rp p hr hpP => .right b rp p hr hpP))
            | none => none
          | none => none
        | none => none
      | none => none
    match fastEqOb hEnvWfL X.1.wf with
    | some ⟨hEnvL⟩ =>
      match fastEqMor (castWfBody hEnvL hBodyWfL) (eqOp X.1).wf with
      | some ⟨hBodyL⟩ =>
        match fastEqOb hEnvWfR .top with
        | some ⟨hEnvR⟩ =>
          match fastEqMor (castWfBody hEnvR hBodyWfR) (ff (Γ := Ob.top ×ₜ Y.1)).wf with
          | some ⟨hBodyR⟩ =>
            let eL : NormVal X.1.raw envSynL := castNormVal hEnvL envValL
            let eR : NormVal .top envSynR := castNormVal hEnvR envValR
            let qA := quoteNormValRaw X.1.raw X.1.wf X.2 eL
            let a : ExecPointRep X := qA.1
            let aPt : PureMor Ob.top X.1 := a.decode
            let ⟨hEnvSynR⟩ := unTopNV eR
            let hLeftSing : leftSyn =
                .comp .top X.1.raw (.exp .omega X.1.raw) (Internal.singleton X.1).raw envSynL := by
              rw [hLeftForm, hEnvL, hBodyL]; rfl
            let hRightEmpty : rightSyn = (emptySet Y.1 ∘ Mor.id (X := Ob.top)).raw := by
              rw [hRightForm, hEnvR, hBodyR, hEnvSynR, emptySet_id_raw_eq Y]
            let hSingWf : WfMor (Internal.singleton X.1).raw X.1.raw (.exp .omega X.1.raw) :=
              (Internal.singleton X.1).wf
            let hSingP : (Internal.singleton X.1).raw.isPure = true := singleton_isPure X.2
            let eqL := castRawEq hLeftSing.symm rfl (reCongR hSingWf X.2 hExpXP hSingP qA.2)
            let eqR := castRawEq hRightEmpty.symm rfl (emptyBangToCompRaw Y X aPt)
            let σL : X.1 ⟶ ((Ob.omega ^ₜ X.1) ×ₜ (Ob.omega ^ₜ Y.1)) :=
              Mor.pair (Internal.singleton X.1) (emptySet Y.1 ∘ Mor.bang X.1)
            let hEmptyBangWf : WfMor (emptySet Y.1 ∘ Mor.bang X.1).raw X.1.raw (.exp .omega Y.1.raw) :=
              (emptySet Y.1 ∘ Mor.bang X.1).wf
            let hEmptyBangP : (emptySet Y.1 ∘ Mor.bang X.1).raw.isPure = true :=
              Mor.comp_isPure (emptySet_isPure Y.2) (Mor.bang_isPure X.2)
            let pSigma := buildGenCoprodSigmaProof X Y pt aPt.1 aPt.2 eqPt pCompInc hPairWf hPairP
              vLeft.wfSyn vRight.wfSyn vLeft.pureSyn vRight.pureSyn pLeft pRight
              σL (Internal.singleton X.1).raw (emptySet Y.1 ∘ Mor.bang X.1).raw
              hSingWf hEmptyBangWf hSingP hEmptyBangP rfl eqL eqR
            some (finishGenCoprodBranch X Y pt aPt.1 aPt.2 (inl (X := X.1) (Y := Y.1))
              (inl_isPure X.2 Y.2) σL (compIncInl (X := X.1) (Y := Y.1))
              (compIncInl_isPure X.2 Y.2) pSigma.1 pSigma.2
              (fun rp p hr hpP => .left a rp p hr hpP))
          | none => tryRight ()
        | none => tryRight ()
      | none => tryRight ()
    | none => tryRight ()

-- Universal fallback path: tag morphism + classifier proof + Mor.omegaOf

private theorem inlMono_pure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (inlMono (X := X) (Y := Y)).isPure = true := by
  have hFst : (Mor.fst (X := Ob.omega ^ₜ X) (Y := Ob.omega ^ₜ Y)).isPure = true :=
    Mor.fst_isPure (Ob.exp_isPure Ob.omega_isPure hx) (Ob.exp_isPure Ob.omega_isPure hy)
  have hComp : (Proof.compCongR Mor.fst (compIncInl (X := X) (Y := Y)) ⟫
      Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X)).isPure = true :=
    Proof.trans_isPure
      (Internal.Proof.compCongR_isPure hFst (compIncInl_isPure hx hy))
      (Proof.pair1_isPure (singleton_isPure hx) (Mor.comp_isPure (emptySet_isPure hy) (Mor.bang_isPure hx)))
  have hMonoFst :
      (Protop.Proof.monoCong (Protop.Proof.sym (Proof.compCongR Mor.fst (compIncInl (X := X) (Y := Y)) ⟫
        Protop.Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X))) (singletonMono X)).isPure = true :=
    Proof.monoCong_isPure (Proof.sym_isPure hComp) (singletonMono_isPure hx)
  exact Internal.Proof.monoCancelLeft_isPure (Internal.Proof.monoCancelLeft_isPure hMonoFst)

private theorem inrMono_pure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (inrMono (X := X) (Y := Y)).isPure = true := by
  have hSnd : (Mor.snd (X := Ob.omega ^ₜ X) (Y := Ob.omega ^ₜ Y)).isPure = true :=
    Mor.snd_isPure (Ob.exp_isPure Ob.omega_isPure hx) (Ob.exp_isPure Ob.omega_isPure hy)
  have hComp : (Proof.compCongR Mor.snd (compIncInr (X := X) (Y := Y)) ⟫
      Protop.Proof.pair2 (emptySet X ∘ Mor.bang Y) (singleton Y)).isPure = true :=
    Proof.trans_isPure
      (Internal.Proof.compCongR_isPure hSnd (compIncInr_isPure hx hy))
      (Proof.pair2_isPure (Mor.comp_isPure (emptySet_isPure hx) (Mor.bang_isPure hy)) (singleton_isPure hy))
  have hMonoSnd :
      (Protop.Proof.monoCong (Protop.Proof.sym (Proof.compCongR Mor.snd (compIncInr (X := X) (Y := Y)) ⟫
        Protop.Proof.pair2 (emptySet X ∘ Mor.bang Y) (singleton Y))) (singletonMono Y)).isPure = true :=
    Proof.monoCong_isPure (Proof.sym_isPure hComp) (singletonMono_isPure hy)
  exact Internal.Proof.monoCancelLeft_isPure (Internal.Proof.monoCancelLeft_isPure hMonoSnd)

def natIsZeroPred : Pred Ob.nat :=
  Mor.natRec Mor.true (ff (Γ := Ob.omega))

theorem natIsZeroPred_isPure : natIsZeroPred.isPure = true :=
  Mor.natRec_isPure Mor.true_isPure (ff_isPure Ob.omega_isPure)

def natIsNonZeroPred : Pred Ob.nat :=
  Mor.natRec (ff (Γ := Ob.top)) (Mor.true ∘ Mor.bang Ob.omega)

theorem natIsNonZeroPred_isPure : natIsNonZeroPred.isPure = true :=
  Mor.natRec_isPure (ff_isPure Ob.top_isPure) (Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure Ob.omega_isPure))

private def impOfConcl {Γ : Ob} (φ : Pred Γ) {ψ : Pred Γ} (h : Valid ψ) : Valid (φ ⇒ₜ ψ) :=
  impIntroValid (entailsOfValid φ h)

private theorem impOfConcl_isPure {Γ : Ob} {φ ψ : Pred Γ} {h : Valid ψ}
    (hφ : φ.isPure = true) (hh : h.isPure = true) : (impOfConcl φ h).isPure = true := by
  have _ := @impIntroValid_isPure
  have _ := @entailsOfValid_isPure
  prove_pure

private def impOfEntails {Γ : Ob} {θ : Pred Γ} (φ : Pred Γ) {ψ : Pred Γ} (h : θ ⊢ₜ ψ) :
    θ ⊢ₜ (φ ⇒ₜ ψ) :=
  impIntro (entailsTrans (andElim1 θ φ) h)

private theorem impOfEntails_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : θ ⊢ₜ ψ}
    (hθ : θ.isPure = true) (hφ : φ.isPure = true) (hh : h.isPure = true) :
    (impOfEntails φ h).isPure = true := by
  have _ := @impIntro_isPure
  have _ := @entailsTrans_isPure
  have _ := @andElim1_isPure
  prove_pure

private def natCasesValid {P : Pred Ob.nat}
    (h0 : Valid (P ∘ Mor.zero)) (hS : Valid (P ∘ Mor.suc)) : Valid P :=
  let stepT : Ob.omega ⟶ Ob.omega := Mor.true ∘ Mor.bang Ob.omega
  let pzP : (P ∘ Mor.zero) ≅ Mor.true :=
    h0 ⟫ Proof.compCongR Mor.true (Proof.term (Mor.bang Ob.top) Mor.id) ⟫ Proof.rightId Mor.true
  let psP : (P ∘ Mor.suc) ≅ (stepT ∘ P) :=
    hS ⟫
    Proof.compCongR Mor.true (Proof.term (Mor.bang Ob.nat) (Mor.bang Ob.omega ∘ P)) ⟫
    Proof.sym (Proof.ass Mor.true (Mor.bang Ob.omega) P)
  let pP : P ≅ Mor.natRec Mor.true stepT := Proof.recUnique Mor.true stepT P pzP psP
  let tNat : Pred Ob.nat := Mor.true ∘ Mor.bang Ob.nat
  let pzT : (tNat ∘ Mor.zero) ≅ Mor.true :=
    Proof.ass Mor.true (Mor.bang Ob.nat) Mor.zero ⟫
    Proof.compCongR Mor.true (Proof.term (Mor.bang Ob.nat ∘ Mor.zero) Mor.id) ⟫
    Proof.rightId Mor.true
  let psT : (tNat ∘ Mor.suc) ≅ (stepT ∘ tNat) :=
    Proof.ass Mor.true (Mor.bang Ob.nat) Mor.suc ⟫
    Proof.compCongR Mor.true (Proof.term (Mor.bang Ob.nat ∘ Mor.suc) (Mor.bang Ob.omega ∘ tNat)) ⟫
    Proof.sym (Proof.ass Mor.true (Mor.bang Ob.omega) tNat)
  let pT : tNat ≅ Mor.natRec Mor.true stepT := Proof.recUnique Mor.true stepT tNat pzT psT
  pP ⟫ Proof.sym pT

private theorem natCasesValid_isPure {P : Pred Ob.nat}
    {h0 : Valid (P ∘ Mor.zero)} {hS : Valid (P ∘ Mor.suc)}
    (hP : P.isPure = true) (hh0 : h0.isPure = true) (hhS : hS.isPure = true) :
    (natCasesValid h0 hS).isPure = true := by
  prove_pure

private def natCurryEqRec {Γ : Ob} (h : Pred (Ob.nat ×ₜ Γ))
    (hz : Valid (h ∘ (Mor.zero ×ₘ Mor.id)))
    (hs : Valid (h ∘ (Mor.suc ×ₘ Mor.id))) :
    Mor.curry h ≅
      Mor.natRec (Mor.curry (Mor.true ∘ Mor.bang (Ob.top ×ₜ Γ)))
        (Mor.curry (Mor.true ∘ Mor.bang (Ob.top ×ₜ Γ)) ∘ Mor.bang (Ob.omega ^ₜ Γ)) :=
  let tTop : Pred (Ob.top ×ₜ Γ) := Mor.true ∘ Mor.bang (Ob.top ×ₜ Γ)
  let z : Ob.top ⟶ (Ob.omega ^ₜ Γ) := Mor.curry tTop
  let s : (Ob.omega ^ₜ Γ) ⟶ (Ob.omega ^ₜ Γ) := z ∘ Mor.bang (Ob.omega ^ₜ Γ)
  let f : Ob.nat ⟶ (Ob.omega ^ₜ Γ) := Mor.curry h
  let pz : (f ∘ Mor.zero) ≅ z :=
    Proof.curryComp h Mor.zero ⟫ Proof.curryCong hz
  let pStep : (s ∘ f) ≅ Mor.curry (Mor.true ∘ Mor.bang (Ob.nat ×ₜ Γ)) :=
    Proof.ass z (Mor.bang (Ob.omega ^ₜ Γ)) f ⟫
    Proof.compCongR z (Proof.bangComp f) ⟫
    Proof.curryComp tTop (Mor.bang Ob.nat) ⟫
    Proof.curryCong
      (Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ Γ)) (Mor.bang Ob.nat ×ₘ Mor.id) ⟫
       Proof.compCongR Mor.true (Proof.bangComp (Mor.bang Ob.nat ×ₘ Mor.id)))
  let ps : (f ∘ Mor.suc) ≅ (s ∘ f) :=
    Proof.curryComp h Mor.suc ⟫ Proof.curryCong hs ⟫ Proof.sym pStep
  Proof.recUnique z s f pz ps

private theorem natCurryEqRec_isPure {Γ : Ob} {h : Pred (Ob.nat ×ₜ Γ)}
    {hz : Valid (h ∘ (Mor.zero ×ₘ Mor.id))} {hs : Valid (h ∘ (Mor.suc ×ₘ Mor.id))}
    (hh : h.isPure = true) (hhz : hz.isPure = true) (hhs : hs.isPure = true) :
    (natCurryEqRec h hz hs).isPure = true := by
  have _ := @Proof.curryComp_isPure
  have _ := @Proof.curryCong_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @prodMap_isPure
  prove_pure

private def natCasesParamValid {Γ : Ob} {P : Pred (Γ ×ₜ Ob.nat)}
    (h0 : Valid (P ∘ Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ)))
    (hS : Valid (P ∘ (Mor.id ×ₘ Mor.suc))) : Valid P :=
  let sw : (Ob.nat ×ₜ Γ) ⟶ (Γ ×ₜ Ob.nat) := swap
  let P' : Pred (Ob.nat ×ₜ Γ) := P ∘ sw
  let swapZeroFst : (Mor.fst ∘ (sw ∘ (Mor.zero ×ₘ Mor.id))) ≅ Mor.snd :=
    Proof.sym (Proof.ass Mor.fst sw (Mor.zero ×ₘ Mor.id)) ⟫
    Proof.compCongL (Proof.pair1 Mor.snd Mor.fst) (Mor.zero ×ₘ Mor.id) ⟫
    Proof.sndProdMap Mor.zero Mor.id ⟫
    Proof.leftId Mor.snd
  let swapZeroSnd : (Mor.snd ∘ (sw ∘ (Mor.zero ×ₘ Mor.id))) ≅ ((Mor.zero ∘ Mor.bang Γ) ∘ Mor.snd) :=
    Proof.sym (Proof.ass Mor.snd sw (Mor.zero ×ₘ Mor.id)) ⟫
    Proof.compCongL (Proof.pair2 Mor.snd Mor.fst) (Mor.zero ×ₘ Mor.id) ⟫
    Proof.fstProdMap Mor.zero Mor.id ⟫
    Proof.compCongR Mor.zero (Proof.term Mor.fst (Mor.bang Γ ∘ Mor.snd)) ⟫
    Proof.sym (Proof.ass Mor.zero (Mor.bang Γ) Mor.snd)
  let pairZeroFst : (Mor.fst ∘ (Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ) ∘ Mor.snd)) ≅ Mor.snd :=
    Proof.sym (Proof.ass Mor.fst (Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ)) Mor.snd) ⟫
    Proof.compCongL (Proof.pair1 Mor.id (Mor.zero ∘ Mor.bang Γ)) Mor.snd ⟫
    Proof.leftId Mor.snd
  let pairZeroSnd : (Mor.snd ∘ (Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ) ∘ Mor.snd)) ≅ ((Mor.zero ∘ Mor.bang Γ) ∘ Mor.snd) :=
    Proof.sym (Proof.ass Mor.snd (Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ)) Mor.snd) ⟫
    Proof.compCongL (Proof.pair2 Mor.id (Mor.zero ∘ Mor.bang Γ)) Mor.snd
  let uZero := sw ∘ (Mor.zero ×ₘ Mor.id (X := Γ))
  let vZero := Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ) ∘ Mor.snd (X := Ob.top) (Y := Γ)
  let swapZero : uZero ≅ vZero :=
    Proof.sym (Proof.leftId uZero) ⟫
    Proof.compCongL (Proof.sym Proof.pairEta) uZero ⟫
    Proof.pairComp Mor.fst Mor.snd uZero ⟫
    Proof.pairCong (swapZeroFst ⟫ Proof.sym pairZeroFst) (swapZeroSnd ⟫ Proof.sym pairZeroSnd) ⟫
    Proof.sym (Proof.pairComp Mor.fst Mor.snd vZero) ⟫
    Proof.compCongL Proof.pairEta vZero ⟫
    Proof.leftId vZero
  let hP0 : Valid (P' ∘ (Mor.zero ×ₘ Mor.id)) :=
    Proof.ass P sw (Mor.zero ×ₘ Mor.id) ⟫
    Proof.compCongR P swapZero ⟫
    Proof.sym (Proof.ass P (Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ)) Mor.snd) ⟫
    Proof.compCongL h0 Mor.snd ⟫
    Proof.ass Mor.true (Mor.bang Γ) Mor.snd ⟫
    Proof.compCongR Mor.true (Proof.bangComp Mor.snd)
  let uSuc := sw ∘ (Mor.suc ×ₘ Mor.id (X := Γ))
  let vSuc := (Mor.id (X := Γ) ×ₘ Mor.suc) ∘ sw
  let sucFstL : (Mor.fst ∘ uSuc) ≅ Mor.snd :=
    Proof.sym (Proof.ass Mor.fst sw (Mor.suc ×ₘ Mor.id)) ⟫
    Proof.compCongL (Proof.pair1 Mor.snd Mor.fst) (Mor.suc ×ₘ Mor.id) ⟫
    Proof.sndProdMap Mor.suc Mor.id ⟫
    Proof.leftId Mor.snd
  let sucFstR : (Mor.fst ∘ vSuc) ≅ Mor.snd :=
    Proof.sym (Proof.ass Mor.fst (Mor.id ×ₘ Mor.suc) sw) ⟫
    Proof.compCongL (Proof.fstProdMap Mor.id Mor.suc ⟫ Proof.leftId Mor.fst) sw ⟫
    Proof.pair1 Mor.snd Mor.fst
  let sucSndL : (Mor.snd ∘ uSuc) ≅ (Mor.suc ∘ Mor.fst) :=
    Proof.sym (Proof.ass Mor.snd sw (Mor.suc ×ₘ Mor.id)) ⟫
    Proof.compCongL (Proof.pair2 Mor.snd Mor.fst) (Mor.suc ×ₘ Mor.id) ⟫
    Proof.fstProdMap Mor.suc Mor.id
  let sucSndR : (Mor.snd ∘ vSuc) ≅ (Mor.suc ∘ Mor.fst) :=
    Proof.sym (Proof.ass Mor.snd (Mor.id ×ₘ Mor.suc) sw) ⟫
    Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) sw ⟫
    Proof.ass Mor.suc Mor.snd sw ⟫
    Proof.compCongR Mor.suc (Proof.pair2 Mor.snd Mor.fst)
  let swapSuc : uSuc ≅ vSuc :=
    Proof.sym (Proof.leftId uSuc) ⟫
    Proof.compCongL (Proof.sym Proof.pairEta) uSuc ⟫
    Proof.pairComp Mor.fst Mor.snd uSuc ⟫
    Proof.pairCong (sucFstL ⟫ Proof.sym sucFstR) (sucSndL ⟫ Proof.sym sucSndR) ⟫
    Proof.sym (Proof.pairComp Mor.fst Mor.snd vSuc) ⟫
    Proof.compCongL Proof.pairEta vSuc ⟫
    Proof.leftId vSuc
  let hPS : Valid (P' ∘ (Mor.suc ×ₘ Mor.id)) :=
    Proof.ass P sw (Mor.suc ×ₘ Mor.id) ⟫
    Proof.compCongR P swapSuc ⟫
    Proof.sym (Proof.ass P (Mor.id ×ₘ Mor.suc) sw) ⟫
    Proof.compCongL hS sw ⟫
    Proof.ass Mor.true (Mor.bang (Γ ×ₜ Ob.nat)) sw ⟫
    Proof.compCongR Mor.true (Proof.bangComp sw)
  let T' : Pred (Ob.nat ×ₜ Γ) := Mor.true ∘ Mor.bang (Ob.nat ×ₜ Γ)
  let hT0 : Valid (T' ∘ (Mor.zero ×ₘ Mor.id)) :=
    Proof.ass Mor.true (Mor.bang (Ob.nat ×ₜ Γ)) (Mor.zero ×ₘ Mor.id) ⟫
    Proof.compCongR Mor.true (Proof.bangComp (Mor.zero ×ₘ Mor.id))
  let hTS : Valid (T' ∘ (Mor.suc ×ₘ Mor.id)) :=
    Proof.ass Mor.true (Mor.bang (Ob.nat ×ₜ Γ)) (Mor.suc ×ₘ Mor.id) ⟫
    Proof.compCongR Mor.true (Proof.bangComp (Mor.suc ×ₘ Mor.id))
  let eqCur : Mor.curry P' ≅ Mor.curry T' :=
    natCurryEqRec P' hP0 hPS ⟫ Proof.sym (natCurryEqRec T' hT0 hTS)
  let eqP' : P' ≅ T' :=
    Proof.sym (Proof.uncurryCurry P') ⟫
    Proof.compCongR Mor.eval (Proof.pairCong (Proof.compCongL eqCur Mor.fst) (Proof.refl Mor.snd)) ⟫
    Proof.uncurryCurry T'
  Proof.sym (Proof.rightId P) ⟫
  Proof.compCongR P (Proof.sym Proof.swapSwap) ⟫
  Proof.sym (Proof.ass P sw swap) ⟫
  Proof.compCongL eqP' swap ⟫
  Proof.ass Mor.true (Mor.bang (Ob.nat ×ₜ Γ)) swap ⟫
  Proof.compCongR Mor.true (Proof.bangComp swap)

private theorem natCasesParamValid_isPure {Γ : Ob} {P : Pred (Γ ×ₜ Ob.nat)}
    {h0 : Valid (P ∘ Mor.pair Mor.id (Mor.zero ∘ Mor.bang Γ))}
    {hS : Valid (P ∘ (Mor.id ×ₘ Mor.suc))}
    (hΓ : Γ.isPure = true) (hP : P.isPure = true) (hh0 : h0.isPure = true) (hhS : hS.isPure = true) :
    (natCasesParamValid h0 hS).isPure = true := by
  have _ := swap_isPure (X := Ob.nat) (Y := Γ) Ob.nat_isPure hΓ
  have _ := swap_isPure (X := Γ) (Y := Ob.nat) hΓ Ob.nat_isPure
  have _ := @prodMap_isPure
  have _ := @Proof.pairEta_isPure
  have _ := @Proof.fstProdMap_isPure
  have _ := @Proof.sndProdMap_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @Proof.compCongL_isPure
  have _ := @Proof.compCongR_isPure
  have _ := @Proof.uncurryCurry_isPure
  have _ := @Proof.swapSwap_isPure
  have _ := @natCurryEqRec_isPure
  prove_pure

private def clampBool : Ob.nat ⟶ Ob.nat :=
  Mor.natRec Mor.zero (Mor.numeral 1 ∘ Mor.bang Ob.nat)

private theorem clampBool_isPure : clampBool.isPure = true := by prove_pure

private def clampBoolZero : (clampBool ∘ Mor.zero) ≅ Mor.zero :=
  Proof.recZ Mor.zero (Mor.numeral 1 ∘ Mor.bang Ob.nat)

private theorem clampBoolZero_isPure : clampBoolZero.isPure = true := by prove_pure

private def clampBoolSuc : (clampBool ∘ Mor.suc) ≅ (Mor.numeral 1 ∘ Mor.bang Ob.nat) :=
  Proof.recS Mor.zero (Mor.numeral 1 ∘ Mor.bang Ob.nat) ⟫
  Proof.ass (Mor.numeral 1) (Mor.bang Ob.nat) clampBool ⟫
  Proof.compCongR (Mor.numeral 1) (Proof.bangComp clampBool)

private theorem clampBoolSuc_isPure : clampBoolSuc.isPure = true := by
  have _ := @Proof.bangComp_isPure
  prove_pure

private def isClampFix : Pred Ob.nat :=
  clampBool =ₜ Mor.id

private theorem isClampFix_isPure : isClampFix.isPure = true := by
  have _ := eq_isPure clampBool_isPure (Mor.id_isPure Ob.nat_isPure)
  prove_pure

private def clampZeroValid : Valid (isClampFix ∘ Mor.zero) :=
  let pEq : (clampBool ∘ Mor.zero) ≅ (Mor.id ∘ Mor.zero) :=
    clampBoolZero ⟫ Proof.sym (Proof.leftId Mor.zero)
  validCong (Proof.sym (eqSubstMap Mor.zero clampBool Mor.id)) (eqOfProof pEq)

private theorem clampZeroValid_isPure : clampZeroValid.isPure = true := by
  have _ := @eqSubstMap_isPure
  have _ := @eqOfProof_isPure
  have _ := clampBoolZero_isPure
  prove_pure

private def clampOneValid : Valid (isClampFix ∘ Mor.numeral 1) :=
  let pClamp : (clampBool ∘ Mor.numeral 1) ≅ Mor.numeral 1 :=
    Proof.sym (Proof.ass clampBool Mor.suc Mor.zero) ⟫
    Proof.compCongL clampBoolSuc Mor.zero ⟫
    Proof.ass (Mor.numeral 1) (Mor.bang Ob.nat) Mor.zero ⟫
    Proof.compCongR (Mor.numeral 1) (Proof.term (Mor.bang Ob.nat ∘ Mor.zero) Mor.id) ⟫
    Proof.rightId (Mor.numeral 1)
  let pEq : (clampBool ∘ Mor.numeral 1) ≅ (Mor.id ∘ Mor.numeral 1) :=
    pClamp ⟫ Proof.sym (Proof.leftId (Mor.numeral 1))
  validCong (Proof.sym (eqSubstMap (Mor.numeral 1) clampBool Mor.id)) (eqOfProof pEq)

private theorem clampOneValid_isPure : clampOneValid.isPure = true := by
  have _ := @eqSubstMap_isPure
  have _ := @eqOfProof_isPure
  have _ := clampBoolSuc_isPure
  prove_pure

private def boolZeroPt : Ob.top ⟶ Comp isClampFix :=
  compLift isClampFix Mor.zero clampZeroValid

private theorem boolZeroPt_isPure : boolZeroPt.isPure = true := by
  have _ := compLift_isPure isClampFix_isPure Mor.zero_isPure clampZeroValid_isPure
  prove_pure

private def boolOnePt : Ob.top ⟶ Comp isClampFix :=
  compLift isClampFix (Mor.numeral 1) clampOneValid

private theorem boolOnePt_isPure : boolOnePt.isPure = true := by
  have _ := compLift_isPure isClampFix_isPure (Mor.numeral_isPure 1) clampOneValid_isPure
  prove_pure

private def natIsZeroZero : (natIsZeroPred ∘ Mor.zero) ≅ Mor.true :=
  Proof.recZ Mor.true (ff (Γ := Ob.omega))

private theorem natIsZeroZero_isPure : natIsZeroZero.isPure = true := by prove_pure

private def natIsZeroSuc : (natIsZeroPred ∘ Mor.suc) ≅ ff (Γ := Ob.nat) :=
  Proof.recS Mor.true (ff (Γ := Ob.omega)) ⟫ ffSubst natIsZeroPred

private theorem natIsZeroSuc_isPure : natIsZeroSuc.isPure = true := by
  have _ := @ffSubst_isPure
  prove_pure

private def fBool : Comp isClampFix ⟶ Ob.omega :=
  natIsZeroPred ∘ compInc isClampFix

private theorem fBool_isPure : fBool.isPure = true := by
  have _ := compInc_isPure isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def fBoolZero : (fBool ∘ boolZeroPt) ≅ Mor.true :=
  Proof.ass natIsZeroPred (compInc isClampFix) boolZeroPt ⟫
  Proof.compCongR natIsZeroPred (compLiftComm isClampFix Mor.zero clampZeroValid) ⟫
  natIsZeroZero

private theorem fBoolZero_isPure : fBoolZero.isPure = true := by
  have _ := @compLiftComm_isPure
  have _ := clampZeroValid_isPure
  have _ := natIsZeroZero_isPure
  have _ := isClampFix_isPure
  prove_pure

private def fBoolOne : (fBool ∘ boolOnePt) ≅ ff (Γ := Ob.top) :=
  Proof.ass natIsZeroPred (compInc isClampFix) boolOnePt ⟫
  Proof.compCongR natIsZeroPred (compLiftComm isClampFix (Mor.numeral 1) clampOneValid) ⟫
  Proof.sym (Proof.ass natIsZeroPred Mor.suc Mor.zero) ⟫
  Proof.compCongL natIsZeroSuc Mor.zero ⟫
  ffSubst Mor.zero

private theorem fBoolOne_isPure : fBoolOne.isPure = true := by
  have _ := @compLiftComm_isPure
  have _ := @ffSubst_isPure
  have _ := clampOneValid_isPure
  have _ := natIsZeroSuc_isPure
  have _ := isClampFix_isPure
  prove_pure

private def natBoolInjPred {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Pred Γ :=
  (isClampFix ∘ a) ⇒ₜ (isClampFix ∘ b) ⇒ₜ
    ((natIsZeroPred ∘ a) =ₜ (natIsZeroPred ∘ b)) ⇒ₜ (a =ₜ b)

private theorem natBoolInjPred_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = true) (hb : b.isPure = true) :
    (natBoolInjPred a b).isPure = true := by
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  have _ := @eq_isPure
  have _ := @imp_isPure
  prove_pure

private def natBoolInjSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    (natBoolInjPred a b ∘ σ) ≅ natBoolInjPred (a ∘ σ) (b ∘ σ) :=
  impSubst σ (isClampFix ∘ a) _ ⟫
  impCong (Proof.ass isClampFix a σ)
    (impSubst σ (isClampFix ∘ b) _ ⟫
     impCong (Proof.ass isClampFix b σ)
       (impSubst σ ((natIsZeroPred ∘ a) =ₜ (natIsZeroPred ∘ b)) (a =ₜ b) ⟫
        impCong
          (eqSubstMap σ (natIsZeroPred ∘ a) (natIsZeroPred ∘ b) ⟫
           eqCongTerm (Proof.ass natIsZeroPred a σ) (Proof.ass natIsZeroPred b σ))
          (eqSubstMap σ a b)))

private theorem natBoolInjSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = true) (ha : a.isPure = true) (hb : b.isPure = true) :
    (natBoolInjSubst σ a b).isPure = true := by
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  have _ := @impSubst_isPure
  have _ := @impCong_isPure
  have _ := @eqSubstMap_isPure
  have _ := @eqCongTerm_isPure
  prove_pure

private def natBoolInjCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    (pa : a₁ ≅ a₂) (pb : b₁ ≅ b₂) : natBoolInjPred a₁ b₁ ≅ natBoolInjPred a₂ b₂ :=
  impCong (Proof.compCongR isClampFix pa)
    (impCong (Proof.compCongR isClampFix pb)
      (impCong (eqCongTerm (Proof.compCongR natIsZeroPred pa) (Proof.compCongR natIsZeroPred pb))
        (eqCongTerm pa pb)))

private theorem natBoolInjCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    {pa : a₁ ≅ a₂} {pb : b₁ ≅ b₂}
    (hpa : pa.isPure = true) (hpb : pb.isPure = true) :
    (natBoolInjCong pa pb).isPure = true := by
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  have _ := @impCong_isPure
  have _ := @eqCongTerm_isPure
  prove_pure

private def ffOfEqTrueFf {Γ : Ob} {u v : Γ ⟶ Ob.omega}
    (hu : u ≅ (Mor.true ∘ Mor.bang Γ)) (hv : v ≅ ff (Γ := Γ)) : (u =ₜ v) ⊢ₜ ff :=
  let i := compInc (u =ₜ v)
  let hEq : (u ∘ i) ≅ (v ∘ i) := eqElim (entailsRefl (u =ₜ v))
  let hValidFf : Valid (ff (Γ := Comp (u =ₜ v))) :=
    Proof.sym (ffSubst i) ⟫
    Proof.compCongL (Proof.sym hv) i ⟫
    Proof.sym hEq ⟫
    Proof.compCongL hu i ⟫
    Proof.ass Mor.true (Mor.bang Γ) i ⟫
    Proof.compCongR Mor.true (Proof.bangComp i)
  validCong (Proof.sym (ffSubst i)) hValidFf

private theorem ffOfEqTrueFf_isPure {Γ : Ob} {u v : Γ ⟶ Ob.omega}
    {hu : u ≅ (Mor.true ∘ Mor.bang Γ)} {hv : v ≅ ff (Γ := Γ)}
    (hhu : hu.isPure = true) (hhv : hv.isPure = true) :
    (ffOfEqTrueFf hu hv).isPure = true := by
  have _ := @eqElim_isPure
  have _ := @entailsRefl_isPure
  have _ := @ffSubst_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @Proof.compCongL_isPure
  have _ := @Proof.compCongR_isPure
  prove_pure

private def natBoolInjOfEqFf {Γ : Ob} (a b : Γ ⟶ Ob.nat)
    (hFf : ((natIsZeroPred ∘ a) =ₜ (natIsZeroPred ∘ b)) ⊢ₜ ff) :
    Valid (natBoolInjPred a b) :=
  impOfConcl (isClampFix ∘ a)
    (impOfConcl (isClampFix ∘ b)
      (impIntroValid (ffElimCtx hFf (a =ₜ b))))

private theorem natBoolInjOfEqFf_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    {hFf : ((natIsZeroPred ∘ a) =ₜ (natIsZeroPred ∘ b)) ⊢ₜ ff}
    (ha : a.isPure = true) (hb : b.isPure = true) (hhFf : hFf.isPure = true) :
    (natBoolInjOfEqFf a b hFf).isPure = true := by
  have _ := @impOfConcl_isPure
  have _ := @impIntroValid_isPure
  have _ := @ffElimCtx_isPure
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def natBoolInjZeroZero : Valid (natBoolInjPred Mor.zero (Mor.zero ∘ Mor.bang Ob.top)) :=
  let hEq : Valid (Mor.zero =ₜ (Mor.zero ∘ Mor.bang Ob.top)) :=
    eqOfProof (Proof.sym (Proof.rightId Mor.zero) ⟫ Proof.compCongR Mor.zero (Proof.term Mor.id (Mor.bang Ob.top)))
  impOfConcl (isClampFix ∘ Mor.zero)
    (impOfConcl (isClampFix ∘ (Mor.zero ∘ Mor.bang Ob.top))
      (impOfConcl ((natIsZeroPred ∘ Mor.zero) =ₜ (natIsZeroPred ∘ (Mor.zero ∘ Mor.bang Ob.top))) hEq))

private theorem natBoolInjZeroZero_isPure : natBoolInjZeroZero.isPure = true := by
  have _ := @eqOfProof_isPure
  have _ := @impOfConcl_isPure
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def natBoolInjSucZero : Valid (natBoolInjPred Mor.suc (Mor.zero ∘ Mor.bang Ob.nat)) :=
  let pTrue : (natIsZeroPred ∘ (Mor.zero ∘ Mor.bang Ob.nat)) ≅ (Mor.true ∘ Mor.bang Ob.nat) :=
    Proof.sym (Proof.ass natIsZeroPred Mor.zero (Mor.bang Ob.nat)) ⟫
    Proof.compCongL natIsZeroZero (Mor.bang Ob.nat)
  let hFf : ((natIsZeroPred ∘ Mor.suc) =ₜ (natIsZeroPred ∘ (Mor.zero ∘ Mor.bang Ob.nat))) ⊢ₜ ff :=
    entailsTrans (eqSymm (entailsRefl _)) (ffOfEqTrueFf pTrue natIsZeroSuc)
  natBoolInjOfEqFf Mor.suc (Mor.zero ∘ Mor.bang Ob.nat) hFf

private theorem natBoolInjSucZero_isPure : natBoolInjSucZero.isPure = true := by
  have _ := @entailsTrans_isPure
  have _ := @eqSymm_isPure
  have _ := @entailsRefl_isPure
  have _ := @ffOfEqTrueFf_isPure
  have _ := @natBoolInjOfEqFf_isPure
  have _ := natIsZeroZero_isPure
  have _ := natIsZeroSuc_isPure
  prove_pure

private def natBoolInjLeftZeroValid : Valid (natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat)) :=
  let pZero : (natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ∘ Mor.zero) ≅
      natBoolInjPred Mor.zero (Mor.zero ∘ Mor.bang Ob.top) :=
    natBoolInjSubst Mor.zero Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ⟫
    natBoolInjCong (Proof.leftId Mor.zero)
      (Proof.ass Mor.zero (Mor.bang Ob.nat) Mor.zero ⟫ Proof.compCongR Mor.zero (Proof.bangComp Mor.zero))
  let hZero : Valid (natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ∘ Mor.zero) :=
    validCong (Proof.sym pZero) natBoolInjZeroZero
  let pSuc : (natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ∘ Mor.suc) ≅
      natBoolInjPred Mor.suc (Mor.zero ∘ Mor.bang Ob.nat) :=
    natBoolInjSubst Mor.suc Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ⟫
    natBoolInjCong (Proof.leftId Mor.suc)
      (Proof.ass Mor.zero (Mor.bang Ob.nat) Mor.suc ⟫ Proof.compCongR Mor.zero (Proof.bangComp Mor.suc))
  let hSuc : Valid (natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat) ∘ Mor.suc) :=
    validCong (Proof.sym pSuc) natBoolInjSucZero
  natCasesValid hZero hSuc

private theorem natBoolInjLeftZeroValid_isPure : natBoolInjLeftZeroValid.isPure = true := by
  have _ := @natBoolInjSubst_isPure
  have _ := @natBoolInjCong_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @Proof.compCongR_isPure
  have _ := natBoolInjZeroZero_isPure
  have _ := natBoolInjSucZero_isPure
  have _ := @natCasesValid_isPure
  have _ := @natBoolInjPred_isPure
  prove_pure

private def natBoolInjSucSucValid :
    Valid (natBoolInjPred (Mor.suc ∘ Mor.snd) (Mor.suc ∘ Mor.fst) : Pred (Ob.nat ×ₜ Ob.nat)) :=
  let Γ := Ob.nat ×ₜ Ob.nat
  let a : Γ ⟶ Ob.nat := Mor.suc ∘ Mor.snd
  let b : Γ ⟶ Ob.nat := Mor.suc ∘ Mor.fst
  let θ := (isClampFix ∘ a) ∧ₜ (isClampFix ∘ b)
  let i := compInc θ
  let fixEq (u : Γ ⟶ Ob.nat) (h : θ ⊢ₜ (isClampFix ∘ u)) : (u ∘ i) ≅ (clampBool ∘ (u ∘ i)) :=
    let hEq : θ ⊢ₜ ((clampBool ∘ u) =ₜ (Mor.id ∘ u)) :=
      entailsCong (Proof.refl θ) (eqSubstMap u clampBool Mor.id) h
    Proof.sym (Proof.leftId (u ∘ i)) ⟫
    Proof.sym (Proof.ass Mor.id u i) ⟫
    Proof.sym (eqElim hEq) ⟫
    Proof.ass clampBool u i
  let clampSucVal (u : Γ ⟶ Ob.nat) :
      (clampBool ∘ ((Mor.suc ∘ u) ∘ i)) ≅ (Mor.numeral 1 ∘ Mor.bang (Comp θ)) :=
    Proof.compCongR clampBool (Proof.ass Mor.suc u i) ⟫
    Proof.sym (Proof.ass clampBool Mor.suc (u ∘ i)) ⟫
    Proof.compCongL clampBoolSuc (u ∘ i) ⟫
    Proof.ass (Mor.numeral 1) (Mor.bang Ob.nat) (u ∘ i) ⟫
    Proof.compCongR (Mor.numeral 1) (Proof.bangComp (u ∘ i))
  let hA : (a ∘ i) ≅ (Mor.numeral 1 ∘ Mor.bang (Comp θ)) :=
    fixEq a (andElim1 _ _) ⟫ clampSucVal Mor.snd
  let hB : (b ∘ i) ≅ (Mor.numeral 1 ∘ Mor.bang (Comp θ)) :=
    fixEq b (andElim2 _ _) ⟫ clampSucVal Mor.fst
  let hEq : θ ⊢ₜ (a =ₜ b) :=
    validCong (Proof.sym (eqSubstMap i a b)) (eqOfProof (hA ⟫ Proof.sym hB))
  impIntroValid (impIntro (impOfEntails ((natIsZeroPred ∘ a) =ₜ (natIsZeroPred ∘ b)) hEq))

private theorem natBoolInjSucSucValid_isPure : natBoolInjSucSucValid.isPure = true := by
  have _ := @eqSubstMap_isPure
  have _ := @eqElim_isPure
  have _ := @andElim1_isPure
  have _ := @andElim2_isPure
  have _ := @eqOfProof_isPure
  have _ := @impIntroValid_isPure
  have _ := @impIntro_isPure
  have _ := @impOfEntails_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @Proof.compCongL_isPure
  have _ := @Proof.compCongR_isPure
  have _ := clampBoolSuc_isPure
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def natBoolInjRightSucSwapValid :
    Valid (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) : Pred (Ob.nat ×ₜ Ob.nat)) :=
  let zeroPair := Mor.pair (Mor.id (X := Ob.nat)) (Mor.zero ∘ Mor.bang Ob.nat)
  let p0 : (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) ∘ zeroPair) ≅
      natBoolInjPred (Mor.zero ∘ Mor.bang Ob.nat) Mor.suc :=
    natBoolInjSubst zeroPair Mor.snd (Mor.suc ∘ Mor.fst) ⟫
    natBoolInjCong (Proof.pair2 Mor.id (Mor.zero ∘ Mor.bang Ob.nat))
      (Proof.ass Mor.suc Mor.fst zeroPair ⟫
       Proof.compCongR Mor.suc (Proof.pair1 Mor.id (Mor.zero ∘ Mor.bang Ob.nat)) ⟫
       Proof.rightId Mor.suc)
  let h0Base : Valid (natBoolInjPred (Mor.zero ∘ Mor.bang Ob.nat) Mor.suc) :=
    let pTrue : (natIsZeroPred ∘ (Mor.zero ∘ Mor.bang Ob.nat)) ≅ (Mor.true ∘ Mor.bang Ob.nat) :=
      Proof.sym (Proof.ass natIsZeroPred Mor.zero (Mor.bang Ob.nat)) ⟫ Proof.compCongL natIsZeroZero (Mor.bang Ob.nat)
    natBoolInjOfEqFf (Mor.zero ∘ Mor.bang Ob.nat) Mor.suc (ffOfEqTrueFf pTrue natIsZeroSuc)
  let h0 : Valid (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) ∘ zeroPair) :=
    validCong (Proof.sym p0) h0Base
  let stepPair := Mor.id (X := Ob.nat) ×ₘ Mor.suc
  let pS : (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) ∘ stepPair) ≅
      natBoolInjPred (Mor.suc ∘ Mor.snd) (Mor.suc ∘ Mor.fst) :=
    natBoolInjSubst stepPair Mor.snd (Mor.suc ∘ Mor.fst) ⟫
    natBoolInjCong (Proof.sndProdMap Mor.id Mor.suc)
      (Proof.ass Mor.suc Mor.fst stepPair ⟫
       Proof.compCongR Mor.suc (Proof.fstProdMap Mor.id Mor.suc ⟫ Proof.leftId Mor.fst))
  let hS : Valid (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) ∘ stepPair) :=
    validCong (Proof.sym pS) natBoolInjSucSucValid
  natCasesParamValid h0 hS

private theorem natBoolInjRightSucSwapValid_isPure : natBoolInjRightSucSwapValid.isPure = true := by
  have _ := @natBoolInjSubst_isPure
  have _ := @natBoolInjCong_isPure
  have _ := @natBoolInjOfEqFf_isPure
  have _ := @ffOfEqTrueFf_isPure
  have _ := @natCasesParamValid_isPure
  have _ := @Proof.fstProdMap_isPure
  have _ := @Proof.sndProdMap_isPure
  have _ := natIsZeroZero_isPure
  have _ := natIsZeroSuc_isPure
  have _ := natBoolInjSucSucValid_isPure
  have _ := @natBoolInjPred_isPure
  prove_pure

private def natBoolInjValid :
    Valid (natBoolInjPred Mor.fst Mor.snd : Pred (Ob.nat ×ₜ Ob.nat)) :=
  let zeroPair := Mor.pair (Mor.id (X := Ob.nat)) (Mor.zero ∘ Mor.bang Ob.nat)
  let p0 : (natBoolInjPred Mor.fst Mor.snd ∘ zeroPair) ≅
      natBoolInjPred Mor.id (Mor.zero ∘ Mor.bang Ob.nat) :=
    natBoolInjSubst zeroPair Mor.fst Mor.snd ⟫
    natBoolInjCong (Proof.pair1 Mor.id (Mor.zero ∘ Mor.bang Ob.nat))
      (Proof.pair2 Mor.id (Mor.zero ∘ Mor.bang Ob.nat))
  let h0 : Valid (natBoolInjPred Mor.fst Mor.snd ∘ zeroPair) :=
    validCong (Proof.sym p0) natBoolInjLeftZeroValid
  let stepPair := Mor.id (X := Ob.nat) ×ₘ Mor.suc
  let pStep : (natBoolInjPred Mor.fst Mor.snd ∘ stepPair) ≅
      natBoolInjPred Mor.fst (Mor.suc ∘ Mor.snd) :=
    natBoolInjSubst stepPair Mor.fst Mor.snd ⟫
    natBoolInjCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Proof.leftId Mor.fst)
      (Proof.sndProdMap Mor.id Mor.suc)
  let sw : (Ob.nat ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) := swap
  let pFromSwap : (natBoolInjPred Mor.snd (Mor.suc ∘ Mor.fst) ∘ sw) ≅
      natBoolInjPred Mor.fst (Mor.suc ∘ Mor.snd) :=
    natBoolInjSubst sw Mor.snd (Mor.suc ∘ Mor.fst) ⟫
    natBoolInjCong (Proof.pair2 Mor.snd Mor.fst)
      (Proof.ass Mor.suc Mor.fst sw ⟫ Proof.compCongR Mor.suc (Proof.pair1 Mor.snd Mor.fst))
  let hS : Valid (natBoolInjPred Mor.fst Mor.snd ∘ stepPair) :=
    validCong (Proof.sym pStep) (validCong pFromSwap (validSubst sw natBoolInjRightSucSwapValid))
  natCasesParamValid h0 hS

private theorem natBoolInjValid_isPure : natBoolInjValid.isPure = true := by
  have _ := @natBoolInjSubst_isPure
  have _ := @natBoolInjCong_isPure
  have _ := @natCasesParamValid_isPure
  have _ := @Proof.fstProdMap_isPure
  have _ := @Proof.sndProdMap_isPure
  have _ := swap_isPure Ob.nat_isPure Ob.nat_isPure
  have _ := natBoolInjLeftZeroValid_isPure
  have _ := natBoolInjRightSucSwapValid_isPure
  have _ := @natBoolInjPred_isPure
  prove_pure

private def fBoolMono : Mor.pi1 fBool fBool ≅ Mor.pi2 fBool fBool :=
  let inc := compInc isClampFix
  let p₁ := Mor.pi1 fBool fBool
  let p₂ := Mor.pi2 fBool fBool
  let σ := Mor.pair (inc ∘ p₁) (inc ∘ p₂)
  let pSub : (natBoolInjPred Mor.fst Mor.snd ∘ σ) ≅ natBoolInjPred (inc ∘ p₁) (inc ∘ p₂) :=
    natBoolInjSubst σ Mor.fst Mor.snd ⟫
    natBoolInjCong (Proof.pair1 (inc ∘ p₁) (inc ∘ p₂)) (Proof.pair2 (inc ∘ p₁) (inc ∘ p₂))
  let hInst : Valid (natBoolInjPred (inc ∘ p₁) (inc ∘ p₂)) :=
    validCong pSub (validSubst σ natBoolInjValid)
  let hClamp1 : Valid (isClampFix ∘ (inc ∘ p₁)) :=
    Proof.sym (Proof.ass isClampFix inc p₁) ⟫ validSubst p₁ (compIncValid isClampFix)
  let hClamp2 : Valid (isClampFix ∘ (inc ∘ p₂)) :=
    Proof.sym (Proof.ass isClampFix inc p₂) ⟫ validSubst p₂ (compIncValid isClampFix)
  let hZEq : Valid ((natIsZeroPred ∘ (inc ∘ p₁)) =ₜ (natIsZeroPred ∘ (inc ∘ p₂))) :=
    eqOfProof
      (Proof.sym (Proof.ass natIsZeroPred inc p₁) ⟫ Proof.pi1Pi2 fBool fBool ⟫ Proof.ass natIsZeroPred inc p₂)
  let hEqInc : (inc ∘ p₁) ≅ (inc ∘ p₂) :=
    proofOfEq (impElimValid (impElimValid (impElimValid hInst hClamp1) hClamp2) hZEq)
  compLiftUnique isClampFix hEqInc

private theorem fBoolMono_isPure : fBoolMono.isPure = true := by
  have _ := @natBoolInjSubst_isPure
  have _ := @natBoolInjCong_isPure
  have _ := natBoolInjValid_isPure
  have _ := @impElimValid_isPure
  have _ := @eqOfProof_isPure
  have _ := @proofOfEq_isPure
  have _ := @compLiftUnique_isPure
  have _ := compInc_isPure isClampFix_isPure
  have _ := fBool_isPure
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def chiFBoolTrue : Valid (Mor.chi fBoolMono ∘ Mor.true) :=
  Proof.compCongR (Mor.chi fBoolMono) (Proof.sym fBoolZero) ⟫
  Proof.sym (Proof.ass (Mor.chi fBoolMono) fBool boolZeroPt) ⟫
  Proof.compCongL (Proof.chiComm fBoolMono) boolZeroPt ⟫
  Proof.ass Mor.true (Mor.bang (Comp isClampFix)) boolZeroPt ⟫
  Proof.compCongR Mor.true (Proof.bangComp boolZeroPt)

private theorem chiFBoolTrue_isPure : chiFBoolTrue.isPure = true := by
  have _ := fBoolMono_isPure
  have _ := fBoolZero_isPure
  have _ := fBool_isPure
  have _ := boolZeroPt_isPure
  have _ := @Proof.bangComp_isPure
  prove_pure

private def chiFBoolFf : Valid (Mor.chi fBoolMono ∘ ff (Γ := Ob.top)) :=
  Proof.compCongR (Mor.chi fBoolMono) (Proof.sym fBoolOne) ⟫
  Proof.sym (Proof.ass (Mor.chi fBoolMono) fBool boolOnePt) ⟫
  Proof.compCongL (Proof.chiComm fBoolMono) boolOnePt ⟫
  Proof.ass Mor.true (Mor.bang (Comp isClampFix)) boolOnePt ⟫
  Proof.compCongR Mor.true (Proof.bangComp boolOnePt)

private theorem chiFBoolFf_isPure : chiFBoolFf.isPure = true := by
  have _ := fBoolMono_isPure
  have _ := fBoolOne_isPure
  have _ := fBool_isPure
  have _ := boolOnePt_isPure
  have _ := @Proof.bangComp_isPure
  prove_pure

private def validCompChiTrue {Γ : Ob} {φ : Pred Γ} (hφ : Valid φ) :
    Valid (Mor.chi fBoolMono ∘ φ) :=
  Proof.compCongR (Mor.chi fBoolMono) hφ ⟫
  Proof.sym (Proof.ass (Mor.chi fBoolMono) Mor.true (Mor.bang Γ)) ⟫
  Proof.compCongL chiFBoolTrue (Mor.bang Γ) ⟫
  Proof.ass Mor.true (Mor.bang Ob.top) (Mor.bang Γ) ⟫
  Proof.compCongR Mor.true (Proof.bangComp (Mor.bang Γ))

private theorem validCompChiTrue_isPure {Γ : Ob} {φ : Pred Γ} {hφ : Valid φ}
    (hhφ : hφ.isPure = true) :
    (validCompChiTrue hφ).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := chiFBoolTrue_isPure
  have _ := @Proof.bangComp_isPure
  prove_pure

private def validCompChiNot {Γ : Ob} {φ : Pred Γ} (hNot : Valid (¬ₜφ)) :
    Valid (Mor.chi fBoolMono ∘ φ) :=
  let pFf : φ ≅ ff (Γ := Γ) := entailsAntisym (entailsOfImpValid hNot) (ffElim φ)
  let pFfTop : φ ≅ (ff (Γ := Ob.top) ∘ Mor.bang Γ) :=
    pFf ⟫ Proof.sym (ffSubst (Mor.bang Γ))
  Proof.compCongR (Mor.chi fBoolMono) pFfTop ⟫
  Proof.sym (Proof.ass (Mor.chi fBoolMono) (ff (Γ := Ob.top)) (Mor.bang Γ)) ⟫
  Proof.compCongL chiFBoolFf (Mor.bang Γ) ⟫
  Proof.ass Mor.true (Mor.bang Ob.top) (Mor.bang Γ) ⟫
  Proof.compCongR Mor.true (Proof.bangComp (Mor.bang Γ))

private theorem validCompChiNot_isPure {Γ : Ob} {φ : Pred Γ} {hNot : Valid (¬ₜφ)}
    (hφ : φ.isPure = true) (hhNot : hNot.isPure = true) :
    (validCompChiNot hNot).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := chiFBoolFf_isPure
  have _ := @ffSubst_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @entailsAntisym_isPure
  have _ := @ffElim_isPure
  have _ := @entailsOfImpValid_isPure
  prove_pure

private def hasLeft (X Y : Ob) : Pred ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) :=
  existsₜ (Γ := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) (X := X) (Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst))

private theorem hasLeft_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (hasLeft X Y).isPure = true := by
  have _ := @forallₜ_isPure
  prove_pure

private def isLeftImpliesHasLeft (X Y : Ob) : isLeft X Y ⊢ₜ hasLeft X Y :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let bodyL : Pred (P ×ₜ X) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (singleton X ∘ Mor.snd)) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (emptySet Y ∘ Mor.bang (P ×ₜ X)))
  let i := compInc bodyL
  let hEq : ((Mor.fst ∘ Mor.fst) ∘ i) ≅ (singleton X ∘ (Mor.snd ∘ i)) :=
    eqElim (andElim1 _ _) ⟫ Proof.ass (singleton X) Mor.snd i
  let hMem : ((Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ∘ i) ≅ ((Mor.snd ∘ i) =ₜ (Mor.snd ∘ i)) :=
    memSubst i Mor.snd (Mor.fst ∘ Mor.fst) ⟫
    memCong (Proof.refl (Mor.snd ∘ i)) hEq ⟫
    memSingleton (Mor.snd ∘ i) (Mor.snd ∘ i)
  let hBody : bodyL ⊢ₜ (Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) :=
    validCong (Proof.sym hMem) (eqRefl (Mor.snd ∘ i))
  existsMono hBody

private theorem isLeftImpliesHasLeft_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (isLeftImpliesHasLeft X Y).isPure = true := by
  have _ := @existsMono_isPure
  have _ := @eqElim_isPure
  have _ := @andElim1_isPure
  have _ := @memSubst_isPure
  have _ := @memCong_isPure
  have _ := @memSingleton_isPure
  have _ := @eqRefl_isPure
  prove_pure

private def isRightAndHasLeftFalse (X Y : Ob) : (isRight X Y ∧ₜ hasLeft X Y) ⊢ₜ ff :=
  let P := (Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)
  let bodyR : Pred (P ×ₜ Y) :=
    ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) ∧ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ (singleton Y ∘ Mor.snd))
  let eqPred : Pred P := Mor.fst =ₜ (emptySet X ∘ Mor.bang P)
  let hBodyR : bodyR ⊢ₜ (eqPred ∘ Mor.fst) :=
    let pEmpty : ((emptySet X ∘ Mor.bang P) ∘ Mor.fst) ≅ (emptySet X ∘ Mor.bang (P ×ₜ Y)) :=
      Proof.ass (emptySet X) (Mor.bang P) Mor.fst ⟫ Proof.compCongR (emptySet X) (Proof.bangComp Mor.fst)
    let pSubst : (eqPred ∘ Mor.fst) ≅ ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ Y))) :=
      eqSubstMap Mor.fst Mor.fst (emptySet X ∘ Mor.bang P) ⟫ eqCongTerm (Proof.refl _) pEmpty
    entailsCong (Proof.refl bodyR) (Proof.sym pSubst) (andElim1 _ _)
  let pR : Comp bodyR ⟶ P := Mor.fst ∘ compInc bodyR
  let hRBody : (eqPred ∘ pR) ≅ (Mor.true ∘ Mor.bang (Comp bodyR)) :=
    Proof.sym (Proof.ass eqPred Mor.fst (compInc bodyR)) ⟫ hBodyR
  let hRightEmpty : isRight X Y ⊢ₜ eqPred := Proof.imElim pR eqPred hRBody
  let φ : Pred (P ×ₜ X) := Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)
  let η : Pred (P ×ₜ X) := (isRight X Y ∘ Mor.fst) ∧ₜ φ
  let i := compInc η
  let hFstEmpty : ((Mor.fst ∘ Mor.fst) ∘ i) ≅ (emptySet X ∘ Mor.bang (Comp η)) :=
    let hSub : η ⊢ₜ ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ X))) :=
      let pSubst : (eqPred ∘ Mor.fst) ≅ ((Mor.fst ∘ Mor.fst) =ₜ (emptySet X ∘ Mor.bang (P ×ₜ X))) :=
        eqSubstMap Mor.fst Mor.fst (emptySet X ∘ Mor.bang P) ⟫
        eqCongTerm (Proof.refl _)
          (Proof.ass (emptySet X) (Mor.bang P) Mor.fst ⟫ Proof.compCongR (emptySet X) (Proof.bangComp Mor.fst))
      entailsTrans (andElim1 _ _) (entailsCong (Proof.refl _) pSubst (entailsSubst Mor.fst hRightEmpty))
    eqElim hSub ⟫ Proof.ass (emptySet X) (Mor.bang (P ×ₜ X)) i ⟫ Proof.compCongR (emptySet X) (Proof.bangComp i)
  let hValidFf : Valid (ff (Γ := Comp η)) :=
    let hMemValid : Valid ((Mor.snd ∘ i) ∈ₜ ((Mor.fst ∘ Mor.fst) ∘ i)) :=
      validCong (memSubst i Mor.snd (Mor.fst ∘ Mor.fst)) (andElim2 _ _)
    validCong (memCong (Proof.refl (Mor.snd ∘ i)) hFstEmpty ⟫ memEmptySet (Mor.snd ∘ i)) hMemValid
  let hContra : η ⊢ₜ (ff (Γ := P) ∘ Mor.fst) :=
    entailsCong (Proof.refl η) (Proof.sym (ffSubst Mor.fst)) (validCong (Proof.sym (ffSubst i)) hValidFf)
  existsElim hContra

private theorem isRightAndHasLeftFalse_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (isRightAndHasLeftFalse X Y).isPure = true := by
  have _ := @hasLeft_isPure
  have _ := @existsElim_isPure
  have _ := @andElim1_isPure
  have _ := @andElim2_isPure
  have _ := @eqSubstMap_isPure
  have _ := @eqCongTerm_isPure
  have _ := @eqElim_isPure
  have _ := @memSubst_isPure
  have _ := @memCong_isPure
  have _ := @memEmptySet_isPure
  have _ := @ffSubst_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @Proof.compCongR_isPure
  prove_pure

private def hasLeftChiValid (X Y : Ob) :
    Valid (Mor.chi fBoolMono ∘ (hasLeft X Y ∘ compInc (isCoprod X Y))) :=
  let inc := compInc (isCoprod X Y)
  let hCop : Valid ((isLeft X Y ∘ inc) ∨ₜ (isRight X Y ∘ inc)) :=
    validCong (orSubst inc (isLeft X Y) (isRight X Y)) (compIncValid (isCoprod X Y))
  let hL : (isLeft X Y ∘ inc) ⊢ₜ (Mor.chi fBoolMono ∘ (hasLeft X Y ∘ inc)) :=
    Proof.ass (Mor.chi fBoolMono) (hasLeft X Y ∘ inc) (compInc (isLeft X Y ∘ inc)) ⟫
    validCompChiTrue (entailsSubst inc (isLeftImpliesHasLeft X Y))
  let hRNot : (isRight X Y ∘ inc) ⊢ₜ ¬ₜ(hasLeft X Y ∘ inc) :=
    entailsCong (Proof.refl (isRight X Y ∘ inc)) (notSubst inc (hasLeft X Y))
      (entailsSubst inc (notIntro (isRightAndHasLeftFalse X Y)))
  let hR : (isRight X Y ∘ inc) ⊢ₜ (Mor.chi fBoolMono ∘ (hasLeft X Y ∘ inc)) :=
    let hNotComp : Valid (¬ₜ((hasLeft X Y ∘ inc) ∘ compInc (isRight X Y ∘ inc))) :=
      validCong (notSubst (compInc (isRight X Y ∘ inc)) (hasLeft X Y ∘ inc)) hRNot
    Proof.ass (Mor.chi fBoolMono) (hasLeft X Y ∘ inc) (compInc (isRight X Y ∘ inc)) ⟫
    validCompChiNot hNotComp
  orElimValid hCop hL hR

private theorem hasLeftChiValid_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (hasLeftChiValid X Y).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := hasLeft_isPure hx hy
  have _ := isLeftImpliesHasLeft_isPure hx hy
  have _ := isRightAndHasLeftFalse_isPure hx hy
  have _ := @validCompChiTrue_isPure
  have _ := @validCompChiNot_isPure
  have _ := @orSubst_isPure
  have _ := @orElimValid_isPure
  have _ := @notIntro_isPure
  have _ := @notSubst_isPure
  prove_pure

private def tagBool (X Y : Ob) : (X +ₜ Y) ⟶ Comp isClampFix :=
  Mor.omegaOf fBoolMono (hasLeft X Y ∘ compInc (isCoprod X Y)) (hasLeftChiValid X Y)

private theorem tagBool_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (tagBool X Y).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := hasLeft_isPure hx hy
  have _ := hasLeftChiValid_isPure hx hy
  prove_pure

def coprodTag (X Y : Ob) : (X +ₜ Y) ⟶ Ob.nat :=
  compInc isClampFix ∘ tagBool X Y

theorem coprodTag_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (coprodTag X Y).isPure = true :=
  Mor.comp_isPure (compInc_isPure isClampFix_isPure) (tagBool_isPure hx hy)

def coprodTagInl (X Y : Ob) :
    (coprodTag X Y ∘ inl (X := X) (Y := Y)) ≅ (Mor.numeral 0 ∘ Mor.bang X) :=
  let σ : X ⟶ ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) := Mor.pair (singleton X) (emptySet Y ∘ Mor.bang X)
  let hMem : Valid ((Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ∘ Mor.pair σ Mor.id) :=
    let p := Mor.pair σ (Mor.id (X := X))
    let eqPair : ((Mor.snd ∈ₜ (Mor.fst ∘ Mor.fst)) ∘ p) ≅ (Mor.id =ₜ Mor.id) :=
      memSubst p Mor.snd (Mor.fst ∘ Mor.fst) ⟫
      memCong (Proof.pair2 σ Mor.id)
        (Proof.ass Mor.fst Mor.fst p ⟫
         Proof.compCongR Mor.fst (Proof.pair1 σ Mor.id) ⟫
         Proof.pair1 (singleton X) (emptySet Y ∘ Mor.bang X)) ⟫
      Proof.compCongR Mor.eval
        (Proof.pairCong (Proof.sym (Proof.rightId (singleton X))) (Proof.refl Mor.id)) ⟫
      memSingleton Mor.id Mor.id
    validCong (Proof.sym eqPair) (eqRefl Mor.id)
  let hHas : Valid (hasLeft X Y ∘ σ) := existsIntroValidAt σ Mor.id hMem
  let hTagEq : (fBool ∘ (tagBool X Y ∘ inl)) ≅ (fBool ∘ (boolZeroPt ∘ Mor.bang X)) :=
    Proof.sym (Proof.ass fBool (tagBool X Y) inl) ⟫
    Proof.compCongL (Proof.omegaOfComm fBoolMono (hasLeft X Y ∘ compInc (isCoprod X Y)) (hasLeftChiValid X Y)) inl ⟫
    Proof.ass (hasLeft X Y) (compInc (isCoprod X Y)) inl ⟫
    Proof.compCongR (hasLeft X Y) (compIncInl (X := X) (Y := Y)) ⟫
    hHas ⟫
    Proof.compCongL (Proof.sym fBoolZero) (Mor.bang X) ⟫
    Proof.ass fBool boolZeroPt (Mor.bang X)
  let hBool : (tagBool X Y ∘ inl) ≅ (boolZeroPt ∘ Mor.bang X) :=
    Proof.toMonic fBoolMono hTagEq
  Proof.ass (compInc isClampFix) (tagBool X Y) inl ⟫
  Proof.compCongR (compInc isClampFix) hBool ⟫
  Proof.sym (Proof.ass (compInc isClampFix) boolZeroPt (Mor.bang X)) ⟫
  Proof.compCongL (compLiftComm isClampFix Mor.zero clampZeroValid) (Mor.bang X)

theorem coprodTagInl_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (coprodTagInl X Y).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := hasLeft_isPure hx hy
  have _ := hasLeftChiValid_isPure hx hy
  have _ := tagBool_isPure hx hy
  have _ := fBool_isPure
  have _ := fBoolZero_isPure
  have _ := boolZeroPt_isPure
  have _ := clampZeroValid_isPure
  have _ := isClampFix_isPure
  have _ := inl_isPure hx hy
  have _ := compIncInl_isPure hx hy
  have _ := @existsIntroValidAt_isPure
  have _ := @memSubst_isPure
  have _ := @memCong_isPure
  have _ := @memSingleton_isPure
  have _ := @eqRefl_isPure
  have _ := @compLiftComm_isPure
  prove_pure

def coprodTagInr (X Y : Ob) :
    (coprodTag X Y ∘ inr (X := X) (Y := Y)) ≅ (Mor.numeral 1 ∘ Mor.bang Y) :=
  let σ : Y ⟶ ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) := Mor.pair (emptySet X ∘ Mor.bang Y) (singleton Y)
  let pSig : Mor.pair (emptySet X ∘ Mor.bang Y) (singleton Y ∘ Mor.id) ≅ σ :=
    Proof.pairCong (Proof.refl _) (Proof.rightId (singleton Y))
  let hRight : Valid (isRight X Y ∘ σ) :=
    validCong (Proof.compCongR (isRight X Y) pSig) (isRightIntroValid (Mor.id (X := Y)))
  let hNotHas : Valid (¬ₜ(hasLeft X Y ∘ σ)) :=
    validCong (notSubst σ (hasLeft X Y))
      (validOfEntails hRight (entailsSubst σ (notIntro (isRightAndHasLeftFalse X Y))))
  let hHasFf : (hasLeft X Y ∘ σ) ≅ ff (Γ := Y) :=
    entailsAntisym (entailsOfImpValid hNotHas) (ffElim (hasLeft X Y ∘ σ))
  let hTagEq : (fBool ∘ (tagBool X Y ∘ inr)) ≅ (fBool ∘ (boolOnePt ∘ Mor.bang Y)) :=
    Proof.sym (Proof.ass fBool (tagBool X Y) inr) ⟫
    Proof.compCongL (Proof.omegaOfComm fBoolMono (hasLeft X Y ∘ compInc (isCoprod X Y)) (hasLeftChiValid X Y)) inr ⟫
    Proof.ass (hasLeft X Y) (compInc (isCoprod X Y)) inr ⟫
    Proof.compCongR (hasLeft X Y) (compIncInr (X := X) (Y := Y)) ⟫
    hHasFf ⟫
    Proof.sym (ffSubst (Mor.bang Y)) ⟫
    Proof.compCongL (Proof.sym fBoolOne) (Mor.bang Y) ⟫
    Proof.ass fBool boolOnePt (Mor.bang Y)
  let hBool : (tagBool X Y ∘ inr) ≅ (boolOnePt ∘ Mor.bang Y) :=
    Proof.toMonic fBoolMono hTagEq
  Proof.ass (compInc isClampFix) (tagBool X Y) inr ⟫
  Proof.compCongR (compInc isClampFix) hBool ⟫
  Proof.sym (Proof.ass (compInc isClampFix) boolOnePt (Mor.bang Y)) ⟫
  Proof.compCongL (compLiftComm isClampFix (Mor.numeral 1) clampOneValid) (Mor.bang Y)

theorem coprodTagInr_isPure {X Y : Ob} (hx : X.isPure = true) (hy : Y.isPure = true) :
    (coprodTagInr X Y).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := hasLeft_isPure hx hy
  have _ := hasLeftChiValid_isPure hx hy
  have _ := isRightAndHasLeftFalse_isPure hx hy
  have _ := tagBool_isPure hx hy
  have _ := fBool_isPure
  have _ := fBoolOne_isPure
  have _ := boolOnePt_isPure
  have _ := clampOneValid_isPure
  have _ := isClampFix_isPure
  have _ := inr_isPure hx hy
  have _ := compIncInr_isPure hx hy
  have _ := @notSubst_isPure
  have _ := @notIntro_isPure
  have _ := @entailsAntisym_isPure
  have _ := @ffElim_isPure
  have _ := @entailsOfImpValid_isPure
  have _ := @ffSubst_isPure
  have _ := @compLiftComm_isPure
  prove_pure

def chiInlInrEqFf (X Y : PureOb) :
    (Mor.chi (inlMono (X := X.1) (Y := Y.1)) ∘ inr (X := X.1) (Y := Y.1)) ≅ ff (Γ := Y.1) :=
  let m := inlMono (X := X.1) (Y := Y.1)
  let iL := inl (X := X.1) (Y := Y.1)
  let iR := inr (X := X.1) (Y := Y.1)
  let θ : Pred Y.1 := Mor.chi m ∘ iR
  let inc := compInc θ
  let hV : Valid (θ ∘ inc) := compIncValid θ
  let pBang : (Mor.chi m ∘ (iR ∘ inc)) ≅ (Mor.true ∘ Mor.bang (Comp θ)) :=
    Proof.sym (Proof.ass (Mor.chi m) iR inc) ⟫ hV
  let x : Comp θ ⟶ X.1 := Mor.omegaOf m (iR ∘ inc) pBang
  let hxComm : (iL ∘ x) ≅ (iR ∘ inc) := Proof.omegaOfComm m (iR ∘ inc) pBang
  let hInEq : (tt (Γ := Comp θ)) ⊢ₜ ((iL ∘ x) =ₜ (iR ∘ inc)) :=
    entailsOfValid (tt (Γ := Comp θ)) (eqOfProof hxComm)
  let hFfComp : Valid (ff (Γ := Comp θ)) :=
    validOfTtEntails (eqInlNeInr hInEq)
  let h1 : θ ⊢ₜ (ff (Γ := Y.1)) := validCong (Proof.sym (ffSubst inc)) hFfComp
  let h2 : (ff (Γ := Y.1)) ⊢ₜ θ := ffElim θ
  entailsAntisym h1 h2

theorem chiInlInrEqFf_isPure (X Y : PureOb) :
    (chiInlInrEqFf X Y).isPure = true := by
  have _ := inl_isPure X.2 Y.2
  have _ := inr_isPure X.2 Y.2
  have _ := inlMono_pure X.2 Y.2
  have _ := @Mor.omegaOf_isPure
  have _ := @eqInlNeInr_isPure
  prove_pure

def chiInrInlEqFf (X Y : PureOb) :
    (Mor.chi (inrMono (X := X.1) (Y := Y.1)) ∘ inl (X := X.1) (Y := Y.1)) ≅ ff (Γ := X.1) :=
  let m := inrMono (X := X.1) (Y := Y.1)
  let iL := inl (X := X.1) (Y := Y.1)
  let iR := inr (X := X.1) (Y := Y.1)
  let θ : Pred X.1 := Mor.chi m ∘ iL
  let inc := compInc θ
  let hV : Valid (θ ∘ inc) := compIncValid θ
  let pBang : (Mor.chi m ∘ (iL ∘ inc)) ≅ (Mor.true ∘ Mor.bang (Comp θ)) :=
    Proof.sym (Proof.ass (Mor.chi m) iL inc) ⟫ hV
  let y : Comp θ ⟶ Y.1 := Mor.omegaOf m (iL ∘ inc) pBang
  let hyComm : (iL ∘ inc) ≅ (iR ∘ y) := Proof.sym (Proof.omegaOfComm m (iL ∘ inc) pBang)
  let hInEq : (tt (Γ := Comp θ)) ⊢ₜ ((iL ∘ inc) =ₜ (iR ∘ y)) :=
    entailsOfValid (tt (Γ := Comp θ)) (eqOfProof hyComm)
  let hFfComp : Valid (ff (Γ := Comp θ)) :=
    validOfTtEntails (eqInlNeInr hInEq)
  let h1 : θ ⊢ₜ (ff (Γ := X.1)) := validCong (Proof.sym (ffSubst inc)) hFfComp
  let h2 : (ff (Γ := X.1)) ⊢ₜ θ := ffElim θ
  entailsAntisym h1 h2

theorem chiInrInlEqFf_isPure (X Y : PureOb) :
    (chiInrInlEqFf X Y).isPure = true := by
  have _ := inl_isPure X.2 Y.2
  have _ := inr_isPure X.2 Y.2
  have _ := inrMono_pure X.2 Y.2
  have _ := @Mor.omegaOf_isPure
  have _ := @eqInlNeInr_isPure
  prove_pure

def coprodChiInlEqTagZero (X Y : PureOb) :
    Mor.chi (inlMono (X := X.1) (Y := Y.1)) ≅ (natIsZeroPred ∘ coprodTag X.1 Y.1) :=
  let iL := inl (X := X.1) (Y := Y.1)
  let iR := inr (X := X.1) (Y := Y.1)
  let tag := coprodTag X.1 Y.1
  let lhsPred : Pred (X.1 +ₜ Y.1) := Mor.chi (inlMono (X := X.1) (Y := Y.1))
  let rhsPred : Pred (X.1 +ₜ Y.1) := natIsZeroPred ∘ tag
  let ρ : Pred (X.1 +ₜ Y.1) := lhsPred =ₜ rhsPred
  let pLhsL : (lhsPred ∘ iL) ≅ (Mor.true ∘ Mor.bang X.1) :=
    Proof.chiComm (inlMono (X := X.1) (Y := Y.1))
  let pRhsL : (rhsPred ∘ iL) ≅ (Mor.true ∘ Mor.bang X.1) :=
    Proof.ass natIsZeroPred tag iL ⟫
    Proof.compCongR natIsZeroPred (coprodTagInl X.1 Y.1) ⟫
    Proof.sym (Proof.ass natIsZeroPred Mor.zero (Mor.bang X.1)) ⟫
    Proof.compCongL (Proof.recZ Mor.true (ff (Γ := Ob.omega))) (Mor.bang X.1)
  let pEqL : (lhsPred ∘ iL) ≅ (rhsPred ∘ iL) := pLhsL ⟫ Proof.sym pRhsL
  let hL : Valid (ρ ∘ iL) :=
    validCong (Proof.sym (eqSubstMap iL lhsPred rhsPred)) (eqOfProof pEqL)
  let pLhsR : (lhsPred ∘ iR) ≅ ff (Γ := Y.1) := chiInlInrEqFf X Y
  let pRhsR : (rhsPred ∘ iR) ≅ ff (Γ := Y.1) :=
    Proof.ass natIsZeroPred tag iR ⟫
    Proof.compCongR natIsZeroPred (coprodTagInr X.1 Y.1) ⟫
    Proof.sym (Proof.ass natIsZeroPred (Mor.suc ∘ Mor.zero) (Mor.bang Y.1)) ⟫
    Proof.compCongL (Proof.sym (Proof.ass natIsZeroPred Mor.suc Mor.zero)) (Mor.bang Y.1) ⟫
    Proof.compCongL (Proof.compCongL (Proof.recS Mor.true (ff (Γ := Ob.omega))) Mor.zero) (Mor.bang Y.1) ⟫
    Proof.compCongL (Proof.ass (ff (Γ := Ob.omega)) natIsZeroPred Mor.zero) (Mor.bang Y.1) ⟫
    Proof.ass (ff (Γ := Ob.omega)) (natIsZeroPred ∘ Mor.zero) (Mor.bang Y.1) ⟫
    ffSubst ((natIsZeroPred ∘ Mor.zero) ∘ Mor.bang Y.1)
  let pEqR : (lhsPred ∘ iR) ≅ (rhsPred ∘ iR) := pLhsR ⟫ Proof.sym pRhsR
  let hR : Valid (ρ ∘ iR) :=
    validCong (Proof.sym (eqSubstMap iR lhsPred rhsPred)) (eqOfProof pEqR)
  proofOfEq (coprodInd ρ hL hR)

theorem coprodChiInlEqTagZero_isPure (X Y : PureOb) :
    (coprodChiInlEqTagZero X Y).isPure = true := by
  have _ := inl_isPure X.2 Y.2
  have _ := inr_isPure X.2 Y.2
  have _ := inlMono_pure X.2 Y.2
  have _ := natIsZeroPred_isPure
  have _ := coprodTag_isPure X.2 Y.2
  have _ := chiInlInrEqFf_isPure X Y
  have _ := @coprodInd_isPure
  have _ := @coprodTagInl_isPure
  have _ := @coprodTagInr_isPure
  have _ := Proof.recZ_isPure Mor.true_isPure (ff_isPure Ob.omega_isPure)
  have _ := Proof.recS_isPure Mor.true_isPure (ff_isPure Ob.omega_isPure)
  prove_pure

def coprodChiInrEqTagNonZero (X Y : PureOb) :
    Mor.chi (inrMono (X := X.1) (Y := Y.1)) ≅ (natIsNonZeroPred ∘ coprodTag X.1 Y.1) :=
  let iL := inl (X := X.1) (Y := Y.1)
  let iR := inr (X := X.1) (Y := Y.1)
  let tag := coprodTag X.1 Y.1
  let lhsPred : Pred (X.1 +ₜ Y.1) := Mor.chi (inrMono (X := X.1) (Y := Y.1))
  let rhsPred : Pred (X.1 +ₜ Y.1) := natIsNonZeroPred ∘ tag
  let ρ : Pred (X.1 +ₜ Y.1) := lhsPred =ₜ rhsPred
  let pLhsL : (lhsPred ∘ iL) ≅ ff (Γ := X.1) := chiInrInlEqFf X Y
  let pRhsL : (rhsPred ∘ iL) ≅ ff (Γ := X.1) :=
    Proof.ass natIsNonZeroPred tag iL ⟫
    Proof.compCongR natIsNonZeroPred (coprodTagInl X.1 Y.1) ⟫
    Proof.sym (Proof.ass natIsNonZeroPred Mor.zero (Mor.bang X.1)) ⟫
    Proof.compCongL (Proof.recZ (ff (Γ := Ob.top)) (Mor.true ∘ Mor.bang Ob.omega)) (Mor.bang X.1) ⟫
    ffSubst (Mor.bang X.1)
  let pEqL : (lhsPred ∘ iL) ≅ (rhsPred ∘ iL) := pLhsL ⟫ Proof.sym pRhsL
  let hL : Valid (ρ ∘ iL) :=
    validCong (Proof.sym (eqSubstMap iL lhsPred rhsPred)) (eqOfProof pEqL)
  let pLhsR : (lhsPred ∘ iR) ≅ (Mor.true ∘ Mor.bang Y.1) :=
    Proof.chiComm (inrMono (X := X.1) (Y := Y.1))
  let pRhsR : (rhsPred ∘ iR) ≅ (Mor.true ∘ Mor.bang Y.1) :=
    Proof.ass natIsNonZeroPred tag iR ⟫
    Proof.compCongR natIsNonZeroPred (coprodTagInr X.1 Y.1) ⟫
    Proof.sym (Proof.ass natIsNonZeroPred (Mor.suc ∘ Mor.zero) (Mor.bang Y.1)) ⟫
    Proof.compCongL (Proof.sym (Proof.ass natIsNonZeroPred Mor.suc Mor.zero)) (Mor.bang Y.1) ⟫
    Proof.compCongL (Proof.compCongL (Proof.recS (ff (Γ := Ob.top)) (Mor.true ∘ Mor.bang Ob.omega)) Mor.zero) (Mor.bang Y.1) ⟫
    Proof.compCongL (Proof.ass (Mor.true ∘ Mor.bang Ob.omega) natIsNonZeroPred Mor.zero) (Mor.bang Y.1) ⟫
    Proof.ass (Mor.true ∘ Mor.bang Ob.omega) (natIsNonZeroPred ∘ Mor.zero) (Mor.bang Y.1) ⟫
    Proof.ass Mor.true (Mor.bang Ob.omega) ((natIsNonZeroPred ∘ Mor.zero) ∘ Mor.bang Y.1) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let pEqR : (lhsPred ∘ iR) ≅ (rhsPred ∘ iR) := pLhsR ⟫ Proof.sym pRhsR
  let hR : Valid (ρ ∘ iR) :=
    validCong (Proof.sym (eqSubstMap iR lhsPred rhsPred)) (eqOfProof pEqR)
  proofOfEq (coprodInd ρ hL hR)

theorem coprodChiInrEqTagNonZero_isPure (X Y : PureOb) :
    (coprodChiInrEqTagNonZero X Y).isPure = true := by
  have _ := inl_isPure X.2 Y.2
  have _ := inr_isPure X.2 Y.2
  have _ := inrMono_pure X.2 Y.2
  have _ := natIsNonZeroPred_isPure
  have _ := coprodTag_isPure X.2 Y.2
  have _ := chiInrInlEqFf_isPure X Y
  have _ := @coprodInd_isPure
  have _ := @coprodTagInl_isPure
  have _ := @coprodTagInr_isPure
  have _ := Proof.recZ_isPure (ff_isPure Ob.top_isPure) (Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure Ob.omega_isPure))
  have _ := Proof.recS_isPure (ff_isPure Ob.top_isPure) (Mor.comp_isPure Mor.true_isPure (Mor.bang_isPure Ob.omega_isPure))
  prove_pure

private def castNatNumeralProof {pt : Ob.top ⟶ Ob.nat} {m n : Nat} (h : m = n)
    (p : pt ≅ Mor.numeral m) : pt ≅ Mor.numeral n := by
  subst h
  exact p

private theorem castNatNumeralProof_isPure {pt : Ob.top ⟶ Ob.nat} {m n : Nat} (h : m = n)
    {p : pt ≅ Mor.numeral m} (hp : p.isPure = true) :
    (castNatNumeralProof h p).isPure = true := by
  subst h
  exact hp

def checkEqZero : (n : Nat) → Option (PLift (n = 0))
  | 0 => some ⟨rfl⟩
  | _ + 1 => none

def checkEqOne : (n : Nat) → Option (PLift (n = 1))
  | 1 => some ⟨rfl⟩
  | 0 => none
  | _ + 2 => none

private def natIsZeroCoprodTagEqHasLeft (X Y : Ob) :
    (natIsZeroPred ∘ coprodTag X Y) ≅ (hasLeft X Y ∘ compInc (isCoprod X Y)) :=
  Proof.sym (Proof.ass natIsZeroPred (compInc isClampFix) (tagBool X Y)) ⟫
  Proof.omegaOfComm fBoolMono (hasLeft X Y ∘ compInc (isCoprod X Y)) (hasLeftChiValid X Y)

private theorem natIsZeroCoprodTagEqHasLeft_isPure {X Y : Ob}
    (hx : X.isPure = true) (hy : Y.isPure = true) :
    (natIsZeroCoprodTagEqHasLeft X Y).isPure = true := by
  have _ := fBoolMono_isPure
  have _ := hasLeft_isPure hx hy
  have _ := hasLeftChiValid_isPure hx hy
  have _ := tagBool_isPure hx hy
  have _ := isClampFix_isPure
  have _ := natIsZeroPred_isPure
  prove_pure

private def isLeftToChiInl (X Y : Ob) :
    (isLeft X Y ∘ compInc (isCoprod X Y)) ⊢ₜ Mor.chi (inlMono (X := X) (Y := Y)) :=
  let j := compInc (isLeft X Y ∘ compInc (isCoprod X Y))
  let hL : (tt (Γ := Comp (isLeft X Y ∘ compInc (isCoprod X Y)))) ⊢ₜ
      (isLeft X Y ∘ compInc (isCoprod X Y) ∘ j) :=
    entailsOfValid tt
      (Proof.sym (Proof.ass (isLeft X Y) (compInc (isCoprod X Y)) j) ⟫ compIncValid _)
  let hEx : Valid (existsₜ (Γ := Comp (isLeft X Y ∘ compInc (isCoprod X Y))) (X := X)
      ((j ∘ Mor.fst) =ₜ (inl ∘ Mor.snd))) :=
    validOfTtEntails (isLeftExtract j hL)
  let step : ((j ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) ⊢ₜ
      ((Mor.chi (inlMono (X := X) (Y := Y)) ∘ j) ∘ Mor.fst) :=
    let θ := (j ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)
    let k := compInc θ
    let eqJ : (j ∘ (Mor.fst ∘ k)) ≅ (inl ∘ (Mor.snd ∘ k)) :=
      Proof.sym (Proof.ass j Mor.fst k) ⟫
      eqElim (entailsRefl θ) ⟫
      Proof.ass inl Mor.snd k
    Proof.ass (Mor.chi (inlMono (X := X) (Y := Y)) ∘ j) Mor.fst k ⟫
    Proof.ass (Mor.chi (inlMono (X := X) (Y := Y))) j (Mor.fst ∘ k) ⟫
    Proof.compCongR (Mor.chi (inlMono (X := X) (Y := Y))) eqJ ⟫
    Proof.sym (Proof.ass (Mor.chi (inlMono (X := X) (Y := Y))) inl (Mor.snd ∘ k)) ⟫
    Proof.compCongL (Proof.chiComm (inlMono (X := X) (Y := Y))) (Mor.snd ∘ k) ⟫
    Proof.ass Mor.true (Mor.bang X) (Mor.snd ∘ k) ⟫
    Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ k))
  existsElimValid hEx step

private theorem isLeftToChiInl_isPure {X Y : Ob}
    (hx : X.isPure = true) (hy : Y.isPure = true) :
    (isLeftToChiInl X Y).isPure = true := by
  have _ := inl_isPure hx hy
  have _ := inlMono_pure hx hy
  have _ := compIncInl_isPure hx hy
  have _ := @existsElimValid_isPure
  have _ := @validOfTtEntails_isPure
  have _ := @entailsOfValid_isPure
  have _ := @eqElim_isPure
  have _ := @entailsRefl_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @existsMono_isPure
  have _ := @existsSubst_isPure
  prove_pure

private def isRightToChiInr (X Y : Ob) :
    (isRight X Y ∘ compInc (isCoprod X Y)) ⊢ₜ Mor.chi (inrMono (X := X) (Y := Y)) :=
  let j := compInc (isRight X Y ∘ compInc (isCoprod X Y))
  let hR : (tt (Γ := Comp (isRight X Y ∘ compInc (isCoprod X Y)))) ⊢ₜ
      (isRight X Y ∘ compInc (isCoprod X Y) ∘ j) :=
    entailsOfValid tt
      (Proof.sym (Proof.ass (isRight X Y) (compInc (isCoprod X Y)) j) ⟫ compIncValid _)
  let hEx : Valid (existsₜ (Γ := Comp (isRight X Y ∘ compInc (isCoprod X Y))) (X := Y)
      ((j ∘ Mor.fst) =ₜ (inr ∘ Mor.snd))) :=
    validOfTtEntails (isRightExtract j hR)
  let step : ((j ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) ⊢ₜ
      ((Mor.chi (inrMono (X := X) (Y := Y)) ∘ j) ∘ Mor.fst) :=
    let θ := (j ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)
    let k := compInc θ
    let eqJ : (j ∘ (Mor.fst ∘ k)) ≅ (inr ∘ (Mor.snd ∘ k)) :=
      Proof.sym (Proof.ass j Mor.fst k) ⟫
      eqElim (entailsRefl θ) ⟫
      Proof.ass inr Mor.snd k
    Proof.ass (Mor.chi (inrMono (X := X) (Y := Y)) ∘ j) Mor.fst k ⟫
    Proof.ass (Mor.chi (inrMono (X := X) (Y := Y))) j (Mor.fst ∘ k) ⟫
    Proof.compCongR (Mor.chi (inrMono (X := X) (Y := Y))) eqJ ⟫
    Proof.sym (Proof.ass (Mor.chi (inrMono (X := X) (Y := Y))) inr (Mor.snd ∘ k)) ⟫
    Proof.compCongL (Proof.chiComm (inrMono (X := X) (Y := Y))) (Mor.snd ∘ k) ⟫
    Proof.ass Mor.true (Mor.bang Y) (Mor.snd ∘ k) ⟫
    Proof.compCongR Mor.true (Proof.bangComp (Mor.snd ∘ k))
  existsElimValid hEx step

private theorem isRightToChiInr_isPure {X Y : Ob}
    (hx : X.isPure = true) (hy : Y.isPure = true) :
    (isRightToChiInr X Y).isPure = true := by
  have _ := inr_isPure hx hy
  have _ := inrMono_pure hx hy
  have _ := compIncInr_isPure hx hy
  have _ := @existsElimValid_isPure
  have _ := @validOfTtEntails_isPure
  have _ := @entailsOfValid_isPure
  have _ := @eqElim_isPure
  have _ := @entailsRefl_isPure
  have _ := @Proof.bangComp_isPure
  have _ := @existsMono_isPure
  have _ := @existsSubst_isPure
  prove_pure

def coprodLeftProof (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (rTag : NatReadback (coprodTag X.1 Y.1 ∘ pt)) (hz : rTag.val = 0) :
    (Mor.chi (inlMono (X := X.1) (Y := Y.1)) ∘ pt) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  let inc := compInc (isCoprod X.1 Y.1)
  let pNum : (coprodTag X.1 Y.1 ∘ pt) ≅ Mor.zero := castNatNumeralProof hz rTag.proof
  let hHasPt : Valid ((hasLeft X.1 Y.1 ∘ inc) ∘ pt) :=
    Proof.compCongL (Proof.sym (natIsZeroCoprodTagEqHasLeft X.1 Y.1)) pt ⟫
    Proof.ass natIsZeroPred (coprodTag X.1 Y.1) pt ⟫
    Proof.compCongR natIsZeroPred pNum ⟫
    natIsZeroZero ⟫
    Proof.sym (Proof.rightId Mor.true) ⟫
    Proof.compCongR Mor.true (Proof.term (Mor.id (X := Ob.top)) (Mor.bang Ob.top))
  let hCop : Valid ((isLeft X.1 Y.1 ∘ inc) ∨ₜ (isRight X.1 Y.1 ∘ inc)) :=
    validCong (orSubst inc (isLeft X.1 Y.1) (isRight X.1 Y.1)) (compIncValid (isCoprod X.1 Y.1))
  let hCopPt : Valid (((isLeft X.1 Y.1 ∘ inc) ∘ pt) ∨ₜ ((isRight X.1 Y.1 ∘ inc) ∘ pt)) :=
    validCong (orSubst pt (isLeft X.1 Y.1 ∘ inc) (isRight X.1 Y.1 ∘ inc)) (validSubst pt hCop)
  let hLeft : ((isLeft X.1 Y.1 ∘ inc) ∘ pt) ⊢ₜ (Mor.chi (inlMono (X := X.1) (Y := Y.1)) ∘ pt) :=
    entailsSubst pt (isLeftToChiInl X.1 Y.1)
  let hRight : ((isRight X.1 Y.1 ∘ inc) ∘ pt) ⊢ₜ (Mor.chi (inlMono (X := X.1) (Y := Y.1)) ∘ pt) :=
    let θ := (isRight X.1 Y.1 ∘ inc) ∘ pt
    let hAnd1 : θ ⊢ₜ (isRight X.1 Y.1 ∘ (inc ∘ pt)) :=
      entailsCong (Proof.refl θ) (Proof.ass (isRight X.1 Y.1) inc pt) (entailsRefl θ)
    let hAnd2 : θ ⊢ₜ (hasLeft X.1 Y.1 ∘ (inc ∘ pt)) :=
      entailsOfValid θ (validCong (Proof.ass (hasLeft X.1 Y.1) inc pt) hHasPt)
    let hAndSub : θ ⊢ₜ ((isRight X.1 Y.1 ∧ₜ hasLeft X.1 Y.1) ∘ (inc ∘ pt)) :=
      entailsCong (Proof.refl θ)
        (Proof.sym (andSubst (inc ∘ pt) (isRight X.1 Y.1) (hasLeft X.1 Y.1)))
        (andIntro hAnd1 hAnd2)
    let hFf : θ ⊢ₜ ff (Γ := Ob.top) :=
      entailsCong (Proof.refl θ) (ffSubst (inc ∘ pt))
        (entailsTrans hAndSub (entailsSubst (inc ∘ pt) (isRightAndHasLeftFalse X.1 Y.1)))
    ffElimCtx hFf (Mor.chi (inlMono (X := X.1) (Y := Y.1)) ∘ pt)
  orElimValid hCopPt hLeft hRight

theorem coprodLeftProof_isPure (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hp : pt.isPure = true) (rTag : NatReadback (coprodTag X.1 Y.1 ∘ pt)) (hz : rTag.val = 0) :
    (coprodLeftProof X Y pt rTag hz).isPure = true := by
  have hpNum : (castNatNumeralProof hz rTag.proof).isPure = true :=
    castNatNumeralProof_isPure hz rTag.hPure
  have _ := natIsZeroCoprodTagEqHasLeft_isPure X.2 Y.2
  have _ := isLeftToChiInl_isPure X.2 Y.2
  have _ := isRightAndHasLeftFalse_isPure X.2 Y.2
  have _ := hasLeft_isPure X.2 Y.2
  have _ := natIsZeroZero_isPure
  have _ := natIsZeroPred_isPure
  have _ := coprodTag_isPure X.2 Y.2
  have _ := inlMono_pure X.2 Y.2
  have _ := hp
  have _ := hpNum
  have _ := @orElimValid_isPure
  have _ := @orSubst_isPure
  have _ := @andIntro_isPure
  have _ := @andSubst_isPure
  have _ := @ffElimCtx_isPure
  have _ := @ffSubst_isPure
  dsimp only [coprodLeftProof]
  prove_pure

def coprodRightProof (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (rTag : NatReadback (coprodTag X.1 Y.1 ∘ pt)) (ho : rTag.val = 1) :
    (Mor.chi (inrMono (X := X.1) (Y := Y.1)) ∘ pt) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  let inc := compInc (isCoprod X.1 Y.1)
  let pNum : (coprodTag X.1 Y.1 ∘ pt) ≅ (Mor.suc ∘ Mor.zero) := castNatNumeralProof ho rTag.proof
  let pHasFf : ((hasLeft X.1 Y.1 ∘ inc) ∘ pt) ≅ ff (Γ := Ob.top) :=
    Proof.compCongL (Proof.sym (natIsZeroCoprodTagEqHasLeft X.1 Y.1)) pt ⟫
    Proof.ass natIsZeroPred (coprodTag X.1 Y.1) pt ⟫
    Proof.compCongR natIsZeroPred pNum ⟫
    Proof.sym (Proof.ass natIsZeroPred Mor.suc Mor.zero) ⟫
    Proof.compCongL natIsZeroSuc Mor.zero ⟫
    ffSubst Mor.zero
  let hCop : Valid ((isLeft X.1 Y.1 ∘ inc) ∨ₜ (isRight X.1 Y.1 ∘ inc)) :=
    validCong (orSubst inc (isLeft X.1 Y.1) (isRight X.1 Y.1)) (compIncValid (isCoprod X.1 Y.1))
  let hCopPt : Valid (((isLeft X.1 Y.1 ∘ inc) ∘ pt) ∨ₜ ((isRight X.1 Y.1 ∘ inc) ∘ pt)) :=
    validCong (orSubst pt (isLeft X.1 Y.1 ∘ inc) (isRight X.1 Y.1 ∘ inc)) (validSubst pt hCop)
  let hLeft : ((isLeft X.1 Y.1 ∘ inc) ∘ pt) ⊢ₜ (Mor.chi (inrMono (X := X.1) (Y := Y.1)) ∘ pt) :=
    let θ := (isLeft X.1 Y.1 ∘ inc) ∘ pt
    let hFf : θ ⊢ₜ ff (Γ := Ob.top) :=
      entailsCong (Proof.refl θ) pHasFf
        (entailsSubst pt (entailsSubst inc (isLeftImpliesHasLeft X.1 Y.1)))
    ffElimCtx hFf (Mor.chi (inrMono (X := X.1) (Y := Y.1)) ∘ pt)
  let hRight : ((isRight X.1 Y.1 ∘ inc) ∘ pt) ⊢ₜ (Mor.chi (inrMono (X := X.1) (Y := Y.1)) ∘ pt) :=
    entailsSubst pt (isRightToChiInr X.1 Y.1)
  orElimValid hCopPt hLeft hRight

theorem coprodRightProof_isPure (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hp : pt.isPure = true) (rTag : NatReadback (coprodTag X.1 Y.1 ∘ pt)) (ho : rTag.val = 1) :
    (coprodRightProof X Y pt rTag ho).isPure = true := by
  have hpNum : (castNatNumeralProof ho rTag.proof).isPure = true :=
    castNatNumeralProof_isPure ho rTag.hPure
  have _ := natIsZeroCoprodTagEqHasLeft_isPure X.2 Y.2
  have _ := isRightToChiInr_isPure X.2 Y.2
  have _ := isLeftImpliesHasLeft_isPure X.2 Y.2
  have _ := hasLeft_isPure X.2 Y.2
  have _ := natIsZeroSuc_isPure
  have _ := natIsZeroPred_isPure
  have _ := coprodTag_isPure X.2 Y.2
  have _ := inrMono_pure X.2 Y.2
  have _ := hp
  have _ := hpNum
  have _ := @orElimValid_isPure
  have _ := @orSubst_isPure
  have _ := @ffElimCtx_isPure
  have _ := @ffSubst_isPure
  dsimp only [coprodRightProof]
  prove_pure

def fallbackCoprod (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hp : pt.isPure = true)
    (fuel vmFuel : Nat) : Except ReadbackError (CoprodReadback X Y pt) :=
  let hTagP : (coprodTag X.1 Y.1 ∘ pt).isPure = true :=
    Mor.comp_isPure (coprodTag_isPure X.2 Y.2) hp
  match readbackNatPure (coprodTag X.1 Y.1 ∘ pt) hTagP fuel vmFuel with
  | .error e => .error e
  | .ok rTag =>
    match checkEqZero rTag.val with
    | some ⟨hz⟩ =>
      let m := inlMono (X := X.1) (Y := Y.1)
      let pChi := coprodLeftProof X Y pt rTag hz
      let hpChi := coprodLeftProof_isPure X Y pt hp rTag hz
      let xPt : Ob.top ⟶ X.1 := Mor.omegaOf m pt pChi
      let hxP : xPt.isPure = true :=
        Mor.omegaOf_isPure (f := inl (X := X.1) (Y := Y.1))
          (inl_isPure X.2 Y.2) (inlMono_pure X.2 Y.2) hp hpChi
      match readbackPointPure X xPt hxP fuel vmFuel with
      | .error e => .error e
      | .ok rx =>
        let pFull : pt ≅ (inl (X := X.1) (Y := Y.1) ∘ rx.rep.decode.1) :=
          Proof.sym (Proof.omegaOfComm m pt pChi) ⟫
          Proof.compCongR (inl (X := X.1) (Y := Y.1)) rx.proof
        let hpFull : pFull.isPure = true :=
          Proof.trans_isPure
            (Proof.sym_isPure (Proof.omegaOfComm_isPure (inlMono_pure X.2 Y.2) hp hpChi))
            (Internal.Proof.compCongR_isPure (inl_isPure X.2 Y.2) rx.hPure)
        .ok (.left rx.rep pFull.raw pFull rfl hpFull)
    | none =>
      match checkEqOne rTag.val with
      | some ⟨ho⟩ =>
        let m := inrMono (X := X.1) (Y := Y.1)
        let pChi := coprodRightProof X Y pt rTag ho
        let hpChi := coprodRightProof_isPure X Y pt hp rTag ho
        let yPt : Ob.top ⟶ Y.1 := Mor.omegaOf m pt pChi
        let hyP : yPt.isPure = true :=
          Mor.omegaOf_isPure (f := inr (X := X.1) (Y := Y.1))
            (inr_isPure X.2 Y.2) (inrMono_pure X.2 Y.2) hp hpChi
        match readbackPointPure Y yPt hyP fuel vmFuel with
        | .error e => .error e
        | .ok ry =>
          let pFull : pt ≅ (inr (X := X.1) (Y := Y.1) ∘ ry.rep.decode.1) :=
            Proof.sym (Proof.omegaOfComm m pt pChi) ⟫
            Proof.compCongR (inr (X := X.1) (Y := Y.1)) ry.proof
          let hpFull : pFull.isPure = true :=
            Proof.trans_isPure
              (Proof.sym_isPure (Proof.omegaOfComm_isPure (inrMono_pure X.2 Y.2) hp hpChi))
              (Internal.Proof.compCongR_isPure (inr_isPure X.2 Y.2) ry.hPure)
          .ok (.right ry.rep pFull.raw pFull rfl hpFull)
      | none => .error (.unsupportedMorph "coprod tag out of range")

def readbackCoprodPure (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hp : pt.isPure = true)
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (CoprodReadback X Y pt) :=
  match evalNorm fuel vmFuel (dom := .top) (cod := (X.1 +ₜ Y.1).raw) pt.raw pt.wf hp NormVal.top with
  | .error e => .error e
  | .ok resEval =>
    match tryFastCoprod X Y pt hp resEval with
    | some res => .ok res
    | none => fallbackCoprod X Y pt hp fuel vmFuel

/-- General tagged-coproduct executable certified readback for any pure `X, Y : PureOb`. -/
def readbackCoprod (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) : Except ReadbackError (CoprodReadback X Y pt) :=
  match checkPureMorFast pt.raw pt.wf with
  | none => .error .impureTerm
  | some ⟨hp⟩ => readbackCoprodPure X Y pt hp fuel vmFuel

/-- Ergonomic doubling-fuel tagged-coproduct readback (`vmFuel = 0`). -/
def readbackCoprodAuto (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (startFuel : Nat := 64) (maxRounds : Nat := 24) : Except ReadbackError (CoprodReadback X Y pt) :=
  runDoublingFuel (fun fuel => readbackCoprod X Y pt fuel 0) startFuel maxRounds

theorem readbackCoprod_impure (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    (h : pt.isPure = false) (fuel : Nat := defaultReadbackFuel)
    (vmFuel : Nat := defaultReadbackVmFuel) :
    readbackCoprod X Y pt fuel vmFuel = .error .impureTerm := by
  unfold readbackCoprod
  rw [checkPureMorFast_false pt.wf h]

theorem readbackCoprod_pureEq (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} {fuel vmFuel : Nat}
    {res : CoprodReadback X Y pt}
    (h : readbackCoprod X Y pt fuel vmFuel = .ok res) :
    PureEq pt res.decode.1 :=
  let _ := h
  ⟨res.proof, res.hPure⟩

theorem readbackCoprod_verifyPureProof (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    {fuel vmFuel : Nat} {res : CoprodReadback X Y pt}
    (h : readbackCoprod X Y pt fuel vmFuel = .ok res) :
    verifyPureProof Ob.top.raw (X.1 +ₜ Y.1).raw pt.raw res.decode.1.raw res.rawProof =
      some ⟨⟨res.hRaw ▸ res.proof.wf, res.hRaw ▸ res.hPure⟩⟩ := by
  let _ := h
  have hWf : WfProof res.rawProof Ob.top.raw (X.1 +ₜ Y.1).raw pt.raw res.decode.1.raw := by
    rw [← res.hRaw]; exact res.proof.wf
  have hP : res.rawProof.isPure = true := by
    rw [← res.hRaw]; exact res.hPure
  exact verifyPureProof_complete hWf hP

private theorem fallbackCoprod_nonFuel_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    (hp : pt.isPure = true) {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {r : Except ReadbackError (CoprodReadback X Y pt)} (hr : r ≠ .error .outOfFuel)
    (h : fallbackCoprod X Y pt hp fuel₁ vmFuel = r) :
    fallbackCoprod X Y pt hp fuel₂ vmFuel = r := by
  unfold fallbackCoprod at h ⊢
  dsimp only at h ⊢
  let hTagP : (coprodTag X.1 Y.1 ∘ pt).isPure = true :=
    Mor.comp_isPure (coprodTag_isPure X.2 Y.2) hp
  cases hTag : readbackNatPure (coprodTag X.1 Y.1 ∘ pt) hTagP fuel₁ vmFuel with
  | error e =>
    rw [hTag] at h
    have hNe : (Except.error e : Except ReadbackError (NatReadback (coprodTag X.1 Y.1 ∘ pt))) ≠ .error .outOfFuel := by
      intro hEq
      cases hEq
      rw [← h] at hr
      exact hr rfl
    have hMono : readbackNat (coprodTag X.1 Y.1 ∘ pt) fuel₂ vmFuel = .error e := by
      refine readbackNat_nonFuel_mono hle hNe ?_
      rw [readbackNat_eq_pure hTagP]
      exact hTag
    rw [readbackNat_eq_pure hTagP] at hMono
    rw [hMono]
    exact h
  | ok rTag =>
    have hMonoTag : readbackNat (coprodTag X.1 Y.1 ∘ pt) fuel₂ vmFuel = .ok rTag := by
      refine readbackNat_fuel_mono hle ?_
      rw [readbackNat_eq_pure hTagP]
      exact hTag
    rw [readbackNat_eq_pure hTagP] at hMonoTag
    rw [hMonoTag]
    rw [hTag] at h
    dsimp only at h ⊢
    cases hZero : checkEqZero rTag.val with
    | some pZ =>
      rcases pZ with ⟨hz⟩
      rw [hZero] at h
      dsimp only at h ⊢
      let xPt : Ob.top ⟶ X.1 :=
        Mor.omegaOf (inlMono (X := X.1) (Y := Y.1)) pt (coprodLeftProof X Y pt rTag hz)
      let hxP : xPt.isPure = true :=
        Mor.omegaOf_isPure (f := inl (X := X.1) (Y := Y.1))
          (inl_isPure X.2 Y.2) (inlMono_pure X.2 Y.2) hp (coprodLeftProof_isPure X Y pt hp rTag hz)
      cases hRx : readbackPointPure X xPt hxP fuel₁ vmFuel with
      | error e =>
        rw [hRx] at h
        have hNe : (Except.error e : Except ReadbackError (PointReadback X xPt)) ≠ .error .outOfFuel := by
          intro hEq
          cases hEq
          rw [← h] at hr
          exact hr rfl
        have hMonoRx : readbackPoint X xPt fuel₂ vmFuel = .error e := by
          refine readbackPoint_nonFuel_mono X hle hNe ?_
          rw [readbackPoint_eq_pure hxP]
          exact hRx
        rw [readbackPoint_eq_pure hxP] at hMonoRx
        rw [hMonoRx]
        exact h
      | ok rx =>
        have hMonoRx : readbackPoint X xPt fuel₂ vmFuel = .ok rx := by
          refine readbackPoint_fuel_mono X hle ?_
          rw [readbackPoint_eq_pure hxP]
          exact hRx
        rw [readbackPoint_eq_pure hxP] at hMonoRx
        rw [hRx] at h
        rw [hMonoRx]
        exact h
    | none =>
      rw [hZero] at h
      dsimp only at h ⊢
      cases hOne : checkEqOne rTag.val with
      | some pO =>
        rcases pO with ⟨ho⟩
        rw [hOne] at h
        dsimp only at h ⊢
        let yPt : Ob.top ⟶ Y.1 :=
          Mor.omegaOf (inrMono (X := X.1) (Y := Y.1)) pt (coprodRightProof X Y pt rTag ho)
        let hyP : yPt.isPure = true :=
          Mor.omegaOf_isPure (f := inr (X := X.1) (Y := Y.1))
            (inr_isPure X.2 Y.2) (inrMono_pure X.2 Y.2) hp (coprodRightProof_isPure X Y pt hp rTag ho)
        cases hRy : readbackPointPure Y yPt hyP fuel₁ vmFuel with
        | error e =>
          rw [hRy] at h
          have hNe : (Except.error e : Except ReadbackError (PointReadback Y yPt)) ≠ .error .outOfFuel := by
            intro hEq
            cases hEq
            rw [← h] at hr
            exact hr rfl
          have hMonoRy : readbackPoint Y yPt fuel₂ vmFuel = .error e := by
            refine readbackPoint_nonFuel_mono Y hle hNe ?_
            rw [readbackPoint_eq_pure hyP]
            exact hRy
          rw [readbackPoint_eq_pure hyP] at hMonoRy
          rw [hMonoRy]
          exact h
        | ok ry =>
          have hMonoRy : readbackPoint Y yPt fuel₂ vmFuel = .ok ry := by
            refine readbackPoint_fuel_mono Y hle ?_
            rw [readbackPoint_eq_pure hyP]
            exact hRy
          rw [readbackPoint_eq_pure hyP] at hMonoRy
          rw [hRy] at h
          rw [hMonoRy]
          exact h
      | none =>
        rw [hOne] at h
        exact h

theorem readbackCoprod_nonFuel_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {r : Except ReadbackError (CoprodReadback X Y pt)} (hr : r ≠ .error .outOfFuel)
    (h : readbackCoprod X Y pt fuel₁ vmFuel = r) :
    readbackCoprod X Y pt fuel₂ vmFuel = r := by
  unfold readbackCoprod readbackCoprodPure at h ⊢
  cases hPure : checkPureMorFast pt.raw pt.wf with
  | none =>
    rw [hPure] at h
    exact h
  | some p =>
    rcases p with ⟨hp⟩
    rw [hPure] at h
    dsimp only at h ⊢
    cases hEval : evalNorm fuel₁ vmFuel (dom := .top) (cod := (X.1 +ₜ Y.1).raw) pt.raw pt.wf hp NormVal.top with
    | error e =>
      rw [hEval] at h
      have hNe : (Except.error e : Except ReadbackError (NormRes .top (X.1 +ₜ Y.1).raw pt.raw (.id .top))) ≠ .error .outOfFuel := by
        intro hEq
        cases hEq
        rw [← h] at hr
        exact hr rfl
      erw [evalNorm_nonFuel_mono hle pt.raw pt.wf hp NormVal.top hNe hEval]
      exact h
    | ok resEval =>
      erw [hEval] at h
      erw [evalNorm_fuel_mono hle pt.raw pt.wf hp NormVal.top hEval]
      dsimp only at h ⊢
      cases hFast : tryFastCoprod X Y pt hp resEval with
      | some res =>
        rw [hFast] at h
        exact h
      | none =>
        rw [hFast] at h
        dsimp only at h ⊢
        exact fallbackCoprod_nonFuel_mono X Y hp hle hr h

theorem readbackCoprod_fuel_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    {fuel₁ fuel₂ vmFuel : Nat} (hle : fuel₁ ≤ fuel₂)
    {res : CoprodReadback X Y pt}
    (h : readbackCoprod X Y pt fuel₁ vmFuel = .ok res) :
    readbackCoprod X Y pt fuel₂ vmFuel = .ok res :=
  readbackCoprod_nonFuel_mono X Y hle (by intro hc; cases hc) h

theorem readbackCoprodAuto_rounds_mono (X Y : PureOb) {pt : Ob.top ⟶ (X.1 +ₜ Y.1)}
    {startFuel r₁ r₂ : Nat} {res : CoprodReadback X Y pt} (hle : r₁ ≤ r₂)
    (h : readbackCoprodAuto X Y pt startFuel r₁ = .ok res) :
    readbackCoprodAuto X Y pt startFuel r₂ = .ok res :=
  runDoublingFuel_mono (fun fuel => readbackCoprod X Y pt fuel 0) hle h

end Protop.Canonicity
