import Protop.Canonicity.Readback

set_option relaxedAutoImplicit false

/-!
# Unconditional Certified Readback Termination

This module removes the `isCoreReadbackMor` restriction from `Readback.lean` by
establishing unconditional normalization/termination (`evalNorm_terminates`,
`readbackNat_terminates`, `readbackNatPair_terminates`) for **all** pure morphisms
of the free elementary topos with NNO.

Because `RawOb`, `RawMor`, and `RawProof` are mutually inductive in `Protop/Raw.lean`
and Lean 4's `Prop` is impredicative (`Prop : Type 0`), we interpret `.omega` points
as predicates `OmegaWit → Prop` (`Eff`-style realizers), avoiding any well-foundedness
cycle when `OmegaWit.chi` / `OmegaWit.im` mention objects larger than `RawOb.omega`.

The executable functions in `Readback.lean` remain strictly zero-axiom (`[]`); the
termination proofs here live cleanly in Lean's standard axiom tier
(`[propext, Classical.choice, Quot.sound]`).
-/

namespace Protop.Canonicity

open Protop

-- ============================================================
-- Section 1: Kripke / Impredicative `Eff` Logical Relation
-- ============================================================

abbrev NormPt (X : RawOb) : Type := Σ syn : RawMor, NormVal X syn

noncomputable def evalNormOpt {dom cod : RawOb} (f : RawMor) (hw : WfMor f dom cod)
    (hfPure : f.isPure = true) (pt : NormPt dom) : Option (NormPt cod) := by
  classical
  exact if h : ∃ fuel res, evalNorm fuel 0 f hw hfPure pt.2 = .ok res then
    let res := Classical.choose (Classical.choose_spec h)
    some ⟨res.wSyn, res.val⟩
  else
    none

theorem evalNormOpt_eq_some {dom cod : RawOb} {f : RawMor} {hw : WfMor f dom cod}
    {hfPure : f.isPure = true} {pt : NormPt dom} {fuel : Nat}
    {res : NormRes dom cod f pt.1}
    (hOk : evalNorm fuel 0 f hw hfPure pt.2 = .ok res) :
    evalNormOpt f hw hfPure pt = some ⟨res.wSyn, res.val⟩ := by
  classical
  have hEx : ∃ fuel' res', evalNorm fuel' 0 f hw hfPure pt.2 = .ok res' := ⟨fuel, res, hOk⟩
  unfold evalNormOpt
  rw [dif_pos hEx]
  let fuel₀ := Classical.choose hEx
  have hSpec : evalNorm fuel₀ 0 f hw hfPure pt.2 =
      .ok (Classical.choose (Classical.choose_spec hEx)) :=
    Classical.choose_spec (Classical.choose_spec hEx)
  have h₁ := evalNorm_fuel_mono (Nat.le_max_left fuel₀ fuel) f hw hfPure pt.2 hSpec
  have h₂ := evalNorm_fuel_mono (Nat.le_max_right fuel₀ fuel) f hw hfPure pt.2 hOk
  rw [h₁] at h₂
  have hRes := Except.ok.inj h₂
  rw [hRes]

theorem evalNormOpt_some_elim {dom cod : RawOb} {f : RawMor} {hw : WfMor f dom cod}
    {hfPure : f.isPure = true} {pt : NormPt dom} {pt' : NormPt cod}
    (hSome : evalNormOpt f hw hfPure pt = some pt') :
    ∃ fuel res, evalNorm fuel 0 f hw hfPure pt.2 = .ok res ∧ pt' = ⟨res.wSyn, res.val⟩ := by
  classical
  unfold evalNormOpt at hSome
  split at hSome
  · rename_i hEx
    refine ⟨Classical.choose hEx, Classical.choose (Classical.choose_spec hEx),
      Classical.choose_spec (Classical.choose_spec hEx), ?_⟩
    exact (Option.some.inj hSome).symm
  · cases hSome

def fibProj1Pt {X Y S : RawOb} {f g : RawMor} : NormPt (.fib X Y S f g) → NormPt X
  | ⟨_, .fib (syn₁ := s₁) _ _ _ _ _ _ _ _ _ v₁ _ _ _ _⟩ => ⟨s₁, v₁⟩

def fibProj2Pt {X Y S : RawOb} {f g : RawMor} : NormPt (.fib X Y S f g) → NormPt Y
  | ⟨_, .fib (syn₂ := s₂) _ _ _ _ _ _ _ _ _ _ v₂ _ _ _⟩ => ⟨s₂, v₂⟩

abbrev fibProj1Syn {X Y S : RawOb} {f g : RawMor} (pt : NormPt (.fib X Y S f g)) : RawMor :=
  (fibProj1Pt pt).1

abbrev fibProj2Syn {X Y S : RawOb} {f g : RawMor} (pt : NormPt (.fib X Y S f g)) : RawMor :=
  (fibProj2Pt pt).1

noncomputable def extractChiOpt {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (pt : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)) :
    Option (Σ' xSyn : RawMor,
      PProd (NormVal X xSyn) (PProd (RawEq .top Y (.comp .top X Y g xSyn) (fibProj1Syn pt)) (ObsEq Y))) := by
  classical
  exact if h : ∃ fuel wit res,
      extractFibOmegaWitness fuel 0 pt.2 = .ok wit ∧
      tryCastChiWit X Y g (fibProj1Syn pt) wit = some res then
    some (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else
    none

theorem extractChiOpt_eq_some {X Y : RawOb} {g : RawMor} {mono : RawProof}
    {pt : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)}
    {fuel : Nat} {wit : OmegaWit}
    {res : Σ' xSyn : RawMor,
      PProd (NormVal X xSyn) (PProd (RawEq .top Y (.comp .top X Y g xSyn) (fibProj1Syn pt)) (ObsEq Y))}
    (hEx : extractFibOmegaWitness fuel 0 pt.2 = .ok wit)
    (hCast : tryCastChiWit X Y g (fibProj1Syn pt) wit = some res) :
    extractChiOpt pt = some res := by
  classical
  have hP : ∃ fuel' wit' res',
      extractFibOmegaWitness fuel' 0 pt.2 = .ok wit' ∧
      tryCastChiWit X Y g (fibProj1Syn pt) wit' = some res' := ⟨fuel, wit, res, hEx, hCast⟩
  unfold extractChiOpt
  rw [dif_pos hP]
  let fuel₀ := Classical.choose hP
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have h₁ := extractFibOmegaWitness_fuel_mono (Nat.le_max_left fuel₀ fuel) pt.2 hSpec.1
  have h₂ := extractFibOmegaWitness_fuel_mono (Nat.le_max_right fuel₀ fuel) pt.2 hEx
  rw [h₁] at h₂
  have hWit := Except.ok.inj h₂
  rw [← hWit, hSpec.2] at hCast
  exact Option.some.inj hCast ▸ rfl

noncomputable def extractImOpt {E B : RawOb} {pr : RawMor}
    (pt : NormPt (rawImComp E B pr)) :
    Option (Σ' eSyn : RawMor,
      PProd (NormVal E eSyn) (PProd (RawEq .top B (.comp .top E B pr eSyn) (fibProj1Syn pt)) (ObsEq B))) := by
  classical
  exact if h : ∃ fuel wit res,
      extractFibOmegaWitness fuel 0 pt.2 = .ok wit ∧
      tryCastImWit E B pr (fibProj1Syn pt) wit = some res then
    some (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else
    none

theorem extractImOpt_eq_some {E B : RawOb} {pr : RawMor}
    {pt : NormPt (rawImComp E B pr)}
    {fuel : Nat} {wit : OmegaWit}
    {res : Σ' eSyn : RawMor,
      PProd (NormVal E eSyn) (PProd (RawEq .top B (.comp .top E B pr eSyn) (fibProj1Syn pt)) (ObsEq B))}
    (hEx : extractFibOmegaWitness fuel 0 pt.2 = .ok wit)
    (hCast : tryCastImWit E B pr (fibProj1Syn pt) wit = some res) :
    extractImOpt pt = some res := by
  classical
  have hP : ∃ fuel' wit' res',
      extractFibOmegaWitness fuel' 0 pt.2 = .ok wit' ∧
      tryCastImWit E B pr (fibProj1Syn pt) wit' = some res' := ⟨fuel, wit, res, hEx, hCast⟩
  unfold extractImOpt
  rw [dif_pos hP]
  let fuel₀ := Classical.choose hP
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hP))
  have h₁ := extractFibOmegaWitness_fuel_mono (Nat.le_max_left fuel₀ fuel) pt.2 hSpec.1
  have h₂ := extractFibOmegaWitness_fuel_mono (Nat.le_max_right fuel₀ fuel) pt.2 hEx
  rw [h₁] at h₂
  have hWit := Except.ok.inj h₂
  rw [← hWit, hSpec.2] at hCast
  exact Option.some.inj hCast ▸ rfl

@[reducible] def RbEl : RawOb → Type
  | .top => Unit
  | .nat => Nat
  | .omega => OmegaWit → Prop
  | .fib X Y _ _ _ => RbEl X × RbEl Y
  | .exp Y X => RbEl X → NormPt X → RbEl Y

def RbEl.default : (X : RawOb) → RbEl X
  | .top => ()
  | .nat => 0
  | .omega => fun _ => False
  | .fib X Y _ _ _ => (RbEl.default X, RbEl.default Y)
  | .exp Y _ => fun _ _ => RbEl.default Y

instance (X : RawOb) : Nonempty (RbEl X) := ⟨RbEl.default X⟩

inductive ObsCtx : {X : RawOb} → OmegaObs X → Type where
  | done : ObsCtx .done
  | pi1 {X Y S : RawOb} {f g : RawMor}
      {hf : WfMor f X S} {hg : WfMor g Y S}
      {hPX : X.isPure = true} {hPY : Y.isPure = true} {hPS : S.isPure = true}
      {hPF : f.isPure = true} {hPG : g.isPure = true}
      {k : OmegaObs X} : ObsCtx k → ObsCtx (.pi1 hf hg hPX hPY hPS hPF hPG k)
  | pi2 {X Y S : RawOb} {f g : RawMor}
      {hf : WfMor f X S} {hg : WfMor g Y S}
      {hPX : X.isPure = true} {hPY : Y.isPure = true} {hPS : S.isPure = true}
      {hPF : f.isPure = true} {hPG : g.isPure = true}
      {k : OmegaObs Y} : ObsCtx k → ObsCtx (.pi2 hf hg hPX hPY hPS hPF hPG k)
  | app {X Y : RawOb} {aSyn : RawMor}
      {hX : WfOb X} {hY : WfOb Y} {hPX : X.isPure = true} {hPY : Y.isPure = true}
      {va : NormVal X aSyn} {k : OmegaObs Y} :
      RbEl X → ObsCtx k → ObsCtx (.app hX hY hPX hPY va k)

def evalObs : {X : RawOb} → (obs : OmegaObs X) → ObsCtx obs → RbEl X → OmegaWit → Prop
  | _, .done, .done, P => P
  | _, .pi1 _ _ _ _ _ _ _ k, .pi1 ctx, x => evalObs k ctx x.1
  | _, .pi2 _ _ _ _ _ _ _ k, .pi2 ctx, x => evalObs k ctx x.2
  | _, .app (aSyn := aSyn) _ _ _ _ va k, .app a ctx, fn => evalObs k ctx (fn a ⟨aSyn, va⟩)

def ProofObsTransports {dom cod : RawOb} {lhs rhs : RawMor}
    (p : RawProof) (hp : WfProof p dom cod lhs rhs) (hpP : p.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs cod)
    (P Q : OmegaWit → Prop) : Prop :=
  (∀ w, P w → ∃ fuel w', evalProofObs fuel 0 p hp hpP v obs true w = .ok w' ∧ Q w') ∧
  (∀ w, Q w → ∃ fuel w', evalProofObs fuel 0 p hp hpP v obs false w = .ok w' ∧ P w')

def ObsEqTransports {Y : RawOb} (plan : ObsEq Y) (obs : OmegaObs Y)
    (P Q : OmegaWit → Prop) : Prop :=
  (∀ w, P w → ∃ fuel w', evalObsEq fuel 0 plan obs true w = .ok w' ∧ Q w') ∧
  (∀ w, Q w → ∃ fuel w', evalObsEq fuel 0 plan obs false w = .ok w' ∧ P w')

def TransportMorObs {Y Z : RawOb} {f : RawMor}
    (hf : WfMor f Y Z) (hfP : f.isPure = true)
    {y₁Syn y₂Syn : RawMor} (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
    (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y) (obs : OmegaObs Z)
    (P₁ P₂ : OmegaWit → Prop) : Prop :=
  (∀ w, P₁ w → ∃ fuel w', transportObsPt fuel 0 hf hfP v₁ v₂ eq plan obs true w = .ok w' ∧ P₂ w') ∧
  (∀ w, P₂ w → ∃ fuel w', transportObsPt fuel 0 hf hfP v₁ v₂ eq plan obs false w = .ok w' ∧ P₁ w')

theorem omegaObs_prod_nat_nat_absurd (obs : OmegaObs (rawProd .nat .nat)) : False := by
  cases obs with
  | pi1 _ _ _ _ _ _ _ k => exact omegaObs_nat_absurd k
  | pi2 _ _ _ _ _ _ _ k => exact omegaObs_nat_absurd k

theorem rawEq_numeral_eq {n₁ n₂ : Nat} (eq : RawEq .top .nat (rawNumeral n₁) (rawNumeral n₂)) :
    n₁ = n₂ := by
  have hWf : WfProof eq.raw Ob.top.raw Ob.nat.raw (Mor.numeral n₁).raw (Mor.numeral n₂).raw := by
    have h := eq.hWf
    rw [numeral_raw n₁, numeral_raw n₂]
    exact h
  let prf := Proof.ofPureRawTyped (X := Ob.top) (Y := Ob.nat)
    (f := Mor.numeral n₁) (g := Mor.numeral n₂) eq.raw hWf eq.hPure
  have hSem := Protop.Eff.proof_sound_nat prf.1 (x₁ := ()) (x₂ := ()) (e := .unit)
    (by change Protop.Eff.semOb .top () () .unit; simp)
  change Protop.Eff.semMor (Mor.numeral n₁).raw .top .nat () =
    Protop.Eff.semMor (Mor.numeral n₂).raw .top .nat () at hSem
  simpa [Protop.Eff.semMor_numeral] using hSem

noncomputable section

mutual
  def rbObsCtxValid (X : RawOb) (obs : OmegaObs X) (ctx : ObsCtx obs) : Prop :=
    match X, obs, ctx with
    | .omega, .done, .done => True
    | .fib A _ _ _ _, .pi1 _ _ _ _ _ _ _ k, .pi1 ctx => rbObsCtxValid A k ctx
    | .fib _ B _ _ _, .pi2 _ _ _ _ _ _ _ k, .pi2 ctx => rbObsCtxValid B k ctx
    | .exp Y X, .app (aSyn := aSyn) _ _ _ _ va k, .app a ctx =>
      rbRel X a ⟨aSyn, va⟩ ∧ rbObsCtxValid Y k ctx
  termination_by sizeOf X * 4

  def rbObsEqTransports (Y : RawOb) (y₁ y₂ : RbEl Y) (plan : ObsEq Y) : Prop :=
    ∀ (obs : OmegaObs Y) (ctx : ObsCtx obs),
      rbObsCtxValid Y obs ctx →
      ObsEqTransports plan obs (evalObs obs ctx y₁) (evalObs obs ctx y₂)
  termination_by sizeOf Y * 4 + 1

  def rbRel (X : RawOb) (x : RbEl X) (pt : NormPt X) : Prop :=
    match X, x, pt with
    | .top, (), ⟨_, .top⟩ => True
    | .nat, n, ⟨_, .nat m⟩ => m = n
    | .omega, P, pt =>
      ∀ w, P w → ∀ {mSyn : RawMor} (eqF : RawEq .top .omega mSyn pt.1),
        ∃ qTrue, omegaWitToTrueEq eqF w = some qTrue
    | .fib A B S f₀ g₀, (x₁, x₂), pt =>
      match pt with
      | ⟨_, .fib hf hg _ _ _ hPF hPG _ _ v₁ v₂ _ _ compat⟩ =>
        rbRel A x₁ ⟨_, v₁⟩ ∧
        rbRel B x₂ ⟨_, v₂⟩ ∧
        ∀ (obs : OmegaObs S) (ctx : ObsCtx obs),
          rbObsCtxValid S obs ctx →
          match compat with
          | .none => False
          | .proof _ _ _ _ _ _ hq hqP vz _ _ =>
            ProofObsTransports _ hq hqP vz obs
              (evalObs obs ctx (rbMor f₀ A S hf hPF x₁ ⟨_, v₁⟩))
              (evalObs obs ctx (rbMor g₀ B S hg hPG x₂ ⟨_, v₂⟩))
          | .obs plan =>
            ObsEqTransports plan obs
              (evalObs obs ctx (rbMor f₀ A S hf hPF x₁ ⟨_, v₁⟩))
              (evalObs obs ctx (rbMor g₀ B S hg hPG x₂ ⟨_, v₂⟩))
    | .exp Y X, fn, pt =>
      match pt with
      | ⟨_, .exp _ _ _ _ hPX hPEnv envVal body hWfBody hPureBody⟩ =>
        ∀ a (ptA : NormPt X), rbRel X a ptA →
          ∃ fuel res,
            evalNorm fuel 0 body hWfBody hPureBody (mkProdPairVal (wfMor_obs envVal.wfSyn).2
              (wfMor_obs ptA.2.wfSyn).2 hPEnv hPX envVal ptA.2) = .ok res ∧
            rbRel Y (fn a ptA) ⟨res.wSyn, res.val⟩ ∧
            ∀ a₂ (ptA₂ : NormPt X) (eqA : RawEq .top X ptA.1 ptA₂.1) (planA : ObsEq X),
              rbRel X a₂ ptA₂ →
              rbObsEqTransports X a a₂ planA →
              ∀ (obs : OmegaObs Y) (ctx : ObsCtx obs),
                rbObsCtxValid Y obs ctx →
                TransportMorObs hWfBody hPureBody
                  (mkProdPairVal (wfMor_obs envVal.wfSyn).2 (wfMor_obs ptA.2.wfSyn).2
                    hPEnv hPX envVal ptA.2)
                  (mkProdPairVal (wfMor_obs envVal.wfSyn).2 (wfMor_obs ptA₂.2.wfSyn).2
                    hPEnv hPX envVal ptA₂.2)
                  (rePairCong .top _ X rfl hPEnv hPX
                    (reRefl envVal.wfSyn rfl hPEnv envVal.pureSyn) eqA)
                  (.fibUnique (.id _) planA)
                  obs
                  (evalObs obs ctx (fn a ptA))
                  (evalObs obs ctx (fn a₂ ptA₂))
  termination_by sizeOf X * 4 + 2

  def rbMor (f : RawMor) (dom cod : RawOb) (hw : WfMor f dom cod)
      (hfP : f.isPure = true) (x : RbEl dom) (pt : NormPt dom) : RbEl cod :=
    match f with
    | .id X =>
      let inv := wfMor_id_inv hw
      inv.2.1.symm ▸ (inv.1 ▸ x)
    | .comp X Y Z g h =>
      let inv := wfMor_comp_inv hw
      let h1 := bool_and_left' hfP
      let hgP := bool_and_right' h1
      let hhP := bool_and_right' hfP
      let ptX : NormPt X := inv.1 ▸ pt
      let xX : RbEl X := inv.1 ▸ x
      match evalNormOpt h inv.2.2.2 hhP ptX with
      | some ptY =>
        inv.2.1.symm ▸ rbMor g Y Z inv.2.2.1 hgP (rbMor h X Y inv.2.2.2 hhP xX ptX) ptY
      | none => RbEl.default cod
    | .bang _ => (wfMor_bang_inv hw).2.1.symm ▸ ()
    | .pi1 _ _ _ _ _ =>
      let inv := wfMor_pi1_inv hw
      inv.2.1.symm ▸ (inv.1 ▸ x).1
    | .pi2 _ _ _ _ _ =>
      let inv := wfMor_pi2_inv hw
      inv.2.1.symm ▸ (inv.1 ▸ x).2
    | .fib _ _ _ Z _ _ u w _ =>
      let inv := wfMor_fib_inv hw
      let h1 := bool_and_left' hfP
      let hwP := bool_and_right' h1
      let huP := bool_and_right' (bool_and_left' h1)
      let xZ : RbEl Z := inv.1 ▸ x
      let ptZ : NormPt Z := inv.1 ▸ pt
      inv.2.1.symm ▸ (rbMor u Z _ inv.2.2.2.2.1 huP xZ ptZ, rbMor w Z _ inv.2.2.2.2.2.1 hwP xZ ptZ)
    | .eval _ _ =>
      let inv := wfMor_eval_inv hw
      let xP := inv.1 ▸ x
      let ptP := inv.1 ▸ pt
      inv.2.1.symm ▸ xP.1 xP.2 (fibProj2Pt ptP)
    | .curry X _ Z body =>
      let inv := wfMor_curry_inv hw
      let hBodyP := bool_and_right' hfP
      let h1 := bool_and_left' hfP
      let hZP := bool_and_right' h1
      let hXP := bool_and_left' (bool_and_left' h1)
      let xZ : RbEl Z := inv.1 ▸ x
      let ptZ : NormPt Z := inv.1 ▸ pt
      inv.2.1.symm ▸ fun a ptA =>
        rbMor body (rawProd Z X) _ inv.2.2.2.2.2 hBodyP (xZ, a)
          ⟨_, mkProdPairVal inv.2.2.2.2.1 inv.2.2.1 hZP hXP ptZ.2 ptA.2⟩
    | .zero => (wfMor_zero_inv hw).2.symm ▸ (0 : RbEl .nat)
    | .suc =>
      let inv := wfMor_suc_inv hw
      let n : RbEl .nat := inv.1 ▸ x
      inv.2.symm ▸ ((n + 1 : Nat) : RbEl .nat)
    | .natRec X z s =>
      let inv := wfMor_natRec_inv hw
      let h1 := bool_and_left' hfP
      let hzP := bool_and_right' h1
      let hsP := bool_and_right' hfP
      let n : RbEl .nat := inv.1 ▸ x
      let base : Option (RbEl X × NormPt X) :=
        Option.map (fun ptZ => (rbMor z .top X inv.2.2.1 hzP () ⟨.id .top, .top⟩, ptZ))
          (evalNormOpt z inv.2.2.1 hzP ⟨.id .top, .top⟩)
      let resN : Option (RbEl X × NormPt X) :=
        Nat.rec base
          (fun _ ih =>
            match ih with
            | none => none
            | some (accX, accPt) =>
              Option.map (fun ptS => (rbMor s X X inv.2.2.2 hsP accX accPt, ptS))
                (evalNormOpt s inv.2.2.2 hsP accPt))
          n
      inv.2.1.symm ▸ match resN with | some (xN, _) => xN | none => RbEl.default X
    | .true =>
      (wfMor_true_inv hw).2.symm ▸ fun wit => wit = .true
    | .chi A B g mono =>
      let inv := wfMor_chi_inv hw
      let h1 := bool_and_left' hfP
      let hgP := bool_and_right' h1
      let ptB : NormPt B := inv.1 ▸ pt
      let b : RbEl B := inv.1 ▸ x
      inv.2.1.symm ▸ fun wit =>
        ∃ (a : RbEl A) (xSyn : RawMor) (vx : NormVal A xSyn)
          (eqW : RawEq .top B (.comp .top A B g xSyn) ptB.1) (planW : ObsEq B),
          wit = .chi A B g mono ptB.1 xSyn vx eqW planW ∧
          rbRel A a ⟨xSyn, vx⟩ ∧
          rbObsEqTransports B (rbMor g A B inv.2.2.1 hgP a ⟨xSyn, vx⟩) b planW
    | .omega X Y g mono =>
      let inv := wfMor_omega_inv hw
      let hg : WfMor g X Y := inv.2.2.1
      let hgP := bool_and_right' (bool_and_left' hfP)
      let xF : RbEl (.fib Y .top .omega (.chi X Y g mono) .true) := inv.1 ▸ x
      let ptF : NormPt (.fib Y .top .omega (.chi X Y g mono) .true) := inv.1 ▸ pt
      match asIdMor? g with
      | some ⟨X', ⟨hId⟩⟩ =>
        let hgId : WfMor (.id X') X Y := hId ▸ hg
        let idInv := wfMor_id_inv hgId
        let hXY : X = Y := idInv.1.trans idInv.2.1.symm
        inv.2.1.symm ▸ (hXY ▸ xF.1)
      | none =>
        Classical.epsilon (fun a : RbEl X =>
          ∃ ex,
            extractChiOpt ptF = some ex ∧
            rbRel X a ⟨ex.1, ex.2.1⟩ ∧
            rbObsEqTransports Y (rbMor g X Y hg hgP a ⟨ex.1, ex.2.1⟩) xF.1 ex.2.2.2)
          |> fun r => inv.2.1.symm ▸ r
    | .im E B pr =>
      let inv := wfMor_im_inv hw
      let hprP := bool_and_right' hfP
      let ptB : NormPt B := inv.1 ▸ pt
      let b : RbEl B := inv.1 ▸ x
      inv.2.1.symm ▸ fun wit =>
        ∃ (e : RbEl E) (eSyn : RawMor) (ve : NormVal E eSyn)
          (eqW : RawEq .top B (.comp .top E B pr eSyn) ptB.1) (planW : ObsEq B),
          wit = .im E B pr ptB.1 eSyn ve eqW planW ∧
          rbRel E e ⟨eSyn, ve⟩ ∧
          rbObsEqTransports B (rbMor pr E B inv.2.2 hprP e ⟨eSyn, ve⟩) b planW
    | .imDescParam P E B _ pr body _ =>
      let inv := wfMor_imDescParam_inv hw
      let h1 := bool_and_left' hfP
      let hBodyP := bool_and_right' h1
      let h2 := bool_and_left' h1
      let hPrP := bool_and_right' h2
      let h4 := bool_and_left' (bool_and_left' h2)
      let h5 := bool_and_left' h4
      let hPP := bool_and_left' h5
      let hEP := bool_and_right' h5
      let hP := inv.2.2.1
      let hPr := inv.2.2.2.2.1
      let hE := (wfMor_obs hPr).1
      let hBody := inv.2.2.2.2.2.1
      let xPI : RbEl (rawProd P (rawImComp E B pr)) := inv.1 ▸ x
      let ptPI : NormPt (rawProd P (rawImComp E B pr)) := inv.1 ▸ pt
      let ptI := fibProj2Pt ptPI
      let e : RbEl E :=
        Classical.epsilon (fun e' : RbEl E =>
          ∃ ex,
            extractImOpt ptI = some ex ∧
            rbRel E e' ⟨ex.1, ex.2.1⟩ ∧
            rbObsEqTransports B (rbMor pr E B hPr hPrP e' ⟨ex.1, ex.2.1⟩) xPI.2.1 ex.2.2.2)
      match extractImOpt ptI with
      | some ex =>
        inv.2.1.symm ▸ rbMor body (rawProd P E) _ hBody hBodyP (xPI.1, e)
          ⟨_, mkProdPairVal hP hE hPP hEP (fibProj1Pt ptPI).2 ex.2.1⟩
      | none => RbEl.default cod
  termination_by sizeOf f * 4 + 3
end

end

-- Unfolding lemmas for the 4-function mutual block
@[simp] theorem rbObsCtxValid_done : rbObsCtxValid .omega .done .done = True := by
  rw [rbObsCtxValid]

@[simp] theorem rbObsCtxValid_pi1 {A B S : RawOb} {f g : RawMor}
    {hf : WfMor f A S} {hg : WfMor g B S}
    {hPA : A.isPure = true} {hPB : B.isPure = true} {hPS : S.isPure = true}
    {hPF : f.isPure = true} {hPG : g.isPure = true}
    {k : OmegaObs A} (ctx : ObsCtx k) :
    rbObsCtxValid (.fib A B S f g) (.pi1 hf hg hPA hPB hPS hPF hPG k) (.pi1 ctx) =
      rbObsCtxValid A k ctx := by
  rw [rbObsCtxValid]

@[simp] theorem rbObsCtxValid_pi2 {A B S : RawOb} {f g : RawMor}
    {hf : WfMor f A S} {hg : WfMor g B S}
    {hPA : A.isPure = true} {hPB : B.isPure = true} {hPS : S.isPure = true}
    {hPF : f.isPure = true} {hPG : g.isPure = true}
    {k : OmegaObs B} (ctx : ObsCtx k) :
    rbObsCtxValid (.fib A B S f g) (.pi2 hf hg hPA hPB hPS hPF hPG k) (.pi2 ctx) =
      rbObsCtxValid B k ctx := by
  rw [rbObsCtxValid]

@[simp] theorem rbObsCtxValid_app {X Y : RawOb} {aSyn : RawMor}
    {hX : WfOb X} {hY : WfOb Y} {hPX : X.isPure = true} {hPY : Y.isPure = true}
    {va : NormVal X aSyn} {k : OmegaObs Y} (a : RbEl X) (ctx : ObsCtx k) :
    rbObsCtxValid (.exp Y X) (.app hX hY hPX hPY va k) (.app a ctx) =
      (rbRel X a ⟨aSyn, va⟩ ∧ rbObsCtxValid Y k ctx) := by
  rw [rbObsCtxValid]

theorem rbObsEqTransports_eq (Y : RawOb) (y₁ y₂ : RbEl Y) (plan : ObsEq Y) :
    rbObsEqTransports Y y₁ y₂ plan =
      (∀ (obs : OmegaObs Y) (ctx : ObsCtx obs),
        rbObsCtxValid Y obs ctx →
        ObsEqTransports plan obs (evalObs obs ctx y₁) (evalObs obs ctx y₂)) := by
  rw [rbObsEqTransports]

-- ============================================================
-- Section 2: Combinators, Pair Construction & Extract Helpers
-- ============================================================

theorem matchDivModFast?_none_of_dom_ne {f : RawMor} {dom cod : RawOb}
    (hDom : dom ≠ rawProd .nat .nat) :
    matchDivModFast? f dom cod = none := by
  unfold matchDivModFast?
  cases hEq : asNatProdOb? dom with
  | none => rfl
  | some p => exact False.elim (hDom p.down)

theorem matchDivModFast?_none_of_cod_ne {f : RawMor} {dom cod : RawOb}
    (hCod : cod ≠ rawProd .nat .nat) :
    matchDivModFast? f dom cod = none := by
  unfold matchDivModFast?
  cases asNatProdOb? dom with
  | none => rfl
  | some _ =>
    dsimp only
    cases hEq : asNatProdOb? cod with
    | none => rfl
    | some p => exact False.elim (hCod p.down)

theorem matchDivModFast?_none_of_mor_ne {f : RawMor} {dom cod : RawOb}
    (hMor : f ≠ divModSucc.raw) :
    matchDivModFast? f dom cod = none := by
  unfold matchDivModFast?
  cases asNatProdOb? dom with
  | none => rfl
  | some _ =>
    dsimp only
    cases asNatProdOb? cod with
    | none => rfl
    | some _ =>
      dsimp only
      cases hEq : eqMor? f divModSucc.raw with
      | none => rfl
      | some p => exact False.elim (hMor p.down)

theorem tryCastChiWit_self (A₀ B₀ : RawOb) (g₀ y₀ xSyn : RawMor) (m : RawProof)
    (vx : NormVal A₀ xSyn) (eqW : RawEq .top B₀ (.comp .top A₀ B₀ g₀ xSyn) y₀)
    (planW : ObsEq B₀) :
    tryCastChiWit A₀ B₀ g₀ y₀ (.chi A₀ B₀ g₀ m y₀ xSyn vx eqW planW) =
      some ⟨xSyn, ⟨vx, eqW, planW⟩⟩ := by
  unfold tryCastChiWit
  dsimp only
  rw [eqOb?_self, eqOb?_self, eqMor?_self, eqMor?_self]
  rfl

theorem tryCastImWit_self (E₀ B₀ : RawOb) (pr₀ b₀ eSyn : RawMor)
    (ve : NormVal E₀ eSyn) (eqW : RawEq .top B₀ (.comp .top E₀ B₀ pr₀ eSyn) b₀)
    (planW : ObsEq B₀) :
    tryCastImWit E₀ B₀ pr₀ b₀ (.im E₀ B₀ pr₀ b₀ eSyn ve eqW planW) =
      some ⟨eSyn, ⟨ve, eqW, planW⟩⟩ := by
  unfold tryCastImWit
  dsimp only
  rw [eqOb?_self, eqOb?_self, eqMor?_self, eqMor?_self]
  rfl

theorem proofObsTransports_congr {dom cod : RawOb} {lhs rhs : RawMor}
    {p : RawProof} {hp : WfProof p dom cod lhs rhs} {hpP : p.isPure = true}
    {vSyn : RawMor} {v : NormVal dom vSyn} {obs : OmegaObs cod}
    {P P' Q Q' : OmegaWit → Prop}
    (hP : ∀ w, P w ↔ P' w) (hQ : ∀ w, Q w ↔ Q' w)
    (h : ProofObsTransports p hp hpP v obs P Q) :
    ProofObsTransports p hp hpP v obs P' Q' := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases h.1 w ((hP w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (hQ w').mp hw'⟩
  · rcases h.2 w ((hQ w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (hP w').mp hw'⟩

theorem proofObsTransports_refl {dom cod : RawOb} {f : RawMor}
    (hf : WfMor f dom cod) (hfP : f.isPure = true)
    (hDomP : dom.isPure = true) (hCodP : cod.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs cod) (P : OmegaWit → Prop) :
    ProofObsTransports (.refl dom cod f) (.refl hf)
      (bool_and_intro' (bool_and_intro' hDomP hCodP) hfP) v obs P P :=
  ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩

theorem proofObsTransports_sym {dom cod : RawOb} {lhs rhs : RawMor}
    {p : RawProof} {hp : WfProof p dom cod lhs rhs} {hpP : p.isPure = true}
    {vSyn : RawMor} {v : NormVal dom vSyn} {obs : OmegaObs cod}
    {P Q : OmegaWit → Prop}
    (h : ProofObsTransports p hp hpP v obs P Q) :
    ProofObsTransports (.sym dom cod lhs rhs p) (.sym hp)
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
        (wfProof_endpoints_isPure hp hpP).1 (wfProof_endpoints_isPure hp hpP).2.1)
        (wfProof_endpoints_isPure hp hpP).2.2.1) (wfProof_endpoints_isPure hp hpP).2.2.2) hpP)
      v obs Q P := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases h.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases h.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem proofObsTransports_trans {dom cod : RawOb} {f g h : RawMor}
    {p q : RawProof} {hp : WfProof p dom cod f g} {hq : WfProof q dom cod g h}
    {hpP : p.isPure = true} {hqP : q.isPure = true}
    (hpqP : (RawProof.trans dom cod f g h p q).isPure = true)
    {vSyn : RawMor} {v : NormVal dom vSyn} {obs : OmegaObs cod}
    {P Q R : OmegaWit → Prop}
    (h1 : ProofObsTransports p hp hpP v obs P Q)
    (h2 : ProofObsTransports q hq hqP v obs Q R) :
    ProofObsTransports (.trans dom cod f g h p q) (.trans hp hq) hpqP v obs P R := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases h1.1 w hw with ⟨f₁, wMid, hOk₁, hwMid⟩
    rcases h2.1 wMid hwMid with ⟨f₂, w', hOk₂, hw'⟩
    let fm := max f₁ f₂
    have h₁' := evalProofObs_fuel_mono (Nat.le_max_left f₁ f₂) p hp hpP v obs true w hOk₁
    have h₂' := evalProofObs_fuel_mono (Nat.le_max_right f₁ f₂) q hq hqP v obs true wMid hOk₂
    refine ⟨fm + 1, w', ?_, hw'⟩
    dsimp only [evalProofObs]
    rw [h₁']
    exact h₂'
  · rcases h2.2 w hw with ⟨f₁, wMid, hOk₁, hwMid⟩
    rcases h1.2 wMid hwMid with ⟨f₂, w', hOk₂, hw'⟩
    let fm := max f₁ f₂
    have h₁' := evalProofObs_fuel_mono (Nat.le_max_left f₁ f₂) q hq hqP v obs false w hOk₁
    have h₂' := evalProofObs_fuel_mono (Nat.le_max_right f₁ f₂) p hp hpP v obs false wMid hOk₂
    refine ⟨fm + 1, w', ?_, hw'⟩
    dsimp only [evalProofObs]
    rw [h₁']
    exact h₂'

theorem proofObsTransports_const {dom cod : RawOb} {lhs rhs : RawMor}
    (p : RawProof) (hp : WfProof p dom cod lhs rhs) (hpP : p.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs cod)
    (hConst : ∀ dir w, evalProofObs 1 0 p hp hpP v obs dir w = .ok w)
    (P : OmegaWit → Prop) :
    ProofObsTransports p hp hpP v obs P P :=
  ⟨fun w hw => ⟨1, w, hConst true w, hw⟩, fun w hw => ⟨1, w, hConst false w, hw⟩⟩

theorem proofObsTransports_term {dom : RawOb} {lhs rhs : RawMor}
    (p : RawProof) (hp : WfProof p dom .top lhs rhs) (hpP : p.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs .top) (P Q : OmegaWit → Prop) :
    ProofObsTransports p hp hpP v obs P Q :=
  False.elim (omegaObs_top_absurd obs)

theorem proofObsTransports_nat {dom : RawOb} {lhs rhs : RawMor}
    (p : RawProof) (hp : WfProof p dom .nat lhs rhs) (hpP : p.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs .nat) (P Q : OmegaWit → Prop) :
    ProofObsTransports p hp hpP v obs P Q :=
  False.elim (omegaObs_nat_absurd obs)

theorem proofObsTransports_prodNatNat {dom : RawOb} {lhs rhs : RawMor}
    (p : RawProof) (hp : WfProof p dom (rawProd .nat .nat) lhs rhs) (hpP : p.isPure = true)
    {vSyn : RawMor} (v : NormVal dom vSyn) (obs : OmegaObs (rawProd .nat .nat))
    (P Q : OmegaWit → Prop) :
    ProofObsTransports p hp hpP v obs P Q :=
  False.elim (omegaObs_prod_nat_nat_absurd obs)

theorem proofObsTransports_cong_with {A B C : RawOb} {f₁ f₂ g₁ g₂ : RawMor}
    {p : RawProof} {q : RawProof}
    (hp : WfProof p B C f₁ f₂) (hq : WfProof q A B g₁ g₂)
    (hpP : p.isPure = true) (hqP : q.isPure = true)
    (hCongP : (RawProof.cong A B C f₁ f₂ g₁ g₂ p q).isPure = true)
    {vSyn : RawMor} (v : NormVal A vSyn) (obs : OmegaObs C)
    {P₁ Q₁ P₂ Q₂ : OmegaWit → Prop}
    (hStep :
      (∀ a b c, q = .refl a b c →
        P₁ = P₂ ∧ Q₁ = Q₂ ∧
        ∃ (f₁' : Nat) (r₁ : NormRes A B g₁ vSyn),
          evalNorm f₁' 0 g₁ (wfProof_wfMor' hq).1 (wfProof_endpoints_isPure hq hqP).2.2.1 v = .ok r₁ ∧
          ProofObsTransports p hp hpP r₁.val obs P₁ Q₁) ∧
      ((∀ a b c, q ≠ .refl a b c) →
        ∃ (f₁' : Nat) (r₁ : NormRes A B g₁ vSyn) (f₂' : Nat) (r₂ : NormRes A B g₂ vSyn),
          evalNorm f₁' 0 g₁ (wfProof_wfMor' hq).1 (wfProof_endpoints_isPure hq hqP).2.2.1 v = .ok r₁ ∧
          evalNorm f₂' 0 g₂ (wfProof_wfMor' hq).2 (wfProof_endpoints_isPure hq hqP).2.2.2 v = .ok r₂ ∧
          let hA := (wfProof_endpoints_isPure hq hqP).1
          let eqMid := reCongL (reOfRawProof q hq hqP) v.wfSyn rfl hA v.pureSyn
          let eq₁₂ := reTrans (reSym r₁.eq) (reTrans eqMid r₂.eq)
          ProofObsTransports p hp hpP r₁.val obs P₁ P₂ ∧
          TransportMorObs (wfProof_wfMor' hp).2 (wfProof_endpoints_isPure hp hpP).2.2.2
            r₁.val r₂.val eq₁₂ (.raw hq hqP v) obs P₂ Q₂ ∧
          ProofObsTransports p hp hpP r₂.val obs Q₁ Q₂ ∧
          TransportMorObs (wfProof_wfMor' hp).1 (wfProof_endpoints_isPure hp hpP).2.2.1
            r₁.val r₂.val eq₁₂ (.raw hq hqP v) obs P₁ Q₁)) :
    ProofObsTransports (.cong A B C f₁ f₂ g₁ g₂ p q) (.cong hp hq) hCongP v obs P₁ Q₂ := by
  cases q with
  | refl a b c =>
    rcases hStep.1 a b c rfl with ⟨hP12, hQ12, f₁', r₁, hG₁, hP⟩
    subst hP12; subst hQ12
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hP.1 w hw with ⟨fp, w', hOk, hw'⟩
      let fm := max f₁' fp
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      rw [evalNorm_fuel_mono (Nat.le_max_left f₁' fp) _ _ _ _ hG₁]
      exact evalProofObs_fuel_mono (Nat.le_max_right f₁' fp) _ _ _ _ _ true w hOk
    · rcases hP.2 w hw with ⟨fp, w', hOk, hw'⟩
      let fm := max f₁' fp
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      rw [evalNorm_fuel_mono (Nat.le_max_left f₁' fp) _ _ _ _ hG₁]
      exact evalProofObs_fuel_mono (Nat.le_max_right f₁' fp) _ _ _ _ _ false w hOk
  | sym _ _ _ _ _ | trans _ _ _ _ _ _ _ | cong _ _ _ _ _ _ _ _ _ | ass _ _ _ _ _ _ _
  | leftId _ _ _ | rightId _ _ _ | term _ _ _ | pi1Pi2 _ _ _ _ _
  | fib1 _ _ _ _ _ _ _ _ _ | fib2 _ _ _ _ _ _ _ _ _ | fibUnique _ _ _ _ _ _ _ _ _ _
  | curryEval _ _ _ _ _ | curryUnique _ _ _ _ _ _ _ | recZ _ _ _ | recS _ _ _
  | recUnique _ _ _ _ _ _ | chiComm _ _ _ _ | omegaFactor _ _ _ _ | chiUnique _ _ _ _ _ _ _
  | imIntro _ _ _ | imElim _ _ _ _ _ | imElimParam _ _ _ _ _ _ | imDescParamBeta _ _ _ _ _ _ _
  | diagElim _ _ _ _ _ _ | acNat _ _ _ _ =>
    rcases hStep.2 (fun a b c hc => by cases hc) with
      ⟨f₁', r₁, f₂', r₂, hG₁, hG₂, hP1, hTr2, hP2, hTr1⟩
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hP1.1 w hw with ⟨fp, wMid, hOkP, hwMid⟩
      rcases hTr2.1 wMid hwMid with ⟨ft, w', hOkT, hw'⟩
      let fm := max f₁' (max fp (max f₂' ft))
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      have hG₁' := evalNorm_fuel_mono (show f₁' ≤ fm from Nat.le_max_left _ _) _ _ _ _ hG₁
      have hP' := evalProofObs_fuel_mono (show fp ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ _ _ _ true w hOkP
      have hG₂' := evalNorm_fuel_mono (show f₂' ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _ _ _ _ hG₂
      have hT' := transportObsPt_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _ _ _ _ _ _ _ true wMid hOkT
      rw [hG₁']; dsimp only; rw [hP']; dsimp only; rw [hG₂']; exact hT'
    · rcases hP2.2 w hw with ⟨fp, wMid, hOkP, hwMid⟩
      rcases hTr1.2 wMid hwMid with ⟨ft, w', hOkT, hw'⟩
      let fm := max f₂' (max fp (max f₁' ft))
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      have hG₂' := evalNorm_fuel_mono (show f₂' ≤ fm from Nat.le_max_left _ _) _ _ _ _ hG₂
      have hP' := evalProofObs_fuel_mono (show fp ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ _ _ _ false w hOkP
      have hG₁' := evalNorm_fuel_mono (show f₁' ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _ _ _ _ hG₁
      have hT' := transportObsPt_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _ _ _ _ _ _ _ false wMid hOkT
      rw [hG₂']; dsimp only; rw [hP']; dsimp only; rw [hG₁']; exact hT'

theorem obsEqTransports_congr {Y : RawOb} {plan : ObsEq Y} {obs : OmegaObs Y}
    {P P' Q Q' : OmegaWit → Prop}
    (hP : ∀ w, P w ↔ P' w) (hQ : ∀ w, Q w ↔ Q' w)
    (h : ObsEqTransports plan obs P Q) :
    ObsEqTransports plan obs P' Q' := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases h.1 w ((hP w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (hQ w').mp hw'⟩
  · rcases h.2 w ((hQ w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (hP w').mp hw'⟩

theorem rbObsEqTransports_id {Y : RawOb} (y : RbEl Y) :
    rbObsEqTransports Y y y (.id Y) := by
  rw [rbObsEqTransports_eq]
  intro obs _ _
  exact ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩

theorem rbObsEqTransports_constTrue {P₁ : RbEl .omega} {w₀ : OmegaWit} (hw : P₁ w₀) :
    rbObsEqTransports .omega P₁ (fun wit => wit = .true) (.constTrue w₀) := by
  rw [rbObsEqTransports_eq]
  intro obs ctx _
  cases obs
  cases ctx
  exact ⟨fun _ _ => ⟨1, .true, rfl, rfl⟩, fun _ hwT => ⟨1, w₀, hwT ▸ rfl, hw⟩⟩

theorem rbObsEqTransports_sym {Y : RawOb} {y₁ y₂ : RbEl Y} {plan : ObsEq Y}
    (h : rbObsEqTransports Y y₁ y₂ plan) :
    rbObsEqTransports Y y₂ y₁ (.sym plan) := by
  rw [rbObsEqTransports_eq] at h ⊢
  intro obs ctx hCtx
  have hObs := h obs ctx hCtx
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hObs.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hObs.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_trans {Y : RawOb} {y₁ y₂ y₃ : RbEl Y} {p q : ObsEq Y}
    (h1 : rbObsEqTransports Y y₁ y₂ p)
    (h2 : rbObsEqTransports Y y₂ y₃ q) :
    rbObsEqTransports Y y₁ y₃ (.trans p q) := by
  rw [rbObsEqTransports_eq] at h1 h2 ⊢
  intro obs ctx hCtx
  have hO1 := h1 obs ctx hCtx
  have hO2 := h2 obs ctx hCtx
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hO1.1 w hw with ⟨f₁, wMid, hOk₁, hwMid⟩
    rcases hO2.1 wMid hwMid with ⟨f₂, w', hOk₂, hw'⟩
    refine ⟨max f₁ f₂ + 1, w', ?_, hw'⟩
    dsimp only [evalObsEq, bindEx]
    rw [evalObsEq_fuel_mono (Nat.le_max_left f₁ f₂) p obs true w hOk₁]
    exact evalObsEq_fuel_mono (Nat.le_max_right f₁ f₂) q obs true wMid hOk₂
  · rcases hO2.2 w hw with ⟨f₁, wMid, hOk₁, hwMid⟩
    rcases hO1.2 wMid hwMid with ⟨f₂, w', hOk₂, hw'⟩
    refine ⟨max f₁ f₂ + 1, w', ?_, hw'⟩
    dsimp only [evalObsEq, bindEx]
    rw [evalObsEq_fuel_mono (Nat.le_max_left f₁ f₂) q obs false w hOk₁]
    exact evalObsEq_fuel_mono (Nat.le_max_right f₁ f₂) p obs false wMid hOk₂

theorem rbObsEqTransports_raw {dom Y : RawOb} {lhs rhs vSyn : RawMor} {p : RawProof}
    (hp : WfProof p dom Y lhs rhs) (hpP : p.isPure = true) (v : NormVal dom vSyn)
    {y₁ y₂ : RbEl Y}
    (hProof : ∀ (obs : OmegaObs Y) (ctx : ObsCtx obs), rbObsCtxValid Y obs ctx →
      ProofObsTransports p hp hpP v obs (evalObs obs ctx y₁) (evalObs obs ctx y₂)) :
    rbObsEqTransports Y y₁ y₂ (.raw hp hpP v) := by
  rw [rbObsEqTransports_eq]
  intro obs ctx hCtx
  have hk := hProof obs ctx hCtx
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_cong {Y Z : RawOb} {f y₁Syn y₂Syn : RawMor}
    (hf : WfMor f Y Z) (hfP : f.isPure = true)
    (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
    (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y)
    {z₁ z₂ : RbEl Z}
    (hTr : ∀ (obs : OmegaObs Z) (ctx : ObsCtx obs), rbObsCtxValid Z obs ctx →
      TransportMorObs hf hfP v₁ v₂ eq plan obs (evalObs obs ctx z₁) (evalObs obs ctx z₂)) :
    rbObsEqTransports Z z₁ z₂ (.cong hf hfP v₁ v₂ eq plan) := by
  rw [rbObsEqTransports_eq]
  intro obs ctx hCtx
  have hk := hTr obs ctx hCtx
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_pi1 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
    (hPF : f.isPure = true) (hPG : g.isPure = true)
    {x₁ x₂ : RbEl (.fib X Y S f g)} {plan : ObsEq (.fib X Y S f g)}
    (h : rbObsEqTransports (.fib X Y S f g) x₁ x₂ plan) :
    rbObsEqTransports X x₁.1 x₂.1 (.pi1 hf hg hPX hPY hPS hPF hPG plan) := by
  rw [rbObsEqTransports_eq] at h ⊢
  intro obs ctx hCtx
  have hk := h (.pi1 hf hg hPX hPY hPS hPF hPG obs) (.pi1 ctx) (by rw [rbObsCtxValid_pi1]; exact hCtx)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
    (hPF : f.isPure = true) (hPG : g.isPure = true)
    {x₁ x₂ : RbEl (.fib X Y S f g)} {plan : ObsEq (.fib X Y S f g)}
    (h : rbObsEqTransports (.fib X Y S f g) x₁ x₂ plan) :
    rbObsEqTransports Y x₁.2 x₂.2 (.pi2 hf hg hPX hPY hPS hPF hPG plan) := by
  rw [rbObsEqTransports_eq] at h ⊢
  intro obs ctx hCtx
  have hk := h (.pi2 hf hg hPX hPY hPS hPF hPG obs) (.pi2 ctx) (by rw [rbObsCtxValid_pi2]; exact hCtx)
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_fibUnique {X Y S : RawOb} {f g : RawMor}
    {x₁ y₁ : RbEl X} {x₂ y₂ : RbEl Y} {p₁ : ObsEq X} {p₂ : ObsEq Y}
    (hp₁ : rbObsEqTransports X x₁ y₁ p₁) (hp₂ : rbObsEqTransports Y x₂ y₂ p₂) :
    rbObsEqTransports (.fib X Y S f g) (x₁, x₂) (y₁, y₂) (.fibUnique p₁ p₂) := by
  rw [rbObsEqTransports_eq] at hp₁ hp₂ ⊢
  intro obs ctx hCtx
  cases obs with
  | pi1 _ _ _ _ _ _ _ k =>
    cases ctx with
    | pi1 c =>
      rw [rbObsCtxValid_pi1] at hCtx
      have hk := hp₁ k c hCtx
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
        exact ⟨fuel + 1, w', hOk, hw'⟩
      · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
        exact ⟨fuel + 1, w', hOk, hw'⟩
  | pi2 _ _ _ _ _ _ _ k =>
    cases ctx with
    | pi2 c =>
      rw [rbObsCtxValid_pi2] at hCtx
      have hk := hp₂ k c hCtx
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
        exact ⟨fuel + 1, w', hOk, hw'⟩
      · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
        exact ⟨fuel + 1, w', hOk, hw'⟩

theorem rbObsEqTransports_top (y₁ y₂ : RbEl .top) (plan : ObsEq .top) :
    rbObsEqTransports .top y₁ y₂ plan := by
  rw [rbObsEqTransports_eq]
  intro obs _ _
  exact False.elim (omegaObs_top_absurd obs)

theorem rbObsEqTransports_nat (y₁ y₂ : RbEl .nat) (plan : ObsEq .nat) :
    rbObsEqTransports .nat y₁ y₂ plan := by
  rw [rbObsEqTransports_eq]
  intro obs _ _
  exact False.elim (omegaObs_nat_absurd obs)

theorem rbObsEqTransports_prodNatNat (y₁ y₂ : RbEl (rawProd .nat .nat))
    (plan : ObsEq (rawProd .nat .nat)) :
    rbObsEqTransports (rawProd .nat .nat) y₁ y₂ plan := by
  rw [rbObsEqTransports_eq]
  intro obs _ _
  exact False.elim (omegaObs_prod_nat_nat_absurd obs)

theorem transportMorObs_congr {Y Z : RawOb} {f : RawMor}
    {hf : WfMor f Y Z} {hfP : f.isPure = true}
    {y₁Syn y₂Syn : RawMor} {v₁ : NormVal Y y₁Syn} {v₂ : NormVal Y y₂Syn}
    {eq : RawEq .top Y y₁Syn y₂Syn} {plan : ObsEq Y} {obs : OmegaObs Z}
    {P₁ P₁' P₂ P₂' : OmegaWit → Prop}
    (h₁ : ∀ w, P₁ w ↔ P₁' w) (h₂ : ∀ w, P₂ w ↔ P₂' w)
    (h : TransportMorObs hf hfP v₁ v₂ eq plan obs P₁ P₂) :
    TransportMorObs hf hfP v₁ v₂ eq plan obs P₁' P₂' := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases h.1 w ((h₁ w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (h₂ w').mp hw'⟩
  · rcases h.2 w ((h₂ w).mpr hw) with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel, w', hOk, (h₁ w').mp hw'⟩

theorem transportMorObs_id {Y : RawOb} (hY : WfOb Y) (hYP : Y.isPure = true)
    {y₁Syn y₂Syn : RawMor} (v₁ : NormVal Y y₁Syn) (v₂ : NormVal Y y₂Syn)
    (eq : RawEq .top Y y₁Syn y₂Syn) (plan : ObsEq Y) (obs : OmegaObs Y)
    {P₁ P₂ : OmegaWit → Prop}
    (hEq : ObsEqTransports plan obs P₁ P₂) :
    TransportMorObs (.id hY) hYP v₁ v₂ eq plan obs P₁ P₂ := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hEq.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hEq.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem transportMorObs_pi1 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi1 X Y S f g).isPure = true)
    {y₁Syn y₂Syn : RawMor} (v₁ : NormVal (.fib X Y S f g) y₁Syn)
    (v₂ : NormVal (.fib X Y S f g) y₂Syn)
    (eq : RawEq .top (.fib X Y S f g) y₁Syn y₂Syn) (plan : ObsEq (.fib X Y S f g)) (obs : OmegaObs X)
    {P₁ P₂ : OmegaWit → Prop}
    (hEq : ∀ (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
      (hFP : f.isPure = true) (hGP : g.isPure = true),
      ObsEqTransports plan (.pi1 hf hg hPX hPY hPS hFP hGP obs) P₁ P₂) :
    TransportMorObs (.pi1 hf hg) hfP v₁ v₂ eq plan obs P₁ P₂ := by
  have h1 := bool_and_left' hfP
  have h2 := bool_and_left' h1
  have h3 := bool_and_left' h2
  have hX := bool_and_left' h3
  have hY := bool_and_right' h3
  have hS := bool_and_right' h2
  have hF := bool_and_right' h1
  have hG := bool_and_right' hfP
  have hk := hEq hX hY hS hF hG
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem transportMorObs_pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi2 X Y S f g).isPure = true)
    {y₁Syn y₂Syn : RawMor} (v₁ : NormVal (.fib X Y S f g) y₁Syn)
    (v₂ : NormVal (.fib X Y S f g) y₂Syn)
    (eq : RawEq .top (.fib X Y S f g) y₁Syn y₂Syn) (plan : ObsEq (.fib X Y S f g)) (obs : OmegaObs Y)
    {P₁ P₂ : OmegaWit → Prop}
    (hEq : ∀ (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPS : S.isPure = true)
      (hFP : f.isPure = true) (hGP : g.isPure = true),
      ObsEqTransports plan (.pi2 hf hg hPX hPY hPS hFP hGP obs) P₁ P₂) :
    TransportMorObs (.pi2 hf hg) hfP v₁ v₂ eq plan obs P₁ P₂ := by
  have h1 := bool_and_left' hfP
  have h2 := bool_and_left' h1
  have h3 := bool_and_left' h2
  have hX := bool_and_left' h3
  have hY := bool_and_right' h3
  have hS := bool_and_right' h2
  have hF := bool_and_right' h1
  have hG := bool_and_right' hfP
  have hk := hEq hX hY hS hF hG
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hk.1 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩
  · rcases hk.2 w hw with ⟨fuel, w', hOk, hw'⟩
    exact ⟨fuel + 1, w', hOk, hw'⟩

theorem transportMorObs_true {y₁Syn y₂Syn : RawMor} (v₁ : NormVal .top y₁Syn) (v₂ : NormVal .top y₂Syn)
    (eq : RawEq .top .top y₁Syn y₂Syn) (plan : ObsEq .top) (P : OmegaWit → Prop) :
    TransportMorObs .true rfl v₁ v₂ eq plan .done P P :=
  ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩

theorem rbRel_mkProdPairVal {A B : RawOb} (hA : WfOb A) (hB : WfOb B)
    (hAP : A.isPure = true) (hBP : B.isPure = true)
    {x₁ : RbEl A} {x₂ : RbEl B} {pt₁ : NormPt A} {pt₂ : NormPt B}
    (hx₁ : rbRel A x₁ pt₁) (hx₂ : rbRel B x₂ pt₂) :
    rbRel (rawProd A B) (x₁, x₂) ⟨_, mkProdPairVal hA hB hAP hBP pt₁.2 pt₂.2⟩ := by
  rw [rbRel.eq_def]
  exact ⟨hx₁, hx₂, fun obs _ _ => False.elim (omegaObs_top_absurd obs)⟩

theorem rbMor_omega_spec {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (hfP : (RawMor.omega X Y g mono).isPure = true)
    (hNone : asIdMor? g = none)
    {xF : RbEl (.fib Y .top .omega (.chi X Y g mono) .true)}
    {ptF : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)}
    (hxF : rbRel (.fib Y .top .omega (.chi X Y g mono) .true) xF ptF) :
    ∃ ex,
      extractChiOpt ptF = some ex ∧
      rbRel X (rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP xF ptF) ⟨ex.1, ex.2.1⟩ ∧
      rbObsEqTransports Y
        (rbMor g X Y hg (bool_and_right' (bool_and_left' hfP))
          (rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP xF ptF) ⟨ex.1, ex.2.1⟩)
        xF.1 ex.2.2.2 := by
  have hxWit := hxF
  rw [rbRel.eq_def] at hxWit
  rcases ptF with ⟨syn, v⟩
  cases v with
  | fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat =>
    let ptF'' : NormPt (.fib Y .top .omega (.chi X Y g mono) .true) :=
      ⟨syn, NormVal.fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat⟩
    have hComp := hxWit.2.2 .done .done (by simp)
    have hWitEx : ∃ fuelWit wit,
        extractFibOmegaWitness fuelWit 0 ptF''.2 = .ok wit ∧
        rbMor (.chi X Y g mono) Y .omega (.chi hg hm) hfP xF.1 (fibProj1Pt ptF'') wit := by
      cases compat with
      | none => exact False.elim hComp
      | proof _ _ _ _ _ _ hq hqP vz _ _ =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwChi⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwChi⟩
      | obs plan =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwChi⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwChi⟩
    rcases hWitEx with ⟨fuelWit, wit, hOkWit, hwChi⟩
    rw [rbMor.eq_def] at hwChi
    dsimp only at hwChi
    rcases hwChi with ⟨a, xSyn, vx, eqW, planW, hWit, hRelA, hEqW⟩
    subst hWit
    have hExt : extractChiOpt ptF'' = some ⟨xSyn, ⟨vx, eqW, planW⟩⟩ :=
      extractChiOpt_eq_some hOkWit (tryCastChiWit_self X Y g (fibProj1Syn ptF'') xSyn mono vx eqW planW)
    have hPredEx : ∃ a' : RbEl X,
        ∃ ex, extractChiOpt ptF'' = some ex ∧
          rbRel X a' ⟨ex.1, ex.2.1⟩ ∧
          rbObsEqTransports Y
            (rbMor g X Y hg (bool_and_right' (bool_and_left' hfP)) a' ⟨ex.1, ex.2.1⟩)
            xF.1 ex.2.2.2 :=
      ⟨a, ⟨xSyn, ⟨vx, eqW, planW⟩⟩, hExt, hRelA, hEqW⟩
    have hEps := Classical.epsilon_spec hPredEx
    have hRbMor : rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP xF ptF'' =
        Classical.epsilon (fun a' : RbEl X =>
          ∃ ex, extractChiOpt ptF'' = some ex ∧
            rbRel X a' ⟨ex.1, ex.2.1⟩ ∧
            rbObsEqTransports Y
              (rbMor g X Y hg (bool_and_right' (bool_and_left' hfP)) a' ⟨ex.1, ex.2.1⟩)
              xF.1 ex.2.2.2) := by
      rw [rbMor.eq_def]
      dsimp only
      rw [hNone]
    change ∃ ex, extractChiOpt ptF'' = some ex ∧ _
    rw [hRbMor]
    exact hEps

theorem rbMor_imDescParam_spec {P E B Z : RawOb} {pr body : RawMor} {hResp : RawProof}
    (_hP : WfOb P) (_hZ : WfOb Z) (hPr : WfMor pr E B) (_hBody : WfMor body (rawProd P E) Z)
    (_hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hfP : (RawMor.imDescParam P E B Z pr body hResp).isPure = true)
    {xPI : RbEl (rawProd P (rawImComp E B pr))}
    {ptPI : NormPt (rawProd P (rawImComp E B pr))}
    (hxPI : rbRel (rawProd P (rawImComp E B pr)) xPI ptPI) :
    ∃ ex,
      extractImOpt (fibProj2Pt ptPI) = some ex ∧
      let e := Classical.epsilon (fun e' : RbEl E =>
        ∃ ex',
          extractImOpt (fibProj2Pt ptPI) = some ex' ∧
          rbRel E e' ⟨ex'.1, ex'.2.1⟩ ∧
          rbObsEqTransports B
            (rbMor pr E B hPr (bool_and_right' (bool_and_left' (bool_and_left' hfP))) e' ⟨ex'.1, ex'.2.1⟩)
            xPI.2.1 ex'.2.2.2)
      rbRel E e ⟨ex.1, ex.2.1⟩ ∧
      rbObsEqTransports B
        (rbMor pr E B hPr (bool_and_right' (bool_and_left' (bool_and_left' hfP))) e ⟨ex.1, ex.2.1⟩)
        xPI.2.1 ex.2.2.2 := by
  have hx2 : rbRel (rawImComp E B pr) xPI.2 (fibProj2Pt ptPI) := by
    rw [rbRel.eq_def] at hxPI
    rcases ptPI with ⟨syn, v⟩
    cases v with
    | fib _ _ _ _ _ _ _ _ _ vp vim _ _ _ => exact hxPI.2.1
  have hxWit := hx2
  rw [rbRel.eq_def] at hxWit
  generalize hPtIEq : fibProj2Pt ptPI = ptI at hxWit ⊢
  rcases ptI with ⟨synI, vI⟩
  cases vI with
  | fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop q₁ q₂ compat =>
    let ptI'' : NormPt (rawImComp E B pr) :=
      ⟨synI, NormVal.fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop q₁ q₂ compat⟩
    have hComp := hxWit.2.2 .done .done (by simp)
    have hPrP : pr.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' hfP))
    have h4 := bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hfP)))
    have hBP : B.isPure = true := bool_and_right' h4
    have hEP : E.isPure = true := bool_and_right' (bool_and_left' h4)
    have hImP : (RawMor.im E B pr).isPure = true := bool_and_intro' (bool_and_intro' hEP hBP) hPrP
    have hWitEx : ∃ fuelWit wit,
        extractFibOmegaWitness fuelWit 0 ptI''.2 = .ok wit ∧
        rbMor (.im E B pr) B .omega (.im hPr) hImP xPI.2.1 (fibProj1Pt ptI'') wit := by
      cases compat with
      | none => exact False.elim hComp
      | proof _ _ _ _ _ _ hq hqP vz _ _ =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwIm⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwIm⟩
      | obs plan =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwIm⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwIm⟩
    rcases hWitEx with ⟨fuelWit, wit, hOkWit, hwIm⟩
    rw [rbMor.eq_def] at hwIm
    dsimp only at hwIm
    rcases hwIm with ⟨e, eSyn, ve, eqW, planW, hWit, hRelE, hEqW⟩
    subst hWit
    have hExt : extractImOpt ptI'' = some ⟨eSyn, ⟨ve, eqW, planW⟩⟩ :=
      extractImOpt_eq_some hOkWit (tryCastImWit_self E B pr (fibProj1Syn ptI'') eSyn ve eqW planW)
    have hPredEx : ∃ e' : RbEl E,
        ∃ ex', extractImOpt ptI'' = some ex' ∧
          rbRel E e' ⟨ex'.1, ex'.2.1⟩ ∧
          rbObsEqTransports B
            (rbMor pr E B hPr (bool_and_right' (bool_and_left' (bool_and_left' hfP))) e' ⟨ex'.1, ex'.2.1⟩)
            xPI.2.1 ex'.2.2.2 :=
      ⟨e, ⟨eSyn, ⟨ve, eqW, planW⟩⟩, hExt, hRelE, hEqW⟩
    exact Classical.epsilon_spec hPredEx

theorem rbMor_im_extract {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) (hfP : (RawMor.im E B pr).isPure = true)
    {xI : RbEl (rawImComp E B pr)} {ptI : NormPt (rawImComp E B pr)}
    (hxI : rbRel (rawImComp E B pr) xI ptI) :
    ∃ ex, ∃ e : RbEl E,
      extractImOpt ptI = some ex ∧
      rbRel E e ⟨ex.1, ex.2.1⟩ ∧
      rbObsEqTransports B (rbMor pr E B hPr (bool_and_right' hfP) e ⟨ex.1, ex.2.1⟩) xI.1 ex.2.2.2 := by
  have hxWit := hxI
  rw [rbRel.eq_def] at hxWit
  rcases ptI with ⟨synI, vI⟩
  cases vI with
  | fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop q₁ q₂ compat =>
    let ptI'' : NormPt (rawImComp E B pr) :=
      ⟨synI, NormVal.fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop q₁ q₂ compat⟩
    have hComp := hxWit.2.2 .done .done (by simp)
    have hWitEx : ∃ fuelWit wit,
        extractFibOmegaWitness fuelWit 0 ptI''.2 = .ok wit ∧
        rbMor (.im E B pr) B .omega (.im hPr) hfP xI.1 (fibProj1Pt ptI'') wit := by
      cases compat with
      | none => exact False.elim hComp
      | proof _ _ _ _ _ _ hq hqP vz _ _ =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwIm⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwIm⟩
      | obs plan =>
        rcases hComp.2 .true (by rw [rbMor]; rfl) with ⟨fuelWit, wit, hOkWit, hwIm⟩
        exact ⟨fuelWit + 1, wit, hOkWit, hwIm⟩
    rcases hWitEx with ⟨fuelWit, wit, hOkWit, hwIm⟩
    rw [rbMor.eq_def] at hwIm
    dsimp only at hwIm
    rcases hwIm with ⟨e, eSyn, ve, eqW, planW, hWit, hRelE, hEqW⟩
    subst hWit
    have hExt : extractImOpt ptI'' = some ⟨eSyn, ⟨ve, eqW, planW⟩⟩ :=
      extractImOpt_eq_some hOkWit (tryCastImWit_self E B pr (fibProj1Syn ptI'') eSyn ve eqW planW)
    exact ⟨⟨eSyn, ⟨ve, eqW, planW⟩⟩, e, hExt, hRelE, hEqW⟩

theorem evalNormOpt_id (X : RawOb) (hX : WfOb X) (hXP : (RawMor.id X).isPure = true)
    (pt : NormPt X) :
    evalNormOpt (.id X) (.id hX) hXP pt = some pt := by
  refine evalNormOpt_eq_some (fuel := 1) (res := ⟨pt.1, pt.2, reLeftId pt.2.wfSyn rfl hXP pt.2.pureSyn⟩) ?_
  dsimp only [evalNorm]
  rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
  rfl

theorem evalNormOpt_bang (X : RawOb) (hX : WfOb X) (hXP : (RawMor.bang X).isPure = true)
    (pt : NormPt X) :
    evalNormOpt (.bang X) (.bang hX) hXP pt = some ⟨.id .top, .top⟩ := by
  refine evalNormOpt_eq_some (fuel := 1)
    (res := ⟨.id .top, .top, reTerm (.comp (.bang hX) pt.2.wfSyn) (.id .top) rfl
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hXP) rfl) hXP) pt.2.pureSyn) rfl⟩) ?_
  dsimp only [evalNorm]
  rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
  rfl

theorem evalNormOpt_pi1 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi1 X Y S f g).isPure = true)
    (pt : NormPt (.fib X Y S f g)) :
    evalNormOpt (.pi1 X Y S f g) (.pi1 hf hg) hfP pt = some (fibProj1Pt pt) := by
  rcases pt with ⟨syn, v⟩
  cases v with
  | fib _ _ _ _ _ _ _ _ _ v₁ _ p₁ _ _ =>
    refine evalNormOpt_eq_some (fuel := 1) (res := ⟨_, v₁, p₁⟩) ?_
    dsimp only [evalNorm]
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
    rfl

theorem evalNormOpt_pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi2 X Y S f g).isPure = true)
    (pt : NormPt (.fib X Y S f g)) :
    evalNormOpt (.pi2 X Y S f g) (.pi2 hf hg) hfP pt = some (fibProj2Pt pt) := by
  rcases pt with ⟨syn, v⟩
  cases v with
  | fib _ _ _ _ _ _ _ _ _ _ v₂ _ p₂ _ =>
    refine evalNormOpt_eq_some (fuel := 1) (res := ⟨_, v₂, p₂⟩) ?_
    dsimp only [evalNorm]
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
    rfl

theorem evalNormOpt_curry {X Y Z : RawOb} {body : RawMor}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z) (hBody : WfMor body (rawProd Z X) Y)
    (hCurryP : (RawMor.curry X Y Z body).isPure = true) (pt : NormPt Z) :
    evalNormOpt (.curry X Y Z body) (.curry hX hY hZ hBody) hCurryP pt =
      some ⟨_, NormVal.exp hY hX hZ
        (bool_and_right' (bool_and_left' (bool_and_left' hCurryP)))
        (bool_and_left' (bool_and_left' (bool_and_left' hCurryP)))
        (bool_and_right' (bool_and_left' hCurryP))
        pt.2 body hBody (bool_and_right' hCurryP)⟩ := by
  have h1 := bool_and_left' hCurryP
  have h2 := bool_and_left' h1
  have hXP := bool_and_left' h2
  have hYP := bool_and_right' h2
  have hZP := bool_and_right' h1
  have hBP := bool_and_right' hCurryP
  let hCurryWf : WfMor (.curry X Y Z body) Z (.exp Y X) := .curry hX hY hZ hBody
  let ret : NormVal (.exp Y X) (.comp .top Z (.exp Y X) (.curry X Y Z body) pt.1) :=
    .exp hY hX hZ hYP hXP hZP pt.2 body hBody hBP
  refine evalNormOpt_eq_some (fuel := 1)
    (res := ⟨_, ret, reRefl (.comp hCurryWf pt.2.wfSyn) rfl (bool_and_intro' hYP hXP)
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hZP) (bool_and_intro' hYP hXP))
        hCurryP) pt.2.pureSyn)⟩) ?_
  dsimp only [evalNorm]
  rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
  rfl

theorem evalNormOpt_zero :
    evalNormOpt .zero .zero rfl ⟨.id .top, .top⟩ = some ⟨rawNumeral 0, .nat 0⟩ := by
  refine evalNormOpt_eq_some (fuel := 1) (res := ⟨rawNumeral 0, .nat 0, reRightId .zero rfl rfl rfl⟩) ?_
  dsimp only [evalNorm]
  rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
  rfl

theorem evalNormOpt_suc (n : Nat) :
    evalNormOpt .suc .suc rfl ⟨rawNumeral n, .nat n⟩ = some ⟨rawNumeral (n + 1), .nat (n + 1)⟩ := by
  let res : NormRes .nat .nat .suc (rawNumeral n) :=
    ⟨rawNumeral (n + 1), .nat (n + 1), reRefl (rawNumeral_wf (n + 1)) rfl rfl (rawNumeral_isPure (n + 1))⟩
  refine evalNormOpt_eq_some (f := .suc) (pt := ⟨rawNumeral n, .nat n⟩) (fuel := 1) (res := res) ?_
  dsimp only [evalNorm]
  rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
  rfl

theorem evalNorm_prod_fib_val {A B Z : RawOb} {u w : RawMor} {q : RawProof}
    (hw : WfMor (.fib A B .top Z (.bang A) (.bang B) u w q) Z (rawProd A B))
    (hfP : (RawMor.fib A B .top Z (.bang A) (.bang B) u w q).isPure = true)
    {fuel : Nat} {vSyn : RawMor} (v : NormVal Z vSyn)
    {res : NormRes Z (rawProd A B) (.fib A B .top Z (.bang A) (.bang B) u w q) vSyn}
    (hOk : evalNorm fuel 0 (.fib A B .top Z (.bang A) (.bang B) u w q) hw hfP v = .ok res) :
    ∃ (ru : NormRes Z A u vSyn) (rwM : NormRes Z B w vSyn),
      (⟨res.wSyn, res.val⟩ : NormPt (rawProd A B)) =
        ⟨rawPair .top A B ru.wSyn rwM.wSyn,
          mkProdPairVal (wfMor_obs (wfMor_fib_inv hw).2.2.2.2.1).2 (wfMor_obs (wfMor_fib_inv hw).2.2.2.2.2.1).2
            (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hfP))))))))
            (bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' hfP))))))))
            ru.val rwM.val⟩ := by
  cases fuel with
  | zero => cases hOk
  | succ f' =>
    dsimp only [evalNorm] at hOk
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)] at hOk
    dsimp only at hOk
    cases hU : evalNorm f' 0 u (wfMor_fib_inv hw).2.2.2.2.1
        (bool_and_right' (bool_and_left' (bool_and_left' hfP))) v with
    | error e => rw [hU] at hOk; cases hOk
    | ok ru =>
      rw [hU] at hOk
      dsimp only at hOk
      cases hW : evalNorm f' 0 w (wfMor_fib_inv hw).2.2.2.2.2.1
          (bool_and_right' (bool_and_left' hfP)) v with
      | error e => rw [hW] at hOk; cases hOk
      | ok rwM =>
        rw [hW] at hOk
        dsimp only at hOk
        rw [matchProdFibLegs?_prod] at hOk
        dsimp only at hOk
        cases (Except.ok.inj hOk)
        exact ⟨ru, rwM, rfl⟩

theorem evalNorm_prod_fib_pair {A B Z : RawOb} {u w : RawMor} {q : RawProof}
    (hw : WfMor (.fib A B .top Z (.bang A) (.bang B) u w q) Z (rawProd A B))
    (hfP : (RawMor.fib A B .top Z (.bang A) (.bang B) u w q).isPure = true)
    {fuel : Nat} {vSyn : RawMor} (v : NormVal Z vSyn)
    {res : NormRes Z (rawProd A B) (.fib A B .top Z (.bang A) (.bang B) u w q) vSyn}
    (hOk : evalNorm fuel 0 (.fib A B .top Z (.bang A) (.bang B) u w q) hw hfP v = .ok res) :
    ∃ (s₁ s₂ : RawMor) (v₁ : NormVal A s₁) (v₂ : NormVal B s₂)
      (hA : WfOb A) (hB : WfOb B) (hAP : A.isPure = true) (hBP : B.isPure = true),
      (⟨res.wSyn, res.val⟩ : NormPt (rawProd A B)) =
        ⟨rawPair .top A B s₁ s₂, mkProdPairVal hA hB hAP hBP v₁ v₂⟩ := by
  rcases evalNorm_prod_fib_val hw hfP v hOk with ⟨ru, rwM, hEq⟩
  exact ⟨ru.wSyn, rwM.wSyn, ru.val, rwM.val, _, _, _, _, hEq⟩

theorem evalNormOpt_prod_fib {A B Z : RawOb} {u w : RawMor} {q : RawProof}
    (hA : WfOb A) (hB : WfOb B) (hAP : A.isPure = true) (hBP : B.isPure = true)
    (hw : WfMor (.fib A B .top Z (.bang A) (.bang B) u w q) Z (rawProd A B))
    (hfP : (RawMor.fib A B .top Z (.bang A) (.bang B) u w q).isPure = true)
    {pt : NormPt Z} {ptU : NormPt A} {ptW : NormPt B}
    (huOk : evalNormOpt u (wfMor_fib_inv hw).2.2.2.2.1 (bool_and_right' (bool_and_left' (bool_and_left' hfP))) pt = some ptU)
    (hwOk : evalNormOpt w (wfMor_fib_inv hw).2.2.2.2.2.1 (bool_and_right' (bool_and_left' hfP)) pt = some ptW) :
    evalNormOpt (.fib A B .top Z (.bang A) (.bang B) u w q) hw hfP pt =
      some ⟨rawPair .top A B ptU.1 ptW.1, mkProdPairVal hA hB hAP hBP ptU.2 ptW.2⟩ := by
  rcases evalNormOpt_some_elim huOk with ⟨fu, ru, hEu, hPtU⟩
  rcases evalNormOpt_some_elim hwOk with ⟨fw, rwM, hEw, hPtW⟩
  let fm := max fu fw
  have hU' := evalNorm_fuel_mono (Nat.le_max_left fu fw) u _ _ pt.2 hEu
  have hW' := evalNorm_fuel_mono (Nat.le_max_right fu fw) w _ _ pt.2 hEw
  have hStep : ∃ res : NormRes Z (rawProd A B) (.fib A B .top Z (.bang A) (.bang B) u w q) pt.1,
      evalNorm (fm + 1) 0 (.fib A B .top Z (.bang A) (.bang B) u w q) hw hfP pt.2 = .ok res ∧
      (⟨res.wSyn, res.val⟩ : NormPt (rawProd A B)) =
        ⟨rawPair .top A B ru.wSyn rwM.wSyn, mkProdPairVal hA hB hAP hBP ru.val rwM.val⟩ := by
    dsimp only [evalNorm]
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
    dsimp only
    rw [hU', hW']
    dsimp only
    rw [matchProdFibLegs?_prod]
    exact ⟨_, rfl, rfl⟩
  rcases hStep with ⟨res, hResOk, hStepPt⟩
  rw [evalNormOpt_eq_some hResOk, hStepPt, hPtU, hPtW]

theorem evalNormOpt_comp_of_none {X Y Z : RawOb} {g h : RawMor}
    (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hgP : g.isPure = true) (hhP : h.isPure = true)
    (hCompP : (RawMor.comp X Y Z g h).isPure = true)
    (hNone : matchDivModFast? (.comp X Y Z g h) X Z = none)
    {pt : NormPt X} {ptY : NormPt Y} {ptZ : NormPt Z}
    (hhOk : evalNormOpt h hh hhP pt = some ptY)
    (hgOk : evalNormOpt g hg hgP ptY = some ptZ) :
    evalNormOpt (.comp X Y Z g h) (.comp hg hh) hCompP pt = some ptZ := by
  rcases evalNormOpt_some_elim hhOk with ⟨fh, rh, hEvalH, hPtY⟩
  rcases evalNormOpt_some_elim hgOk with ⟨fg, rg, hEvalG, hPtZ⟩
  subst hPtY
  let fm := max fh fg
  have hH' := evalNorm_fuel_mono (Nat.le_max_left fh fg) h hh hhP pt.2 hEvalH
  have hG' := evalNorm_fuel_mono (Nat.le_max_right fh fg) g hg hgP rh.val hEvalG
  have hStep : ∃ res : NormRes X Z (.comp X Y Z g h) pt.1,
      evalNorm (fm + 1) 0 (.comp X Y Z g h) (.comp hg hh) hCompP pt.2 = .ok res ∧
      (⟨res.wSyn, res.val⟩ : NormPt Z) = ⟨rg.wSyn, rg.val⟩ := by
    dsimp only [evalNorm]
    rw [hNone]; dsimp only
    rw [hH']; dsimp only
    rw [hG']; dsimp only
    exact ⟨_, rfl, rfl⟩
  rcases hStep with ⟨res, hOk, hPt⟩
  rw [evalNormOpt_eq_some hOk, hPt, hPtZ]

theorem normValTerm_prod_nat_nat {syn : RawMor} (v : NormVal (rawProd .nat .nat) syn) :
    NormValTerm (rawProd .nat .nat) v := by
  cases v with
  | fib _ _ _ _ _ _ _ _ _ v₁ v₂ _ _ _ =>
    cases v₁ with
    | nat _ =>
      cases v₂ with
      | nat _ => exact ⟨trivial, trivial⟩

theorem evalDivModSucc_terminates_rb (k d : Nat) :
    ∃ fuel res, evalDivModSucc fuel 0 k d = .ok res := by
  induction k with
  | zero =>
    cases hOut : evalDivModSucc 1 0 0 d with
    | error e => cases hOut
    | ok res => exact ⟨1, res, hOut⟩
  | succ k' ihK =>
    rcases ihK with ⟨f₁, resPrev, hPrev⟩
    let vIn := mkProdPairVal (rawProd_wf .nat .nat) .nat (rawProd_isPure .nat .nat rfl rfl) rfl resPrev.val (.nat d)
    have hTermIn : NormValTerm (rawProd (rawProd .nat .nat) .nat) vIn :=
      ⟨normValTerm_prod_nat_nat resPrev.val, trivial⟩
    rcases evalNorm_core_terminates divModStepBody.raw divModStepBody.wf divModStepBody_isPure rfl vIn hTermIn with
      ⟨f₂, resNext, hNext⟩
    let fm := f₁ + f₂
    have hPrev' := evalDivModSucc_fuel_mono (Nat.le_add_right f₁ f₂) hPrev
    have hNext' := evalNorm_fuel_mono (Nat.add_comm f₁ f₂ ▸ Nat.le_add_right f₂ f₁)
      divModStepBody.raw divModStepBody.wf divModStepBody_isPure vIn hNext
    cases hOut : evalDivModSucc (fm + 1) 0 (k' + 1) d with
    | error e =>
      dsimp only [evalDivModSucc] at hOut
      rw [hPrev'] at hOut; dsimp only at hOut; rw [hNext'] at hOut; cases hOut
    | ok res => exact ⟨fm + 1, res, hOut⟩

theorem evalDivModSucc_val_eq {fuel k d : Nat}
    {res : NormRes (rawProd .nat .nat) (rawProd .nat .nat) divModSucc.raw
      (rawPair .top .nat .nat (rawNumeral k) (rawNumeral d))}
    (h : evalDivModSucc fuel 0 k d = .ok res) :
    ∃ q r : Nat,
      (⟨res.wSyn, res.val⟩ : NormPt (rawProd .nat .nat)) =
        ⟨rawPair .top .nat .nat (rawNumeral q) (rawNumeral r),
          mkProdPairVal .nat .nat rfl rfl (.nat q) (.nat r)⟩ := by
  induction k generalizing fuel with
  | zero =>
    cases fuel with
    | zero => cases h
    | succ f' =>
      dsimp only [evalDivModSucc] at h
      cases (Except.ok.inj h)
      exact ⟨0, 0, rfl⟩
  | succ k' _ =>
    cases fuel with
    | zero => cases h
    | succ f' =>
      dsimp only [evalDivModSucc] at h
      cases hP : evalDivModSucc f' 0 k' d with
      | error e => rw [hP] at h; cases h
      | ok resPrev =>
        rw [hP] at h; dsimp only at h
        let vIn := mkProdPairVal (rawProd_wf .nat .nat) .nat (rawProd_isPure .nat .nat rfl rfl) rfl resPrev.val (.nat d)
        cases hN : evalNorm f' 0 divModStepBody.raw divModStepBody.wf divModStepBody_isPure vIn with
        | error e => rw [hN] at h; cases h
        | ok resNext =>
          rw [hN] at h; cases (Except.ok.inj h)
          change evalNorm f' 0 (.fib .nat .nat .top ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat).raw (.bang .nat) (.bang .nat) _ _ _)
            divModStepBody.wf divModStepBody_isPure vIn = .ok resNext at hN
          rcases evalNorm_prod_fib_pair divModStepBody.wf divModStepBody_isPure vIn hN with
            ⟨s₁, s₂, v₁, v₂, _, _, _, _, hEq⟩
          cases v₁ with
          | nat q =>
            cases v₂ with
            | nat r =>
              exact ⟨q, r, hEq⟩

theorem evalNorm_curry_val {X Y Z : RawOb} {body : RawMor}
    (hw : WfMor (.curry X Y Z body) Z (.exp Y X))
    (hCurryP : (RawMor.curry X Y Z body).isPure = true)
    {fuel : Nat} {vSyn : RawMor} (v : NormVal Z vSyn)
    {res : NormRes Z (.exp Y X) (.curry X Y Z body) vSyn}
    (hOk : evalNorm fuel 0 (.curry X Y Z body) hw hCurryP v = .ok res) :
    ∃ (hY : WfOb Y) (hX : WfOb X) (hZ : WfOb Z)
      (hPY : Y.isPure = true) (hPX : X.isPure = true) (hPZ : Z.isPure = true)
      (hBody : WfMor body (rawProd Z X) Y) (hPBody : body.isPure = true),
      (⟨res.wSyn, res.val⟩ : NormPt (.exp Y X)) =
        ⟨.comp .top Z (.exp Y X) (.curry X Y Z body) vSyn,
          NormVal.exp hY hX hZ hPY hPX hPZ v body hBody hPBody⟩ := by
  cases fuel with
  | zero => cases hOk
  | succ f' =>
    dsimp only [evalNorm] at hOk
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)] at hOk
    cases (Except.ok.inj hOk)
    exact ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem evalNatRec_divModSuccCurried_shape (fNat k : Nat)
    {hz hs hX hzP hsP}
    {resNat : NormRes .nat (.exp (rawProd .nat .nat) .nat)
      divModSuccCurried.raw (rawNumeral k)}
    (h : evalNatRec fNat 0 (.exp (rawProd .nat .nat) .nat)
      (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))).raw
      (Mor.curry divModSuccBody).raw hz hs hX hzP hsP k = .ok resNat) :
    (∃ (hY : WfOb (rawProd .nat .nat)) (hX' : WfOb .nat) (hZ : WfOb .top)
      (hPY : (rawProd .nat .nat).isPure = true) (hPX : (RawOb.nat).isPure = true) (hPZ : (RawOb.top).isPure = true)
      (hWfB : _) (hPB : _),
      (⟨resNat.wSyn, resNat.val⟩ : NormPt (.exp (rawProd .nat .nat) .nat)) =
        ⟨_, NormVal.exp hY hX' hZ hPY hPX hPZ .top
          (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw hWfB hPB⟩) ∨
    (∃ envSyn : RawMor, ∃ (hEnv : WfOb (.exp (rawProd .nat .nat) .nat))
      (hPEnv : (RawOb.exp (rawProd .nat .nat) .nat).isPure = true)
      (envVal : NormVal (.exp (rawProd .nat .nat) .nat) envSyn)
      (hY : WfOb (rawProd .nat .nat)) (hX' : WfOb .nat)
      (hPY : (rawProd .nat .nat).isPure = true) (hPX : (RawOb.nat).isPure = true) (hWfB : _) (hPB : _),
      (⟨resNat.wSyn, resNat.val⟩ : NormPt (.exp (rawProd .nat .nat) .nat)) =
        ⟨_, NormVal.exp hY hX' hEnv hPY hPX hPEnv envVal
          divModSuccBody.raw hWfB hPB⟩) := by
  cases fNat with
  | zero => cases h
  | succ f' =>
    cases k with
    | zero =>
      dsimp only [evalNatRec] at h
      cases hZ : evalNorm f' 0
          (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))).raw hz hzP .top with
      | error e => rw [hZ] at h; cases h
      | ok resZ =>
        rw [hZ] at h; cases (Except.ok.inj h)
        rcases evalNorm_curry_val hz hzP .top hZ with
          ⟨hY, hX', hZ', hPY, hPX, hPZ, hWfB, hPB, hPtZ⟩
        exact Or.inl ⟨hY, hX', hZ', hPY, hPX, hPZ, hWfB, hPB, hPtZ⟩
    | succ k' =>
      dsimp only [evalNatRec] at h
      cases hK : evalNatRec f' 0 (.exp (rawProd .nat .nat) .nat)
          (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))).raw
          (Mor.curry divModSuccBody).raw hz hs hX hzP hsP k' with
      | error e => rw [hK] at h; cases h
      | ok resK =>
        rw [hK] at h; dsimp only at h
        cases hS : evalNorm f' 0 (Mor.curry divModSuccBody).raw hs hsP resK.val with
        | error e => rw [hS] at h; cases h
        | ok resNext =>
          rw [hS] at h; cases (Except.ok.inj h)
          rcases evalNorm_curry_val hs hsP resK.val hS with
            ⟨hY, hX', hZ', hPY, hPX, hPZ, hWfB, hPB, hPtS⟩
          exact Or.inr ⟨_, hZ', hPZ, resK.val, hY, hX', hPY, hPX, hWfB, hPB, hPtS⟩

theorem evalNormOpt_eval_exp {X Y envOb : RawOb} {envSyn vaSyn body : RawMor}
    (hX : WfOb X) (hY : WfOb Y) (hEnv : WfOb envOb)
    (hPX : X.isPure = true) (hPY : Y.isPure = true) (hPEnv : envOb.isPure = true)
    (hBody : WfMor body (rawProd envOb X) Y) (hPBody : body.isPure = true)
    (envVal : NormVal envOb envSyn) (va : NormVal X vaSyn) {ptOut : NormPt Y}
    (hEvalOk : evalNormOpt (.eval X Y) (.eval hX hY) (bool_and_intro' hPX hPY)
      ⟨_, mkProdPairVal (.exp hY hX) hX (bool_and_intro' hPY hPX) hPX
        (.exp hY hX hEnv hPY hPX hPEnv envVal body hBody hPBody) va⟩ = some ptOut) :
    evalNormOpt body hBody hPBody ⟨_, mkProdPairVal hEnv hX hPEnv hPX envVal va⟩ = some ptOut := by
  rcases evalNormOpt_some_elim hEvalOk with ⟨f, res, hEv, hPt⟩
  cases f with
  | zero => cases hEv
  | succ f' =>
    have ⟨g, hGpt, hGeq⟩ :
        ∃ g : NormRes (rawProd envOb X) Y body (rawPair .top envOb X envSyn vaSyn) →
              NormRes (rawProd (.exp Y X) X) Y (.eval X Y)
                (rawPair .top (.exp Y X) X
                  (.comp .top envOb (.exp Y X) (.curry X Y envOb body) envSyn) vaSyn),
          (∀ r, (⟨(g r).wSyn, (g r).val⟩ : NormPt Y) = ⟨r.wSyn, r.val⟩) ∧
          evalNorm (f' + 1) 0 (.eval X Y) (.eval hX hY) (bool_and_intro' hPX hPY)
            (mkProdPairVal (.exp hY hX) hX (bool_and_intro' hPY hPX) hPX
              (.exp hY hX hEnv hPY hPX hPEnv envVal body hBody hPBody) va) =
          mapNormRes g
            (evalNorm f' 0 body hBody hPBody (mkProdPairVal hEnv hX hPEnv hPX envVal va)) :=
      ⟨_, fun _ => rfl, by
        dsimp only [evalNorm]
        rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)]
        rfl⟩
    rw [hGeq] at hEv
    cases hB : evalNorm f' 0 body hBody hPBody (mkProdPairVal hEnv hX hPEnv hPX envVal va) with
    | error e => rw [hB] at hEv; cases hEv
    | ok rBody =>
      rw [hB] at hEv; cases (Except.ok.inj hEv)
      rw [hPt, hGpt rBody]
      exact evalNormOpt_eq_some hB

theorem evalNorm_divModZeroBody {f : Nat} {envSyn : RawMor}
    (v : NormVal (rawProd .top .nat) envSyn)
    (hw : WfMor (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw
      (rawProd .top .nat) (rawProd .nat .nat))
    (hP : (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw.isPure = true)
    {res : NormRes (rawProd .top .nat) (rawProd .nat .nat)
      (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw envSyn}
    (hOk : evalNorm f 0 (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw hw hP v = .ok res) :
    ∃ q r : Nat,
      (⟨res.wSyn, res.val⟩ : NormPt (rawProd .nat .nat)) =
        ⟨rawPair .top .nat .nat (rawNumeral q) (rawNumeral r),
          mkProdPairVal .nat .nat rfl rfl (.nat q) (.nat r)⟩ := by
  have hPairOk := evalNormOpt_prod_fib .nat .nat rfl rfl (rawPair_wf .zero .zero)
    (rawPair_isPure .top .nat .nat .zero .zero rfl rfl rfl rfl rfl)
    evalNormOpt_zero evalNormOpt_zero
  have hCompOk := evalNormOpt_comp_of_none (rawPair_wf .zero .zero) (.bang (rawProd_wf .top .nat))
    (rawPair_isPure .top .nat .nat .zero .zero rfl rfl rfl rfl rfl) rfl hP
    (matchDivModFast?_none_of_dom_ne (by intro c; cases c))
    (evalNormOpt_bang (rawProd .top .nat) (rawProd_wf .top .nat) rfl ⟨envSyn, v⟩) hPairOk
  have hSelfOk : evalNormOpt
      (.comp (rawProd .top .nat) .top (rawProd .nat .nat)
        (rawPair .top .nat .nat .zero .zero) (.bang (rawProd .top .nat)))
      (.comp (rawPair_wf .zero .zero) (.bang (rawProd_wf .top .nat))) hP ⟨envSyn, v⟩ =
      some ⟨res.wSyn, res.val⟩ :=
    evalNormOpt_eq_some (f := (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw) (hw := hw) hOk
  rw [hSelfOk] at hCompOk
  exact ⟨0, 0, Option.some.inj hCompOk⟩

theorem evalNorm_divModSucc_slow_eq
    {mid : RawOb} {g h : RawMor}
    (hEqDm : RawMor.comp (rawProd .nat .nat) mid (rawProd .nat .nat) g h = divModSucc.raw)
    (hg : WfMor g mid (rawProd .nat .nat)) (hh : WfMor h (rawProd .nat .nat) mid)
    (hgP : g.isPure = true) (hhP : h.isPure = true)
    {pt : NormPt (rawProd .nat .nat)} {ptY : NormPt mid} {ptZ : NormPt (rawProd .nat .nat)}
    (hhOk : evalNormOpt h hh hhP pt = some ptY)
    (hgOk : evalNormOpt g hg hgP ptY = some ptZ) :
    ∃ q r : Nat,
      ptZ =
        ⟨rawPair .top .nat .nat (rawNumeral q) (rawNumeral r),
          mkProdPairVal .nat .nat rfl rfl (.nat q) (.nat r)⟩ := by
  rcases (by rfl : divModSucc.raw =
      RawMor.comp (rawProd .nat .nat) (rawProd (.exp (rawProd .nat .nat) .nat) .nat) (rawProd .nat .nat)
        (.eval .nat (rawProd .nat .nat))
        (rawPair (rawProd .nat .nat) (.exp (rawProd .nat .nat) .nat) .nat
          (.comp (rawProd .nat .nat) .nat (.exp (rawProd .nat .nat) .nat) divModSuccCurried.raw
            (.pi1 .nat .nat .top (.bang .nat) (.bang .nat)))
          (.pi2 .nat .nat .top (.bang .nat) (.bang .nat)))) ▸ hEqDm |> RawMor.comp.inj with
    ⟨_, hMidEq, _, hGEq, hHEq⟩
  subst hMidEq hGEq hHEq
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP v₁ v₂ p₁ p₂ compat =>
    cases v₁ with
    | nat k =>
      cases v₂ with
      | nat d =>
        let vPair : NormVal (rawProd .nat .nat) vSyn :=
          NormVal.fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP (.nat k) (.nat d) p₁ p₂ compat
        have hCurPure : divModSuccCurried.raw.isPure = true := rfl
        have hCurCore : isCoreReadbackMor divModSuccCurried.raw = true := rfl
        rcases evalNorm_core_terminates divModSuccCurried.raw divModSuccCurried.wf hCurPure hCurCore (.nat k) trivial with
          ⟨fCur, rCur, hCurOk⟩
        have hShape :
            (∃ (hY : WfOb (rawProd .nat .nat)) (hX' : WfOb .nat) (hZ : WfOb .top)
              (hPY : (rawProd .nat .nat).isPure = true) (hPX : (RawOb.nat).isPure = true) (hPZ : (RawOb.top).isPure = true)
              (hWfB : _) (hPB : _),
              (⟨rCur.wSyn, rCur.val⟩ : NormPt (.exp (rawProd .nat .nat) .nat)) =
                ⟨_, NormVal.exp hY hX' hZ hPY hPX hPZ .top
                  (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat)).raw hWfB hPB⟩) ∨
            (∃ envSyn : RawMor, ∃ (hEnv : WfOb (.exp (rawProd .nat .nat) .nat))
              (hPEnv : (RawOb.exp (rawProd .nat .nat) .nat).isPure = true)
              (envVal : NormVal (.exp (rawProd .nat .nat) .nat) envSyn)
              (hY : WfOb (rawProd .nat .nat)) (hX' : WfOb .nat)
              (hPY : (rawProd .nat .nat).isPure = true) (hPX : (RawOb.nat).isPure = true) (hWfB : _) (hPB : _),
              (⟨rCur.wSyn, rCur.val⟩ : NormPt (.exp (rawProd .nat .nat) .nat)) =
                ⟨_, NormVal.exp hY hX' hEnv hPY hPX hPEnv envVal
                  divModSuccBody.raw hWfB hPB⟩) := by
          cases fCur with
          | zero => cases hCurOk
          | succ fCur' =>
            have hCurOk' : evalNorm (fCur' + 1) 0
                (.natRec (.exp (rawProd .nat .nat) .nat)
                  (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))).raw
                  (Mor.curry divModSuccBody).raw)
                divModSuccCurried.wf hCurPure (.nat k) = .ok rCur := hCurOk
            dsimp only [evalNorm] at hCurOk'
            rw [matchDivModFast?_none_of_cod_ne (by intro c; cases c)] at hCurOk'
            dsimp only at hCurOk'
            cases hRec : evalNatRec fCur' 0 (.exp (rawProd .nat .nat) .nat)
                (Mor.curry (Mor.pair Mor.zero Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))).raw
                (Mor.curry divModSuccBody).raw _ _ rfl _ _ k with
            | error e => rw [hRec] at hCurOk'; cases hCurOk'
            | ok resRec =>
              rw [hRec] at hCurOk'; cases (Except.ok.inj hCurOk')
              exact evalNatRec_divModSuccCurried_shape fCur' k hRec
        have hCurOpt : evalNormOpt divModSuccCurried.raw
            (divModSuccCurried.wf : WfMor divModSuccCurried.raw .nat (.exp (rawProd .nat .nat) .nat))
            hCurPure ⟨rawNumeral k, .nat k⟩ =
            some (⟨rCur.wSyn, rCur.val⟩ : NormPt (.exp (rawProd .nat .nat) .nat)) :=
          evalNormOpt_eq_some (pt := ⟨rawNumeral k, .nat k⟩) hCurOk
        have hExpOb : WfOb (.exp (rawProd .nat .nat) .nat) := .exp (rawProd_wf .nat .nat) .nat
        have hExpP : (RawOb.exp (rawProd .nat .nat) .nat).isPure = true := rfl
        have hNNP : (rawProd .nat .nat).isPure = true := rfl
        rcases hShape with
          ⟨hY, hX', hZ, hPY, hPX, hPZ, hWfB, hPB, hValZ⟩ |
          ⟨envSyn, hEnv, hPEnv, envVal, hY, hX', hPY, hPX, hWfB, hPB, hValS⟩
        · rw [hValZ] at hCurOpt
          have hU1 := evalNormOpt_comp_of_none divModSuccCurried.wf (.pi1 (.bang .nat) (.bang .nat)) hCurPure hNNP
            (bool_and_right' (bool_and_left' (bool_and_left' hhP)))
            (matchDivModFast?_none_of_cod_ne (by intro c; cases c))
            (evalNormOpt_pi1 (.bang .nat) (.bang .nat) hNNP ⟨vSyn, vPair⟩)
            hCurOpt
          have hU2 := evalNormOpt_pi2 (.bang .nat) (.bang .nat) hNNP ⟨vSyn, vPair⟩
          have hHOk := evalNormOpt_prod_fib hExpOb .nat hExpP rfl hh hhP hU1 hU2
          rw [hhOk] at hHOk
          rw [Option.some.inj hHOk] at hgOk
          have hBodyOk := evalNormOpt_eval_exp .nat (rawProd_wf .nat .nat) hZ rfl rfl hPZ hWfB hPB .top (.nat d) hgOk
          rcases evalNormOpt_some_elim hBodyOk with ⟨fB, rB, hEvalB, hPtB⟩
          rw [hPtB]
          exact evalNorm_divModZeroBody (.nat d |> mkProdPairVal hZ .nat hPZ rfl .top) hWfB hPB hEvalB
        · rw [hValS] at hCurOpt
          have hU1 := evalNormOpt_comp_of_none divModSuccCurried.wf (.pi1 (.bang .nat) (.bang .nat)) hCurPure hNNP
            (bool_and_right' (bool_and_left' (bool_and_left' hhP)))
            (matchDivModFast?_none_of_cod_ne (by intro c; cases c))
            (evalNormOpt_pi1 (.bang .nat) (.bang .nat) hNNP ⟨vSyn, vPair⟩)
            hCurOpt
          have hU2 := evalNormOpt_pi2 (.bang .nat) (.bang .nat) hNNP ⟨vSyn, vPair⟩
          have hHOk := evalNormOpt_prod_fib hExpOb .nat hExpP rfl hh hhP hU1 hU2
          rw [hhOk] at hHOk
          rw [Option.some.inj hHOk] at hgOk
          have hBodyOk := evalNormOpt_eval_exp .nat (rawProd_wf .nat .nat) hEnv rfl rfl hPEnv hWfB hPB envVal (.nat d) hgOk
          rcases evalNormOpt_some_elim hBodyOk with ⟨fB, rB, hEvalB, hPtB⟩
          let hWfB' :
              WfMor (.fib .nat .nat .top (((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) ×ₜ Ob.nat).raw
                (.bang .nat) (.bang .nat) _ _ _)
                (((Ob.nat ×ₜ Ob.nat) ^ₜ Ob.nat) ×ₜ Ob.nat).raw (rawProd .nat .nat) := hWfB
          change evalNorm fB 0 _ hWfB' hPB _ = .ok rB at hEvalB
          rcases evalNorm_prod_fib_pair hWfB' hPB _ hEvalB with ⟨s₁, s₂, v₁, v₂, _, _, _, _, hEq⟩
          cases v₁ with
          | nat q =>
            cases v₂ with
            | nat r => exact ⟨q, r, hPtB.trans hEq⟩

theorem prod_pair_eq_of_rawEq {q₁ r₁ q₂ r₂ : Nat}
    (eq : RawEq .top (rawProd .nat .nat)
      (rawPair .top .nat .nat (rawNumeral q₁) (rawNumeral r₁))
      (rawPair .top .nat .nat (rawNumeral q₂) (rawNumeral r₂))) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hPi1 : WfMor (.pi1 .nat .nat .top (.bang .nat) (.bang .nat)) (rawProd .nat .nat) .nat :=
    .pi1 (.bang .nat) (.bang .nat)
  have hPi2 : WfMor (.pi2 .nat .nat .top (.bang .nat) (.bang .nat)) (rawProd .nat .nat) .nat :=
    .pi2 (.bang .nat) (.bang .nat)
  have eqQ : RawEq .top .nat (rawNumeral q₁) (rawNumeral q₂) :=
    reTrans
      (reSym (rePair1 (rawNumeral_wf q₁) (rawNumeral_wf r₁) rfl rfl rfl (rawNumeral_isPure q₁) (rawNumeral_isPure r₁)))
      (reTrans (reCongR hPi1 rfl rfl rfl eq)
        (rePair1 (rawNumeral_wf q₂) (rawNumeral_wf r₂) rfl rfl rfl (rawNumeral_isPure q₂) (rawNumeral_isPure r₂)))
  have eqR : RawEq .top .nat (rawNumeral r₁) (rawNumeral r₂) :=
    reTrans
      (reSym (rePair2 (rawNumeral_wf q₁) (rawNumeral_wf r₁) rfl rfl rfl (rawNumeral_isPure q₁) (rawNumeral_isPure r₁)))
      (reTrans (reCongR hPi2 rfl rfl rfl eq)
        (rePair2 (rawNumeral_wf q₂) (rawNumeral_wf r₂) rfl rfl rfl (rawNumeral_isPure q₂) (rawNumeral_isPure r₂)))
  exact ⟨rawEq_numeral_eq eqQ, rawEq_numeral_eq eqR⟩

theorem castNormRes_pt {dom dom' cod cod' : RawOb} {f f' vSyn : RawMor}
    (hd : dom = dom') (hc : cod = cod') (hf : f = f')
    (r : NormRes dom' cod' f' vSyn) :
    (⟨(castNormRes hd hc hf r).wSyn, (castNormRes hd hc hf r).val⟩ : NormPt cod) =
      hc ▸ (⟨r.wSyn, r.val⟩ : NormPt cod') := by
  cases hd; cases hc; cases hf; rfl

theorem evalNormOpt_comp_eq {X Y Z : RawOb} {g h : RawMor}
    (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hgP : g.isPure = true) (hhP : h.isPure = true)
    (hCompP : (RawMor.comp X Y Z g h).isPure = true)
    {pt : NormPt X} {ptY : NormPt Y} {ptZ : NormPt Z}
    (hhOk : evalNormOpt h hh hhP pt = some ptY)
    (hgOk : evalNormOpt g hg hgP ptY = some ptZ) :
    evalNormOpt (.comp X Y Z g h) (.comp hg hh) hCompP pt = some ptZ := by
  cases hDm : matchDivModFast? (.comp X Y Z g h) X Z with
  | none =>
    exact evalNormOpt_comp_of_none hg hh hgP hhP hCompP hDm hhOk hgOk
  | some p =>
    rcases p with ⟨⟨hX, hZ, hEq⟩⟩
    subst hX hZ
    rcases evalNorm_divModSucc_slow_eq hEq hg hh hgP hhP hhOk hgOk with
      ⟨q₂, r₂, hPtSlow⟩
    rcases evalNormOpt_some_elim hhOk with ⟨f₁, rh, hEvalH, hPtY⟩
    rcases evalNormOpt_some_elim hgOk with ⟨f₂, rg, hEvalG, hPtZ⟩
    subst hPtY
    rw [hPtZ] at hPtSlow
    have hXOb : (rawProd .nat .nat).isPure = true := rfl
    have hYOb : Y.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' hCompP)))
    rcases pt with ⟨vSyn, v⟩
    have eqSlow : RawEq .top (rawProd .nat .nat)
        (.comp .top (rawProd .nat .nat) (rawProd .nat .nat) (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h) vSyn)
        rg.wSyn :=
      reTrans (reAss hg hh v.wfSyn rfl hXOb hYOb hXOb hgP hhP v.pureSyn)
        (reTrans (reCongR hg hYOb hXOb hgP rh.eq) rg.eq)
    cases v with
    | fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP v₁ v₂ p₁ p₂ compat =>
      cases v₁ with
      | nat k =>
        cases v₂ with
        | nat d =>
          rcases evalDivModSucc_terminates_rb k d with ⟨fDiv, resDiv, hDivOk⟩
          let vPair : NormVal (rawProd .nat .nat) vSyn :=
            NormVal.fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP (.nat k) (.nat d) p₁ p₂ compat
          have hFastEval : ∃ resFast : NormRes (rawProd .nat .nat) (rawProd .nat .nat)
              (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h) vSyn,
              evalNorm (fDiv + 1) 0 (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h)
                (.comp hg hh) hCompP vPair = .ok resFast ∧
              (⟨resFast.wSyn, resFast.val⟩ : NormPt (rawProd .nat .nat)) = ⟨resDiv.wSyn, resDiv.val⟩ := by
            have hStepMatch :
                evalNorm (fDiv + 1) 0 (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h) (.comp hg hh) hCompP
                  (NormVal.fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP (.nat k) (.nat d) p₁ p₂ compat) =
                match evalDivModSucc fDiv 0 k d with
                | .error e => .error e
                | .ok rD =>
                  .ok (castNormRes rfl rfl hEq (mkDivModFastRes
                    (NormVal.fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP (.nat k) (.nat d) p₁ p₂ compat)
                    p₁ p₂ rD)) := by
              dsimp only [evalNorm]
              rw [hDm]
              rfl
            change evalNorm (fDiv + 1) 0 _ (.comp hg hh) hCompP
                (NormVal.fib hf0 hg0 hPA hPB hPS hPF0 hPG0 hSynWf hSynP (.nat k) (.nat d) p₁ p₂ compat) = _ at *
            rw [hStepMatch, hDivOk]
            exact ⟨_, rfl, castNormRes_pt rfl rfl hEq _⟩
          rcases hFastEval with ⟨resFast, hFastOk, hFastPt⟩
          have hFastEq : evalNormOpt (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h)
              (.comp hg hh) hCompP ⟨vSyn, vPair⟩ = some ⟨resDiv.wSyn, resDiv.val⟩ := by
            rw [evalNormOpt_eq_some (pt := ⟨vSyn, vPair⟩) hFastOk, hFastPt]
          rcases evalDivModSucc_val_eq hDivOk with ⟨q₁, r₁, hPtFast⟩
          have hW₁ : resFast.wSyn = rawPair .top .nat .nat (rawNumeral q₁) (rawNumeral r₁) := by
            have := congrArg Sigma.fst hFastPt
            exact this.trans (congrArg Sigma.fst hPtFast)
          have hW₂ : rg.wSyn = rawPair .top .nat .nat (rawNumeral q₂) (rawNumeral r₂) :=
            congrArg Sigma.fst hPtSlow
          have eqFastSlow : RawEq .top (rawProd .nat .nat)
              (rawPair .top .nat .nat (rawNumeral q₁) (rawNumeral r₁))
              (rawPair .top .nat .nat (rawNumeral q₂) (rawNumeral r₂)) :=
            castRawEq hW₁ hW₂ (reTrans (reSym resFast.eq) eqSlow)
          rcases prod_pair_eq_of_rawEq eqFastSlow with ⟨hqEq, hrEq⟩
          have hPtsEq : (⟨resDiv.wSyn, resDiv.val⟩ : NormPt (rawProd .nat .nat)) = ⟨rg.wSyn, rg.val⟩ := by
            rw [hPtFast, hPtSlow, hqEq, hrEq]
          change evalNormOpt (.comp (rawProd .nat .nat) Y (rawProd .nat .nat) g h)
              (.comp hg hh) hCompP ⟨vSyn, vPair⟩ = some ptZ
          rw [hFastEq, hPtsEq, hPtZ]

theorem evalNormOpt_rawProdMap_id_pi1 {P E B : RawOb} {pr : RawMor}
    (hP : WfOb P) (hE : WfOb E) (hB : WfOb B) (hPr : WfMor pr E B)
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    {vpSyn vkSyn ve₁Syn ve₂Syn : RawMor}
    (vp : NormVal P vpSyn) (ve₁ : NormVal E ve₁Syn) (ve₂ : NormVal E ve₂Syn)
    (p₁ : RawEq .top E (.comp .top (.fib E E B pr pr) E (.pi1 E E B pr pr) vkSyn) ve₁Syn)
    (p₂ : RawEq .top E (.comp .top (.fib E E B pr pr) E (.pi2 E E B pr pr) vkSyn) ve₂Syn)
    (hVkWf : WfMor vkSyn .top (.fib E E B pr pr)) (hVkP : vkSyn.isPure = true)
    (compat : FibCompat E E B pr pr ve₁Syn ve₂Syn) :
    let hK := WfOb.fib hE hE hB hPr hPr
    let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
    let vK : NormVal (.fib E E B pr pr) vkSyn :=
      .fib hPr hPr hEP hEP hBP hPrP hPrP hVkWf hVkP ve₁ ve₂ p₁ p₂ compat
    let vPK : NormVal (rawProd P (.fib E E B pr pr)) (rawPair .top P (.fib E E B pr pr) vpSyn vkSyn) :=
      mkProdPairVal hP hK hPP hKP vp vK
    let hwPm : WfMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr))
        (rawProd P (.fib E E B pr pr)) (rawProd P E) :=
      rawProdMap_wf (.id hP) (.pi1 hPr hPr)
    let hPmP := rawProdMap_isPure P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr) hPP hKP hPP hEP hPP hKP
    evalNormOpt (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)) hwPm hPmP ⟨_, vPK⟩ =
      some ⟨_, mkProdPairVal hP hE hPP hEP vp ve₁⟩ := by
  intro hK hKP vK vPK hwPm hPmP
  have hU1 := evalNormOpt_comp_eq (.id hP) (.pi1 (.bang hP) (.bang hK)) hPP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPP hKP) rfl) hPP) hKP)
    (bool_and_right' (bool_and_left' (bool_and_left' hPmP)))
    (evalNormOpt_pi1 (.bang hP) (.bang hK) _ ⟨_, vPK⟩)
    (evalNormOpt_id P hP hPP ⟨vpSyn, vp⟩)
  have hU2 := evalNormOpt_comp_eq (.pi1 hPr hPr) (.pi2 (.bang hP) (.bang hK)) hKP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPP hKP) rfl) hPP) hKP)
    (bool_and_right' (bool_and_left' hPmP))
    (evalNormOpt_pi2 (.bang hP) (.bang hK) _ ⟨_, vPK⟩)
    (evalNormOpt_pi1 hPr hPr hKP ⟨vkSyn, vK⟩)
  exact evalNormOpt_prod_fib hP hE hPP hEP hwPm hPmP hU1 hU2

theorem evalNormOpt_rawProdMap_id_pi2 {P E B : RawOb} {pr : RawMor}
    (hP : WfOb P) (hE : WfOb E) (hB : WfOb B) (hPr : WfMor pr E B)
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    {vpSyn vkSyn ve₁Syn ve₂Syn : RawMor}
    (vp : NormVal P vpSyn) (ve₁ : NormVal E ve₁Syn) (ve₂ : NormVal E ve₂Syn)
    (p₁ : RawEq .top E (.comp .top (.fib E E B pr pr) E (.pi1 E E B pr pr) vkSyn) ve₁Syn)
    (p₂ : RawEq .top E (.comp .top (.fib E E B pr pr) E (.pi2 E E B pr pr) vkSyn) ve₂Syn)
    (hVkWf : WfMor vkSyn .top (.fib E E B pr pr)) (hVkP : vkSyn.isPure = true)
    (compat : FibCompat E E B pr pr ve₁Syn ve₂Syn) :
    let hK := WfOb.fib hE hE hB hPr hPr
    let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
    let vK : NormVal (.fib E E B pr pr) vkSyn :=
      .fib hPr hPr hEP hEP hBP hPrP hPrP hVkWf hVkP ve₁ ve₂ p₁ p₂ compat
    let vPK : NormVal (rawProd P (.fib E E B pr pr)) (rawPair .top P (.fib E E B pr pr) vpSyn vkSyn) :=
      mkProdPairVal hP hK hPP hKP vp vK
    let hwPm : WfMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))
        (rawProd P (.fib E E B pr pr)) (rawProd P E) :=
      rawProdMap_wf (.id hP) (.pi2 hPr hPr)
    let hPmP := rawProdMap_isPure P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr) hPP hKP hPP hEP hPP hKP
    evalNormOpt (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr)) hwPm hPmP ⟨_, vPK⟩ =
      some ⟨_, mkProdPairVal hP hE hPP hEP vp ve₂⟩ := by
  intro hK hKP vK vPK hwPm hPmP
  have hU1 := evalNormOpt_comp_eq (.id hP) (.pi1 (.bang hP) (.bang hK)) hPP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPP hKP) rfl) hPP) hKP)
    (bool_and_right' (bool_and_left' (bool_and_left' hPmP)))
    (evalNormOpt_pi1 (.bang hP) (.bang hK) _ ⟨_, vPK⟩)
    (evalNormOpt_id P hP hPP ⟨vpSyn, vp⟩)
  have hU2 := evalNormOpt_comp_eq (.pi2 hPr hPr) (.pi2 (.bang hP) (.bang hK)) hKP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hPP hKP) rfl) hPP) hKP)
    (bool_and_right' (bool_and_left' hPmP))
    (evalNormOpt_pi2 (.bang hP) (.bang hK) _ ⟨_, vPK⟩)
    (evalNormOpt_pi2 hPr hPr hKP ⟨vkSyn, vK⟩)
  exact evalNormOpt_prod_fib hP hE hPP hEP hwPm hPmP hU1 hU2

theorem evalNormOpt_curry_prod_map {X Y Z : RawOb} {g : RawMor} {q : RawProof}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hXP : X.isPure = true) (hYP : Y.isPure = true) (hZP : Z.isPure = true)
    (hg : WfMor g Z (.exp Y X)) (hgP : g.isPure = true)
    {pt : NormPt (rawProd Z X)} {ptG : NormPt (.exp Y X)}
    (hgOk : evalNormOpt g hg hgP (fibProj1Pt pt) = some ptG)
    (hwPair : WfMor (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
        (.pi2 Z X .top (.bang Z) (.bang X)) q)
      (rawProd Z X) (rawProd (.exp Y X) X))
    (hPairP : (RawMor.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
        (.pi2 Z X .top (.bang Z) (.bang X)) q).isPure = true) :
    evalNormOpt (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
        (.pi2 Z X .top (.bang Z) (.bang X)) q)
      hwPair hPairP pt =
      some ⟨_, mkProdPairVal (.exp hY hX) hX (bool_and_intro' hYP hXP) hXP ptG.2 (fibProj2Pt pt).2⟩ := by
  have hU1 := evalNormOpt_comp_eq hg (.pi1 (.bang hZ) (.bang hX)) hgP
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZP hXP) rfl) hZP) hXP)
    (bool_and_right' (bool_and_left' (bool_and_left' hPairP)))
    (evalNormOpt_pi1 (.bang hZ) (.bang hX) _ pt)
    hgOk
  have hU2 := evalNormOpt_pi2 (.bang hZ) (.bang hX)
    (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZP hXP) rfl) hZP) hXP) pt
  exact evalNormOpt_prod_fib (.exp hY hX) hX (bool_and_intro' hYP hXP) hXP hwPair hPairP hU1 hU2

theorem evalProofObs_imIntro_false {fuel : Nat} {E B : RawOb} {pr vSyn : RawMor}
    (hPr : WfMor pr E B) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    (ve : NormVal E vSyn) {rPr : NormRes E B pr vSyn}
    (hOkPr : evalNorm fuel 0 pr hPr hPrP ve = .ok rPr) :
    evalProofObs (fuel + 1) 0 (.imIntro E B pr) (.imIntro hPr)
      (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) ve .done false .true =
      .ok (.im E B pr rPr.wSyn vSyn ve rPr.eq (.id B)) := by
  dsimp only [evalProofObs, bindEx]
  rw [hOkPr]

theorem evalNormOpt_rawImLift {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    {veSyn : RawMor} (ve : NormVal E veSyn)
    {fPr : Nat} {rPr : NormRes E B pr veSyn}
    (hOkPr : evalNorm fPr 0 pr hPr hPrP ve = .ok rPr) :
    ∃ ptI : NormPt (rawImComp E B pr),
      ∃ eqPr : RawEq .top B (.comp .top E B pr veSyn) (fibProj1Syn ptI),
      evalNormOpt (rawImLift E B pr) (rawImLift_wf hPr) (rawImLift_isPure E B pr hEP hBP hPrP) ⟨veSyn, ve⟩ =
        some ptI ∧
      extractImOpt ptI = some ⟨veSyn, ⟨ve, eqPr, .id B⟩⟩ := by
  let fm := max fPr 1
  have hPr' := evalNorm_fuel_mono (Nat.le_max_left fPr 1) pr hPr hPrP ve hOkPr
  have hBang' : evalNorm fm 0 (.bang E) (.bang (wfMor_obs hPr).1) hEP ve =
      .ok ⟨.id .top, .top, reTerm (.comp (.bang (wfMor_obs hPr).1) ve.wfSyn) (.id .top) rfl
        (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hEP) rfl) hEP) ve.pureSyn) rfl⟩ := by
    have hFm : 1 ≤ fm := Nat.le_max_right fPr 1
    exact evalNorm_fuel_mono hFm (.bang E) (.bang (wfMor_obs hPr).1) hEP ve (by
      dsimp only [evalNorm]
      rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
      rfl)
  have hEvalLift : ∃ resLift : NormRes E (rawImComp E B pr) (rawImLift E B pr) veSyn,
      evalNorm (fm + 1) 0 (rawImLift E B pr) (rawImLift_wf hPr)
        (rawImLift_isPure E B pr hEP hBP hPrP) ve = .ok resLift ∧
      ∃ p1 p2, resLift.val = NormVal.fib (.im hPr) .true hBP rfl rfl
        (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) rfl
        resLift.val.wfSyn resLift.val.pureSyn rPr.val .top p1 p2
        (.proof (wfMor_obs hPr).1 hEP hPr (.bang (wfMor_obs hPr).1) hPrP hEP (.imIntro hPr)
          (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) ve rPr.eq
          (reTerm (.comp (.bang (wfMor_obs hPr).1) ve.wfSyn) (.id .top) rfl
            (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hEP) rfl) hEP) ve.pureSyn) rfl)) := by
    dsimp only [evalNorm]
    rw [matchDivModFast?_none_of_mor_ne (by intro h; cases h)]
    dsimp only
    rw [hPr', hBang']
    dsimp only
    have hNe : matchProdFibLegs? (.im hPr) .true = none := rfl
    rw [hNe]
    dsimp only
    exact ⟨_, rfl, _, _, rfl⟩
  rcases hEvalLift with ⟨resLift, hLiftOk, p1, p2, hLiftVal⟩
  let ptI : NormPt (rawImComp E B pr) := ⟨resLift.wSyn, resLift.val⟩
  have hExtract : extractFibOmegaWitness (fPr + 2) 0 ptI.2 =
      .ok (.im E B pr rPr.wSyn veSyn ve rPr.eq (.id B)) := by
    have hExtStep :
        extractFibOmegaWitness (fPr + 2) 0
          (NormVal.fib (.im hPr) .true hBP rfl rfl
            (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) rfl
            resLift.val.wfSyn resLift.val.pureSyn rPr.val .top p1 p2
            (.proof (wfMor_obs hPr).1 hEP hPr (.bang (wfMor_obs hPr).1) hPrP hEP (.imIntro hPr)
              (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) ve rPr.eq
              (reTerm (.comp (.bang (wfMor_obs hPr).1) ve.wfSyn) (.id .top) rfl
                (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hEP) rfl) hEP) ve.pureSyn) rfl))) =
          evalProofObs (fPr + 1) 0 (.imIntro E B pr) (.imIntro hPr)
            (bool_and_intro' (bool_and_intro' hEP hBP) hPrP) ve .done false .true := rfl
    change extractFibOmegaWitness (fPr + 2) 0 resLift.val = _
    rw [hLiftVal, hExtStep]
    exact evalProofObs_imIntro_false hPr hEP hBP hPrP ve hOkPr
  have hFib1 : rPr.wSyn = fibProj1Syn ptI := by
    change rPr.wSyn = (fibProj1Pt ⟨resLift.wSyn, resLift.val⟩).1
    rw [hLiftVal]
    rfl
  have hCast : tryCastImWit E B pr (fibProj1Syn ptI) (.im E B pr rPr.wSyn veSyn ve rPr.eq (.id B)) =
      some ⟨veSyn, ⟨ve, hFib1 ▸ rPr.eq, .id B⟩⟩ := by
    have hGen : ∀ (y₀ y₁ : RawMor) (hy : y₁ = y₀) (eqW : RawEq .top B (.comp .top E B pr veSyn) y₁),
        tryCastImWit E B pr y₀ (.im E B pr y₁ veSyn ve eqW (.id B)) =
          some ⟨veSyn, ⟨ve, hy ▸ eqW, .id B⟩⟩ := by
      intro y₀ y₁ hy eqW
      subst hy
      exact tryCastImWit_self E B pr y₁ veSyn ve eqW (.id B)
    exact hGen (fibProj1Syn ptI) rPr.wSyn hFib1 rPr.eq
  exact ⟨ptI, hFib1 ▸ rPr.eq, evalNormOpt_eq_some hLiftOk, extractImOpt_eq_some hExtract hCast⟩

theorem evalNormOpt_rawImParamMap {P E B : RawOb} {pr : RawMor}
    (hP : WfOb P) (hPr : WfMor pr E B)
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hBP : B.isPure = true) (hPrP : pr.isPure = true)
    {vSyn v₁Syn v₂Syn : RawMor} (hSynWf : WfMor vSyn .top (rawProd P E)) (hSynP : vSyn.isPure = true)
    (v₁ : NormVal P v₁Syn) (v₂ : NormVal E v₂Syn)
    (p₁ : RawEq .top P (.comp .top (rawProd P E) P (.pi1 P E .top (.bang P) (.bang E)) vSyn) v₁Syn)
    (p₂ : RawEq .top E (.comp .top (rawProd P E) E (.pi2 P E .top (.bang P) (.bang E)) vSyn) v₂Syn)
    (compat : FibCompat P E .top (.bang P) (.bang E) v₁Syn v₂Syn)
    {fPr : Nat} {rPr : NormRes E B pr v₂Syn}
    (hOkPr : evalNorm fPr 0 pr hPr hPrP v₂ = .ok rPr) :
    let pt : NormPt (rawProd P E) :=
      ⟨vSyn, .fib (.bang hP) (.bang (wfMor_obs hPr).1) hPP hEP rfl hPP hEP hSynWf hSynP v₁ v₂ p₁ p₂ compat⟩
    ∃ ptPm : NormPt (rawProd P (rawImComp E B pr)),
      ∃ eqPr : RawEq .top B (.comp .top E B pr v₂Syn) (fibProj1Syn (fibProj2Pt ptPm)),
      evalNormOpt (rawImParamMap P E B pr) (rawImParamMap_wf hP hPr)
        (rawImParamMap_isPure P E B pr hPP hEP hBP hPrP) pt = some ptPm ∧
      fibProj1Pt ptPm = ⟨v₁Syn, v₁⟩ ∧
      extractImOpt (fibProj2Pt ptPm) = some ⟨v₂Syn, ⟨v₂, eqPr, .id B⟩⟩ := by
  intro pt
  rcases evalNormOpt_rawImLift hPr hEP hBP hPrP v₂ hOkPr with ⟨ptI, eqPr, hLiftOk, hExtI⟩
  have hE := (wfMor_obs hPr).1
  have hI := rawImComp_wf hPr
  have hIP := rawImComp_isPure E B pr hEP hBP hPrP
  have hPEP := rawProd_isPure P E hPP hEP
  have hPmWf := rawImParamMap_wf hP hPr
  have hPmP := rawImParamMap_isPure P E B pr hPP hEP hBP hPrP
  have hU1 := evalNormOpt_comp_eq (.id hP) (.pi1 (.bang hP) (.bang hE)) hPP hPEP
    (bool_and_right' (bool_and_left' (bool_and_left' hPmP)))
    (evalNormOpt_pi1 (.bang hP) (.bang hE) _ pt)
    (evalNormOpt_id P hP hPP ⟨v₁Syn, v₁⟩)
  have hU2 := evalNormOpt_comp_eq (rawImLift_wf hPr) (.pi2 (.bang hP) (.bang hE))
    (rawImLift_isPure E B pr hEP hBP hPrP) hPEP
    (bool_and_right' (bool_and_left' hPmP))
    (evalNormOpt_pi2 (.bang hP) (.bang hE) _ pt)
    hLiftOk
  have hProdOk := evalNormOpt_prod_fib hP hI hPP hIP hPmWf hPmP hU1 hU2
  exact ⟨⟨_, mkProdPairVal hP hI hPP hIP v₁ ptI.2⟩, eqPr, hProdOk, rfl, hExtI⟩

-- ============================================================
-- Section 3: Logical Relations Soundness (SoundMor & SoundProof)
-- ============================================================

theorem extractChiOpt_some_elim {X Y : RawOb} {g : RawMor} {mono : RawProof}
    {pt : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)}
    {ex : (xSyn : RawMor) ×' NormVal X xSyn ×'
      RawEq .top Y (.comp .top X Y g xSyn) (fibProj1Syn pt) ×' ObsEq Y}
    (hOpt : extractChiOpt pt = some ex) :
    ∃ fuel wit,
      extractFibOmegaWitness fuel 0 pt.snd = .ok wit ∧
      tryCastChiWit X Y g (fibProj1Syn pt) wit = some ex := by
  unfold extractChiOpt at hOpt
  split at hOpt
  · next h =>
    have hEx : ∃ res, ∃ fuel wit,
        extractFibOmegaWitness fuel 0 pt.snd = .ok wit ∧
        tryCastChiWit X Y g (fibProj1Syn pt) wit = some res :=
      let ⟨f, w, r, hf, hw⟩ := h; ⟨r, f, w, hf, hw⟩
    rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)) with
      ⟨hWit, hCast⟩
    -- Either single-choose or triple-choose; match whatever Classical.choose hOpt uses:
    have _ := hEx
    cases (Option.some.inj hOpt)
    exact ⟨_, _, hWit, hCast⟩
  · cases hOpt

theorem extractImOpt_some_elim {E B : RawOb} {pr : RawMor}
    {pt : NormPt (rawImComp E B pr)}
    {ex : (eSyn : RawMor) ×' NormVal E eSyn ×'
      RawEq .top B (.comp .top E B pr eSyn) (fibProj1Syn pt) ×' ObsEq B}
    (hOpt : extractImOpt pt = some ex) :
    ∃ fuel wit,
      extractFibOmegaWitness fuel 0 pt.snd = .ok wit ∧
      tryCastImWit E B pr (fibProj1Syn pt) wit = some ex := by
  unfold extractImOpt at hOpt
  split at hOpt
  · next h =>
    rcases Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)) with
      ⟨hWit, hCast⟩
    cases (Option.some.inj hOpt)
    exact ⟨_, _, hWit, hCast⟩
  · cases hOpt

theorem rawEq_numeral_inj {m n : Nat}
    (eq : RawEq .top .nat (rawNumeral m) (rawNumeral n)) : m = n := by
  let prf := (Proof.ofPureRawTyped (X := Ob.top) (Y := Ob.nat)
    (f := Mor.numeral m) (g := Mor.numeral n) eq.raw
    (by rw [numeral_raw m, numeral_raw n]; exact eq.hWf) eq.hPure).1
  have hSem := Protop.Eff.proof_sound_nat prf (x₁ := ()) (x₂ := ()) (e := .unit)
    (by change Protop.Eff.semOb .top () () .unit; simp)
  change Protop.Eff.semMor (Mor.numeral m).raw .top .nat () =
    Protop.Eff.semMor (Mor.numeral n).raw .top .nat () at hSem
  simpa [Protop.Eff.semMor_numeral] using hSem

-- Clean unfolding equations for `rbMor` at canonical indices

theorem rbMor_id_eq {X : RawOb} (hX : WfOb X) (hfP : (RawMor.id X).isPure = true)
    (x : RbEl X) (pt : NormPt X) :
    rbMor (.id X) X X (.id hX) hfP x pt = x := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_comp_eq {X Y Z : RawOb} {g h : RawMor}
    (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (hgP : g.isPure = true) (hhP : h.isPure = true) (hCompP : (RawMor.comp X Y Z g h).isPure = true)
    (x : RbEl X) (pt : NormPt X) :
    rbMor (.comp X Y Z g h) X Z (.comp hg hh) hCompP x pt =
      match evalNormOpt h hh hhP pt with
      | some ptY => rbMor g Y Z hg hgP (rbMor h X Y hh hhP x pt) ptY
      | none => RbEl.default Z := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_bang_eq {X : RawOb} (hX : WfOb X) (hfP : (RawMor.bang X).isPure = true)
    (x : RbEl X) (pt : NormPt X) :
    rbMor (.bang X) X .top (.bang hX) hfP x pt = () := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_pi1_eq {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi1 X Y S f g).isPure = true)
    (x : RbEl (.fib X Y S f g)) (pt : NormPt (.fib X Y S f g)) :
    rbMor (.pi1 X Y S f g) (.fib X Y S f g) X (.pi1 hf hg) hfP x pt = x.1 := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_pi2_eq {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hfP : (RawMor.pi2 X Y S f g).isPure = true)
    (x : RbEl (.fib X Y S f g)) (pt : NormPt (.fib X Y S f g)) :
    rbMor (.pi2 X Y S f g) (.fib X Y S f g) Y (.pi2 hf hg) hfP x pt = x.2 := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_fib_eq {X Y S Z : RawOb} {f g u w : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hw : WfMor w Z Y)
    (hp : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g w))
    (huP : u.isPure = true) (hwP : w.isPure = true)
    (hFibP : (RawMor.fib X Y S Z f g u w p).isPure = true)
    (x : RbEl Z) (pt : NormPt Z) :
    rbMor (.fib X Y S Z f g u w p) Z (.fib X Y S f g) (.fib hf hg hu hw hp) hFibP x pt =
      (rbMor u Z X hu huP x pt, rbMor w Z Y hw hwP x pt) := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_eval_eq {X Y : RawOb} (hX : WfOb X) (hY : WfOb Y)
    (hfP : (RawMor.eval X Y).isPure = true)
    (x : RbEl (rawProd (.exp Y X) X)) (pt : NormPt (rawProd (.exp Y X) X)) :
    rbMor (.eval X Y) (rawProd (.exp Y X) X) Y (.eval hX hY) hfP x pt =
      x.1 x.2 (fibProj2Pt pt) := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_curry_eq {X Y Z : RawOb} {body : RawMor}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hBody : WfMor body (rawProd Z X) Y) (hBodyP : body.isPure = true)
    (hCurryP : (RawMor.curry X Y Z body).isPure = true)
    (hZP : Z.isPure = true) (hXP : X.isPure = true)
    (x : RbEl Z) (pt : NormPt Z) :
    rbMor (.curry X Y Z body) Z (.exp Y X) (.curry hX hY hZ hBody) hCurryP x pt =
      fun a ptA =>
        rbMor body (rawProd Z X) Y hBody hBodyP (x, a)
          ⟨_, mkProdPairVal hZ hX hZP hXP pt.2 ptA.2⟩ := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_zero_eq (hfP : RawMor.zero.isPure = true) (pt : NormPt .top) :
    rbMor .zero .top .nat .zero hfP () pt = 0 := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_suc_eq (hfP : RawMor.suc.isPure = true) (n : Nat) (pt : NormPt .nat) :
    rbMor .suc .nat .nat .suc hfP n pt = n + 1 := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_true_eq (hfP : RawMor.true.isPure = true) (pt : NormPt .top) :
    rbMor .true .top .omega .true hfP () pt = fun wit => wit = .true := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_chi_eq {A B : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g A B) (hm : WfProof mono (.fib A A B g g) A (.pi1 A A B g g) (.pi2 A A B g g))
    (hgP : g.isPure = true) (hChiP : (RawMor.chi A B g mono).isPure = true)
    (b : RbEl B) (ptB : NormPt B) :
    rbMor (.chi A B g mono) B .omega (.chi hg hm) hChiP b ptB = fun wit =>
      ∃ (a : RbEl A) (xSyn : RawMor) (vx : NormVal A xSyn)
        (eqW : RawEq .top B (.comp .top A B g xSyn) ptB.1) (planW : ObsEq B),
        wit = .chi A B g mono ptB.1 xSyn vx eqW planW ∧
        rbRel A a ⟨xSyn, vx⟩ ∧
        rbObsEqTransports B (rbMor g A B hg hgP a ⟨xSyn, vx⟩) b planW := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_omega_id_eq {X Y X' : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (hfP : (RawMor.omega X Y g mono).isPure = true) (hId : g = .id X')
    (xF : RbEl (.fib Y .top .omega (.chi X Y g mono) .true))
    (ptF : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)) :
    ∃ hXY : X = Y,
      rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP xF ptF = hXY ▸ xF.1 := by
  subst hId
  have idInv := wfMor_id_inv hg
  refine ⟨idInv.1.trans idInv.2.1.symm, ?_⟩
  rw [rbMor.eq_def]
  rfl

theorem rbMor_omega_none_eq {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (hgP : g.isPure = true) (hfP : (RawMor.omega X Y g mono).isPure = true) (hNone : asIdMor? g = none)
    (xF : RbEl (.fib Y .top .omega (.chi X Y g mono) .true))
    (ptF : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)) :
    rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP xF ptF =
      Classical.epsilon (fun a : RbEl X =>
        ∃ ex, extractChiOpt ptF = some ex ∧ rbRel X a ⟨ex.1, ex.2.1⟩ ∧
          rbObsEqTransports Y (rbMor g X Y hg hgP a ⟨ex.1, ex.2.1⟩) xF.1 ex.2.2.2) := by
  rw [rbMor.eq_def]; dsimp only; rw [hNone]

theorem rbMor_im_eq {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) (hprP : pr.isPure = true) (hImP : (RawMor.im E B pr).isPure = true)
    (b : RbEl B) (ptB : NormPt B) :
    rbMor (.im E B pr) B .omega (.im hPr) hImP b ptB = fun wit =>
      ∃ (e : RbEl E) (eSyn : RawMor) (ve : NormVal E eSyn)
        (eqW : RawEq .top B (.comp .top E B pr eSyn) ptB.1) (planW : ObsEq B),
        wit = .im E B pr ptB.1 eSyn ve eqW planW ∧
        rbRel E e ⟨eSyn, ve⟩ ∧
        rbObsEqTransports B (rbMor pr E B hPr hprP e ⟨eSyn, ve⟩) b planW := by
  conv => lhs; rw [rbMor.eq_def]

theorem rbMor_imDescParam_eq {P E B Z : RawOb} {pr body : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hPr : WfMor pr E B) (hBody : WfMor body (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (hPP : P.isPure = true) (hEP : E.isPure = true) (hPrP : pr.isPure = true)
    (hBodyP : body.isPure = true)
    (hfP : (RawMor.imDescParam P E B Z pr body hResp).isPure = true)
    (xPI : RbEl (rawProd P (rawImComp E B pr))) (ptPI : NormPt (rawProd P (rawImComp E B pr)))
    {ex} (hExt : extractImOpt (fibProj2Pt ptPI) = some ex) :
    let e := Classical.epsilon (fun e' : RbEl E =>
      ∃ ex', extractImOpt (fibProj2Pt ptPI) = some ex' ∧ rbRel E e' ⟨ex'.1, ex'.2.1⟩ ∧
        rbObsEqTransports B (rbMor pr E B hPr hPrP e' ⟨ex'.1, ex'.2.1⟩) xPI.2.1 ex'.2.2.2)
    rbMor (.imDescParam P E B Z pr body hResp) _ Z
        (.imDescParam hP hZ hPr hBody hRespWf) hfP xPI ptPI =
      rbMor body (rawProd P E) Z hBody hBodyP (xPI.1, e)
        ⟨_, mkProdPairVal hP (wfMor_obs hPr).1 hPP hEP (fibProj1Pt ptPI).2 ex.2.1⟩ := by
  intro e
  conv => lhs; rw [rbMor.eq_def]
  dsimp only
  split
  · next ex' hEq =>
    rw [hExt] at hEq
    cases (Option.some.inj hEq)
    rfl
  · next hEq => rw [hExt] at hEq; cases hEq

-- Core mutual predicates

def SoundMor (f : RawMor) (dom cod : RawOb) (hw : WfMor f dom cod) : Prop :=
  ∀ (hfP : f.isPure = true),
    (∀ (x : RbEl dom) (pt : NormPt dom),
      rbRel dom x pt →
      ∃ fuel res,
        evalNorm fuel 0 f hw hfP pt.2 = .ok res ∧
        rbRel cod (rbMor f dom cod hw hfP x pt) ⟨res.wSyn, res.val⟩) ∧
    (∀ (x₁ x₂ : RbEl dom) (pt₁ pt₂ : NormPt dom)
      (eq : RawEq .top dom pt₁.1 pt₂.1) (plan : ObsEq dom),
      rbRel dom x₁ pt₁ →
      rbRel dom x₂ pt₂ →
      rbObsEqTransports dom x₁ x₂ plan →
      ∀ (obs : OmegaObs cod) (ctx : ObsCtx obs),
        rbObsCtxValid cod obs ctx →
        TransportMorObs hw hfP pt₁.2 pt₂.2 eq plan obs
          (evalObs obs ctx (rbMor f dom cod hw hfP x₁ pt₁))
          (evalObs obs ctx (rbMor f dom cod hw hfP x₂ pt₂)))

def SoundProof (p : RawProof) (dom cod : RawOb) (lhs rhs : RawMor)
    (hp : WfProof p dom cod lhs rhs) : Prop :=
  ∀ (hpP : p.isPure = true),
    ∀ (x : RbEl dom) (pt : NormPt dom),
      rbRel dom x pt →
      ∀ (obs : OmegaObs cod) (ctx : ObsCtx obs),
        rbObsCtxValid cod obs ctx →
        ProofObsTransports p hp hpP pt.2 obs
          (evalObs obs ctx (rbMor lhs dom cod (wfProof_wfMor' hp).1
            (wfProof_endpoints_isPure hp hpP).2.2.1 x pt))
          (evalObs obs ctx (rbMor rhs dom cod (wfProof_wfMor' hp).2
            (wfProof_endpoints_isPure hp hpP).2.2.2 x pt))

-- 16 `soundMor_*` lemmas

theorem soundMor_id {X : RawOb} (hX : WfOb X) :
    SoundMor (.id X) X X (.id hX) := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases evalNormOpt_some_elim (evalNormOpt_id X hX hfP pt) with ⟨fuel, res, hOk, hPt⟩
    refine ⟨fuel, res, hOk, ?_⟩
    rw [rbMor_id_eq hX hfP x pt, ← hPt]
    exact hx
  · rw [rbMor_id_eq hX hfP x₁ pt₁, rbMor_id_eq hX hfP x₂ pt₂]
    exact transportMorObs_id hX hfP pt₁.2 pt₂.2 eq plan obs ((rbObsEqTransports_eq X x₁ x₂ plan).mp hTr obs ctx hCtx)

theorem soundMor_comp {X Y Z : RawOb} {g h : RawMor}
    (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (ihG : SoundMor g Y Z hg) (ihH : SoundMor h X Y hh) :
    SoundMor (.comp X Y Z g h) X Z (.comp hg hh) := by
  intro hfP
  have h1 := bool_and_left' hfP
  have hgP : g.isPure = true := bool_and_right' h1
  have hhP : h.isPure = true := bool_and_right' hfP
  have ihg := ihG hgP
  have ihh := ihH hhP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases ihh.1 x pt hx with ⟨fH, rH, hOkH, hxH⟩
    have hOptH : evalNormOpt h hh hhP pt = some ⟨rH.wSyn, rH.val⟩ := evalNormOpt_eq_some hOkH
    rcases ihg.1 (rbMor h X Y hh hhP x pt) ⟨rH.wSyn, rH.val⟩ hxH with ⟨fG, rG, hOkG, hxG⟩
    have hOptG : evalNormOpt g hg hgP ⟨rH.wSyn, rH.val⟩ = some ⟨rG.wSyn, rG.val⟩ := evalNormOpt_eq_some hOkG
    have hOptComp := evalNormOpt_comp_eq hg hh hgP hhP hfP hOptH hOptG
    rcases evalNormOpt_some_elim hOptComp with ⟨fuel, res, hOkComp, hPt⟩
    refine ⟨fuel, res, hOkComp, ?_⟩
    rw [rbMor_comp_eq hg hh hgP hhP hfP x pt, hOptH, ← hPt]
    exact hxG
  · rcases ihh.1 x₁ pt₁ hx₁ with ⟨f₁, r₁, hOk₁, hxY₁⟩
    rcases ihh.1 x₂ pt₂ hx₂ with ⟨f₂, r₂, hOk₂, hxY₂⟩
    have hOpt₁ : evalNormOpt h hh hhP pt₁ = some ⟨r₁.wSyn, r₁.val⟩ := evalNormOpt_eq_some hOk₁
    have hOpt₂ : evalNormOpt h hh hhP pt₂ = some ⟨r₂.wSyn, r₂.val⟩ := evalNormOpt_eq_some hOk₂
    have hXP : X.isPure = true := bool_and_left' (bool_and_left' (bool_and_left' h1))
    have hYP : Y.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' h1))
    let y₁ := rbMor h X Y hh hhP x₁ pt₁
    let y₂ := rbMor h X Y hh hhP x₂ pt₂
    let eqMid := reCongR hh hXP hYP hhP eq
    let eqM := reTrans (reSym r₁.eq) (reTrans eqMid r₂.eq)
    let planM : ObsEq Y := .cong hh hhP pt₁.2 pt₂.2 eq plan
    have hTransY : rbObsEqTransports Y y₁ y₂ planM := by
      rw [rbObsEqTransports_eq]
      intro obsY ctxY hCtxY
      have hTrH := ihh.2 x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obsY ctxY hCtxY
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hTrH.1 w hw with ⟨ft, w', hOkT, hw'⟩
        exact ⟨ft + 1, w', hOkT, hw'⟩
      · rcases hTrH.2 w hw with ⟨ft, w', hOkT, hw'⟩
        exact ⟨ft + 1, w', hOkT, hw'⟩
    have hTrG := ihg.2 y₁ y₂ ⟨r₁.wSyn, r₁.val⟩ ⟨r₂.wSyn, r₂.val⟩ eqM planM hxY₁ hxY₂ hTransY obs ctx hCtx
    rw [rbMor_comp_eq hg hh hgP hhP hfP x₁ pt₁, hOpt₁, rbMor_comp_eq hg hh hgP hhP hfP x₂ pt₂, hOpt₂]
    change TransportMorObs (.comp hg hh) hfP pt₁.2 pt₂.2 eq plan obs _ _
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hTrG.1 w hw with ⟨ft, w', hOkT, hw'⟩
      let fm := max f₁ (max f₂ ft)
      have h1' := evalNorm_fuel_mono (show f₁ ≤ fm from Nat.le_max_left _ _) _ _ _ _ hOk₁
      have h2' := evalNorm_fuel_mono (show f₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ _ _ hOk₂
      have ht' := transportObsPt_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) _ _ _ _ _ _ _ true w hOkT
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [transportObsPt, bindEx]
      rw [h1']; dsimp only; rw [h2']; exact ht'
    · rcases hTrG.2 w hw with ⟨ft, w', hOkT, hw'⟩
      let fm := max f₁ (max f₂ ft)
      have h1' := evalNorm_fuel_mono (show f₁ ≤ fm from Nat.le_max_left _ _) _ _ _ _ hOk₁
      have h2' := evalNorm_fuel_mono (show f₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ _ _ _ hOk₂
      have ht' := transportObsPt_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) _ _ _ _ _ _ _ false w hOkT
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [transportObsPt, bindEx]
      rw [h1']; dsimp only; rw [h2']; exact ht'

theorem soundMor_bang {X : RawOb} (hX : WfOb X) :
    SoundMor (.bang X) X .top (.bang hX) := by
  intro hfP
  refine ⟨fun x pt _ => ?_, fun _ _ _ _ _ _ _ _ _ obs _ _ => False.elim (omegaObs_top_absurd obs)⟩
  rcases evalNormOpt_some_elim (evalNormOpt_bang X hX hfP pt) with ⟨fuel, res, hOk, hPt⟩
  refine ⟨fuel, res, hOk, ?_⟩
  rw [rbMor_bang_eq hX hfP x pt, ← hPt, rbRel.eq_def]
  trivial

theorem soundMor_pi1 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) :
    SoundMor (.pi1 X Y S f g) (.fib X Y S f g) X (.pi1 hf hg) := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan _ _ hTr obs ctx hCtx => ?_⟩
  · rcases evalNormOpt_some_elim (evalNormOpt_pi1 hf hg hfP pt) with ⟨fuel, res, hOk, hPt⟩
    refine ⟨fuel, res, hOk, ?_⟩
    rw [rbMor_pi1_eq hf hg hfP x pt, ← hPt]
    rcases pt with ⟨vSyn, v⟩
    cases v with
    | fib =>
      rw [rbRel.eq_def] at hx
      exact hx.1
  · rw [rbMor_pi1_eq hf hg hfP x₁ pt₁, rbMor_pi1_eq hf hg hfP x₂ pt₂]
    refine transportMorObs_pi1 hf hg hfP pt₁.2 pt₂.2 eq plan obs fun hPX hPY hPS hFP hGP => ?_
    exact (rbObsEqTransports_eq (.fib X Y S f g) x₁ x₂ plan).mp hTr (.pi1 hf hg hPX hPY hPS hFP hGP obs) (.pi1 ctx)
      (by rw [rbObsCtxValid_pi1]; exact hCtx)

theorem soundMor_pi2 {X Y S : RawOb} {f g : RawMor}
    (hf : WfMor f X S) (hg : WfMor g Y S) :
    SoundMor (.pi2 X Y S f g) (.fib X Y S f g) Y (.pi2 hf hg) := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan _ _ hTr obs ctx hCtx => ?_⟩
  · rcases evalNormOpt_some_elim (evalNormOpt_pi2 hf hg hfP pt) with ⟨fuel, res, hOk, hPt⟩
    refine ⟨fuel, res, hOk, ?_⟩
    rw [rbMor_pi2_eq hf hg hfP x pt, ← hPt]
    rcases pt with ⟨vSyn, v⟩
    cases v with
    | fib =>
      rw [rbRel.eq_def] at hx
      exact hx.2.1
  · rw [rbMor_pi2_eq hf hg hfP x₁ pt₁, rbMor_pi2_eq hf hg hfP x₂ pt₂]
    refine transportMorObs_pi2 hf hg hfP pt₁.2 pt₂.2 eq plan obs fun hPX hPY hPS hFP hGP => ?_
    exact (rbObsEqTransports_eq (.fib X Y S f g) x₁ x₂ plan).mp hTr (.pi2 hf hg hPX hPY hPS hFP hGP obs) (.pi2 ctx)
      (by rw [rbObsCtxValid_pi2]; exact hCtx)

private abbrev NormVal.syn {A : RawOb} {s : RawMor} (_ : NormVal A s) : RawMor := s

theorem soundMor_fib {X Y S Z : RawOb} {f₀ g₀ u w : RawMor} {p : RawProof}
    (hf : WfMor f₀ X S) (hg : WfMor g₀ Y S) (hu : WfMor u Z X) (hw : WfMor w Z Y)
    (hp : WfProof p Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w))
    (ihU : SoundMor u Z X hu) (ihW : SoundMor w Z Y hw)
    (ihP : SoundProof p Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w) hp) :
    SoundMor (.fib X Y S Z f₀ g₀ u w p) Z (.fib X Y S f₀ g₀) (.fib hf hg hu hw hp) := by
  intro hfP
  have h1 := bool_and_left' hfP
  have hwP : w.isPure = true := bool_and_right' h1
  have h2 := bool_and_left' h1
  have huP : u.isPure = true := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hg₀P : g₀.isPure = true := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hf₀P : f₀.isPure = true := bool_and_right' h4
  have hpP : p.isPure = true := bool_and_right' hfP
  have ihu := ihU huP
  have ihw := ihW hwP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases ihu.1 x pt hx with ⟨fU, rU, hOkU, hxU⟩
    rcases ihw.1 x pt hx with ⟨fW, rW, hOkW, hxW⟩
    let fm := max fU fW
    have hOkU' := evalNorm_fuel_mono (Nat.le_max_left fU fW) _ _ _ _ hOkU
    have hOkW' := evalNorm_fuel_mono (Nat.le_max_right fU fW) _ _ _ _ hOkW
    cases hLegs : matchProdFibLegs? hf hg with
    | none =>
      have hZOb : WfOb Z := (wfMor_obs hu).1
      have hZP : Z.isPure = true := pt.2.pureOb
      have hSP : S.isPure = true := bool_and_right' (bool_and_left' (bool_and_left' h4))
      have hExOk : ∃ (p₁ p₂ eqRes : _) (hW : _) (hSynP : _),
          evalNorm (fm + 1) 0 (.fib X Y S Z f₀ g₀ u w p) (.fib hf hg hu hw hp) hfP pt.2 =
          .ok (castNormRes rfl rfl rfl
            ⟨.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w p) pt.1,
              .fib hf hg rU.val.pureOb rW.val.pureOb hSP hf₀P hg₀P hW hSynP rU.val rW.val p₁ p₂
                (.proof hZOb hZP hu hw huP hwP hp hpP pt.2 rU.eq rW.eq), eqRes⟩) := by
        dsimp only [evalNorm]
        rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)]
        dsimp only
        rw [hOkU']; dsimp only; rw [hOkW']; dsimp only; rw [hLegs]
        exact ⟨_, _, _, _, _, rfl⟩
      rcases hExOk with ⟨p₁, p₂, eqRes, hW, hSynP, hStep⟩
      refine ⟨fm + 1, _, hStep, ?_⟩
      rw [rbMor_fib_eq hf hg hu hw hp huP hwP hfP x pt, rbRel.eq_def]
      refine ⟨hxU, hxW, fun obsS ctxS hCtxS => ?_⟩
      have hOptU : evalNormOpt u hu huP pt = some ⟨rU.wSyn, rU.val⟩ := evalNormOpt_eq_some hOkU
      have hOptW : evalNormOpt w hw hwP pt = some ⟨rW.wSyn, rW.val⟩ := evalNormOpt_eq_some hOkW
      have hLhsEq : rbMor (.comp Z X S f₀ u) Z S (.comp hf hu) (wfProof_endpoints_isPure hp hpP).2.2.1 x pt =
          rbMor f₀ X S hf hf₀P (rbMor u Z X hu huP x pt) ⟨rU.wSyn, rU.val⟩ := by
        rw [rbMor_comp_eq hf hu hf₀P huP _ x pt, hOptU]
      have hRhsEq : rbMor (.comp Z Y S g₀ w) Z S (.comp hg hw) (wfProof_endpoints_isPure hp hpP).2.2.2 x pt =
          rbMor g₀ Y S hg hg₀P (rbMor w Z Y hw hwP x pt) ⟨rW.wSyn, rW.val⟩ := by
        rw [rbMor_comp_eq hg hw hg₀P hwP _ x pt, hOptW]
      have hProof := ihP hpP x pt hx obsS ctxS hCtxS
      rw [hLhsEq, hRhsEq] at hProof
      exact hProof
    | some pLegs =>
      rcases pLegs with ⟨⟨rfl, rfl, rfl⟩⟩
      have hX := (wfMor_obs hf).1
      have hY := (wfMor_obs hg).1
      have hProdOk := evalNormOpt_prod_fib hX hY rU.val.pureOb rW.val.pureOb
        (.fib hf hg hu hw hp) hfP (evalNormOpt_eq_some hOkU) (evalNormOpt_eq_some hOkW)
      rcases evalNormOpt_some_elim hProdOk with ⟨fP, resP, hOkP, hPtP⟩
      refine ⟨fP, resP, hOkP, ?_⟩
      rw [← hPtP, rbMor_fib_eq hf hg hu hw hp huP hwP hfP x pt]
      exact rbRel_mkProdPairVal hX hY rU.val.pureOb rW.val.pureOb hxU hxW
  · rw [rbMor_fib_eq hf hg hu hw hp huP hwP hfP x₁ pt₁, rbMor_fib_eq hf hg hu hw hp huP hwP hfP x₂ pt₂]
    cases obs with
    | pi1 _ _ _ _ _ _ _ k =>
      cases ctx with
      | pi1 ctxK =>
        rw [rbObsCtxValid_pi1] at hCtx
        have hTrU := ihu.2 x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr k ctxK hCtx
        refine ⟨fun w0 hw0 => ?_, fun w0 hw0 => ?_⟩
        · rcases hTrU.1 w0 hw0 with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩
        · rcases hTrU.2 w0 hw0 with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩
    | pi2 _ _ _ _ _ _ _ k =>
      cases ctx with
      | pi2 ctxK =>
        rw [rbObsCtxValid_pi2] at hCtx
        have hTrW := ihw.2 x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr k ctxK hCtx
        refine ⟨fun w0 hw0 => ?_, fun w0 hw0 => ?_⟩
        · rcases hTrW.1 w0 hw0 with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩
        · rcases hTrW.2 w0 hw0 with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩

theorem soundMor_eval {X Y : RawOb} (hX : WfOb X) (hY : WfOb Y) :
    SoundMor (.eval X Y) (rawProd (.exp Y X) X) Y (.eval hX hY) := by
  intro hfP
  have hXP : X.isPure = true := bool_and_left' hfP
  have hYP : Y.isPure = true := bool_and_right' hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases pt with ⟨vSyn, v⟩
    cases v with
    | fib hf0 hg0 hPX0 hPY0 hPS0 hPF0 hPG0 hSynWf0 hSynP0 vf va p₁ p₂ compat =>
      rw [rbRel.eq_def] at hx
      rcases hx with ⟨hxF, hxA, _⟩
      cases vf with
      | exp hY' hX' hEnv hPY' hPX' hPEnv envVal body hWfBody hPureBody =>
        rw [rbRel.eq_def] at hxF
        rcases hxF x.2 ⟨_, va⟩ hxA with ⟨fB, rB, hOkB, hRelB, _⟩
        have ⟨g, hGpt, hGeq⟩ :
            ∃ g : NormRes _ Y body _ → NormRes (rawProd (.exp Y X) X) Y (.eval X Y) vSyn,
              (∀ r, (⟨(g r).wSyn, (g r).val⟩ : NormPt Y) = ⟨r.wSyn, r.val⟩) ∧
              evalNorm (fB + 1) 0 (.eval X Y) (.eval hX hY) hfP
                (NormVal.fib hf0 hg0 hPX0 hPY0 hPS0 hPF0 hPG0 hSynWf0 hSynP0
                  (.exp hY' hX' hEnv hPY' hPX' hPEnv envVal body hWfBody hPureBody)
                  va p₁ p₂ compat) =
              mapNormRes g (evalNorm fB 0 body hWfBody hPureBody
                (mkProdPairVal hEnv hX hPEnv hPX' envVal va)) :=
          ⟨_, fun _ => rfl, by
            dsimp only [evalNorm]
            rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)]
            dsimp only
            rfl⟩
        refine ⟨fB + 1, g rB, ?_, ?_⟩
        · dsimp only
          rw [hGeq, hOkB]
          rfl
        · rw [rbMor_eval_eq hX hY hfP x ⟨vSyn, _⟩, hGpt rB]
          exact hRelB
  · rcases pt₁ with ⟨v₁Syn, v₁⟩
    rcases pt₂ with ⟨v₂Syn, v₂⟩
    cases v₁ with
    | fib hf1 hg1 hPX1 hPY1 hPS1 hPF1 hPG1 hSyn₁ hSynP1 vf₁ va₁ p₁₁ p₁₂ compat₁ =>
      cases v₂ with
      | fib hf2 hg2 hPX2 hPY2 hPS2 hPF2 hPG2 hSyn₂ hSynP2 vf₂ va₂ p₂₁ p₂₂ compat₂ =>
        rw [rbRel.eq_def] at hx₁ hx₂
        rcases hx₁ with ⟨_, hxA₁, _⟩
        rcases hx₂ with ⟨hxF₂, hxA₂, _⟩
        cases vf₂ with
        | exp hY' hX' hEnv₂ hPY' hPX' hPEnv₂ envVal₂ body₂ hWfBody₂ hPureBody₂ =>
          let hExpP : (RawOb.exp Y X).isPure = true := bool_and_intro' hYP hXP
          let hProdP : (rawProd (.exp Y X) X).isPure = true := rawProd_isPure (.exp Y X) X hExpP hXP
          let hPi2 : WfMor (.pi2 (.exp Y X) X .top (.bang (.exp Y X)) (.bang X)) (rawProd (.exp Y X) X) X :=
            .pi2 (.bang (.exp hY hX)) (.bang hX)
          let eqA := reTrans (reSym p₁₂) (reTrans (reCongR hPi2 hProdP hXP hProdP eq) p₂₂)
          let obsApp : OmegaObs (.exp Y X) := .app hX hY hXP hYP va₁ obs
          let obsPi1App : OmegaObs (rawProd (.exp Y X) X) :=
            .pi1 (.bang (.exp hY hX)) (.bang hX) hExpP hXP rfl hExpP hXP obsApp
          have hCtxPi1 : rbObsCtxValid (rawProd (.exp Y X) X) obsPi1App (.pi1 (.app x₁.2 ctx)) := by
            rw [rbObsCtxValid_pi1, rbObsCtxValid_app]
            exact ⟨hxA₁, hCtx⟩
          have hStepFn := (rbObsEqTransports_eq (rawProd (.exp Y X) X) x₁ x₂ plan).mp hTr obsPi1App (.pi1 (.app x₁.2 ctx)) hCtxPi1
          let planA : ObsEq X := .pi2 (.bang (.exp hY hX)) (.bang hX) hExpP hXP rfl hExpP hXP plan
          have hTransA : rbObsEqTransports X x₁.2 x₂.2 planA := rbObsEqTransports_pi2 _ _ _ _ _ _ _ hTr
          rw [rbRel.eq_def] at hxF₂
          rcases hxF₂ x₁.2 ⟨_, va₁⟩ hxA₁ with ⟨_, _, _, _, hStepArgFun⟩
          have hStepArg := hStepArgFun x₂.2 ⟨_, va₂⟩ eqA planA hxA₂ hTransA obs ctx hCtx
          rw [rbMor_eval_eq hX hY hfP x₁ ⟨v₁Syn, _⟩, rbMor_eval_eq hX hY hfP x₂ ⟨v₂Syn, _⟩]
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · rcases hStepFn.1 w hw with ⟨fFn, wMid, hOkFn, hwMid⟩
            rcases hStepArg.1 wMid hwMid with ⟨fArg, w', hOkArg, hw'⟩
            let fm := max fFn fArg
            have hFn' := evalObsEq_fuel_mono (Nat.le_max_left fFn fArg) plan obsPi1App true w hOkFn
            have hArg' := transportObsPt_fuel_mono (Nat.le_max_right fFn fArg) hWfBody₂ hPureBody₂ _ _ _ _ obs true wMid hOkArg
            have hStep :
                transportObsPt (fm + 1) 0 (.eval hX hY) hfP
                  (.fib hf1 hg1 hPX1 hPY1 hPS1 hPF1 hPG1 hSyn₁ hSynP1 vf₁ va₁ p₁₁ p₁₂ compat₁)
                  (.fib hf2 hg2 hPX2 hPY2 hPS2 hPF2 hPG2 hSyn₂ hSynP2
                    (.exp hY' hX' hEnv₂ hPY' hPX' hPEnv₂ envVal₂ body₂ hWfBody₂ hPureBody₂)
                    va₂ p₂₁ p₂₂ compat₂)
                  eq plan obs true w =
                bindEx (evalObsEq fm 0 plan obsPi1App true w) fun wIn =>
                  transportObsPt fm 0 hWfBody₂ hPureBody₂
                    (mkProdPairVal hEnv₂ hX' hPEnv₂ hPX' envVal₂ va₁)
                    (mkProdPairVal hEnv₂ hX' hPEnv₂ hPX' envVal₂ va₂)
                    (rePairCong .top _ X rfl hPEnv₂ hXP (reRefl envVal₂.wfSyn rfl hPEnv₂ envVal₂.pureSyn) eqA)
                    (.fibUnique (.id _) (.pi2 (.bang (.exp hY hX)) (.bang hX) hExpP hXP rfl hExpP hXP plan))
                    obs true wIn := rfl
            refine ⟨fm + 1, w', ?_, hw'⟩
            rw [hStep, hFn']
            exact hArg'
          · rcases hStepArg.2 w hw with ⟨fArg, wMid, hOkArg, hwMid⟩
            rcases hStepFn.2 wMid hwMid with ⟨fFn, w', hOkFn, hw'⟩
            let fm := max fArg fFn
            have hArg' := transportObsPt_fuel_mono (Nat.le_max_left fArg fFn) hWfBody₂ hPureBody₂ _ _ _ _ obs false w hOkArg
            have hFn' := evalObsEq_fuel_mono (Nat.le_max_right fArg fFn) plan obsPi1App false wMid hOkFn
            have hStep :
                transportObsPt (fm + 1) 0 (.eval hX hY) hfP
                  (.fib hf1 hg1 hPX1 hPY1 hPS1 hPF1 hPG1 hSyn₁ hSynP1 vf₁ va₁ p₁₁ p₁₂ compat₁)
                  (.fib hf2 hg2 hPX2 hPY2 hPS2 hPF2 hPG2 hSyn₂ hSynP2
                    (.exp hY' hX' hEnv₂ hPY' hPX' hPEnv₂ envVal₂ body₂ hWfBody₂ hPureBody₂)
                    va₂ p₂₁ p₂₂ compat₂)
                  eq plan obs false w =
                bindEx
                  (transportObsPt fm 0 hWfBody₂ hPureBody₂
                    (mkProdPairVal hEnv₂ hX' hPEnv₂ hPX' envVal₂ va₁)
                    (mkProdPairVal hEnv₂ hX' hPEnv₂ hPX' envVal₂ va₂)
                    (rePairCong .top _ X rfl hPEnv₂ hXP (reRefl envVal₂.wfSyn rfl hPEnv₂ envVal₂.pureSyn) eqA)
                    (.fibUnique (.id _) (.pi2 (.bang (.exp hY hX)) (.bang hX) hExpP hXP rfl hExpP hXP plan))
                    obs false w)
                  fun wIn => evalObsEq fm 0 plan obsPi1App false wIn := rfl
            refine ⟨fm + 1, w', ?_, hw'⟩
            rw [hStep, hArg']
            exact hFn'

theorem soundMor_curry {X Y Z : RawOb} {body : RawMor}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hBody : WfMor body (rawProd Z X) Y)
    (ihBody : SoundMor body (rawProd Z X) Y hBody) :
    SoundMor (.curry X Y Z body) Z (.exp Y X) (.curry hX hY hZ hBody) := by
  intro hfP
  have hBodyP : body.isPure = true := bool_and_right' hfP
  have h1 := bool_and_left' hfP
  have hZP : Z.isPure = true := bool_and_right' h1
  have hXP : X.isPure = true := bool_and_left' (bool_and_left' h1)
  have ih := ihBody hBodyP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases evalNormOpt_some_elim (evalNormOpt_curry hX hY hZ hBody hfP pt) with ⟨fuel, res, hOk, hPt⟩
    refine ⟨fuel, res, hOk, ?_⟩
    rw [← hPt, rbMor_curry_eq hX hY hZ hBody hBodyP hfP hZP hXP x pt]
    rw [rbRel.eq_def]
    intro a ptA ha
    have hRelPair := rbRel_mkProdPairVal hZ hX hZP hXP hx ha
    rcases ih.1 (x, a) ⟨_, mkProdPairVal hZ hX hZP hXP pt.2 ptA.2⟩ hRelPair with ⟨fB, rB, hOkB, hRelB⟩
    refine ⟨fB, rB, hOkB, hRelB, fun a₂ ptA₂ eqA planA ha₂ hTrA obsY ctxY hCtxY => ?_⟩
    have hRelPair₂ := rbRel_mkProdPairVal hZ hX hZP hXP hx ha₂
    have hTrPair : rbObsEqTransports (rawProd Z X) (x, a) (x, a₂) (.fibUnique (.id Z) planA) :=
      rbObsEqTransports_fibUnique
        (by rw [rbObsEqTransports_eq]; intro o _ _; exact ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩)
        hTrA
    exact ih.2 (x, a) (x, a₂) ⟨_, mkProdPairVal hZ hX hZP hXP pt.2 ptA.2⟩ ⟨_, mkProdPairVal hZ hX hZP hXP pt.2 ptA₂.2⟩
      _ (.fibUnique (.id Z) planA) hRelPair hRelPair₂ hTrPair obsY ctxY hCtxY
  · cases obs with
    | app _ _ _ _ va k =>
      cases ctx with
      | app a ctxK =>
        rw [rbObsCtxValid_app] at hCtx
        rcases hCtx with ⟨ha, hCtxK⟩
        have hRelPair₁ := rbRel_mkProdPairVal hZ hX hZP hXP hx₁ ha
        have hRelPair₂ := rbRel_mkProdPairVal hZ hX hZP hXP hx₂ ha
        have hTrPair : rbObsEqTransports (rawProd Z X) (x₁, a) (x₂, a) (.fibUnique plan (.id X)) :=
          rbObsEqTransports_fibUnique hTr
            (by rw [rbObsEqTransports_eq]; intro o _ _; exact ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩)
        have hTrB := ih.2 (x₁, a) (x₂, a)
          ⟨_, mkProdPairVal hZ hX hZP hXP pt₁.2 va⟩ ⟨_, mkProdPairVal hZ hX hZP hXP pt₂.2 va⟩
          (rePairCong .top Z X rfl hZP hXP eq (reRefl va.wfSyn rfl hXP va.pureSyn))
          (.fibUnique plan (.id X)) hRelPair₁ hRelPair₂ hTrPair k ctxK hCtxK
        rw [rbMor_curry_eq hX hY hZ hBody hBodyP hfP hZP hXP x₁ pt₁,
            rbMor_curry_eq hX hY hZ hBody hBodyP hfP hZP hXP x₂ pt₂]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases hTrB.1 w hw with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩
        · rcases hTrB.2 w hw with ⟨ft, w', hOkT, hw'⟩
          exact ⟨ft + 1, w', hOkT, hw'⟩

theorem soundMor_zero : SoundMor .zero .top .nat .zero := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun _ _ _ _ _ _ _ _ _ obs _ _ => False.elim (omegaObs_nat_absurd obs)⟩
  rcases evalNormOpt_some_elim evalNormOpt_zero with ⟨fuel, res, hOk, hPt⟩
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | top =>
    refine ⟨fuel, res, hOk, ?_⟩
    rw [rbMor_zero_eq hfP ⟨.id .top, .top⟩, ← hPt, rbRel.eq_def]

theorem soundMor_suc : SoundMor .suc .nat .nat .suc := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun _ _ _ _ _ _ _ _ _ obs _ _ => False.elim (omegaObs_nat_absurd obs)⟩
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | nat m =>
    rw [rbRel.eq_def] at hx
    subst hx
    rcases evalNormOpt_some_elim (evalNormOpt_suc m) with ⟨fuel, res, hOk, hPt⟩
    refine ⟨fuel, res, hOk, ?_⟩
    rw [rbMor_suc_eq hfP m ⟨rawNumeral m, .nat m⟩, ← hPt, rbRel.eq_def]

theorem soundMor_natRec_aux {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hXP : X.isPure = true) (hzP : z.isPure = true) (hsP : s.isPure = true)
    (ihZ : SoundMor z .top X hz) (ihS : SoundMor s X X hs) :
    ∀ n : Nat,
      let base : Option (RbEl X × NormPt X) :=
        Option.map (fun ptZ => (rbMor z .top X hz hzP () ⟨.id .top, .top⟩, ptZ))
          (evalNormOpt z hz hzP ⟨.id .top, .top⟩)
      let stepFn : Nat → Option (RbEl X × NormPt X) → Option (RbEl X × NormPt X) :=
        fun _ ih => match ih with
          | none => none
          | some (accX, accPt) =>
            Option.map (fun ptS => (rbMor s X X hs hsP accX accPt, ptS)) (evalNormOpt s hs hsP accPt)
      ∃ (fuel : Nat) (res : NormRes .nat X (.natRec X z s) (rawNumeral n)) (accX : RbEl X),
        evalNatRec fuel 0 X z s hz hs hXP hzP hsP n = .ok res ∧
        Nat.rec base stepFn n = some (accX, ⟨res.wSyn, res.val⟩) ∧
        rbRel X accX ⟨res.wSyn, res.val⟩ := by
  intro n base stepFn
  induction n with
  | zero =>
    rcases (ihZ hzP).1 () ⟨.id .top, .top⟩ (by rw [rbRel.eq_def]; trivial) with ⟨fZ, rZ, hOkZ, hxZ⟩
    have hOptZ : evalNormOpt z hz hzP ⟨.id .top, .top⟩ = some ⟨rZ.wSyn, rZ.val⟩ :=
      evalNormOpt_eq_some hOkZ
    cases hOut : evalNatRec (fZ + 1) 0 X z s hz hs hXP hzP hsP 0 with
    | error e =>
      exfalso
      dsimp only [evalNatRec] at hOut
      rw [hOkZ] at hOut; cases hOut
    | ok res =>
      refine ⟨fZ + 1, res, rbMor z .top X hz hzP () ⟨.id .top, .top⟩, hOut, ?_, ?_⟩
      · dsimp only [evalNatRec] at hOut
        rw [hOkZ] at hOut
        cases (Except.ok.inj hOut)
        change base = some (_, ⟨rZ.wSyn, rZ.val⟩)
        dsimp only [base]
        rw [hOptZ]
        rfl
      · dsimp only [evalNatRec] at hOut
        rw [hOkZ] at hOut
        cases (Except.ok.inj hOut)
        exact hxZ
  | succ k ih =>
    rcases ih with ⟨fK, rK, accK, hOkK, hRecK, hRelK⟩
    rcases (ihS hsP).1 accK ⟨rK.wSyn, rK.val⟩ hRelK with ⟨fS, rS, hOkS, hxS⟩
    have hOptS : evalNormOpt s hs hsP ⟨rK.wSyn, rK.val⟩ = some ⟨rS.wSyn, rS.val⟩ :=
      evalNormOpt_eq_some hOkS
    let fm := max fK fS
    have hOkK' := evalNatRec_fuel_mono (Nat.le_max_left fK fS) X z s hz hs hXP hzP hsP k hOkK
    have hOkS' := evalNorm_fuel_mono (Nat.le_max_right fK fS) s hs hsP rK.val hOkS
    cases hOut : evalNatRec (fm + 1) 0 X z s hz hs hXP hzP hsP (k + 1) with
    | error e =>
      exfalso
      dsimp only [evalNatRec] at hOut
      rw [hOkK'] at hOut; dsimp only at hOut
      rw [hOkS'] at hOut; cases hOut
    | ok res =>
      refine ⟨fm + 1, res, rbMor s X X hs hsP accK ⟨rK.wSyn, rK.val⟩, hOut, ?_, ?_⟩
      · dsimp only [evalNatRec] at hOut
        rw [hOkK'] at hOut; dsimp only at hOut
        rw [hOkS'] at hOut
        cases (Except.ok.inj hOut)
        change stepFn k (Nat.rec base stepFn k) = some (_, ⟨rS.wSyn, rS.val⟩)
        rw [hRecK]
        dsimp only [stepFn]
        rw [hOptS]
        rfl
      · dsimp only [evalNatRec] at hOut
        rw [hOkK'] at hOut; dsimp only at hOut
        rw [hOkS'] at hOut
        cases (Except.ok.inj hOut)
        exact hxS

theorem rbMor_natRec_eq {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (hzP : z.isPure = true) (hsP : s.isPure = true)
    (hfP : (RawMor.natRec X z s).isPure = true) (n : Nat) (pt : NormPt .nat) :
    rbMor (.natRec X z s) .nat X (.natRec hz hs) hfP n pt =
      let base : Option (RbEl X × NormPt X) :=
        Option.map (fun ptZ => (rbMor z .top X hz hzP () ⟨.id .top, .top⟩, ptZ))
          (evalNormOpt z hz hzP ⟨.id .top, .top⟩)
      let stepFn : Nat → Option (RbEl X × NormPt X) → Option (RbEl X × NormPt X) :=
        fun _ ih => match ih with
          | none => none
          | some (accX, accPt) =>
            Option.map (fun ptS => (rbMor s X X hs hsP accX accPt, ptS)) (evalNormOpt s hs hsP accPt)
      match Nat.rec (motive := fun _ => Option (RbEl X × NormPt X)) base stepFn n with
      | some (xN, _) => xN
      | none => RbEl.default X := by
  conv => lhs; rw [rbMor.eq_def]

theorem soundMor_natRec {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (ihZ : SoundMor z .top X hz) (ihS : SoundMor s X X hs) :
    SoundMor (.natRec X z s) .nat X (.natRec hz hs) := by
  intro hfP
  have h1 := bool_and_left' hfP
  have hXP : X.isPure = true := bool_and_left' h1
  have hzP : z.isPure = true := bool_and_right' h1
  have hsP : s.isPure = true := bool_and_right' hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ _ obs ctx _ => ?_⟩
  · rcases pt with ⟨vSyn, v⟩
    cases v with
    | nat m =>
      rw [rbRel.eq_def] at hx
      subst hx
      rcases soundMor_natRec_aux hz hs hXP hzP hsP ihZ ihS m with
        ⟨fN, rN, accN, hOkN, hRecN, hRelN⟩
      cases hOut : evalNorm (fN + 1) 0 (.natRec X z s) (.natRec hz hs) hfP (.nat m) with
      | error e =>
        exfalso
        dsimp only [evalNorm] at hOut
        rw [matchDivModFast?_none_of_dom_ne (by intro c; cases c)] at hOut
        dsimp only at hOut
        rw [hOkN] at hOut; cases hOut
      | ok res =>
        refine ⟨fN + 1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut
        rw [matchDivModFast?_none_of_dom_ne (by intro c; cases c)] at hOut
        dsimp only at hOut
        rw [hOkN] at hOut
        cases (Except.ok.inj hOut)
        rw [rbMor_natRec_eq hz hs hzP hsP hfP m ⟨rawNumeral m, .nat m⟩]
        dsimp only
        rw [hRecN]
        exact hRelN
  · rcases pt₁ with ⟨v₁Syn, v₁⟩
    rcases pt₂ with ⟨v₂Syn, v₂⟩
    cases v₁ with
    | nat m₁ =>
      cases v₂ with
      | nat m₂ =>
        rw [rbRel.eq_def] at hx₁ hx₂
        subst hx₁ hx₂
        have hEqM : m₁ = m₂ := rawEq_numeral_inj eq
        subst hEqM
        refine ⟨fun w hw => ⟨1, w, ?_, hw⟩, fun w hw => ⟨1, w, ?_, hw⟩⟩
        · dsimp only [transportObsPt]; split
          · rfl
          · contradiction
        · dsimp only [transportObsPt]; split
          · rfl
          · contradiction

theorem soundMor_true : SoundMor .true .top .omega .true := by
  intro hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases pt with ⟨vSyn, v⟩
    cases v with
    | top =>
      cases hOut : evalNorm 1 0 .true .true hfP .top with
      | error e =>
        exfalso; dsimp only [evalNorm] at hOut
        rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
        cases hOut
      | ok res =>
        refine ⟨1, res, hOut, ?_⟩
        dsimp only [evalNorm] at hOut
        rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
        cases (Except.ok.inj hOut)
        rw [rbRel.eq_def, rbMor_true_eq hfP ⟨.id .top, .top⟩]
        intro wit hWit mSyn eqF
        subst hWit
        refine ⟨_, by unfold omegaWitToTrueEq; dsimp only [castNormRes]; rw [eqMor?_self]⟩
  · rw [rbMor_true_eq hfP pt₁, rbMor_true_eq hfP pt₂]
    cases obs with
    | done =>
      exact transportMorObs_true pt₁.2 pt₂.2 eq plan _

theorem soundMor_chi {A B : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g A B)
    (hm : WfProof mono (.fib A A B g g) A (.pi1 A A B g g) (.pi2 A A B g g)) :
    SoundMor (.chi A B g mono) B .omega (.chi hg hm) := by
  intro hfP
  have h1 := bool_and_left' hfP
  have hgP : g.isPure = true := bool_and_right' h1
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · cases hOut : evalNorm 1 0 (.chi A B g mono) (.chi hg hm) hfP pt.2 with
    | error e =>
      exfalso; dsimp only [evalNorm] at hOut
      rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
      cases hOut
    | ok res =>
      refine ⟨1, res, hOut, ?_⟩
      dsimp only [evalNorm] at hOut
      rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
      cases (Except.ok.inj hOut)
      rw [rbRel.eq_def, rbMor_chi_eq hg hm hgP hfP x pt]
      intro wit hWit mSyn eqF
      rcases hWit with ⟨a, xSyn, vx, eqW, planW, hWitEq, _, _⟩
      subst hWitEq
      dsimp only [castNormRes] at eqF
      exact omegaWitToTrueEq_chi_self eqF vx eqW planW
  · cases obs with
    | done =>
      cases ctx with
      | done =>
        rw [rbMor_chi_eq hg hm hgP hfP x₁ pt₁, rbMor_chi_eq hg hm hgP hfP x₂ pt₂]
        dsimp only [evalObs]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases hw with ⟨a, xSyn, vx, eqW, planW, hWEq, haRel, haTr⟩
          subst hWEq
          refine ⟨1, .chi A B g mono pt₂.1 xSyn vx (reTrans eqW eq) (.trans planW plan), ?_, ?_⟩
          · dsimp only [transportObsPt, bindOptEx]
            rw [tryCastChiWitWf_eq, tryCastChiWit_self A B g pt₁.1 xSyn mono vx eqW planW]
          · refine ⟨a, xSyn, vx, reTrans eqW eq, .trans planW plan, rfl, haRel, ?_⟩
            exact rbObsEqTransports_trans haTr hTr
        · rcases hw with ⟨a, xSyn, vx, eqW, planW, hWEq, haRel, haTr⟩
          subst hWEq
          refine ⟨1, .chi A B g mono pt₁.1 xSyn vx (reTrans eqW (reSym eq)) (.trans planW (.sym plan)), ?_, ?_⟩
          · dsimp only [transportObsPt, bindOptEx]
            rw [tryCastChiWitWf_eq, tryCastChiWit_self A B g pt₂.1 xSyn mono vx eqW planW]
          · refine ⟨a, xSyn, vx, reTrans eqW (reSym eq), .trans planW (.sym plan), rfl, haRel, ?_⟩
            exact rbObsEqTransports_trans haTr (rbObsEqTransports_sym hTr)

theorem soundMor_im {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) :
    SoundMor (.im E B pr) B .omega (.im hPr) := by
  intro hfP
  have hprP : pr.isPure = true := bool_and_right' hfP
  refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · cases hOut : evalNorm 1 0 (.im E B pr) (.im hPr) hfP pt.2 with
    | error e =>
      exfalso; dsimp only [evalNorm] at hOut
      rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
      cases hOut
    | ok res =>
      refine ⟨1, res, hOut, ?_⟩
      dsimp only [evalNorm] at hOut
      rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
      cases (Except.ok.inj hOut)
      rw [rbRel.eq_def, rbMor_im_eq hPr hprP hfP x pt]
      intro wit hWit mSyn eqF
      rcases hWit with ⟨e, eSyn, ve, eqW, planW, hWitEq, _, _⟩
      subst hWitEq
      dsimp only [castNormRes] at eqF
      exact omegaWitToTrueEq_im_self eqF ve eqW planW
  · cases obs with
    | done =>
      cases ctx with
      | done =>
        rw [rbMor_im_eq hPr hprP hfP x₁ pt₁, rbMor_im_eq hPr hprP hfP x₂ pt₂]
        dsimp only [evalObs]
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases hw with ⟨e, eSyn, ve, eqW, planW, hWEq, heRel, heTr⟩
          subst hWEq
          refine ⟨1, .im E B pr pt₂.1 eSyn ve (reTrans eqW eq) (.trans planW plan), ?_, ?_⟩
          · dsimp only [transportObsPt, bindOptEx]
            rw [tryCastImWitWf_eq, tryCastImWit_self E B pr pt₁.1 eSyn ve eqW planW]
          · refine ⟨e, eSyn, ve, reTrans eqW eq, .trans planW plan, rfl, heRel, ?_⟩
            exact rbObsEqTransports_trans heTr hTr
        · rcases hw with ⟨e, eSyn, ve, eqW, planW, hWEq, heRel, heTr⟩
          subst hWEq
          refine ⟨1, .im E B pr pt₁.1 eSyn ve (reTrans eqW (reSym eq)) (.trans planW (.sym plan)), ?_, ?_⟩
          · dsimp only [transportObsPt, bindOptEx]
            rw [tryCastImWitWf_eq, tryCastImWit_self E B pr pt₂.1 eSyn ve eqW planW]
          · refine ⟨e, eSyn, ve, reTrans eqW (reSym eq), .trans planW (.sym plan), rfl, heRel, ?_⟩
            exact rbObsEqTransports_trans heTr (rbObsEqTransports_sym hTr)

theorem soundMor_omega {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y)
    (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (ihM : SoundProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g) hm) :
    SoundMor (.omega X Y g mono) (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega hg hm) := by
  intro hfP
  have hmP : mono.isPure = true := bool_and_right' hfP
  have h1 := bool_and_left' hfP
  have hgP : g.isPure = true := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hYP : Y.isPure = true := bool_and_right' h2
  have hXP : X.isPure = true := bool_and_left' h2
  cases hAs : asIdMor? g with
  | some p =>
    rcases p with ⟨X', ⟨hId⟩⟩
    subst hId
    cases hg with
    | id hX =>
      refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
      · rcases pt with ⟨vSyn, v⟩
        cases v with
        | fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat' =>
          cases hOut : evalNorm 1 0 (.omega X X (.id X) mono) (.omega (.id hX) hm) hfP
              (.fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat') with
          | error e =>
            exfalso; dsimp only [evalNorm] at hOut
            rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
            dsimp only [asIdMor?] at hOut; cases hOut
          | ok res =>
            refine ⟨1, res, hOut, ?_⟩
            dsimp only [evalNorm] at hOut
            rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
            dsimp only [asIdMor?, omegaIdStep, omegaIdFast, castNormRes] at hOut
            cases (Except.ok.inj hOut)
            have hRbEq : rbMor (.omega X X (.id X) mono) _ X (.omega (.id hX) hm) hfP x
                ⟨vSyn, .fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat'⟩ = x.1 := by
              rw [rbMor.eq_def]; rfl
            rw [hRbEq]
            rw [rbRel.eq_def] at hx
            exact hx.1
      · have hRbEq₁ : rbMor (.omega X X (.id X) mono) _ X (.omega (.id hX) hm) hfP x₁ pt₁ = x₁.1 := by
          rw [rbMor.eq_def]; rfl
        have hRbEq₂ : rbMor (.omega X X (.id X) mono) _ X (.omega (.id hX) hm) hfP x₂ pt₂ = x₂.1 := by
          rw [rbMor.eq_def]; rfl
        rw [hRbEq₁, hRbEq₂]
        have hTrPi1 := (rbObsEqTransports_eq _ x₁ x₂ plan).mp hTr
          (.pi1 (.chi (.id hX) hm) .true hYP rfl rfl (bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hgP) hmP) rfl obs)
          (.pi1 ctx) (by rw [rbObsCtxValid_pi1]; exact hCtx)
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases hTrPi1.1 w hw with ⟨ft, w', hOkT, hw'⟩
          refine ⟨ft + 1, w', ?_, hw'⟩
          dsimp only [transportObsPt]; exact hOkT
        · rcases hTrPi1.2 w hw with ⟨ft, w', hOkT, hw'⟩
          refine ⟨ft + 1, w', ?_, hw'⟩
          dsimp only [transportObsPt]; exact hOkT
  | none =>
    refine ⟨fun x pt hx => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
    · rcases rbMor_omega_spec hg hm hfP hAs hx with ⟨ex, hExt, hRelA, _⟩
      rcases extractChiOpt_some_elim hExt with ⟨fWit, wit, hOkWit, hCastWit⟩
      rcases pt with ⟨vSyn, v⟩
      cases v with
      | fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat =>
        have hNotNone : ∀ c, compat = .none → c := by
          intro c hc
          have hWitCheck := hx
          rw [rbRel.eq_def] at hWitCheck
          have hC := hWitCheck.2.2 .done .done (by simp)
          rw [hc] at hC
          exact False.elim hC
        let vF : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) vSyn :=
          .fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat
        have hDmNone : matchDivModFast? (.omega X Y g mono) (.fib Y .top .omega (.chi X Y g mono) .true) X = none := by
          cases matchDivModFast? (.omega X Y g mono) (.fib Y .top .omega (.chi X Y g mono) .true) X with
          | none => rfl
          | some p => exact absurd p.down.2.2 (by intro c; cases c)
        have hRed :
            ∃ eqP : (xW : (xSyn : RawMor) ×' NormVal X xSyn ×' RawEq .top Y (.comp .top X Y g xSyn) (NormVal.syn vy) ×' ObsEq Y) →
                RawEq .top X (.comp .top (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega X Y g mono) vSyn) xW.1,
              evalNorm (fWit + 1) 0 (.omega X Y g mono) (.omega hg hm) hfP vF =
              bindEx (extractFibOmegaWitness fWit 0 vF) fun wit' =>
                bindOptEx "omega: witness mismatch" (tryCastChiWitWf hg vy.wfSyn wit') fun xW =>
                  .ok (castNormRes rfl rfl rfl ⟨xW.1, xW.2.1, eqP xW⟩) := by
          cases compat with
          | none => exact False.elim (hNotNone False rfl)
          | proof _ _ _ _ _ _ _ _ _ _ _ =>
            dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rw [hAs]; exact ⟨_, rfl⟩
          | obs _ =>
            dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rw [hAs]; exact ⟨_, rfl⟩
        rcases hRed with ⟨eqP, hEqRed⟩
        have hStepOk : ∃ res : NormRes _ X (.omega X Y g mono) vSyn,
            evalNorm (fWit + 1) 0 (.omega X Y g mono) (.omega hg hm) hfP vF = .ok res ∧
            (⟨res.wSyn, res.val⟩ : NormPt X) = ⟨ex.1, ex.2.1⟩ := by
          rw [hEqRed]
          dsimp only [bindEx, bindOptEx]
          rw [hOkWit]; dsimp only; rw [tryCastChiWitWf_eq]; erw [hCastWit]
          exact ⟨_, rfl, rfl⟩
        rcases hStepOk with ⟨res, hOk, hPtEq⟩
        refine ⟨fWit + 1, res, hOk, ?_⟩
        rw [hPtEq]
        exact hRelA
    · rcases rbMor_omega_spec hg hm hfP hAs hx₁ with ⟨ex₁, hExt₁, hRel₁, hTr₁⟩
      rcases rbMor_omega_spec hg hm hfP hAs hx₂ with ⟨ex₂, hExt₂, hRel₂, hTr₂⟩
      rcases extractChiOpt_some_elim hExt₁ with ⟨fWit₁, wit₁, hOkWit₁, hCast₁⟩
      rcases extractChiOpt_some_elim hExt₂ with ⟨fWit₂, wit₂, hOkWit₂, hCast₂⟩
      rcases pt₁ with ⟨v₁Syn, v₁⟩
      rcases pt₂ with ⟨v₂Syn, v₂⟩
      cases v₁ with
      | fib hf₁' hg₁' hPY₁' hTop₁' hOm₁' hChiP₁' hTrueP₁' hSynWf₁' hSynP₁' vy₁ vTop₁ p₁₁ p₁₂ compat₁ =>
        cases v₂ with
        | fib hf₂' hg₂' hPY₂' hTop₂' hOm₂' hChiP₂' hTrueP₂' hSynWf₂' hSynP₂' vy₂ vTop₂ p₂₁ p₂₂ compat₂ =>
          let hXOb := (wfMor_obs hg).1
          let hYOb := (wfMor_obs hg).2
          let hChiP := bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hgP) hmP
          let pi1Om : WfMor (.pi1 Y .top .omega (.chi X Y g mono) .true)
              (.fib Y .top .omega (.chi X Y g mono) .true) Y := .pi1 (.chi hg hm) .true
          let v₁F : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) v₁Syn :=
            .fib hf₁' hg₁' hPY₁' hTop₁' hOm₁' hChiP₁' hTrueP₁' hSynWf₁' hSynP₁' vy₁ vTop₁ p₁₁ p₁₂ compat₁
          let v₂F : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) v₂Syn :=
            .fib hf₂' hg₂' hPY₂' hTop₂' hOm₂' hChiP₂' hTrueP₂' hSynWf₂' hSynP₂' vy₂ vTop₂ p₂₁ p₂₂ compat₂
          let eqGx₁ := ex₁.2.2.1
          let eqGx₂ := ex₂.2.2.1
          let vx₁ := ex₁.2.1
          let vx₂ := ex₂.2.1
          let planGx₁ := ex₁.2.2.2
          let planGx₂ := ex₂.2.2.2
          let hSrcP := v₁F.pureOb
          let stepA := reTrans eqGx₁ (reTrans (reSym p₁₁) (reCongR pi1Om hSrcP hYP hSrcP eq))
          let eqGxBoth := reTrans stepA (reTrans p₂₁ (reSym eqGx₂))
          let uMor := RawMor.fib X X Y .top g g ex₁.1 ex₂.1 eqGxBoth.raw
          let huMor : WfMor uMor .top (.fib X X Y g g) := .fib hg hg vx₁.wfSyn vx₂.wfSyn eqGxBoth.hWf
          let huMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
            (bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hXP) hYP) rfl) hgP) hgP)
            vx₁.pureSyn) vx₂.pureSyn) eqGxBoth.hPure
          let p1U := reFib1 hg hg vx₁.wfSyn vx₂.wfSyn hXP hXP hYP rfl hgP hgP vx₁.pureSyn vx₂.pureSyn eqGxBoth
          let p2U := reFib2 hg hg vx₁.wfSyn vx₂.wfSyn hXP hXP hYP rfl hgP hgP vx₁.pureSyn vx₂.pureSyn eqGxBoth
          let planGxBoth : ObsEq Y :=
            .trans planGx₁ (.trans (.pi1 (.chi hg hm) .true hYP rfl rfl hChiP rfl plan) (.sym planGx₂))
          let uVal : NormVal (.fib X X Y g g) uMor :=
            .fib hg hg hXP hXP hYP hgP hgP huMor huMorP vx₁ vx₂ p1U p2U (.obs planGxBoth)
          have hTrPlan : rbObsEqTransports Y x₁.1 x₂.1 (.pi1 (.chi hg hm) .true hYP rfl rfl hChiP rfl plan) :=
            rbObsEqTransports_pi1 (.chi hg hm) .true hYP rfl rfl hChiP rfl hTr
          have hTrBoth : rbObsEqTransports Y (rbMor g X Y hg hgP _ ⟨ex₁.1, vx₁⟩) (rbMor g X Y hg hgP _ ⟨ex₂.1, vx₂⟩) planGxBoth :=
            rbObsEqTransports_trans hTr₁ (rbObsEqTransports_trans hTrPlan (rbObsEqTransports_sym hTr₂))
          have hRelU : rbRel (.fib X X Y g g)
              (rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₁ ⟨v₁Syn, v₁F⟩,
               rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₂ ⟨v₂Syn, v₂F⟩) ⟨uMor, uVal⟩ := by
            rw [rbRel.eq_def]
            refine ⟨hRel₁, hRel₂, fun obsY ctxY hCtxY => ?_⟩
            have hp1Eq : rbMor (.pi1 X X Y g g) (.fib X X Y g g) X (.pi1 hg hg)
                (wfProof_endpoints_isPure hm hmP).2.2.1
                (rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₁ ⟨v₁Syn, v₁F⟩,
                 rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₂ ⟨v₂Syn, v₂F⟩) ⟨uMor, uVal⟩ =
                rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₁ ⟨v₁Syn, v₁F⟩ :=
              rbMor_pi1_eq hg hg _ _ _
            have hp2Eq : rbMor (.pi2 X X Y g g) (.fib X X Y g g) X (.pi2 hg hg)
                (wfProof_endpoints_isPure hm hmP).2.2.2
                (rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₁ ⟨v₁Syn, v₁F⟩,
                 rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₂ ⟨v₂Syn, v₂F⟩) ⟨uMor, uVal⟩ =
                rbMor (.omega X Y g mono) _ X (.omega hg hm) hfP x₂ ⟨v₂Syn, v₂F⟩ :=
              rbMor_pi2_eq hg hg _ _ _
            exact (rbObsEqTransports_eq Y _ _ planGxBoth).mp hTrBoth obsY ctxY hCtxY
          have hPrfU := ihM hmP _ ⟨uMor, uVal⟩ hRelU obs ctx hCtx
          rw [rbMor_pi1_eq hg hg _ _ _, rbMor_pi2_eq hg hg _ _ _] at hPrfU
          refine ⟨fun w hw => ?_, fun w hw => ?_⟩
          · rcases hPrfU.1 w hw with ⟨fM, w', hOkM, hw'⟩
            let fm := max fWit₁ (max fWit₂ fM)
            have h1' := extractFibOmegaWitness_fuel_mono (show fWit₁ ≤ fm from Nat.le_max_left _ _) v₁F hOkWit₁
            have h2' := extractFibOmegaWitness_fuel_mono (show fWit₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) v₂F hOkWit₂
            have hm' := evalProofObs_fuel_mono (show fM ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              mono hm hmP uVal obs true w hOkM
            have hRedT :
                transportObsPt (fm + 1) 0 (.omega hg hm) hfP
                  (.fib hf₁' hg₁' hPY₁' hTop₁' hOm₁' hChiP₁' hTrueP₁' hSynWf₁' hSynP₁' vy₁ vTop₁ p₁₁ p₁₂ compat₁)
                  (.fib hf₂' hg₂' hPY₂' hTop₂' hOm₂' hChiP₂' hTrueP₂' hSynWf₂' hSynP₂' vy₂ vTop₂ p₂₁ p₂₂ compat₂)
                  eq plan obs true w =
                bindEx (extractFibOmegaWitness fm 0 v₁F) fun w₁ =>
                  bindEx (extractFibOmegaWitness fm 0 v₂F) fun w₂ =>
                    bindOptEx "transportObsPt.omega: lhs witness mismatch"
                      (tryCastChiWitWf hg vy₁.wfSyn w₁) fun x₁' =>
                      bindOptEx "transportObsPt.omega: rhs witness mismatch"
                        (tryCastChiWitWf hg vy₂.wfSyn w₂) fun x₂' =>
                        let eqGxBoth' := reTrans (reTrans x₁'.2.2.1 (reTrans (reSym p₁₁) (reCongR pi1Om hSrcP hYP hSrcP eq))) (reTrans p₂₁ (reSym x₂'.2.2.1))
                        let huMor' : WfMor (.fib X X Y .top g g x₁'.1 x₂'.1 eqGxBoth'.raw) .top (.fib X X Y g g) :=
                          .fib hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn eqGxBoth'.hWf
                        let huMorP' := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                          (bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hXP) hYP) rfl) hgP) hgP)
                          x₁'.2.1.pureSyn) x₂'.2.1.pureSyn) eqGxBoth'.hPure
                        let p1U' := reFib1 hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn hXP hXP hYP rfl hgP hgP x₁'.2.1.pureSyn x₂'.2.1.pureSyn eqGxBoth'
                        let p2U' := reFib2 hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn hXP hXP hYP rfl hgP hgP x₁'.2.1.pureSyn x₂'.2.1.pureSyn eqGxBoth'
                        let planGxBoth' : ObsEq Y :=
                          .trans x₁'.2.2.2 (.trans (.pi1 (.chi hg hm) .true hYP rfl rfl hChiP rfl plan) (.sym x₂'.2.2.2))
                        let uVal' : NormVal (.fib X X Y g g) _ :=
                          .fib hg hg hXP hXP hYP hgP hgP huMor' huMorP' x₁'.2.1 x₂'.2.1 p1U' p2U' (.obs planGxBoth')
                        evalProofObs fm 0 mono hm hmP uVal' obs true w := by
              dsimp only [transportObsPt]
              rw [hAs]; dsimp only
              rfl
            refine ⟨fm + 1, w', ?_, hw'⟩
            dsimp only [v₁F, v₂F]
            rw [hRedT]
            dsimp only [bindEx, bindOptEx]
            erw [h1']; dsimp only; erw [h2']; dsimp only
            rw [tryCastChiWitWf_eq]; erw [hCast₁]; dsimp only
            rw [tryCastChiWitWf_eq]; erw [hCast₂]; dsimp only; exact hm'
          · rcases hPrfU.2 w hw with ⟨fM, w', hOkM, hw'⟩
            let fm := max fWit₁ (max fWit₂ fM)
            have h1' := extractFibOmegaWitness_fuel_mono (show fWit₁ ≤ fm from Nat.le_max_left _ _) v₁F hOkWit₁
            have h2' := extractFibOmegaWitness_fuel_mono (show fWit₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) v₂F hOkWit₂
            have hm' := evalProofObs_fuel_mono (show fM ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
              mono hm hmP uVal obs false w hOkM
            have hRedF :
                transportObsPt (fm + 1) 0 (.omega hg hm) hfP
                  (.fib hf₁' hg₁' hPY₁' hTop₁' hOm₁' hChiP₁' hTrueP₁' hSynWf₁' hSynP₁' vy₁ vTop₁ p₁₁ p₁₂ compat₁)
                  (.fib hf₂' hg₂' hPY₂' hTop₂' hOm₂' hChiP₂' hTrueP₂' hSynWf₂' hSynP₂' vy₂ vTop₂ p₂₁ p₂₂ compat₂)
                  eq plan obs false w =
                bindEx (extractFibOmegaWitness fm 0 v₁F) fun w₁ =>
                  bindEx (extractFibOmegaWitness fm 0 v₂F) fun w₂ =>
                    bindOptEx "transportObsPt.omega: lhs witness mismatch"
                      (tryCastChiWitWf hg vy₁.wfSyn w₁) fun x₁' =>
                      bindOptEx "transportObsPt.omega: rhs witness mismatch"
                        (tryCastChiWitWf hg vy₂.wfSyn w₂) fun x₂' =>
                        let eqGxBoth' := reTrans (reTrans x₁'.2.2.1 (reTrans (reSym p₁₁) (reCongR pi1Om hSrcP hYP hSrcP eq))) (reTrans p₂₁ (reSym x₂'.2.2.1))
                        let huMor' : WfMor (.fib X X Y .top g g x₁'.1 x₂'.1 eqGxBoth'.raw) .top (.fib X X Y g g) :=
                          .fib hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn eqGxBoth'.hWf
                        let huMorP' := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                          (bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hXP) hYP) rfl) hgP) hgP)
                          x₁'.2.1.pureSyn) x₂'.2.1.pureSyn) eqGxBoth'.hPure
                        let p1U' := reFib1 hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn hXP hXP hYP rfl hgP hgP x₁'.2.1.pureSyn x₂'.2.1.pureSyn eqGxBoth'
                        let p2U' := reFib2 hg hg x₁'.2.1.wfSyn x₂'.2.1.wfSyn hXP hXP hYP rfl hgP hgP x₁'.2.1.pureSyn x₂'.2.1.pureSyn eqGxBoth'
                        let planGxBoth' : ObsEq Y :=
                          .trans x₁'.2.2.2 (.trans (.pi1 (.chi hg hm) .true hYP rfl rfl hChiP rfl plan) (.sym x₂'.2.2.2))
                        let uVal' : NormVal (.fib X X Y g g) _ :=
                          .fib hg hg hXP hXP hYP hgP hgP huMor' huMorP' x₁'.2.1 x₂'.2.1 p1U' p2U' (.obs planGxBoth')
                        evalProofObs fm 0 mono hm hmP uVal' obs false w := by
              dsimp only [transportObsPt]
              rw [hAs]; dsimp only
              rfl
            refine ⟨fm + 1, w', ?_, hw'⟩
            dsimp only [v₁F, v₂F]
            rw [hRedF]
            dsimp only [bindEx, bindOptEx]
            erw [h1']; dsimp only; erw [h2']; dsimp only
            rw [tryCastChiWitWf_eq]; erw [hCast₁]; dsimp only
            rw [tryCastChiWitWf_eq]; erw [hCast₂]; dsimp only; exact hm'

-- Composite raw-combinator helpers for `imDescParam` and `diagElim`

theorem soundMor_rawProdMap {A₁ A₂ B₁ B₂ : RawOb} {u₁ u₂ : RawMor}
    (hu₁ : WfMor u₁ A₁ B₁) (hu₂ : WfMor u₂ A₂ B₂)
    (hu₁P : u₁.isPure = true) (hu₂P : u₂.isPure = true)
    (hA₁P : A₁.isPure = true) (hA₂P : A₂.isPure = true)
    (hB₁P : B₁.isPure = true) (hB₂P : B₂.isPure = true)
    (hw : WfMor (rawProdMap A₁ A₂ B₁ B₂ u₁ u₂) (rawProd A₁ A₂) (rawProd B₁ B₂))
    (hPmP : (rawProdMap A₁ A₂ B₁ B₂ u₁ u₂).isPure = true)
    (x : RbEl (rawProd A₁ A₂)) (pt : NormPt (rawProd A₁ A₂))
    {ptU₁ : NormPt B₁} {ptU₂ : NormPt B₂}
    (hOpt₁ : evalNormOpt u₁ hu₁ hu₁P (fibProj1Pt pt) = some ptU₁)
    (hOpt₂ : evalNormOpt u₂ hu₂ hu₂P (fibProj2Pt pt) = some ptU₂) :
    evalNormOpt (rawProdMap A₁ A₂ B₁ B₂ u₁ u₂) hw hPmP pt =
      some ⟨_, mkProdPairVal (wfMor_obs hu₁).2 (wfMor_obs hu₂).2 hB₁P hB₂P ptU₁.2 ptU₂.2⟩ ∧
    rbMor (rawProdMap A₁ A₂ B₁ B₂ u₁ u₂) (rawProd A₁ A₂) (rawProd B₁ B₂) hw hPmP x pt =
      (rbMor u₁ A₁ B₁ hu₁ hu₁P x.1 (fibProj1Pt pt), rbMor u₂ A₂ B₂ hu₂ hu₂P x.2 (fibProj2Pt pt)) := by
  have hA₁ := (wfMor_obs hu₁).1
  have hA₂ := (wfMor_obs hu₂).1
  have hB₁ := (wfMor_obs hu₁).2
  have hB₂ := (wfMor_obs hu₂).2
  let hPi1P : (RawMor.pi1 A₁ A₂ .top (.bang A₁) (.bang A₂)).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hA₁P hA₂P) rfl) hA₁P) hA₂P
  let hPi2P : (RawMor.pi2 A₁ A₂ .top (.bang A₁) (.bang A₂)).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hA₁P hA₂P) rfl) hA₁P) hA₂P
  have hPi1Opt := evalNormOpt_pi1 (.bang hA₁) (.bang hA₂) hPi1P pt
  have hPi2Opt := evalNormOpt_pi2 (.bang hA₁) (.bang hA₂) hPi2P pt
  have hU1 := evalNormOpt_comp_eq hu₁ (.pi1 (.bang hA₁) (.bang hA₂)) hu₁P hPi1P
    (bool_and_right' (bool_and_left' (bool_and_left' hPmP))) hPi1Opt hOpt₁
  have hU2 := evalNormOpt_comp_eq hu₂ (.pi2 (.bang hA₁) (.bang hA₂)) hu₂P hPi2P
    (bool_and_right' (bool_and_left' hPmP)) hPi2Opt hOpt₂
  refine ⟨evalNormOpt_prod_fib hB₁ hB₂ hB₁P hB₂P hw hPmP hU1 hU2, ?_⟩
  conv => lhs; rw [rbMor.eq_def]
  dsimp only
  rw [rbMor_comp_eq hu₁ (.pi1 (.bang hA₁) (.bang hA₂)) hu₁P hPi1P _ x pt, hPi1Opt]
  rw [rbMor_comp_eq hu₂ (.pi2 (.bang hA₁) (.bang hA₂)) hu₂P hPi2P _ x pt, hPi2Opt]
  rw [rbMor_pi1_eq (.bang hA₁) (.bang hA₂) hPi1P x pt,
      rbMor_pi2_eq (.bang hA₁) (.bang hA₂) hPi2P x pt]

theorem soundMor_imDescParam {P E B Z : RawOb} {pr body : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hPr : WfMor pr E B) (hBody : WfMor body (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (ihBody : SoundMor body (rawProd P E) Z hBody)
    (ihResp : SoundProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr)))
      hRespWf) :
    SoundMor (.imDescParam P E B Z pr body hResp) (rawProd P (rawImComp E B pr)) Z
      (.imDescParam hP hZ hPr hBody hRespWf) := by
  intro hfP
  have hRespP : hResp.isPure = true := bool_and_right' hfP
  have h1 := bool_and_left' hfP
  have hBodyP : body.isPure = true := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hPrP : pr.isPure = true := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hZP : Z.isPure = true := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hBP : B.isPure = true := bool_and_right' h4
  have h5 := bool_and_left' h4
  have hPP : P.isPure = true := bool_and_left' h5
  have hEP : E.isPure = true := bool_and_right' h5
  have hE : WfOb E := (wfMor_obs hPr).1
  have ihB := ihBody hBodyP
  refine ⟨fun xPI ptPI hxPI => ?_, fun x₁ x₂ pt₁ pt₂ eq plan hx₁ hx₂ hTr obs ctx hCtx => ?_⟩
  · rcases rbMor_imDescParam_spec hP hZ hPr hBody hRespWf hfP hxPI with ⟨⟨exSyn, veEx, eqEx, planEx⟩, hExt, hRelE, _⟩
    rcases extractImOpt_some_elim hExt with ⟨fWit, wit, hOkWit, hCastWit⟩
    have hx1 : rbRel P xPI.1 (fibProj1Pt ptPI) := by
      rcases ptPI with ⟨vSyn, v⟩; cases v with | fib => rw [rbRel.eq_def] at hxPI; exact hxPI.1
    have hRelPE := rbRel_mkProdPairVal hP hE hPP hEP hx1 hRelE
    rcases ihB.1 (xPI.1, _) ⟨_, mkProdPairVal hP hE hPP hEP (fibProj1Pt ptPI).2 veEx⟩ hRelPE with
      ⟨fB, rB, hOkB, hRelB⟩
    let fm := max fWit fB
    have hWit' : extractFibOmegaWitness fm 0 (fibProj2Pt ptPI).2 = .ok wit :=
      extractFibOmegaWitness_fuel_mono (Nat.le_max_left fWit fB) _ hOkWit
    have hB' := evalNorm_fuel_mono (Nat.le_max_right fWit fB) body hBody hBodyP _ hOkB
    rcases ptPI with ⟨vSyn, v⟩
    cases v with
    | fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp vim pFst pSnd compatPI =>
      cases vim with
      | fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat =>
        have hNotNone : innerCompat = .none → False := by
          intro hc
          rw [rbRel.eq_def] at hxPI
          have hxVim := hxPI.2.1
          rw [rbRel.eq_def] at hxVim
          have hC := hxVim.2.2 .done .done (by simp)
          rw [hc] at hC
          exact hC
        have hDmNone : matchDivModFast? (.imDescParam P E B Z pr body hResp) (rawProd P (rawImComp E B pr)) Z = none := by
          cases matchDivModFast? (.imDescParam P E B Z pr body hResp) (rawProd P (rawImComp E B pr)) Z with
          | none => rfl
          | some p => exact absurd p.down.2.2 (by intro c; cases c)
        let vPair : NormVal (rawProd P (rawImComp E B pr)) vSyn :=
          .fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp
            (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)
            pFst pSnd compatPI
        have hRed :
            evalNorm (fm + 1) 0 (.imDescParam P E B Z pr body hResp) (.imDescParam hP hZ hPr hBody hRespWf) hfP
              (.fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp
                (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)
                pFst pSnd compatPI) =
            bindEx (extractFibOmegaWitness fm 0
                (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)) fun wit' =>
              bindOptEx "imDescParam: witness mismatch" (tryCastImWitWf hPr vb.wfSyn wit') fun ⟨_, ve', eqPr, _⟩ =>
                match evalNorm fm 0 body hBody hBodyP (mkProdPairVal hP hE hPP hEP vp ve') with
                | .error e => .error e
                | .ok rF => .ok (castNormRes rfl rfl rfl
                    (mkImDescParamRes hP hE hZ hPr hBody hRespWf hPP hEP hBP hZP hPrP hBodyP hRespP hSynWf hSynP vp ve'
                      pFst pSnd (mkImDescParamTier2Eq hE hPr hEP hBP hPrP hVimWf hVimP ve' qB eqPr) rF)) := by
          cases innerCompat with
          | none => exact False.elim (hNotNone rfl)
          | proof _ _ _ _ _ _ _ _ _ _ _ => dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rfl
          | obs _ => dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rfl
        have hStepOk : ∃ res : NormRes (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr body hResp) vSyn,
            evalNorm (fm + 1) 0 (.imDescParam P E B Z pr body hResp) (.imDescParam hP hZ hPr hBody hRespWf) hfP vPair = .ok res ∧
            (⟨res.wSyn, res.val⟩ : NormPt Z) = ⟨rB.wSyn, rB.val⟩ := by
          dsimp only [vPair]
          rw [hRed]
          dsimp only [bindEx, bindOptEx]
          erw [hWit']; dsimp only; rw [tryCastImWitWf_eq]; erw [hCastWit]; dsimp only
          erw [hB']
          exact ⟨_, rfl, rfl⟩
        rcases hStepOk with ⟨res, hOk, hPtEq⟩
        refine ⟨fm + 1, res, hOk, ?_⟩
        rw [rbMor_imDescParam_eq hP hZ hPr hBody hRespWf hPP hEP hPrP hBodyP hfP _ _ hExt, hPtEq]
        exact hRelB
  · have hImP : (RawMor.im E B pr).isPure = true := bool_and_intro' (bool_and_intro' hEP hBP) hPrP
    have hIP : (rawImComp E B pr).isPure = true := rawImComp_isPure E B pr hEP hBP hPrP
    have hPIP : (rawProd P (rawImComp E B pr)).isPure = true := rawProd_isPure P (rawImComp E B pr) hPP hIP
    have hPEP : (rawProd P E).isPure = true := rawProd_isPure P E hPP hEP
    have hI : WfOb (rawImComp E B pr) := rawImComp_wf hPr
    have hB : WfOb B := (wfMor_obs hPr).2
    rcases rbMor_imDescParam_spec hP hZ hPr hBody hRespWf hfP hx₁ with ⟨ex₁, hExt₁, hRel₁, hTr₁⟩
    rcases rbMor_imDescParam_spec hP hZ hPr hBody hRespWf hfP hx₂ with ⟨ex₂, hExt₂, hRel₂, hTr₂⟩
    rcases extractImOpt_some_elim hExt₁ with ⟨fWit₁, wit₁, hOkWit₁, hCast₁⟩
    rcases extractImOpt_some_elim hExt₂ with ⟨fWit₂, wit₂, hOkWit₂, hCast₂⟩
    rw [rbMor_imDescParam_eq hP hZ hPr hBody hRespWf hPP hEP hPrP hBodyP hfP x₁ pt₁ hExt₁,
        rbMor_imDescParam_eq hP hZ hPr hBody hRespWf hPP hEP hPrP hBodyP hfP x₂ pt₂ hExt₂]
    let e₁ := Classical.epsilon (fun e' : RbEl E =>
      ∃ ex', extractImOpt (fibProj2Pt pt₁) = some ex' ∧ rbRel E e' ⟨ex'.1, ex'.2.1⟩ ∧
        rbObsEqTransports B (rbMor pr E B hPr hPrP e' ⟨ex'.1, ex'.2.1⟩) x₁.2.1 ex'.2.2.2)
    let e₂ := Classical.epsilon (fun e' : RbEl E =>
      ∃ ex', extractImOpt (fibProj2Pt pt₂) = some ex' ∧ rbRel E e' ⟨ex'.1, ex'.2.1⟩ ∧
        rbObsEqTransports B (rbMor pr E B hPr hPrP e' ⟨ex'.1, ex'.2.1⟩) x₂.2.1 ex'.2.2.2)
    rcases pt₁ with ⟨v₁Syn, v₁⟩
    rcases pt₂ with ⟨v₂Syn, v₂⟩
    cases v₁ with
    | fib hfP₁ hgP₁ hPP₁ hIP₁ hTop₁ hBP1₁ hBP2₁ hSynWf₁ hSynP₁ vp₁ vim₁ pFst₁ pSnd₁ compatPI₁ =>
      cases v₂ with
      | fib hfP₂ hgP₂ hPP₂ hIP₂ hTop₂ hBP1₂ hBP2₂ hSynWf₂ hSynP₂ vp₂ vim₂ pFst₂ pSnd₂ compatPI₂ =>
        cases vim₁ with
        | fib hfV₁ hgV₁ hBV₁ hTV₁ hOV₁ hIV₁ hTrV₁ hVimWf₁ hVimP₁ vb₁ vTop₁ qB₁ qTop₁ inner₁ =>
          cases vim₂ with
          | fib hfV₂ hgV₂ hBV₂ hTV₂ hOV₂ hIV₂ hTrV₂ hVimWf₂ hVimP₂ vb₂ vTop₂ qB₂ qTop₂ inner₂ =>
            rw [rbRel.eq_def] at hx₁ hx₂
            have hxP₁ := hx₁.1
            have hxP₂ := hx₂.1
            let pi1PI : WfMor (.pi1 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr)))
                (rawProd P (rawImComp E B pr)) P := .pi1 (.bang hP) (.bang hI)
            let pi2PI : WfMor (.pi2 P (rawImComp E B pr) .top (.bang P) (.bang (rawImComp E B pr)))
                (rawProd P (rawImComp E B pr)) (rawImComp E B pr) := .pi2 (.bang hP) (.bang hI)
            let pi1Im : WfMor (.pi1 B .top .omega (.im E B pr) .true) (rawImComp E B pr) B :=
              .pi1 (.im hPr) .true
            let eqP := reTrans (reSym pFst₁) (reTrans (reCongR pi1PI hPIP hPP hPIP eq) pFst₂)
            let eqVim := reTrans (reSym pSnd₁) (reTrans (reCongR pi2PI hPIP hIP hPIP eq) pSnd₂)
            let eqB := reTrans ex₁.2.2.1 (reTrans (reSym qB₁) (reTrans (reCongR pi1Im hIP hBP hIP eqVim) (reTrans qB₂ (reSym ex₂.2.2.1))))
            let hK := WfOb.fib hE hE hB hPr hPr
            let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
            let kMor := RawMor.fib E E B .top pr pr ex₁.1 ex₂.1 eqB.raw
            let hkMorWf : WfMor kMor .top (.fib E E B pr pr) := .fib hPr hPr ex₁.2.1.wfSyn ex₂.2.1.wfSyn eqB.hWf
            let hkMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
              (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) rfl) hPrP) hPrP) ex₁.2.1.pureSyn) ex₂.2.1.pureSyn) eqB.hPure
            let p1K := reFib1 hPr hPr ex₁.2.1.wfSyn ex₂.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP ex₁.2.1.pureSyn ex₂.2.1.pureSyn eqB
            let p2K := reFib2 hPr hPr ex₁.2.1.wfSyn ex₂.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP ex₁.2.1.pureSyn ex₂.2.1.pureSyn eqB
            let planP : ObsEq P := .pi1 (.bang hP) (.bang hI) hPP hIP rfl hPP hIP plan
            let planVim : ObsEq (rawImComp E B pr) := .pi2 (.bang hP) (.bang hI) hPP hIP rfl hPP hIP plan
            let planB : ObsEq B := .trans ex₁.2.2.2 (.trans (.pi1 (.im hPr) .true hBP rfl rfl hImP rfl planVim) (.sym ex₂.2.2.2))
            let kVal : NormVal (.fib E E B pr pr) kMor :=
              .fib hPr hPr hEP hEP hBP hPrP hPrP hkMorWf hkMorP ex₁.2.1 ex₂.2.1 p1K p2K (.obs planB)
            let vPK := mkProdPairVal hP hK hPP hKP vp₁ kVal
            let vU1 := mkProdPairVal hP hE hPP hEP vp₁ ex₁.2.1
            let vU2 := mkProdPairVal hP hE hPP hEP vp₁ ex₂.2.1
            let vPE2 := mkProdPairVal hP hE hPP hEP vp₂ ex₂.2.1
            let eqPair2 := rePairCong .top P E rfl hPP hEP eqP (reRefl ex₂.2.1.wfSyn rfl hEP ex₂.2.1.pureSyn)
            let planPair2 : ObsEq (rawProd P E) := .fibUnique planP (.id E)
            have hTrVim : rbObsEqTransports (rawImComp E B pr) x₁.2 x₂.2 planVim :=
              rbObsEqTransports_pi2 (.bang hP) (.bang hI) hPP hIP rfl hPP hIP hTr
            have hTrB12 : rbObsEqTransports B x₁.2.1 x₂.2.1 (.pi1 (.im hPr) .true hBP rfl rfl hImP rfl planVim) :=
              rbObsEqTransports_pi1 (.im hPr) .true hBP rfl rfl hImP rfl hTrVim
            have hTrK : rbObsEqTransports B
                (rbMor pr E B hPr hPrP _ ⟨ex₁.1, ex₁.2.1⟩) (rbMor pr E B hPr hPrP _ ⟨ex₂.1, ex₂.2.1⟩) planB :=
              rbObsEqTransports_trans hTr₁ (rbObsEqTransports_trans hTrB12 (rbObsEqTransports_sym hTr₂))
            have hRelK : rbRel (.fib E E B pr pr) (e₁, e₂) ⟨kMor, kVal⟩ := by
              rw [rbRel.eq_def]
              refine ⟨hRel₁, hRel₂, fun obsB ctxB hCtxB => ?_⟩
              exact (rbObsEqTransports_eq B _ _ planB).mp hTrK obsB ctxB hCtxB
            have hRelPK := rbRel_mkProdPairVal hP hK hPP hKP hxP₁ hRelK
            have hRespPrf := ihResp hRespP (x₁.1, (e₁, e₂)) ⟨_, vPK⟩ hRelPK obs ctx hCtx
            have hPiKP : (RawMor.pi1 E E B pr pr).isPure = true :=
              bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
            have hPiKP2 : (RawMor.pi2 E E B pr pr).isPure = true :=
              bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
            have hPm1P : (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)).isPure = true :=
              bool_and_right' (wfProof_endpoints_isPure hRespWf hRespP).2.2.1
            have hPm2P : (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr)).isPure = true :=
              bool_and_right' (wfProof_endpoints_isPure hRespWf hRespP).2.2.2
            have hComp1Eq :
                rbMor (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
                  (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
                  (rawProd P (.fib E E B pr pr)) Z
                  (wfProof_wfMor' hRespWf).1 (wfProof_endpoints_isPure hRespWf hRespP).2.2.1
                  (x₁.1, (e₁, e₂)) ⟨_, vPK⟩ =
                rbMor body (rawProd P E) Z hBody hBodyP (x₁.1, e₁) ⟨_, vU1⟩ := by
              have hPmOpt1 := evalNormOpt_rawProdMap_id_pi1 hP hE hB hPr hPP hEP hBP hPrP
                vp₁ ex₁.2.1 ex₂.2.1 p1K p2K hkMorWf hkMorP (.obs planB)
              have hRaw1 :
                  rbMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr))
                    (rawProd P (.fib E E B pr pr)) (rawProd P E)
                    (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hPm1P (x₁.1, (e₁, e₂)) ⟨_, vPK⟩ =
                  (x₁.1, e₁) := by
                have := (soundMor_rawProdMap (.id hP) (.pi1 hPr hPr) hPP hPiKP hPP hKP hPP hEP
                  (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hPm1P (x₁.1, (e₁, e₂)) ⟨_, vPK⟩
                  (evalNormOpt_id P hP hPP ⟨_, vp₁⟩)
                  (evalNormOpt_pi1 hPr hPr hPiKP ⟨kMor, kVal⟩)).2
                rw [this, rbMor_id_eq hP hPP _ _, rbMor_pi1_eq hPr hPr hPiKP _ _]
              rw [rbMor_comp_eq hBody (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hBodyP hPm1P _ (x₁.1, (e₁, e₂)) ⟨_, vPK⟩,
                  hPmOpt1, hRaw1]
            have hComp2Eq :
                rbMor (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z body
                  (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr)))
                  (rawProd P (.fib E E B pr pr)) Z
                  (wfProof_wfMor' hRespWf).2 (wfProof_endpoints_isPure hRespWf hRespP).2.2.2
                  (x₁.1, (e₁, e₂)) ⟨_, vPK⟩ =
                rbMor body (rawProd P E) Z hBody hBodyP (x₁.1, e₂) ⟨_, vU2⟩ := by
              have hPmOpt2 := evalNormOpt_rawProdMap_id_pi2 hP hE hB hPr hPP hEP hBP hPrP
                vp₁ ex₁.2.1 ex₂.2.1 p1K p2K hkMorWf hkMorP (.obs planB)
              have hRaw2 :
                  rbMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))
                    (rawProd P (.fib E E B pr pr)) (rawProd P E)
                    (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hPm2P (x₁.1, (e₁, e₂)) ⟨_, vPK⟩ =
                  (x₁.1, e₂) := by
                have := (soundMor_rawProdMap (.id hP) (.pi2 hPr hPr) hPP hPiKP2 hPP hKP hPP hEP
                  (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hPm2P (x₁.1, (e₁, e₂)) ⟨_, vPK⟩
                  (evalNormOpt_id P hP hPP ⟨_, vp₁⟩)
                  (evalNormOpt_pi2 hPr hPr hPiKP2 ⟨kMor, kVal⟩)).2
                rw [this, rbMor_id_eq hP hPP _ _, rbMor_pi2_eq hPr hPr hPiKP2 _ _]
              rw [rbMor_comp_eq hBody (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hBodyP hPm2P _ (x₁.1, (e₁, e₂)) ⟨_, vPK⟩,
                  hPmOpt2, hRaw2]
            rw [hComp1Eq, hComp2Eq] at hRespPrf
            have hTrP : rbObsEqTransports P x₁.1 x₂.1 planP :=
              rbObsEqTransports_pi1 (.bang hP) (.bang hI) hPP hIP rfl hPP hIP hTr
            have hTrPE2 : rbObsEqTransports (rawProd P E) (x₁.1, e₂) (x₂.1, e₂) planPair2 :=
              rbObsEqTransports_fibUnique hTrP
                (by rw [rbObsEqTransports_eq]; intro o _ _; exact ⟨fun w hw => ⟨1, w, rfl, hw⟩, fun w hw => ⟨1, w, rfl, hw⟩⟩)
            have hBodyTr := ihB.2 (x₁.1, e₂) (x₂.1, e₂) ⟨_, vU2⟩ ⟨_, vPE2⟩ eqPair2 planPair2
              (rbRel_mkProdPairVal hP hE hPP hEP hxP₁ hRel₂)
              (rbRel_mkProdPairVal hP hE hPP hEP hxP₂ hRel₂)
              hTrPE2 obs ctx hCtx
            refine ⟨fun w hw => ?_, fun w hw => ?_⟩
            · rcases hRespPrf.1 w hw with ⟨fR, wMid, hOkR, hwMid⟩
              rcases hBodyTr.1 wMid hwMid with ⟨fT, w', hOkT, hw'⟩
              let fm := max fWit₁ (max fWit₂ (max fR fT))
              have h1' := extractFibOmegaWitness_fuel_mono (show fWit₁ ≤ fm from Nat.le_max_left _ _) _ hOkWit₁
              have h2' := extractFibOmegaWitness_fuel_mono (show fWit₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ hOkWit₂
              have hR' := evalProofObs_fuel_mono (show fR ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                hResp hRespWf hRespP vPK obs true w hOkR
              have hT' := transportObsPt_fuel_mono (show fT ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                hBody hBodyP vU2 vPE2 eqPair2 planPair2 obs true wMid hOkT
              have hRedT :
                  transportObsPt (fm + 1) 0 (.imDescParam hP hZ hPr hBody hRespWf) hfP
                    (.fib hfP₁ hgP₁ hPP₁ hIP₁ hTop₁ hBP1₁ hBP2₁ hSynWf₁ hSynP₁ vp₁
                      (.fib hfV₁ hgV₁ hBV₁ hTV₁ hOV₁ hIV₁ hTrV₁ hVimWf₁ hVimP₁ vb₁ vTop₁ qB₁ qTop₁ inner₁) pFst₁ pSnd₁ compatPI₁)
                    (.fib hfP₂ hgP₂ hPP₂ hIP₂ hTop₂ hBP1₂ hBP2₂ hSynWf₂ hSynP₂ vp₂
                      (.fib hfV₂ hgV₂ hBV₂ hTV₂ hOV₂ hIV₂ hTrV₂ hVimWf₂ hVimP₂ vb₂ vTop₂ qB₂ qTop₂ inner₂) pFst₂ pSnd₂ compatPI₂)
                    eq plan obs true w =
                  bindEx (extractFibOmegaWitness fm 0
                      (.fib hfV₁ hgV₁ hBV₁ hTV₁ hOV₁ hIV₁ hTrV₁ hVimWf₁ hVimP₁ vb₁ vTop₁ qB₁ qTop₁ inner₁)) fun wit₁' =>
                    bindEx (extractFibOmegaWitness fm 0
                        (.fib hfV₂ hgV₂ hBV₂ hTV₂ hOV₂ hIV₂ hTrV₂ hVimWf₂ hVimP₂ vb₂ vTop₂ qB₂ qTop₂ inner₂)) fun wit₂' =>
                      bindOptEx "transportObsPt.imDescParam: lhs witness mismatch"
                        (tryCastImWitWf hPr vb₁.wfSyn wit₁') fun x =>
                          bindOptEx "transportObsPt.imDescParam: rhs witness mismatch"
                            (tryCastImWitWf hPr vb₂.wfSyn wit₂') fun x_1 =>
                              let eqB' := reTrans x.2.2.1 (reTrans (reSym qB₁) (reTrans (reCongR pi1Im hIP hBP hIP eqVim) (reTrans qB₂ (reSym x_1.2.2.1))))
                              let hkMorWf' : WfMor (.fib E E B .top pr pr x.1 x_1.1 eqB'.raw) .top (.fib E E B pr pr) :=
                                .fib hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn eqB'.hWf
                              let hkMorP' := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                                (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) rfl) hPrP) hPrP) x.2.1.pureSyn) x_1.2.1.pureSyn) eqB'.hPure
                              let p1K' := reFib1 hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP x.2.1.pureSyn x_1.2.1.pureSyn eqB'
                              let p2K' := reFib2 hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP x.2.1.pureSyn x_1.2.1.pureSyn eqB'
                              let planB' : ObsEq B := .trans x.2.2.2 (.trans (.pi1 (.im hPr) .true hBP rfl rfl hImP rfl planVim) (.sym x_1.2.2.2))
                              let kVal' : NormVal (.fib E E B pr pr) _ := .fib hPr hPr hEP hEP hBP hPrP hPrP hkMorWf' hkMorP' x.2.1 x_1.2.1 p1K' p2K' (.obs planB')
                              let vPK' := mkProdPairVal hP hK hPP hKP vp₁ kVal'
                              let vU2' := mkProdPairVal hP hE hPP hEP vp₁ x_1.2.1
                              let vPE2' := mkProdPairVal hP hE hPP hEP vp₂ x_1.2.1
                              let eqPair2' := rePairCong .top P E rfl hPP hEP eqP (reRefl x_1.2.1.wfSyn rfl hEP x_1.2.1.pureSyn)
                              bindEx (evalProofObs fm 0 hResp hRespWf hRespP vPK' obs true w) fun wMid' =>
                                transportObsPt fm 0 hBody hBodyP vU2' vPE2' eqPair2' planPair2 obs true wMid' := rfl
              refine ⟨fm + 1, w', ?_, hw'⟩
              rw [hRedT]
              dsimp only [bindEx, bindOptEx]
              erw [h1']; dsimp only; erw [h2']; dsimp only
              rw [tryCastImWitWf_eq]; erw [hCast₁]; dsimp only
              rw [tryCastImWitWf_eq]; erw [hCast₂]; dsimp only
              erw [hR']; dsimp only; exact hT'
            · rcases hBodyTr.2 w hw with ⟨fT, wMid, hOkT, hwMid⟩
              rcases hRespPrf.2 wMid hwMid with ⟨fR, w', hOkR, hw'⟩
              let fm := max fWit₁ (max fWit₂ (max fT fR))
              have h1' := extractFibOmegaWitness_fuel_mono (show fWit₁ ≤ fm from Nat.le_max_left _ _) _ hOkWit₁
              have h2' := extractFibOmegaWitness_fuel_mono (show fWit₂ ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ hOkWit₂
              have hT' := transportObsPt_fuel_mono (show fT ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                hBody hBodyP vU2 vPE2 eqPair2 planPair2 obs false w hOkT
              have hR' := evalProofObs_fuel_mono (show fR ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
                hResp hRespWf hRespP vPK obs false wMid hOkR
              have hRedF :
                  transportObsPt (fm + 1) 0 (.imDescParam hP hZ hPr hBody hRespWf) hfP
                    (.fib hfP₁ hgP₁ hPP₁ hIP₁ hTop₁ hBP1₁ hBP2₁ hSynWf₁ hSynP₁ vp₁
                      (.fib hfV₁ hgV₁ hBV₁ hTV₁ hOV₁ hIV₁ hTrV₁ hVimWf₁ hVimP₁ vb₁ vTop₁ qB₁ qTop₁ inner₁) pFst₁ pSnd₁ compatPI₁)
                    (.fib hfP₂ hgP₂ hPP₂ hIP₂ hTop₂ hBP1₂ hBP2₂ hSynWf₂ hSynP₂ vp₂
                      (.fib hfV₂ hgV₂ hBV₂ hTV₂ hOV₂ hIV₂ hTrV₂ hVimWf₂ hVimP₂ vb₂ vTop₂ qB₂ qTop₂ inner₂) pFst₂ pSnd₂ compatPI₂)
                    eq plan obs false w =
                  bindEx (extractFibOmegaWitness fm 0
                      (.fib hfV₁ hgV₁ hBV₁ hTV₁ hOV₁ hIV₁ hTrV₁ hVimWf₁ hVimP₁ vb₁ vTop₁ qB₁ qTop₁ inner₁)) fun wit₁' =>
                    bindEx (extractFibOmegaWitness fm 0
                        (.fib hfV₂ hgV₂ hBV₂ hTV₂ hOV₂ hIV₂ hTrV₂ hVimWf₂ hVimP₂ vb₂ vTop₂ qB₂ qTop₂ inner₂)) fun wit₂' =>
                      bindOptEx "transportObsPt.imDescParam: lhs witness mismatch"
                        (tryCastImWitWf hPr vb₁.wfSyn wit₁') fun x =>
                          bindOptEx "transportObsPt.imDescParam: rhs witness mismatch"
                            (tryCastImWitWf hPr vb₂.wfSyn wit₂') fun x_1 =>
                              let eqB' := reTrans x.2.2.1 (reTrans (reSym qB₁) (reTrans (reCongR pi1Im hIP hBP hIP eqVim) (reTrans qB₂ (reSym x_1.2.2.1))))
                              let hkMorWf' : WfMor (.fib E E B .top pr pr x.1 x_1.1 eqB'.raw) .top (.fib E E B pr pr) :=
                                .fib hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn eqB'.hWf
                              let hkMorP' := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
                                (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) rfl) hPrP) hPrP) x.2.1.pureSyn) x_1.2.1.pureSyn) eqB'.hPure
                              let p1K' := reFib1 hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP x.2.1.pureSyn x_1.2.1.pureSyn eqB'
                              let p2K' := reFib2 hPr hPr x.2.1.wfSyn x_1.2.1.wfSyn hEP hEP hBP rfl hPrP hPrP x.2.1.pureSyn x_1.2.1.pureSyn eqB'
                              let planB' : ObsEq B := .trans x.2.2.2 (.trans (.pi1 (.im hPr) .true hBP rfl rfl hImP rfl planVim) (.sym x_1.2.2.2))
                              let kVal' : NormVal (.fib E E B pr pr) _ := .fib hPr hPr hEP hEP hBP hPrP hPrP hkMorWf' hkMorP' x.2.1 x_1.2.1 p1K' p2K' (.obs planB')
                              let vPK' := mkProdPairVal hP hK hPP hKP vp₁ kVal'
                              let vU2' := mkProdPairVal hP hE hPP hEP vp₁ x_1.2.1
                              let vPE2' := mkProdPairVal hP hE hPP hEP vp₂ x_1.2.1
                              let eqPair2' := rePairCong .top P E rfl hPP hEP eqP (reRefl x_1.2.1.wfSyn rfl hEP x_1.2.1.pureSyn)
                              bindEx (transportObsPt fm 0 hBody hBodyP vU2' vPE2' eqPair2' planPair2 obs false w) fun wMid' =>
                                evalProofObs fm 0 hResp hRespWf hRespP vPK' obs false wMid' := rfl
              refine ⟨fm + 1, w', ?_, hw'⟩
              rw [hRedF]
              dsimp only [bindEx, bindOptEx]
              erw [h1']; dsimp only; erw [h2']; dsimp only
              rw [tryCastImWitWf_eq]; erw [hCast₁]; dsimp only
              rw [tryCastImWitWf_eq]; erw [hCast₂]; dsimp only
              erw [hT']; dsimp only; exact hR'

-- ============================================================
-- Section 3 Part B: SoundProof Cases
-- ============================================================

theorem soundProof_refl {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) :
    SoundProof (.refl X Y f) X Y f f (.refl hf) := by
  intro hReflP _ pt _ obs _ _
  exact proofObsTransports_refl hf (bool_and_right' hReflP) (bool_and_left' (bool_and_left' hReflP))
    (bool_and_right' (bool_and_left' hReflP)) pt.2 obs _

theorem soundProof_sym {X Y : RawOb} {f g : RawMor} {p : RawProof}
    (hp : WfProof p X Y f g) (ihP : SoundProof p X Y f g hp) :
    SoundProof (.sym X Y f g p) X Y g f (.sym hp) := by
  intro hSymP x pt hx obs ctx hCtx
  have hpP : p.isPure = true := bool_and_right' hSymP
  exact proofObsTransports_sym (ihP hpP x pt hx obs ctx hCtx)

theorem soundProof_trans {X Y : RawOb} {f g h : RawMor} {p q : RawProof}
    (hp : WfProof p X Y f g) (hq : WfProof q X Y g h)
    (ihP : SoundProof p X Y f g hp) (ihQ : SoundProof q X Y g h hq) :
    SoundProof (.trans X Y f g h p q) X Y f h (.trans hp hq) := by
  intro hTrP x pt hx obs ctx hCtx
  have hpP : p.isPure = true := bool_and_right' (bool_and_left' hTrP)
  have hqP : q.isPure = true := bool_and_right' hTrP
  exact proofObsTransports_trans hTrP
    (ihP hpP x pt hx obs ctx hCtx) (ihQ hqP x pt hx obs ctx hCtx)

theorem soundProof_cong {X Y Z : RawOb} {f₁ f₂ g₁ g₂ : RawMor} {p q : RawProof}
    (hp : WfProof p Y Z f₁ f₂) (hq : WfProof q X Y g₁ g₂)
    (ihP : SoundProof p Y Z f₁ f₂ hp) (ihQ : SoundProof q X Y g₁ g₂ hq)
    (ihF1 : SoundMor f₁ Y Z (wfProof_wfMor' hp).1) (ihF2 : SoundMor f₂ Y Z (wfProof_wfMor' hp).2)
    (ihG1 : SoundMor g₁ X Y (wfProof_wfMor' hq).1) (ihG2 : SoundMor g₂ X Y (wfProof_wfMor' hq).2) :
    SoundProof (.cong X Y Z f₁ f₂ g₁ g₂ p q) X Z (.comp X Y Z f₁ g₁) (.comp X Y Z f₂ g₂) (.cong hp hq) := by
  intro hCongP x pt hx obs ctx hCtx
  have hqP : q.isPure = true := bool_and_right' hCongP
  have h1 := bool_and_left' hCongP
  have hpP : p.isPure = true := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hg₂P : g₂.isPure = true := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hg₁P : g₁.isPure = true := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hf₂P : f₂.isPure = true := bool_and_right' h4
  have hf₁P : f₁.isPure = true := bool_and_right' (bool_and_left' h4)
  have hf1Wf := (wfProof_wfMor' hp).1
  have hf2Wf := (wfProof_wfMor' hp).2
  have hg1Wf := (wfProof_wfMor' hq).1
  have hg2Wf := (wfProof_wfMor' hq).2
  have hComp1P := (wfProof_endpoints_isPure (.cong hp hq) hCongP).2.2.1
  have hComp2P := (wfProof_endpoints_isPure (.cong hp hq) hCongP).2.2.2
  cases q with
  | refl a b c =>
    rcases wfProof_refl_inv hq with ⟨_, _, hEqG1, hEqG2, _⟩
    have hEqG : g₁ = g₂ := hEqG1.trans hEqG2.symm
    rcases (ihG1 hg₁P).1 x pt hx with ⟨f₁', r₁, hG₁, hRel₁⟩
    have hOpt1 : evalNormOpt g₁ hg1Wf hg₁P pt = some ⟨r₁.wSyn, r₁.val⟩ := evalNormOpt_eq_some hG₁
    have hOpt2 : evalNormOpt g₂ hg2Wf hg₂P pt = some ⟨r₁.wSyn, r₁.val⟩ := by
      cases hEqG; exact hOpt1
    have hLhsEq : rbMor (.comp X Y Z f₁ g₁) X Z (.comp hf1Wf hg1Wf) hComp1P x pt =
        rbMor f₁ Y Z hf1Wf hf₁P (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩ := by
      rw [rbMor_comp_eq hf1Wf hg1Wf hf₁P hg₁P hComp1P x pt, hOpt1]
    have hRhsEq : rbMor (.comp X Y Z f₂ g₂) X Z (.comp hf2Wf hg2Wf) hComp2P x pt =
        rbMor f₂ Y Z hf2Wf hf₂P (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩ := by
      rw [rbMor_comp_eq hf2Wf hg2Wf hf₂P hg₂P hComp2P x pt, hOpt2]; dsimp only
      cases hEqG; rfl
    have hP := ihP hpP (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩ hRel₁ obs ctx hCtx
    rw [← hLhsEq, ← hRhsEq] at hP
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hP.1 w hw with ⟨fp, w', hOkP, hw'⟩
      let fm := max f₁' fp
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      rw [evalNorm_fuel_mono (Nat.le_max_left f₁' fp) g₁ hg1Wf hg₁P pt.2 hG₁]
      exact evalProofObs_fuel_mono (Nat.le_max_right f₁' fp) p hp hpP r₁.val obs true w hOkP
    · rcases hP.2 w hw with ⟨fp, w', hOkP, hw'⟩
      let fm := max f₁' fp
      refine ⟨fm + 1, w', ?_, hw'⟩
      dsimp only [evalProofObs, bindEx]
      rw [evalNorm_fuel_mono (Nat.le_max_left f₁' fp) g₁ hg1Wf hg₁P pt.2 hG₁]
      exact evalProofObs_fuel_mono (Nat.le_max_right f₁' fp) p hp hpP r₁.val obs false w hOkP
  | sym _ _ _ _ _ | trans _ _ _ _ _ _ _ | cong _ _ _ _ _ _ _ _ _ | ass _ _ _ _ _ _ _
  | leftId _ _ _ | rightId _ _ _ | term _ _ _ | pi1Pi2 _ _ _ _ _
  | fib1 _ _ _ _ _ _ _ _ _ | fib2 _ _ _ _ _ _ _ _ _ | fibUnique _ _ _ _ _ _ _ _ _ _
  | curryEval _ _ _ _ _ | curryUnique _ _ _ _ _ _ _ | recZ _ _ _ | recS _ _ _
  | recUnique _ _ _ _ _ _ | chiComm _ _ _ _ | omegaFactor _ _ _ _ | chiUnique _ _ _ _ _ _ _
  | imIntro _ _ _ | imElim _ _ _ _ _ | imElimParam _ _ _ _ _ _ | imDescParamBeta _ _ _ _ _ _ _
  | diagElim _ _ _ _ _ _ | acNat _ _ _ _ =>
    rcases (ihG1 hg₁P).1 x pt hx with ⟨f₁', r₁, hG₁, hRel₁⟩
    rcases (ihG2 hg₂P).1 x pt hx with ⟨f₂', r₂, hG₂, hRel₂⟩
    have hOpt1 : evalNormOpt g₁ hg1Wf hg₁P pt = some ⟨r₁.wSyn, r₁.val⟩ := evalNormOpt_eq_some hG₁
    have hOpt2 : evalNormOpt g₂ hg2Wf hg₂P pt = some ⟨r₂.wSyn, r₂.val⟩ := evalNormOpt_eq_some hG₂
    have hLhsEq : rbMor (.comp X Y Z f₁ g₁) X Z (.comp hf1Wf hg1Wf) hComp1P x pt =
        rbMor f₁ Y Z hf1Wf hf₁P (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩ := by
      rw [rbMor_comp_eq hf1Wf hg1Wf hf₁P hg₁P hComp1P x pt, hOpt1]
    have hRhsEq : rbMor (.comp X Y Z f₂ g₂) X Z (.comp hf2Wf hg2Wf) hComp2P x pt =
        rbMor f₂ Y Z hf2Wf hf₂P (rbMor g₂ X Y hg2Wf hg₂P x pt) ⟨r₂.wSyn, r₂.val⟩ := by
      rw [rbMor_comp_eq hf2Wf hg2Wf hf₂P hg₂P hComp2P x pt, hOpt2]
    rw [hLhsEq, hRhsEq]
    have hTrQ : rbObsEqTransports Y (rbMor g₁ X Y hg1Wf hg₁P x pt) (rbMor g₂ X Y hg2Wf hg₂P x pt) (.raw hq hqP pt.2) := by
      rw [rbObsEqTransports_eq]; intro obsY ctxY hCtxY
      have hQ := ihQ hqP x pt hx obsY ctxY hCtxY
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hQ.1 w hw with ⟨fp, w', hOkQ, hw'⟩
        exact ⟨fp + 1, w', hOkQ, hw'⟩
      · rcases hQ.2 w hw with ⟨fp, w', hOkQ, hw'⟩
        exact ⟨fp + 1, w', hOkQ, hw'⟩
    refine proofObsTransports_cong_with hp hq hpP hqP hCongP pt.2 obs
      (P₁ := evalObs obs ctx (rbMor f₁ Y Z hf1Wf hf₁P (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩))
      (P₂ := evalObs obs ctx (rbMor f₂ Y Z hf2Wf hf₂P (rbMor g₁ X Y hg1Wf hg₁P x pt) ⟨r₁.wSyn, r₁.val⟩))
      (Q₁ := evalObs obs ctx (rbMor f₁ Y Z hf1Wf hf₁P (rbMor g₂ X Y hg2Wf hg₂P x pt) ⟨r₂.wSyn, r₂.val⟩))
      (Q₂ := evalObs obs ctx (rbMor f₂ Y Z hf2Wf hf₂P (rbMor g₂ X Y hg2Wf hg₂P x pt) ⟨r₂.wSyn, r₂.val⟩))
      ⟨fun a b c hc => (by cases hc), fun _ => ?_⟩
    exact ⟨f₁', r₁, f₂', r₂, hG₁, hG₂,
      ihP hpP _ ⟨r₁.wSyn, r₁.val⟩ hRel₁ obs ctx hCtx,
      (ihF2 hf₂P).2 _ _ ⟨r₁.wSyn, r₁.val⟩ ⟨r₂.wSyn, r₂.val⟩ _ (.raw hq hqP pt.2) hRel₁ hRel₂ hTrQ obs ctx hCtx,
      ihP hpP _ ⟨r₂.wSyn, r₂.val⟩ hRel₂ obs ctx hCtx,
      (ihF1 hf₁P).2 _ _ ⟨r₁.wSyn, r₁.val⟩ ⟨r₂.wSyn, r₂.val⟩ _ (.raw hq hqP pt.2) hRel₁ hRel₂ hTrQ obs ctx hCtx⟩

theorem soundProof_ass {X Y Z U : RawOb} {f g h : RawMor}
    (hf : WfMor f Z U) (hg : WfMor g Y Z) (hh : WfMor h X Y)
    (_ihF : SoundMor f Z U hf) (ihG : SoundMor g Y Z hg) (ihH : SoundMor h X Y hh) :
    SoundProof (.ass X Y Z U f g h) X U (.comp X Y U (.comp Y Z U f g) h) (.comp X Z U f (.comp X Y Z g h))
      (.ass hf hg hh) := by
  intro hAssP x pt hx obs ctx _
  have hhP := bool_and_right' hAssP
  have hgP := bool_and_right' (bool_and_left' hAssP)
  have hfP := bool_and_right' (bool_and_left' (bool_and_left' hAssP))
  have hLhsP := (wfProof_endpoints_isPure (.ass hf hg hh) hAssP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.ass hf hg hh) hAssP).2.2.2
  have hFgP := bool_and_right' (bool_and_left' hLhsP)
  have hGhP := bool_and_right' hRhsP
  rcases (ihH hhP).1 x pt hx with ⟨_, rH, hOkH, hRelH⟩
  rcases (ihG hgP).1 (rbMor h X Y hh hhP x pt) ⟨rH.wSyn, rH.val⟩ hRelH with ⟨_, rG, hOkG, _⟩
  have hOptH := evalNormOpt_eq_some hOkH
  have hOptG := evalNormOpt_eq_some hOkG
  have hOptGH := evalNormOpt_comp_eq hg hh hgP hhP hGhP hOptH hOptG
  rw [rbMor_comp_eq (.comp hf hg) hh hFgP hhP hLhsP x pt, hOptH]; dsimp only
  rw [rbMor_comp_eq hf hg hfP hgP hFgP (rbMor h X Y hh hhP x pt) ⟨rH.wSyn, rH.val⟩, hOptG]; dsimp only
  rw [rbMor_comp_eq hf (.comp hg hh) hfP hGhP hRhsP x pt, hOptGH]; dsimp only
  rw [rbMor_comp_eq hg hh hgP hhP hGhP x pt, hOptH]; dsimp only
  exact proofObsTransports_const (.ass X Y Z U f g h) (.ass hf hg hh) hAssP pt.2 obs (fun _ _ => rfl) _

theorem soundProof_leftId {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y)
    (ihF : SoundMor f X Y hf) :
    SoundProof (.leftId X Y f) X Y (.comp X Y Y (.id Y) f) f (.leftId hf) := by
  intro hLP x pt hx obs ctx _
  have hfP := bool_and_right' hLP
  have hYP := bool_and_right' (bool_and_left' hLP)
  have hLhsP := (wfProof_endpoints_isPure (.leftId hf) hLP).2.2.1
  rcases (ihF hfP).1 x pt hx with ⟨_, rF, hOkF, _⟩
  have hOptF := evalNormOpt_eq_some hOkF
  rw [rbMor_comp_eq (.id (wfMor_obs hf).2) hf hYP hfP hLhsP x pt, hOptF]; dsimp only
  rw [rbMor_id_eq (wfMor_obs hf).2 hYP]
  exact proofObsTransports_const (.leftId X Y f) (.leftId hf) hLP pt.2 obs (fun _ _ => rfl) _

theorem soundProof_rightId {X Y : RawOb} {f : RawMor} (hf : WfMor f X Y) :
    SoundProof (.rightId X Y f) X Y (.comp X X Y f (.id X)) f (.rightId hf) := by
  intro hRP x pt _ obs ctx _
  have hfP := bool_and_right' hRP
  have hXP := bool_and_left' (bool_and_left' hRP)
  have hLhsP := (wfProof_endpoints_isPure (.rightId hf) hRP).2.2.1
  rw [rbMor_comp_eq hf (.id (wfMor_obs hf).1) hfP hXP hLhsP x pt,
      evalNormOpt_id X (wfMor_obs hf).1 hXP pt]; dsimp only
  rw [rbMor_id_eq (wfMor_obs hf).1 hXP x pt]
  exact proofObsTransports_const (.rightId X Y f) (.rightId hf) hRP pt.2 obs (fun _ _ => rfl) _

theorem soundProof_term {X : RawOb} {f g : RawMor} (hf : WfMor f X .top) (hg : WfMor g X .top) :
    SoundProof (.term X f g) X .top f g (.term hf hg) := by
  intro _ _ _ _ obs _ _
  exact False.elim (omegaObs_top_absurd obs)

theorem soundProof_pi1Pi2 {X Y S : RawOb} {f g : RawMor} (hf : WfMor f X S) (hg : WfMor g Y S) :
    SoundProof (.pi1Pi2 X Y S f g) (.fib X Y S f g) S
      (.comp (.fib X Y S f g) X S f (.pi1 X Y S f g))
      (.comp (.fib X Y S f g) Y S g (.pi2 X Y S f g)) (.pi1Pi2 hf hg) := by
  intro hPP x pt hx obs ctx hCtx
  have hLhsP := (wfProof_endpoints_isPure (.pi1Pi2 hf hg) hPP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.pi1Pi2 hf hg) hPP).2.2.2
  have hgP := bool_and_right' hPP
  have hfP := bool_and_right' (bool_and_left' hPP)
  have hPi1P := bool_and_right' hLhsP
  have hPi2P := bool_and_right' hRhsP
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' v₁ v₂ p₁ p₂ compat =>
    rw [rbMor_comp_eq hf (.pi1 hf hg) hfP hPi1P hLhsP x ⟨vSyn, _⟩,
        evalNormOpt_pi1 hf hg hPi1P ⟨vSyn, _⟩]; dsimp only
    rw [rbMor_pi1_eq hf hg hPi1P x ⟨vSyn, _⟩,
        rbMor_comp_eq hg (.pi2 hf hg) hgP hPi2P hRhsP x ⟨vSyn, _⟩,
        evalNormOpt_pi2 hf hg hPi2P ⟨vSyn, _⟩]; dsimp only
    rw [rbMor_pi2_eq hf hg hPi2P x ⟨vSyn, _⟩]
    rw [rbRel.eq_def] at hx
    have hC := hx.2.2 obs ctx hCtx
    cases compat with
    | none => exact False.elim hC
    | proof _ _ _ _ _ _ hq hqP vz _ _ =>
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hC.1 w hw with ⟨fq, w', hOkQ, hw'⟩
        exact ⟨fq + 1, w', hOkQ, hw'⟩
      · rcases hC.2 w hw with ⟨fq, w', hOkQ, hw'⟩
        exact ⟨fq + 1, w', hOkQ, hw'⟩
    | obs plan =>
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hC.1 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
      · rcases hC.2 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩

private theorem evalNormOpt_fib_proj {X Y S Z : RawOb} {f₀ g₀ u w : RawMor} {p : RawProof}
    (hf : WfMor f₀ X S) (hg : WfMor g₀ Y S) (hu : WfMor u Z X) (hw : WfMor w Z Y)
    (hp : WfProof p Z S (.comp Z X S f₀ u) (.comp Z Y S g₀ w))
    (huP : u.isPure = true) (hwP : w.isPure = true)
    (hFibP : (RawMor.fib X Y S Z f₀ g₀ u w p).isPure = true)
    {pt : NormPt Z} {ptU : NormPt X} {ptW : NormPt Y}
    (hOptU : evalNormOpt u hu huP pt = some ptU)
    (hOptW : evalNormOpt w hw hwP pt = some ptW) :
    ∃ ptF : NormPt (.fib X Y S f₀ g₀),
      evalNormOpt (.fib X Y S Z f₀ g₀ u w p) (.fib hf hg hu hw hp) hFibP pt = some ptF ∧
      fibProj1Pt ptF = ptU ∧
      fibProj2Pt ptF = ptW := by
  rcases evalNormOpt_some_elim hOptU with ⟨fU, rU, hOkU, hPtU⟩
  rcases evalNormOpt_some_elim hOptW with ⟨fW, rW, hOkW, hPtW⟩
  let fm := max fU fW
  have hOkU' := evalNorm_fuel_mono (Nat.le_max_left fU fW) u hu huP pt.2 hOkU
  have hOkW' := evalNorm_fuel_mono (Nat.le_max_right fU fW) w hw hwP pt.2 hOkW
  have hDm : matchDivModFast? (.fib X Y S Z f₀ g₀ u w p) Z (.fib X Y S f₀ g₀) = none :=
    matchDivModFast?_none_of_mor_ne (by intro c; cases c)
  have hA1 := bool_and_left' hFibP
  have hA2 := bool_and_left' hA1
  have hA3 := bool_and_left' hA2
  have hg₀P := bool_and_right' hA3
  have hA4 := bool_and_left' hA3
  have hf₀P := bool_and_right' hA4
  have hA5 := bool_and_left' hA4
  have hA6 := bool_and_left' hA5
  have hSP := bool_and_right' hA6
  cases hLegs : matchProdFibLegs? hf hg with
  | none =>
    have hEx : ∃ (p₁ p₂ eqRes : _) (hW : _) (hSynP : _) (compat : _),
        evalNorm (fm + 1) 0 (.fib X Y S Z f₀ g₀ u w p) (.fib hf hg hu hw hp) hFibP pt.2 =
        .ok (castNormRes rfl rfl rfl
          ⟨.comp .top Z (.fib X Y S f₀ g₀) (.fib X Y S Z f₀ g₀ u w p) pt.1,
            .fib hf hg rU.val.pureOb rW.val.pureOb hSP hf₀P hg₀P
              hW hSynP rU.val rW.val p₁ p₂ compat, eqRes⟩) := by
      dsimp only [evalNorm]; rw [hDm]; dsimp only
      rw [hOkU']; dsimp only; rw [hOkW']; dsimp only; rw [hLegs]; dsimp only
      exact ⟨_, _, _, _, _, _, rfl⟩
    rcases hEx with ⟨_, _, _, _, _, _, hOkF⟩
    exact ⟨_, evalNormOpt_eq_some hOkF, hPtU.symm, hPtW.symm⟩
  | some pLegs =>
    rcases pLegs with ⟨⟨rfl, rfl, rfl⟩⟩
    have hX := (wfMor_obs hf).1
    have hY := (wfMor_obs hg).1
    have hProdOk := evalNormOpt_prod_fib hX hY rU.val.pureOb rW.val.pureOb
      (.fib hf hg hu hw hp) hFibP hOptU hOptW
    exact ⟨_, hProdOk, rfl, rfl⟩

theorem soundProof_fib1 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hp : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (ihU : SoundMor u Z X hu) (ihV : SoundMor v Z Y hv) :
    SoundProof (.fib1 X Y S Z f g u v p) Z X
      (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) (.fib X Y S Z f g u v p)) u (.fib1 hf hg hu hv hp) := by
  intro hF1P x pt hx obs ctx _
  have huP := (wfProof_endpoints_isPure (.fib1 hf hg hu hv hp) hF1P).2.2.2
  have hLhsP := (wfProof_endpoints_isPure (.fib1 hf hg hu hv hp) hF1P).2.2.1
  have hPi1P := bool_and_right' (bool_and_left' hLhsP)
  have hFibP := bool_and_right' hLhsP
  have hvP := bool_and_right' (bool_and_left' hFibP)
  rcases (ihU huP).1 x pt hx with ⟨_, rU, hOkU, _⟩
  rcases (ihV hvP).1 x pt hx with ⟨_, rV, hOkV, _⟩
  have hOptU := evalNormOpt_eq_some hOkU
  have hOptV := evalNormOpt_eq_some hOkV
  rcases evalNormOpt_fib_proj hf hg hu hv hp huP hvP hFibP hOptU hOptV with
    ⟨ptF, hOptF, hFst, _⟩
  rw [rbMor_comp_eq (.pi1 hf hg) (.fib hf hg hu hv hp) hPi1P hFibP hLhsP x pt, hOptF]; dsimp only
  rw [rbMor_pi1_eq hf hg hPi1P _ ptF,
      rbMor_fib_eq hf hg hu hv hp huP hvP hFibP x pt]
  exact proofObsTransports_const (.fib1 X Y S Z f g u v p) (.fib1 hf hg hu hv hp) hF1P pt.2 obs (fun _ _ => rfl) _

theorem soundProof_fib2 {X Y S Z : RawOb} {f g u v : RawMor} {p : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S) (hu : WfMor u Z X) (hv : WfMor v Z Y)
    (hp : WfProof p Z S (.comp Z X S f u) (.comp Z Y S g v))
    (ihU : SoundMor u Z X hu) (ihV : SoundMor v Z Y hv) :
    SoundProof (.fib2 X Y S Z f g u v p) Z Y
      (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) (.fib X Y S Z f g u v p)) v (.fib2 hf hg hu hv hp) := by
  intro hF2P x pt hx obs ctx _
  have hvP := (wfProof_endpoints_isPure (.fib2 hf hg hu hv hp) hF2P).2.2.2
  have hLhsP := (wfProof_endpoints_isPure (.fib2 hf hg hu hv hp) hF2P).2.2.1
  have hPi2P := bool_and_right' (bool_and_left' hLhsP)
  have hFibP := bool_and_right' hLhsP
  have huP := bool_and_right' (bool_and_left' (bool_and_left' hFibP))
  rcases (ihU huP).1 x pt hx with ⟨_, rU, hOkU, _⟩
  rcases (ihV hvP).1 x pt hx with ⟨_, rV, hOkV, _⟩
  have hOptU := evalNormOpt_eq_some hOkU
  have hOptV := evalNormOpt_eq_some hOkV
  rcases evalNormOpt_fib_proj hf hg hu hv hp huP hvP hFibP hOptU hOptV with
    ⟨ptF, hOptF, _, hSnd⟩
  rw [rbMor_comp_eq (.pi2 hf hg) (.fib hf hg hu hv hp) hPi2P hFibP hLhsP x pt, hOptF]; dsimp only
  rw [rbMor_pi2_eq hf hg hPi2P _ ptF,
      rbMor_fib_eq hf hg hu hv hp huP hvP hFibP x pt]
  exact proofObsTransports_const (.fib2 X Y S Z f g u v p) (.fib2 hf hg hu hv hp) hF2P pt.2 obs (fun _ _ => rfl) _

theorem soundProof_fibUnique {X Y S Z : RawOb} {f g a b : RawMor} {p₁ p₂ : RawProof}
    (hf : WfMor f X S) (hg : WfMor g Y S)
    (ha : WfMor a Z (.fib X Y S f g)) (hb : WfMor b Z (.fib X Y S f g))
    (hp₁ : WfProof p₁ Z X (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) a)
      (.comp Z (.fib X Y S f g) X (.pi1 X Y S f g) b))
    (hp₂ : WfProof p₂ Z Y (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) a)
      (.comp Z (.fib X Y S f g) Y (.pi2 X Y S f g) b))
    (ihA : SoundMor a Z (.fib X Y S f g) ha) (ihB : SoundMor b Z (.fib X Y S f g) hb)
    (ihP1 : SoundProof p₁ Z X _ _ hp₁) (ihP2 : SoundProof p₂ Z Y _ _ hp₂) :
    SoundProof (.fibUnique X Y S Z f g a b p₁ p₂) Z (.fib X Y S f g) a b
      (.fibUnique hf hg ha hb hp₁ hp₂) := by
  intro hFUP x pt hx obs ctx hCtx
  have hp₂P := bool_and_right' hFUP
  have hp₁P := bool_and_right' (bool_and_left' hFUP)
  have hbP := (wfProof_endpoints_isPure (.fibUnique hf hg ha hb hp₁ hp₂) hFUP).2.2.2
  have haP := (wfProof_endpoints_isPure (.fibUnique hf hg ha hb hp₁ hp₂) hFUP).2.2.1
  have hPi1P := bool_and_right' (bool_and_left' (wfProof_endpoints_isPure hp₁ hp₁P).2.2.1)
  have hPi2P := bool_and_right' (bool_and_left' (wfProof_endpoints_isPure hp₂ hp₂P).2.2.1)
  rcases (ihA haP).1 x pt hx with ⟨_, rA, hOkA, _⟩
  rcases (ihB hbP).1 x pt hx with ⟨_, rB, hOkB, _⟩
  have hOptA := evalNormOpt_eq_some hOkA
  have hOptB := evalNormOpt_eq_some hOkB
  cases obs with
  | pi1 _ _ _ _ _ _ _ obsX =>
    cases ctx with
    | pi1 ctxX =>
      rw [rbObsCtxValid_pi1] at hCtx
      have h1 := ihP1 hp₁P x pt hx obsX ctxX hCtx
      rw [rbMor_comp_eq (.pi1 hf hg) ha hPi1P haP _ x pt, hOptA] at h1
      dsimp only at h1
      rw [rbMor_pi1_eq hf hg hPi1P, rbMor_comp_eq (.pi1 hf hg) hb hPi1P hbP _ x pt, hOptB] at h1
      dsimp only at h1
      rw [rbMor_pi1_eq hf hg hPi1P] at h1
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases h1.1 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
      · rcases h1.2 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
  | pi2 _ _ _ _ _ _ _ obsY =>
    cases ctx with
    | pi2 ctxY =>
      rw [rbObsCtxValid_pi2] at hCtx
      have h2 := ihP2 hp₂P x pt hx obsY ctxY hCtx
      rw [rbMor_comp_eq (.pi2 hf hg) ha hPi2P haP _ x pt, hOptA] at h2
      dsimp only at h2
      rw [rbMor_pi2_eq hf hg hPi2P, rbMor_comp_eq (.pi2 hf hg) hb hPi2P hbP _ x pt, hOptB] at h2
      dsimp only at h2
      rw [rbMor_pi2_eq hf hg hPi2P] at h2
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases h2.1 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
      · rcases h2.2 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩

theorem soundProof_curryEval {X Y Z : RawOb} {f : RawMor} {q : RawProof}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hf : WfMor f (rawProd Z X) Y)
    (hq : WfProof q (rawProd Z X) .top
      (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))))
    (ihF : SoundMor f (rawProd Z X) Y hf) :
    SoundProof (.curryEval X Y Z f q) (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f (.curryEval hX hY hZ hf hq) := by
  intro hCEP x pt hx obs ctx hCtx
  have h1 := bool_and_left' hCEP
  have hfP := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hZP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hYP := bool_and_right' h3
  have hXP := bool_and_left' h3
  have hLhsP := (wfProof_endpoints_isPure (.curryEval hX hY hZ hf hq) hCEP).2.2.1
  have hEvalP := bool_and_right' (bool_and_left' hLhsP)
  have hPairP := bool_and_right' hLhsP
  have hCurP : (RawMor.curry X Y Z f).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hZP) hfP
  have hCurWf : WfMor (.curry X Y Z f) Z (.exp Y X) := .curry hX hY hZ hf
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf' hg' hZP' hXP' hTop' hB1 hB2 hSynWf hSynP v₁ v₂ p₁ p₂ compat =>
    let vF : NormVal (rawProd Z X) vSyn :=
      .fib hf' hg' hZP' hXP' hTop' hB1 hB2 hSynWf hSynP v₁ v₂ p₁ p₂ compat
    have hOptCur : evalNormOpt (.curry X Y Z f) hCurWf hCurP (fibProj1Pt ⟨vSyn, vF⟩) =
        some ⟨_, .exp hY hX hZ hYP hXP hZP v₁ f hf hfP⟩ :=
      evalNormOpt_curry hX hY hZ hf hCurP (fibProj1Pt ⟨vSyn, vF⟩)
    have hwPair : WfMor (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q)
        (rawProd Z X) (rawProd (.exp Y X) X) :=
      .fib (.bang (.exp hY hX)) (.bang hX) (.comp hCurWf (.pi1 (.bang hZ) (.bang hX))) (.pi2 (.bang hZ) (.bang hX)) hq
    have hOptPair := evalNormOpt_curry_prod_map hX hY hZ hXP hYP hZP hCurWf hCurP hOptCur hwPair hPairP
    have hPi1Z := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZP hXP) rfl) hZP) hXP
    have hLhsEq : rbMor (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
          (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
            (.comp (rawProd Z X) Z (.exp Y X) (.curry X Y Z f) (.pi1 Z X .top (.bang Z) (.bang X)))
            (.pi2 Z X .top (.bang Z) (.bang X)) q))
          (rawProd Z X) Y (.comp (.eval hX hY) hwPair) hLhsP x ⟨vSyn, vF⟩ =
        rbMor f (rawProd Z X) Y hf hfP x ⟨_, mkProdPairVal hZ hX hZP hXP v₁ v₂⟩ := by
      rw [rbMor_comp_eq (.eval hX hY) hwPair hEvalP hPairP hLhsP x ⟨vSyn, vF⟩, hOptPair]; dsimp only
      rw [rbMor_eval_eq hX hY hEvalP _ _,
          rbMor_fib_eq (.bang (.exp hY hX)) (.bang hX) (.comp hCurWf (.pi1 (.bang hZ) (.bang hX)))
            (.pi2 (.bang hZ) (.bang hX)) hq (bool_and_right' (bool_and_left' (bool_and_left' hPairP))) hPi1Z hPairP x ⟨vSyn, vF⟩,
          rbMor_comp_eq hCurWf (.pi1 (.bang hZ) (.bang hX)) hCurP hPi1Z _ x ⟨vSyn, vF⟩,
          evalNormOpt_pi1 (.bang hZ) (.bang hX) hPi1Z ⟨vSyn, vF⟩]; dsimp only
      rw [rbMor_pi1_eq (.bang hZ) (.bang hX) hPi1Z x ⟨vSyn, vF⟩,
          rbMor_pi2_eq (.bang hZ) (.bang hX) hPi1Z x ⟨vSyn, vF⟩,
          rbMor_curry_eq hX hY hZ hf hfP hCurP hZP hXP x.1 (fibProj1Pt ⟨vSyn, vF⟩)]
      rfl
    rw [hLhsEq]
    rw [rbRel.eq_def] at hx
    have hRelPair := rbRel_mkProdPairVal hZ hX hZP hXP hx.1 hx.2.1
    let vPair := mkProdPairVal hZ hX hZP hXP v₁ v₂
    let q₁ := reTrans p₁ (reSym (rePair1 v₁.wfSyn v₂.wfSyn rfl hZP hXP v₁.pureSyn v₂.pureSyn))
    let q₂ := reTrans p₂ (reSym (rePair2 v₁.wfSyn v₂.wfSyn rfl hZP hXP v₁.pureSyn v₂.pureSyn))
    let eqToPair := rePairUnique .top Z X hZP hXP rfl hSynWf vPair.wfSyn hSynP vPair.pureSyn q₁ q₂
    have hTrPair := (ihF hfP).2 x x ⟨vSyn, vF⟩ ⟨_, vPair⟩ eqToPair (.id _)
      (by rw [rbRel.eq_def]; exact ⟨hx.1, hx.2.1, hx.2.2⟩) hRelPair
      (rbObsEqTransports_id x) obs ctx hCtx
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hTrPair.2 w hw with ⟨ft, w', hOkT, hw'⟩
      exact ⟨ft + 1, w', hOkT, hw'⟩
    · rcases hTrPair.1 w hw with ⟨ft, w', hOkT, hw'⟩
      exact ⟨ft + 1, w', hOkT, hw'⟩

theorem soundProof_curryUnique {X Y Z : RawOb} {f g : RawMor} {q p : RawProof}
    (hX : WfOb X) (hY : WfOb Y) (hZ : WfOb Z)
    (hf : WfMor f (rawProd Z X) Y) (hg : WfMor g Z (.exp Y X))
    (hq : WfProof q (rawProd Z X) .top
      (.comp (rawProd Z X) (.exp Y X) .top (.bang (.exp Y X))
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X))))
      (.comp (rawProd Z X) X .top (.bang X) (.pi2 Z X .top (.bang Z) (.bang X))))
    (hp : WfProof p (rawProd Z X) Y
      (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
        (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
          (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
          (.pi2 Z X .top (.bang Z) (.bang X)) q))
      f)
    (ihG : SoundMor g Z (.exp Y X) hg) (ihP : SoundProof p (rawProd Z X) Y _ f hp) :
    SoundProof (.curryUnique X Y Z f g q p) Z (.exp Y X) g (.curry X Y Z f)
      (.curryUnique hX hY hZ hf hg hq hp) := by
  intro hCUP x pt hx obs ctx hCtx
  have hpP := bool_and_right' hCUP
  have h1 := bool_and_left' hCUP
  have h2 := bool_and_left' h1
  have hgP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hfP := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hZP := bool_and_right' h4
  have h5 := bool_and_left' h4
  have hYP := bool_and_right' h5
  have hXP := bool_and_left' h5
  have hCurP : (RawMor.curry X Y Z f).isPure = true :=
    bool_and_intro' (bool_and_intro' (bool_and_intro' hXP hYP) hZP) hfP
  have hLhsPP := (wfProof_endpoints_isPure hp hpP).2.2.1
  have hEvalP := bool_and_right' (bool_and_left' hLhsPP)
  have hPairP := bool_and_right' hLhsPP
  have hwPair : WfMor (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
        (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
        (.pi2 Z X .top (.bang Z) (.bang X)) q)
      (rawProd Z X) (rawProd (.exp Y X) X) :=
    .fib (.bang (.exp hY hX)) (.bang hX) (.comp hg (.pi1 (.bang hZ) (.bang hX))) (.pi2 (.bang hZ) (.bang hX)) hq
  cases obs with
  | app _ _ _ _ va k =>
    cases ctx with
    | app a ctxK =>
      rw [rbObsCtxValid_app] at hCtx
      rcases hCtx with ⟨hxA, hCtxK⟩
      rcases pt with ⟨ptSyn, ptVal⟩
      let vPair := mkProdPairVal hZ hX hZP hXP ptVal va
      have hRelPair := rbRel_mkProdPairVal hZ hX hZP hXP hx hxA
      rcases (ihG hgP).1 x ⟨ptSyn, ptVal⟩ hx with ⟨_, rG, hOkG, _⟩
      have hOptG := evalNormOpt_eq_some hOkG
      have hOptPair := evalNormOpt_curry_prod_map hX hY hZ hXP hYP hZP hg hgP
        (pt := ⟨_, vPair⟩) hOptG hwPair hPairP
      have hPi1Z := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hZP hXP) rfl) hZP) hXP
      have hLhsEq : rbMor (.comp (rawProd Z X) (rawProd (.exp Y X) X) Y (.eval X Y)
            (.fib (.exp Y X) X .top (rawProd Z X) (.bang (.exp Y X)) (.bang X)
              (.comp (rawProd Z X) Z (.exp Y X) g (.pi1 Z X .top (.bang Z) (.bang X)))
              (.pi2 Z X .top (.bang Z) (.bang X)) q))
            (rawProd Z X) Y (.comp (.eval hX hY) hwPair) hLhsPP (x, a) ⟨_, vPair⟩ =
          rbMor g Z (.exp Y X) hg hgP x ⟨ptSyn, ptVal⟩ a ⟨_, va⟩ := by
        rw [rbMor_comp_eq (.eval hX hY) hwPair hEvalP hPairP hLhsPP (x, a) ⟨_, vPair⟩, hOptPair]; dsimp only
        rw [rbMor_eval_eq hX hY hEvalP _ _,
            rbMor_fib_eq (.bang (.exp hY hX)) (.bang hX) (.comp hg (.pi1 (.bang hZ) (.bang hX)))
              (.pi2 (.bang hZ) (.bang hX)) hq (bool_and_right' (bool_and_left' (bool_and_left' hPairP))) hPi1Z hPairP (x, a) ⟨_, vPair⟩,
            rbMor_comp_eq hg (.pi1 (.bang hZ) (.bang hX)) hgP hPi1Z _ (x, a) ⟨_, vPair⟩,
            evalNormOpt_pi1 (.bang hZ) (.bang hX) hPi1Z ⟨_, vPair⟩]; dsimp only
        rw [rbMor_pi1_eq (.bang hZ) (.bang hX) hPi1Z (x, a) ⟨_, vPair⟩,
            rbMor_pi2_eq (.bang hZ) (.bang hX) hPi1Z (x, a) ⟨_, vPair⟩]
        rfl
      have hP := ihP hpP (x, a) ⟨_, vPair⟩ hRelPair k ctxK hCtxK
      rw [hLhsEq] at hP
      have hCurEq : rbMor (.curry X Y Z f) Z (.exp Y X) (.curry hX hY hZ hf) hCurP x ⟨ptSyn, ptVal⟩ a ⟨_, va⟩ =
          rbMor f (rawProd Z X) Y hf hfP (x, a) ⟨_, vPair⟩ := by
        rw [rbMor_curry_eq hX hY hZ hf hfP hCurP hZP hXP x ⟨ptSyn, ptVal⟩]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hP.1 w hw with ⟨fp, w', hOkP, hw'⟩
        change ∃ fuel w', evalProofObs fuel 0 (.curryUnique X Y Z f g q p) (.curryUnique hX hY hZ hf hg hq hp)
            hCUP ptVal (.app _ _ _ _ va k) true w = .ok w' ∧
          evalObs k ctxK (rbMor (.curry X Y Z f) Z (.exp Y X) (.curry hX hY hZ hf) hCurP x ⟨ptSyn, ptVal⟩ a ⟨_, va⟩) w'
        rw [hCurEq]
        exact ⟨fp + 1, w', hOkP, hw'⟩
      · change evalObs k ctxK (rbMor (.curry X Y Z f) Z (.exp Y X) (.curry hX hY hZ hf) hCurP x ⟨ptSyn, ptVal⟩ a ⟨_, va⟩) w at hw
        rw [hCurEq] at hw
        rcases hP.2 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩

theorem soundProof_recZ {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X) (ihZ : SoundMor z .top X hz) :
    SoundProof (.recZ X z s) .top X (.comp .top .nat X (.natRec X z s) .zero) z (.recZ hz hs) := by
  intro hRZP _ pt _ obs ctx _
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | top =>
    have hLhsP := (wfProof_endpoints_isPure (.recZ hz hs) hRZP).2.2.1
    have hRecP := bool_and_right' (bool_and_left' hLhsP)
    have hSP := bool_and_right' hRZP
    have hZP := bool_and_right' (bool_and_left' hRZP)
    rcases (ihZ hZP).1 () ⟨.id .top, .top⟩ (by rw [rbRel.eq_def]; trivial) with ⟨_, rZ, hOkZ, _⟩
    have hOptZ := evalNormOpt_eq_some hOkZ
    rw [rbMor_comp_eq (.natRec hz hs) .zero hRecP rfl hLhsP () ⟨.id .top, .top⟩,
        evalNormOpt_zero]; dsimp only
    rw [rbMor_natRec_eq hz hs hZP hSP hRecP _ ⟨rawNumeral 0, .nat 0⟩,
        rbMor_zero_eq rfl ⟨.id .top, .top⟩]
    dsimp only; rw [hOptZ]
    exact proofObsTransports_const (.recZ X z s) (.recZ hz hs) hRZP .top obs (fun _ _ => rfl) _

theorem soundProof_recS {X : RawOb} {z s : RawMor}
    (hz : WfMor z .top X) (hs : WfMor s X X)
    (ihZ : SoundMor z .top X hz) (ihS : SoundMor s X X hs) :
    SoundProof (.recS X z s) .nat X
      (.comp .nat .nat X (.natRec X z s) .suc) (.comp .nat X X s (.natRec X z s)) (.recS hz hs) := by
  intro hRSP n pt hx obs ctx _
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | nat m =>
    rw [rbRel.eq_def] at hx; subst hx
    have hLhsP := (wfProof_endpoints_isPure (.recS hz hs) hRSP).2.2.1
    have hRhsP := (wfProof_endpoints_isPure (.recS hz hs) hRSP).2.2.2
    have hRecP := bool_and_right' (bool_and_left' hLhsP)
    have hSP := bool_and_right' (bool_and_left' hRhsP)
    have hZP := bool_and_right' (bool_and_left' hRecP)
    have hXP := bool_and_left' (bool_and_left' hRecP)
    rcases soundMor_natRec_aux hz hs hXP hZP hSP ihZ ihS m with
      ⟨fNat, rNat, accM, hOkNat, hRecM, hRelM⟩
    have hOkRec : evalNorm (fNat + 1) 0 (.natRec X z s) (.natRec hz hs) hRecP (.nat m) =
        .ok ⟨rNat.wSyn, rNat.val, rNat.eq⟩ := by
      dsimp only [evalNorm]
      rw [matchDivModFast?_none_of_dom_ne (by intro c; cases c)]
      dsimp only; rw [hOkNat]; rfl
    have hOptRec := evalNormOpt_eq_some (pt := ⟨rawNumeral m, .nat m⟩) hOkRec
    rcases (ihS hSP).1 accM ⟨rNat.wSyn, rNat.val⟩ hRelM with ⟨_, rS, hOkS, _⟩
    have hOptS := evalNormOpt_eq_some hOkS
    rw [rbMor_comp_eq (.natRec hz hs) .suc hRecP rfl hLhsP m ⟨rawNumeral m, .nat m⟩,
        evalNormOpt_suc m]; dsimp only
    rw [rbMor_suc_eq rfl m ⟨rawNumeral m, .nat m⟩,
        rbMor_natRec_eq hz hs hZP hSP hRecP (m + 1) ⟨rawNumeral (m + 1), .nat (m + 1)⟩,
        rbMor_comp_eq hs (.natRec hz hs) hSP hRecP hRhsP m ⟨rawNumeral m, .nat m⟩,
        hOptRec]; dsimp only
    rw [rbMor_natRec_eq hz hs hZP hSP hRecP m ⟨rawNumeral m, .nat m⟩]
    dsimp only
    rw [hRecM]; dsimp only; rw [hOptS]; dsimp only
    exact proofObsTransports_const (.recS X z s) (.recS hz hs) hRSP (.nat m) obs (fun _ _ => rfl) _

theorem soundProof_recUnique {X : RawOb} {z s f : RawMor} {pz ps : RawProof}
    (hz : WfMor z .top X) (hs : WfMor s X X) (hf : WfMor f .nat X)
    (hpz : WfProof pz .top X (.comp .top .nat X f .zero) z)
    (hps : WfProof ps .nat X (.comp .nat .nat X f .suc) (.comp .nat X X s f))
    (ihZ : SoundMor z .top X hz) (ihS : SoundMor s X X hs) (ihF : SoundMor f .nat X hf)
    (ihPz : SoundProof pz .top X _ z hpz) (ihPs : SoundProof ps .nat X _ _ hps) :
    SoundProof (.recUnique X z s f pz ps) .nat X f (.natRec X z s)
      (.recUnique hz hs hf hpz hps) := by
  intro hRUP n pt hx obs ctx hCtx
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | nat m =>
    rw [rbRel.eq_def] at hx; subst hx
    have hpsP := bool_and_right' hRUP
    have h1 := bool_and_left' hRUP
    have hpzP := bool_and_right' h1
    have h2 := bool_and_left' h1
    have hfP := bool_and_right' h2
    have h3 := bool_and_left' h2
    have hsP := bool_and_right' h3
    have h4 := bool_and_left' h3
    have hzP := bool_and_right' h4
    have hXP := bool_and_left' h4
    have hRecP : (RawMor.natRec X z s).isPure = true := bool_and_intro' (bool_and_intro' hXP hzP) hsP
    have hCompZ : (RawMor.comp .top .nat X f .zero).isPure = true :=
      (wfProof_endpoints_isPure hpz hpzP).2.2.1
    have hCompFs : (RawMor.comp .nat .nat X f .suc).isPure = true :=
      (wfProof_endpoints_isPure hps hpsP).2.2.1
    have hCompSf : (RawMor.comp .nat X X s f).isPure = true :=
      (wfProof_endpoints_isPure hps hpsP).2.2.2
    revert obs ctx
    induction m with
    | zero =>
      intro obsG ctxG hCtxG
      rcases (ihZ hzP).1 () ⟨.id .top, .top⟩ (by rw [rbRel.eq_def]; trivial) with ⟨_, rZ, hOkZ, _⟩
      have hOptZ := evalNormOpt_eq_some hOkZ
      have hP0 := ihPz hpzP () ⟨.id .top, .top⟩ (by rw [rbRel.eq_def]; trivial) obsG ctxG hCtxG
      rw [rbMor_comp_eq hf .zero hfP rfl hCompZ () ⟨.id .top, .top⟩,
          evalNormOpt_zero] at hP0
      dsimp only at hP0
      rw [rbMor_zero_eq rfl ⟨.id .top, .top⟩] at hP0
      rw [rbMor_natRec_eq hz hs hzP hsP hRecP 0 ⟨rawNumeral 0, .nat 0⟩]
      dsimp only; rw [hOptZ]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hP0.1 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
      · rcases hP0.2 w hw with ⟨fp, w', hOkP, hw'⟩
        exact ⟨fp + 1, w', hOkP, hw'⟩
    | succ k ihK =>
      intro obsG ctxG hCtxG
      have hTrK : rbObsEqTransports X (rbMor f .nat X hf hfP k ⟨rawNumeral k, .nat k⟩)
          (rbMor (.natRec X z s) .nat X (.natRec hz hs) hRecP k ⟨rawNumeral k, .nat k⟩)
          (.raw (.recUnique hz hs hf hpz hps) hRUP (.nat k)) := by
        rw [rbObsEqTransports_eq]; intro obsX ctxX hCtxX
        have hK := ihK obsX ctxX hCtxX
        refine ⟨fun w hw => ?_, fun w hw => ?_⟩
        · rcases hK.1 w hw with ⟨fp, w', hOkK, hw'⟩; exact ⟨fp + 1, w', hOkK, hw'⟩
        · rcases hK.2 w hw with ⟨fp, w', hOkK, hw'⟩; exact ⟨fp + 1, w', hOkK, hw'⟩
      rcases (ihF hfP).1 k ⟨rawNumeral k, .nat k⟩ (by rw [rbRel.eq_def]) with ⟨fF, rF, hOkF, hRelF⟩
      rcases soundMor_natRec_aux hz hs hXP hzP hsP ihZ ihS k with
        ⟨fNat, rNat, accK, hOkNat, hRecK, hRelAcc⟩
      have hOkR : evalNorm (fNat + 1) 0 (.natRec X z s) (.natRec hz hs) hRecP (.nat k) =
          .ok ⟨rNat.wSyn, rNat.val, rNat.eq⟩ := by
        dsimp only [evalNorm]
        rw [matchDivModFast?_none_of_dom_ne (by intro c; cases c)]
        dsimp only; rw [hOkNat]; rfl
      have hOptF := evalNormOpt_eq_some hOkF
      have hAccEq : rbMor (.natRec X z s) .nat X (.natRec hz hs) hRecP k ⟨rawNumeral k, .nat k⟩ = accK := by
        rw [rbMor_natRec_eq hz hs hzP hsP hRecP k ⟨rawNumeral k, .nat k⟩]; dsimp only; rw [hRecK]
      rw [← hAccEq] at hRelAcc hRecK
      rcases (ihS hsP).1 _ ⟨rNat.wSyn, rNat.val⟩ hRelAcc with ⟨_, rS, hOkS, _⟩
      have hOptS := evalNormOpt_eq_some hOkS
      have hStepRec : rbMor (.natRec X z s) .nat X (.natRec hz hs) hRecP (k + 1) ⟨rawNumeral (k + 1), .nat (k + 1)⟩ =
          rbMor s X X hs hsP (rbMor (.natRec X z s) .nat X (.natRec hz hs) hRecP k ⟨rawNumeral k, .nat k⟩)
            ⟨rNat.wSyn, rNat.val⟩ := by
        rw [rbMor_natRec_eq hz hs hzP hsP hRecP (k + 1) ⟨rawNumeral (k + 1), .nat (k + 1)⟩]
        dsimp only; rw [hRecK]; dsimp only; rw [hOptS]; rfl
      have hPs := ihPs hpsP k ⟨rawNumeral k, .nat k⟩ (by rw [rbRel.eq_def]) obsG ctxG hCtxG
      rw [rbMor_comp_eq hf .suc hfP rfl hCompFs k ⟨rawNumeral k, .nat k⟩,
          evalNormOpt_suc k] at hPs
      dsimp only at hPs
      rw [rbMor_suc_eq rfl k ⟨rawNumeral k, .nat k⟩,
          rbMor_comp_eq hs hf hsP hfP hCompSf k ⟨rawNumeral k, .nat k⟩,
          hOptF] at hPs
      dsimp only at hPs
      have hTrS := (ihS hsP).2 _ _ ⟨rF.wSyn, rF.val⟩ ⟨rNat.wSyn, rNat.val⟩
        (reTrans (reSym rF.eq) (reTrans (reCongL (reOfRawProof _ (.recUnique hz hs hf hpz hps) hRUP)
          (rawNumeral_wf k) rfl rfl (rawNumeral_isPure k)) rNat.eq))
        (.raw (.recUnique hz hs hf hpz hps) hRUP (.nat k)) hRelF hRelAcc hTrK obsG ctxG hCtxG
      rw [hStepRec]
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hPs.1 w hw with ⟨fps, wMid, hOkPs, hwMid⟩
        rcases hTrS.1 wMid hwMid with ⟨fs, w', hOkS', hw'⟩
        let fm := max fps (max fF (max (fNat + 1) fs))
        refine ⟨fm + 1, w', ?_, hw'⟩
        dsimp only [evalProofObs, bindEx]
        rw [evalProofObs_fuel_mono (show fps ≤ fm from Nat.le_max_left _ _) _ hps hpsP _ _ true w hOkPs]
        dsimp only
        rw [evalNorm_fuel_mono (show fF ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ hf hfP _ hOkF]
        dsimp only
        rw [evalNorm_fuel_mono (show fNat + 1 ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) _ (.natRec hz hs) hRecP _ hOkR]
        dsimp only
        exact transportObsPt_fuel_mono (show fs ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          hs hsP rF.val rNat.val _ _ obsG true wMid hOkS'
      · rcases hTrS.2 w hw with ⟨fs, wMid, hOkS', hwMid⟩
        rcases hPs.2 wMid hwMid with ⟨fps, w', hOkPs, hw'⟩
        let fm := max fF (max (fNat + 1) (max fs fps))
        refine ⟨fm + 1, w', ?_, hw'⟩
        dsimp only [evalProofObs, bindEx]
        rw [evalNorm_fuel_mono (show fF ≤ fm from Nat.le_max_left _ _) _ hf hfP _ hOkF]
        dsimp only
        rw [evalNorm_fuel_mono (show fNat + 1 ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) _ (.natRec hz hs) hRecP _ hOkR]
        dsimp only
        rw [transportObsPt_fuel_mono (show fs ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          hs hsP rF.val rNat.val _ _ obsG false w hOkS']
        dsimp only
        exact evalProofObs_fuel_mono (show fps ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          _ hps hpsP _ _ false wMid hOkPs

theorem soundProof_chiComm {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (ihG : SoundMor g X Y hg) :
    SoundProof (.chiComm X Y g mono) X .omega (.comp X Y .omega (.chi X Y g mono) g)
      (.comp X .top .omega .true (.bang X)) (.chiComm hg hm) := by
  intro hCCP x pt hx obs ctx _
  cases obs; cases ctx
  have hmP := bool_and_right' hCCP
  have hgP := bool_and_right' (bool_and_left' hCCP)
  have hXP := bool_and_left' (bool_and_left' (bool_and_left' hCCP))
  have hLhsP := (wfProof_endpoints_isPure (.chiComm hg hm) hCCP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.chiComm hg hm) hCCP).2.2.2
  have hChiP := bool_and_right' (bool_and_left' hLhsP)
  rcases (ihG hgP).1 x pt hx with ⟨fG, rG, hOkG, hRelG⟩
  have hOptG := evalNormOpt_eq_some hOkG
  rw [rbMor_comp_eq (.chi hg hm) hg hChiP hgP hLhsP x pt, hOptG]; dsimp only
  rw [rbMor_chi_eq hg hm hgP hChiP,
      rbMor_comp_eq .true (.bang (wfMor_obs hg).1) rfl hXP hRhsP x pt,
      evalNormOpt_bang X (wfMor_obs hg).1 hXP pt]; dsimp only
  rw [rbMor_true_eq rfl]
  refine ⟨fun _ _ => ⟨1, .true, rfl, rfl⟩, fun w hw => ?_⟩
  refine ⟨fG + 1, .chi X Y g mono rG.wSyn pt.1 pt.2 rG.eq (.id Y), ?_, ?_⟩
  · dsimp only [evalProofObs, bindEx]; rw [hOkG]
  · exact ⟨x, pt.1, pt.2, rG.eq, .id Y, rfl, hx, rbObsEqTransports_id _⟩

theorem soundProof_imIntro {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) (ihPr : SoundMor pr E B hPr) :
    SoundProof (.imIntro E B pr) E .omega (.comp E B .omega (.im E B pr) pr)
      (.comp E .top .omega .true (.bang E)) (.imIntro hPr) := by
  intro hIIP x pt hx obs ctx _
  cases obs; cases ctx
  have hprP := bool_and_right' hIIP
  have hEP := bool_and_left' (bool_and_left' hIIP)
  have hLhsP := (wfProof_endpoints_isPure (.imIntro hPr) hIIP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.imIntro hPr) hIIP).2.2.2
  have hImP := bool_and_right' (bool_and_left' hLhsP)
  rcases (ihPr hprP).1 x pt hx with ⟨fPr, rPr, hOkPr, hRelPr⟩
  have hOptPr := evalNormOpt_eq_some hOkPr
  rw [rbMor_comp_eq (.im hPr) hPr hImP hprP hLhsP x pt, hOptPr]; dsimp only
  rw [rbMor_im_eq hPr hprP hImP,
      rbMor_comp_eq .true (.bang (wfMor_obs hPr).1) rfl hEP hRhsP x pt,
      evalNormOpt_bang E (wfMor_obs hPr).1 hEP pt]; dsimp only
  rw [rbMor_true_eq rfl]
  refine ⟨fun _ _ => ⟨1, .true, rfl, rfl⟩, fun w hw => ?_⟩
  refine ⟨fPr + 1, .im E B pr rPr.wSyn pt.1 pt.2 rPr.eq (.id B), ?_, ?_⟩
  · dsimp only [evalProofObs, bindEx]; rw [hOkPr]
  · exact ⟨x, pt.1, pt.2, rPr.eq, .id B, rfl, hx, rbObsEqTransports_id _⟩

-- Derived SoundMor combinators (via soundProof_term and soundProof_imIntro)

theorem soundMor_rawImLift {E B : RawOb} {pr : RawMor}
    (hPr : WfMor pr E B) (ihPr : SoundMor pr E B hPr) :
    SoundMor (rawImLift E B pr) E (rawImComp E B pr) (rawImLift_wf hPr) :=
  soundMor_fib (.im hPr) .true hPr (.bang (wfMor_obs hPr).1) (.imIntro hPr)
    ihPr (soundMor_bang (wfMor_obs hPr).1) (soundProof_imIntro hPr ihPr)

theorem soundMor_rawProdMap_mor {A₁ A₂ B₁ B₂ : RawOb} {u₁ u₂ : RawMor}
    (hA₁ : WfOb A₁) (hA₂ : WfOb A₂)
    (hu₁ : WfMor u₁ A₁ B₁) (hu₂ : WfMor u₂ A₂ B₂)
    (ihu₁ : SoundMor u₁ A₁ B₁ hu₁) (ihu₂ : SoundMor u₂ A₂ B₂ hu₂) :
    SoundMor (rawProdMap A₁ A₂ B₁ B₂ u₁ u₂) (rawProd A₁ A₂) (rawProd B₁ B₂)
      (rawProdMap_wf hu₁ hu₂) := by
  have hB₁ := (wfMor_obs hu₁).2
  have hB₂ := (wfMor_obs hu₂).2
  have hc1Wf : WfMor (.comp (rawProd A₁ A₂) A₁ B₁ u₁ (.pi1 A₁ A₂ .top (.bang A₁) (.bang A₂)))
      (rawProd A₁ A₂) B₁ := .comp hu₁ (.pi1 (.bang hA₁) (.bang hA₂))
  have hc2Wf : WfMor (.comp (rawProd A₁ A₂) A₂ B₂ u₂ (.pi2 A₁ A₂ .top (.bang A₁) (.bang A₂)))
      (rawProd A₁ A₂) B₂ := .comp hu₂ (.pi2 (.bang hA₁) (.bang hA₂))
  have hc1 := soundMor_comp hu₁ (.pi1 (.bang hA₁) (.bang hA₂)) ihu₁ (soundMor_pi1 (.bang hA₁) (.bang hA₂))
  have hc2 := soundMor_comp hu₂ (.pi2 (.bang hA₁) (.bang hA₂)) ihu₂ (soundMor_pi2 (.bang hA₁) (.bang hA₂))
  let ht1 := WfMor.comp (.bang hB₁) hc1Wf
  let ht2 := WfMor.comp (.bang hB₂) hc2Wf
  exact soundMor_fib (.bang hB₁) (.bang hB₂) hc1Wf hc2Wf (.term ht1 ht2) hc1 hc2
    (soundProof_term ht1 ht2)

theorem soundMor_rawImParamMap {P E B : RawOb} {pr : RawMor}
    (hP : WfOb P) (hPr : WfMor pr E B) (ihPr : SoundMor pr E B hPr) :
    SoundMor (rawImParamMap P E B pr) (rawProd P E) (rawProd P (rawImComp E B pr))
      (rawImParamMap_wf hP hPr) :=
  soundMor_rawProdMap_mor hP (wfMor_obs hPr).1 (.id hP) (rawImLift_wf hPr)
    (soundMor_id hP) (soundMor_rawImLift hPr ihPr)

theorem soundMor_rawDiag {X : RawOb} (hX : WfOb X) :
    SoundMor (rawDiag X) X (rawProd X X) (rawDiag_wf hX) :=
  soundMor_fib (.bang hX) (.bang hX) (.id hX) (.id hX) _
    (soundMor_id hX) (soundMor_id hX)
    (soundProof_term (.comp (.bang hX) (.id hX)) (.comp (.bang hX) (.id hX)))

private def isNotNoneFibVal {ob : RawOb} {syn : RawMor} : NormVal ob syn → Prop
  | .fib _ _ _ _ _ _ _ _ _ _ _ _ _ .none => False
  | _ => True

private theorem evalNormOpt_omega_none {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g))
    (hfP : (RawMor.omega X Y g mono).isPure = true)
    (hAs : asIdMor? g = none)
    {pt : NormPt (.fib Y .top .omega (.chi X Y g mono) .true)}
    {fWit : Nat} {wit : OmegaWit}
    {ex : (xSyn : RawMor) ×' NormVal X xSyn ×' RawEq .top Y (.comp .top X Y g xSyn) (fibProj1Syn pt) ×' ObsEq Y}
    (hOkWit : extractFibOmegaWitness fWit 0 pt.2 = .ok wit)
    (hCast : tryCastChiWit X Y g (fibProj1Syn pt) wit = some ex)
    (hNotNone : isNotNoneFibVal pt.2) :
    evalNormOpt (.omega X Y g mono) (.omega hg hm) hfP pt = some ⟨ex.1, ex.2.1⟩ := by
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat =>
    let vF : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) vSyn :=
      .fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat
    have hDmNone : matchDivModFast? (.omega X Y g mono) (.fib Y .top .omega (.chi X Y g mono) .true) X = none :=
      matchDivModFast?_none_of_mor_ne (by intro c; cases c)
    have hRed :
        ∃ eqP : (xW : (xSyn : RawMor) ×' NormVal X xSyn ×' RawEq .top Y (.comp .top X Y g xSyn) (NormVal.syn vy) ×' ObsEq Y) →
            RawEq .top X (.comp .top (.fib Y .top .omega (.chi X Y g mono) .true) X (.omega X Y g mono) vSyn) xW.1,
          evalNorm (fWit + 1) 0 (.omega X Y g mono) (.omega hg hm) hfP vF =
          bindEx (extractFibOmegaWitness fWit 0 vF) fun wit' =>
            bindOptEx "omega: witness mismatch" (tryCastChiWitWf hg vy.wfSyn wit') fun xW =>
              .ok (castNormRes rfl rfl rfl ⟨xW.1, xW.2.1, eqP xW⟩) := by
      cases compat with
      | none => exact False.elim hNotNone
      | proof _ _ _ _ _ _ _ _ _ _ _ => dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rw [hAs]; exact ⟨_, rfl⟩
      | obs _ => dsimp only [evalNorm]; rw [hDmNone]; dsimp only; rw [hAs]; exact ⟨_, rfl⟩
    rcases hRed with ⟨eqP, hEqRed⟩
    have hStep : evalNorm (fWit + 1) 0 (.omega X Y g mono) (.omega hg hm) hfP (⟨vSyn, vF⟩ : NormPt _).2 =
        .ok (castNormRes rfl rfl rfl ⟨ex.1, ex.2.1, eqP ex⟩) := by
      rw [hEqRed]; dsimp only [bindEx, bindOptEx]; erw [hOkWit]; dsimp only; rw [tryCastChiWitWf_eq]; erw [hCast]
    exact evalNormOpt_eq_some hStep

theorem soundProof_omegaFactor {X Y : RawOb} {g : RawMor} {mono : RawProof}
    (hg : WfMor g X Y) (hm : WfProof mono (.fib X X Y g g) X (.pi1 X X Y g g) (.pi2 X X Y g g)) :
    SoundProof (.omegaFactor X Y g mono) (.fib Y .top .omega (.chi X Y g mono) .true) Y
      (.comp (.fib Y .top .omega (.chi X Y g mono) .true) X Y g (.omega X Y g mono))
      (.pi1 Y .top .omega (.chi X Y g mono) .true) (.omegaFactor hg hm) := by
  intro hOFP x pt hx obs ctx hCtx
  have hmP := bool_and_right' hOFP
  have hgP := bool_and_right' (bool_and_left' hOFP)
  have hLhsP := (wfProof_endpoints_isPure (.omegaFactor hg hm) hOFP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.omegaFactor hg hm) hOFP).2.2.2
  have hOmP := bool_and_right' hLhsP
  cases hAs : asIdMor? g with
  | some p =>
    rcases p with ⟨X', ⟨hId⟩⟩
    subst hId
    cases hg with
    | id hX =>
      rcases pt with ⟨vSyn, v⟩
      cases v with
      | fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat' =>
        have hOmId : ∃ res : NormRes (.fib X .top .omega (.chi X X (.id X) mono) .true) X (.omega X X (.id X) mono) vSyn,
            evalNorm 1 0 (.omega X X (.id X) mono) (.omega (.id hX) hm) hOmP
              (.fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat') = .ok res := by
          cases hOut : evalNorm 1 0 (.omega X X (.id X) mono) (.omega (.id hX) hm) hOmP
              (.fib hf' hg' hPX' hPY' hPS' hPF' hPG' hSynWf' hSynP' vx₁ vx₂ p₁' p₂' compat') with
          | error e =>
            exfalso; dsimp only [evalNorm] at hOut
            rw [matchDivModFast?_none_of_mor_ne (by intro c; cases c)] at hOut
            dsimp only [asIdMor?] at hOut; cases hOut
          | ok res => exact ⟨res, rfl⟩
        rcases hOmId with ⟨res, hOkOm⟩
        rcases rbMor_omega_id_eq (.id hX) hm hOmP rfl x ⟨vSyn, _⟩ with ⟨_, hOmIdEq⟩
        rw [rbMor_comp_eq (.id hX) (.omega (.id hX) hm) hgP hOmP hLhsP x ⟨vSyn, _⟩,
            evalNormOpt_eq_some hOkOm]; dsimp only
        rw [rbMor_id_eq hX hgP, hOmIdEq,
            rbMor_pi1_eq (.chi (.id hX) hm) .true hRhsP x ⟨vSyn, _⟩]
        exact proofObsTransports_const (.omegaFactor X X (.id X) mono) (.omegaFactor (.id hX) hm)
          hOFP _ obs (fun _ _ => by dsimp only [evalProofObs]; rfl) _
  | none =>
    rcases rbMor_omega_spec hg hm hOmP hAs hx with ⟨⟨xSyn, vx, eqGx, planW⟩, hExt, _, hTr⟩
    rcases extractChiOpt_some_elim hExt with ⟨fWit, wit, hOkWit, hCastWit⟩
    rcases pt with ⟨vSyn, v⟩
    cases v with
    | fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat =>
      let vF : NormVal (.fib Y .top .omega (.chi X Y g mono) .true) vSyn :=
        .fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat
      have hNotNone : isNotNoneFibVal (⟨vSyn, vF⟩ : NormPt _).2 := by
        cases compat with
        | none =>
          rw [rbRel.eq_def] at hx
          exact hx.2.2 .done .done (by rw [rbObsCtxValid_done]; trivial)
        | proof _ _ _ _ _ _ _ _ _ _ _ => trivial
        | obs _ => trivial
      have hOptOm := evalNormOpt_omega_none hg hm hOmP hAs (pt := ⟨vSyn, vF⟩) hOkWit hCastWit hNotNone
      rw [rbMor_comp_eq hg (.omega hg hm) hgP hOmP hLhsP x ⟨vSyn, vF⟩, hOptOm]; dsimp only
      rw [rbMor_pi1_eq (.chi hg hm) .true hRhsP x ⟨vSyn, vF⟩]
      have hTrEq := (rbObsEqTransports_eq Y _ _ planW).mp hTr obs ctx hCtx
      have hRed (fFuel : Nat) (dir : Bool) (w0 : OmegaWit) :
          evalProofObs (fFuel + 1) 0 (.omegaFactor X Y g mono) (.omegaFactor hg hm) hOFP
            (.fib hf' hg' hPY' hTop' hOm' hChiP' hTrueP' hSynWf' hSynP' vy vTop p₁ p₂ compat) obs dir w0 =
          bindEx (extractFibOmegaWitness fFuel 0 vF) fun wit' =>
            bindOptEx "omegaFactor: witness mismatch" (tryCastChiWitWf hg vy.wfSyn wit')
              fun ⟨_, _, _, planW'⟩ => evalObsEq fFuel 0 planW' obs dir w0 := by
        dsimp only [evalProofObs]; rw [hAs]; rfl
      refine ⟨fun w hw => ?_, fun w hw => ?_⟩
      · rcases hTrEq.1 w hw with ⟨fEq, w', hOkEq, hw'⟩
        refine ⟨fWit + fEq + 1, w', ?_, hw'⟩
        rw [hRed]; dsimp only [bindEx, bindOptEx]
        erw [extractFibOmegaWitness_fuel_mono (Nat.le_add_right fWit fEq) _ hOkWit]; dsimp only
        rw [tryCastChiWitWf_eq]; erw [hCastWit]; dsimp only
        exact evalObsEq_fuel_mono (Nat.add_comm fWit fEq ▸ Nat.le_add_right fEq fWit) planW obs true w hOkEq
      · rcases hTrEq.2 w hw with ⟨fEq, w', hOkEq, hw'⟩
        refine ⟨fWit + fEq + 1, w', ?_, hw'⟩
        rw [hRed]; dsimp only [bindEx, bindOptEx]
        erw [extractFibOmegaWitness_fuel_mono (Nat.le_add_right fWit fEq) _ hOkWit]; dsimp only
        rw [tryCastChiWitWf_eq]; erw [hCastWit]; dsimp only
        exact evalObsEq_fuel_mono (Nat.add_comm fWit fEq ▸ Nat.le_add_right fEq fWit) planW obs false w hOkEq

private theorem evalProofObs_chiUnique_step
    {Y : RawOb} {f g u v : RawMor} {p₁ p₂ : RawProof}
    {hf : WfMor f Y .omega} {hg : WfMor g Y .omega}
    {hu : WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true)}
    {hv : WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true)}
    {hp₁ : WfProof p₁ (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true)}
    {hp₂ : WfProof p₂ (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true)}
    (ihF : SoundMor f Y .omega hf) (ihG : SoundMor g Y .omega hg)
    (ihU : SoundMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) hu)
    (ihP1 : SoundProof p₁ (.fib Y .top .omega f .true) Y _ _ hp₁)
    (hYP : Y.isPure = true) (hfP : f.isPure = true) (hgP : g.isPure = true)
    (huP : u.isPure = true) (hp₁P : p₁.isPure = true)
    (hCUP : (RawProof.chiUnique Y f g u v p₁ p₂).isPure = true)
    {x : RbEl Y} {vSyn : RawMor} (vY : NormVal Y vSyn) (hx : rbRel Y x ⟨vSyn, vY⟩)
    {w : OmegaWit} (hw : rbMor f Y .omega hf hfP x ⟨vSyn, vY⟩ w) :
    ∃ fuel w', evalProofObs fuel 0 (.chiUnique Y f g u v p₁ p₂)
        (.chiUnique hf hg hu hv hp₁ hp₂) hCUP vY .done true w = .ok w' ∧
      rbMor g Y .omega hg hgP x ⟨vSyn, vY⟩ w' := by
  rcases (ihF hfP).1 x ⟨vSyn, vY⟩ hx with ⟨ff, rf, hOkF, hRelF⟩
  rw [rbRel.eq_def] at hRelF
  rcases hRelF w hw rf.eq with ⟨qTrue, hQTrue⟩
  let fibMor := RawMor.fib Y .top .omega .top f .true vSyn (.id .top) qTrue.raw
  let hFibMor : WfMor fibMor .top (.fib Y .top .omega f .true) := .fib hf .true vY.wfSyn (.id .top) qTrue.hWf
  let hFibFP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) hfP) rfl
  let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
    (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) rfl) hfP) rfl) vY.pureSyn) rfl) qTrue.hPure
  let p1Fib := reFib1 hf .true vY.wfSyn (.id .top) hYP rfl rfl rfl hfP rfl vY.pureSyn rfl qTrue
  let p2Fib := reFib2 hf .true vY.wfSyn (.id .top) hYP rfl rfl rfl hfP rfl vY.pureSyn rfl qTrue
  let rFibVal : NormVal (.fib Y .top .omega f .true) fibMor :=
    .fib hf .true hYP rfl rfl hfP rfl hFibMor hFibMorP vY .top p1Fib p2Fib (.obs (.constTrue w))
  have hRelFib : rbRel (.fib Y .top .omega f .true) (x, ()) ⟨fibMor, rFibVal⟩ := by
    rw [rbRel.eq_def]
    refine ⟨hx, by rw [rbRel.eq_def]; trivial, fun obsO ctxO hCtxO => ?_⟩
    cases obsO; cases ctxO
    rw [rbObsCtxValid_done] at hCtxO
    rw [rbMor_true_eq rfl]
    exact (rbObsEqTransports_eq .omega _ (fun wit => wit = .true) (.constTrue w)).mp
      (rbObsEqTransports_constTrue hw) .done .done (by rw [rbObsCtxValid_done]; trivial)
  rcases (ihU huP).1 (x, ()) ⟨fibMor, rFibVal⟩ hRelFib with ⟨fu, ru, hOkU, hRelRu⟩
  rcases hRuEq : ru.val with _ | _ |
    ⟨hfG, hgG, hYG, hTopG, hOmG, hGP, hTrueG, hRuWf, hRuP, vy', vTop', q₁', q₂', compatG⟩ | _ | _
  rw [hRuEq] at hRelRu
  rw [rbRel.eq_def] at hRelRu
  have hCompG := hRelRu.2.2 .done .done (by simp)
  let y' := (rbMor u _ _ hu huP (x, ()) ⟨fibMor, rFibVal⟩).1
  have hWitG : ∃ fWit wG,
      extractFibOmegaWitness fWit 0
        (.fib hfG hgG hYG hTopG hOmG hGP hTrueG hRuWf hRuP vy' vTop' q₁' q₂' compatG) = .ok wG ∧
      rbMor g Y .omega hg hgP y' ⟨_, vy'⟩ wG := by
    cases compatG with
    | none => exact False.elim hCompG
    | proof _ _ _ _ _ _ _ _ _ _ _ =>
      rcases hCompG.2 .true (by rw [rbMor]; rfl) with ⟨fW, wG, hOkW, hGwG⟩
      exact ⟨fW + 1, wG, hOkW, hGwG⟩
    | obs _ =>
      rcases hCompG.2 .true (by rw [rbMor]; rfl) with ⟨fW, wG, hOkW, hGwG⟩
      exact ⟨fW + 1, wG, hOkW, hGwG⟩
  rcases hWitG with ⟨fWit, wG, hOkWG, hGwG⟩
  have hTr1 : rbObsEqTransports Y y' x (.raw hp₁ hp₁P rFibVal) := by
    rw [rbObsEqTransports_eq]; intro obsY ctxY hCtxY
    have hPrf1 := ihP1 hp₁P (x, ()) ⟨fibMor, rFibVal⟩ hRelFib obsY ctxY hCtxY
    have hPi1G := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) hgP) rfl
    have hPi1F := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) hfP) rfl
    have hOptU : evalNormOpt u hu huP ⟨fibMor, rFibVal⟩ = some ⟨ru.wSyn, ru.val⟩ := evalNormOpt_eq_some hOkU
    rw [hRuEq] at hOptU
    rw [rbMor_comp_eq (.pi1 hg .true) hu hPi1G huP (wfProof_endpoints_isPure hp₁ hp₁P).2.2.1 (x, ()) ⟨fibMor, rFibVal⟩,
        hOptU] at hPrf1
    dsimp only at hPrf1
    rw [rbMor_pi1_eq hg .true hPi1G, rbMor_pi1_eq hf .true hPi1F] at hPrf1
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hPrf1.1 w hw with ⟨fp, w', hOkP, hw'⟩; exact ⟨fp + 1, w', hOkP, hw'⟩
    · rcases hPrf1.2 w hw with ⟨fp, w', hOkP, hw'⟩; exact ⟨fp + 1, w', hOkP, hw'⟩
  let pi1G : WfMor (.pi1 Y .top .omega g .true) (.fib Y .top .omega g .true) Y := .pi1 hg .true
  let hFibGP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) hgP) rfl
  let eq₁ := reSym q₁'
  let eq₂ := reCongR pi1G hFibGP hYP hFibGP (reSym ru.eq)
  let eq₃ := reSym (reAss pi1G hu hFibMor rfl hFibFP hFibGP hYP hFibGP huP hFibMorP)
  let eq₄ := reCongL (reOfRawProof p₁ hp₁ hp₁P) hFibMor rfl hFibFP hFibMorP
  let eqTarget := reTrans eq₁ (reTrans eq₂ (reTrans eq₃ (reTrans eq₄ p1Fib)))
  have hTrG := ((ihG hgP).2 y' x ⟨_, vy'⟩ ⟨vSyn, vY⟩ eqTarget (.raw hp₁ hp₁P rFibVal) hRelRu.1 hx hTr1
    .done .done (by rw [rbObsCtxValid_done]; trivial)).1 wG hGwG
  rcases hTrG with ⟨ft, w', hOkT, hw'⟩
  let fm := max ff (max fu (max fWit ft))
  refine ⟨fm + 1, w', ?_, hw'⟩
  have hF' := evalNorm_fuel_mono (show ff ≤ fm from Nat.le_max_left _ _) f hf hfP vY hOkF
  have hU' := evalNorm_fuel_mono (show fu ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) u hu huP rFibVal hOkU
  have hW' := extractFibOmegaWitness_fuel_mono
    (show fWit ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    _ hOkWG
  have hT' := transportObsPt_fuel_mono
    (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    hg hgP vy' vY eqTarget (.raw hp₁ hp₁P rFibVal) .done true wG hOkT
  dsimp only [evalProofObs, bindEx, bindOptEx]
  rw [hF']; dsimp only; rw [hQTrue]; dsimp only; erw [hU']; dsimp only
  rw [hRuEq]; dsimp only
  erw [hW']; dsimp only
  exact hT'

theorem soundProof_chiUnique {Y : RawOb} {f g u v : RawMor} {p₁ p₂ : RawProof}
    (hf : WfMor f Y .omega) (hg : WfMor g Y .omega)
    (hu : WfMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true))
    (hv : WfMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true))
    (hp₁ : WfProof p₁ (.fib Y .top .omega f .true) Y
      (.comp (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) Y (.pi1 Y .top .omega g .true) u)
      (.pi1 Y .top .omega f .true))
    (hp₂ : WfProof p₂ (.fib Y .top .omega g .true) Y
      (.comp (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) Y (.pi1 Y .top .omega f .true) v)
      (.pi1 Y .top .omega g .true))
    (ihF : SoundMor f Y .omega hf) (ihG : SoundMor g Y .omega hg)
    (ihU : SoundMor u (.fib Y .top .omega f .true) (.fib Y .top .omega g .true) hu)
    (ihV : SoundMor v (.fib Y .top .omega g .true) (.fib Y .top .omega f .true) hv)
    (ihP1 : SoundProof p₁ (.fib Y .top .omega f .true) Y _ _ hp₁)
    (ihP2 : SoundProof p₂ (.fib Y .top .omega g .true) Y _ _ hp₂) :
    SoundProof (.chiUnique Y f g u v p₁ p₂) Y .omega f g (.chiUnique hf hg hu hv hp₁ hp₂) := by
  intro hCUP x pt hx obs ctx _
  cases obs; cases ctx
  have hp₂P := bool_and_right' hCUP
  have h1 := bool_and_left' hCUP
  have hp₁P := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hvP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have huP := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hgP := bool_and_right' h4
  have h5 := bool_and_left' h4
  have hfP := bool_and_right' h5
  have hYP := bool_and_left' h5
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact evalProofObs_chiUnique_step (hv := hv) (hp₂ := hp₂) ihF ihG ihU ihP1 hYP hfP hgP huP hp₁P hCUP pt.2 hx hw
  · have hSwP : (RawProof.chiUnique Y g f v u p₂ p₁).isPure = true :=
      bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
        (bool_and_intro' hYP hgP) hfP) hvP) huP) hp₂P) hp₁P
    have hBack := evalProofObs_chiUnique_step (hv := hu) (hp₂ := hp₁) ihG ihF ihV ihP2 hYP hgP hfP hvP hp₂P
      hSwP pt.2 hx hw
    rcases hBack with ⟨fm, w', hOkBack, hw'⟩
    refine ⟨fm, w', ?_, hw'⟩
    cases fm with
    | zero => cases hOkBack
    | succ fm' =>
      dsimp only [evalProofObs] at hOkBack ⊢
      cases hG : evalNorm fm' 0 g hg hgP pt.2 with
      | error e => rw [hG] at hOkBack; cases hOkBack
      | ok rg =>
        rw [hG] at hOkBack
        dsimp only [bindEx] at hOkBack ⊢
        cases hQ : omegaWitToTrueEq rg.eq w with
        | none => rw [hQ] at hOkBack; cases hOkBack
        | some qTrue =>
          rw [hQ] at hOkBack
          dsimp only [bindOptEx] at hOkBack ⊢
          let fibMor := RawMor.fib Y .top .omega .top g .true pt.1 (.id .top) qTrue.raw
          let hFibMor : WfMor fibMor .top (.fib Y .top .omega g .true) := .fib hg .true pt.2.wfSyn (.id .top) qTrue.hWf
          let hFibGP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) hgP) rfl
          let hFibMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
            (bool_and_intro' (bool_and_intro' (bool_and_intro' hYP rfl) rfl) rfl) hgP) rfl) pt.2.pureSyn) rfl) qTrue.hPure
          let p1Fib := reFib1 hg .true pt.2.wfSyn (.id .top) hYP rfl rfl rfl hgP rfl pt.2.pureSyn rfl qTrue
          let p2Fib := reFib2 hg .true pt.2.wfSyn (.id .top) hYP rfl rfl rfl hgP rfl pt.2.pureSyn rfl qTrue
          let rFibVal : NormVal (.fib Y .top .omega g .true) fibMor :=
            .fib hg .true hYP rfl rfl hgP rfl hFibMor hFibMorP pt.2 .top p1Fib p2Fib (.obs (.constTrue w))
          cases hV : evalNorm fm' 0 v hv hvP rFibVal with
          | error e => erw [hV] at hOkBack; cases hOkBack
          | ok rv =>
            erw [hV] at hOkBack
            dsimp only [bindEx, bindOptEx] at hOkBack ⊢
            cases hW : extractFibOmegaWitness fm' 0 rv.val with
            | error e => erw [hW] at hOkBack; cases hOkBack
            | ok wF =>
              erw [hW] at hOkBack
              rcases hRv : rv.val with _ | _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ | _ | _
              erw [hRv] at hOkBack
              dsimp only at hOkBack ⊢
              exact hOkBack

theorem soundProof_imElim {E B : RawOb} {pr ψ : RawMor} {h : RawProof}
    (hPr : WfMor pr E B) (hPsi : WfMor ψ B .omega)
    (hh : WfProof h E .omega (.comp E B .omega ψ pr) (.comp E .top .omega .true (.bang E)))
    (ihPr : SoundMor pr E B hPr) (ihPsi : SoundMor ψ B .omega hPsi)
    (ihH : SoundProof h E .omega _ _ hh) :
    SoundProof (.imElim E B pr ψ h) (.fib B .top .omega (.im E B pr) .true) .omega
      (.comp (.fib B .top .omega (.im E B pr) .true) B .omega ψ (.pi1 B .top .omega (.im E B pr) .true))
      (.comp (.fib B .top .omega (.im E B pr) .true) .top .omega .true (.bang (.fib B .top .omega (.im E B pr) .true)))
      (.imElim hPr hPsi hh) := by
  intro hIEP x pt hx obs ctx _
  cases obs; cases ctx
  have hhP := bool_and_right' hIEP
  have h1 := bool_and_left' hIEP
  have hPsiP := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hPrP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hBP := bool_and_right' h3
  have hEP := bool_and_left' h3
  have hLhsP := (wfProof_endpoints_isPure (.imElim hPr hPsi hh) hIEP).2.2.1
  have hRhsP := (wfProof_endpoints_isPure (.imElim hPr hPsi hh) hIEP).2.2.2
  have hPi1P := bool_and_right' hLhsP
  have hBangP := bool_and_right' hRhsP
  have hImP : (RawMor.im E B pr).isPure = true := bool_and_intro' (bool_and_intro' hEP hBP) hPrP
  have hB := (wfMor_obs hPr).2
  have hFib := WfOb.fib hB .top .omega (.im hPr) .true
  rw [rbMor_comp_eq hPsi (.pi1 (.im hPr) .true) hPsiP hPi1P hLhsP x pt,
      evalNormOpt_pi1 (.im hPr) .true hPi1P pt]; dsimp only
  rw [rbMor_pi1_eq (.im hPr) .true hPi1P x pt,
      rbMor_comp_eq .true (.bang hFib) rfl hBangP hRhsP x pt,
      evalNormOpt_bang _ hFib hBangP pt]; dsimp only
  rw [rbMor_true_eq rfl]
  refine ⟨fun _ _ => ⟨1, .true, rfl, rfl⟩, fun w hw => ?_⟩
  dsimp only [evalObs] at hw
  subst hw
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop qB qTop compat =>
    let vF : NormVal (.fib B .top .omega (.im E B pr) .true) vSyn :=
      .fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop qB qTop compat
    have hxFull : rbRel (rawImComp E B pr) x ⟨vSyn, vF⟩ := hx
    rw [rbRel.eq_def] at hx
    rcases rbMor_im_extract hPr hImP hxFull with ⟨⟨eSyn, ve, eqPr, planPr⟩, e, hExt, hRelE, hTrPr⟩
    rcases extractImOpt_some_elim hExt with ⟨fWit, wit, hOkWit, hCastWit⟩
    have hH := ihH hhP e ⟨eSyn, ve⟩ hRelE .done .done (by rw [rbObsCtxValid_done]; trivial)
    rcases (ihPr hPrP).1 e ⟨eSyn, ve⟩ hRelE with ⟨fPr, rPr, hOkPr, hRelPr⟩
    have hOptPr := evalNormOpt_eq_some hOkPr
    have hHEq : rbMor (.comp E B .omega ψ pr) E .omega (.comp hPsi hPr) (wfProof_endpoints_isPure hh hhP).2.2.1 e ⟨eSyn, ve⟩ =
        rbMor ψ B .omega hPsi hPsiP (rbMor pr E B hPr hPrP e ⟨eSyn, ve⟩) ⟨rPr.wSyn, rPr.val⟩ := by
      rw [rbMor_comp_eq hPsi hPr hPsiP hPrP _ e ⟨eSyn, ve⟩, hOptPr]
    have hBangH : rbMor (.comp E .top .omega .true (.bang E)) E .omega (.comp .true (.bang (wfMor_obs hPr).1))
        (wfProof_endpoints_isPure hh hhP).2.2.2 e ⟨eSyn, ve⟩ .true := by
      rw [rbMor_comp_eq .true (.bang (wfMor_obs hPr).1) rfl hEP _ e ⟨eSyn, ve⟩,
          evalNormOpt_bang E (wfMor_obs hPr).1 hEP ⟨eSyn, ve⟩]; dsimp only
      rw [rbMor_true_eq rfl]
    rcases hH.2 .true hBangH with ⟨fh, wE, hOkH, hPsiE⟩
    rw [hHEq] at hPsiE
    let eqB := reTrans (reSym rPr.eq) eqPr
    have hTrPsi := ((ihPsi hPsiP).2 _ x.1 ⟨rPr.wSyn, rPr.val⟩ (fibProj1Pt ⟨vSyn, vF⟩) eqB planPr hRelPr hx.1 hTrPr
      .done .done (by rw [rbObsCtxValid_done]; trivial)).1 wE hPsiE
    rcases hTrPsi with ⟨ft, w', hOkT, hw'⟩
    let fm := max fWit (max fh (max fPr ft))
    refine ⟨fm + 1, w', ?_, hw'⟩
    have hW' := extractFibOmegaWitness_fuel_mono (show fWit ≤ fm from Nat.le_max_left _ _) _ hOkWit
    have hH' := evalProofObs_fuel_mono (show fh ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      h hh hhP ve .done false .true hOkH
    have hP' := evalNorm_fuel_mono (show fPr ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      pr hPr hPrP ve hOkPr
    have hT' := transportObsPt_fuel_mono
      (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      hPsi hPsiP rPr.val vb eqB planPr .done true wE hOkT
    have hRed :
        evalProofObs (fm + 1) 0 (.imElim E B pr ψ h) (.imElim hPr hPsi hh) hIEP
          (.fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop qB qTop compat) .done false .true =
        bindEx (extractFibOmegaWitness fm 0
            (.fib hf' hg' hPB' hTop' hOm' hImP' hTrueP' hSynWf' hSynP' vb vTop qB qTop compat)) fun wit' =>
          bindOptEx "imElim: witness mismatch" (tryCastImWitWf hPr vb.wfSyn wit')
            fun ⟨_, ve', eqPr', planPr'⟩ =>
              bindEx (evalProofObs fm 0 h hh hhP ve' .done false .true) fun wE' =>
                bindEx (evalNorm fm 0 pr hPr hPrP ve') fun rPr' =>
                  let eqB' := reTrans (reSym rPr'.eq) eqPr'
                  transportObsPt fm 0 hPsi hPsiP rPr'.val vb eqB' planPr' .done true wE' := rfl
    rw [hRed]; dsimp only [bindEx, bindOptEx]
    erw [hW']; dsimp only; rw [tryCastImWitWf_eq]; erw [hCastWit]; dsimp only
    rw [hH']; dsimp only; rw [hP']; dsimp only
    exact hT'

theorem soundProof_imElimParam {P E B : RawOb} {pr ρ : RawMor} {h : RawProof}
    (hP : WfOb P) (hPr : WfMor pr E B) (hRho : WfMor ρ (rawProd P (rawImComp E B pr)) .omega)
    (hh : WfProof h (rawProd P E) .omega
      (.comp (rawProd P E) (rawProd P (rawImComp E B pr)) .omega ρ (rawImParamMap P E B pr))
      (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))))
    (ihPr : SoundMor pr E B hPr) (ihRho : SoundMor ρ (rawProd P (rawImComp E B pr)) .omega hRho)
    (ihH : SoundProof h (rawProd P E) .omega _ _ hh) :
    SoundProof (.imElimParam P E B pr ρ h) (rawProd P (rawImComp E B pr)) .omega ρ
      (.comp (rawProd P (rawImComp E B pr)) .top .omega .true (.bang (rawProd P (rawImComp E B pr))))
      (.imElimParam hP hPr hRho hh) := by
  intro hIEPP x pt hx obs ctx _
  cases obs; cases ctx
  have hhP := bool_and_right' hIEPP
  have h1 := bool_and_left' hIEPP
  have hRhoP := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hPrP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hBP := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hPP := bool_and_left' h4
  have hEP := bool_and_right' h4
  have hE := (wfMor_obs hPr).1
  have hB := (wfMor_obs hPr).2
  have hI := rawImComp_wf hPr
  have hIP := rawImComp_isPure E B pr hEP hBP hPrP
  have hImP : (RawMor.im E B pr).isPure = true := bool_and_intro' (bool_and_intro' hEP hBP) hPrP
  have hRhsP := (wfProof_endpoints_isPure (.imElimParam hP hPr hRho hh) hIEPP).2.2.2
  have hBangP := bool_and_right' hRhsP
  have hProd := rawProd_wf hP hI
  rw [rbMor_comp_eq .true (.bang hProd) rfl hBangP hRhsP x pt,
      evalNormOpt_bang _ hProd hBangP pt]; dsimp only
  rw [rbMor_true_eq rfl]
  refine ⟨fun _ _ => ⟨1, .true, rfl, rfl⟩, fun w hw => ?_⟩
  dsimp only [evalObs] at hw
  subst hw
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp vim pFst pSnd compatPI =>
    cases vim with
    | fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat =>
      have hxFull := hx
      rw [rbRel.eq_def] at hx
      rcases rbMor_im_extract hPr hImP hx.2.1 with ⟨⟨eSyn, ve, eqPr, planPr⟩, e, hExt, hRelE, hTrPr⟩
      rcases extractImOpt_some_elim hExt with ⟨fWit, wit, hOkWit, hCastWit⟩
      let vPE := mkProdPairVal hP hE hPP hEP vp ve
      have hRelPE := rbRel_mkProdPairVal hP hE hPP hEP hx.1 hRelE
      have hH := ihH hhP (x.1, e) ⟨_, vPE⟩ hRelPE .done .done (by rw [rbObsCtxValid_done]; trivial)
      have hPmWf := rawImParamMap_wf hP hPr
      have hPmP := rawImParamMap_isPure P E B pr hPP hEP hBP hPrP
      have ihPm := soundMor_rawImParamMap hP hPr ihPr hPmP
      rcases ihPm.1 (x.1, e) ⟨_, vPE⟩ hRelPE with ⟨fPm, rPm, hOkPm, hRelPm⟩
      have hOptPm := evalNormOpt_eq_some hOkPm
      have hHEq : rbMor (.comp (rawProd P E) (rawProd P (rawImComp E B pr)) .omega ρ (rawImParamMap P E B pr))
            (rawProd P E) .omega (.comp hRho hPmWf) (wfProof_endpoints_isPure hh hhP).2.2.1 (x.1, e) ⟨_, vPE⟩ =
          rbMor ρ _ .omega hRho hRhoP (rbMor (rawImParamMap P E B pr) _ _ hPmWf hPmP (x.1, e) ⟨_, vPE⟩)
            ⟨rPm.wSyn, rPm.val⟩ := by
        rw [rbMor_comp_eq hRho hPmWf hRhoP hPmP _ (x.1, e) ⟨_, vPE⟩, hOptPm]
      have hBangH : rbMor (.comp (rawProd P E) .top .omega .true (.bang (rawProd P E))) (rawProd P E) .omega
          (.comp .true (.bang (rawProd_wf hP hE))) (wfProof_endpoints_isPure hh hhP).2.2.2 (x.1, e) ⟨_, vPE⟩ .true := by
        rw [rbMor_comp_eq .true (.bang (rawProd_wf hP hE)) rfl (rawProd_isPure P E hPP hEP) _ (x.1, e) ⟨_, vPE⟩,
            evalNormOpt_bang _ (rawProd_wf hP hE) (rawProd_isPure P E hPP hEP) ⟨_, vPE⟩]; dsimp only
        rw [rbMor_true_eq rfl]
      rcases hH.2 .true hBangH with ⟨fh, wPE, hOkH, hRhoPE⟩
      rw [hHEq] at hRhoPE
      have hPmValEq : rbMor (rawImParamMap P E B pr) (rawProd P E) (rawProd P (rawImComp E B pr)) hPmWf hPmP
          (x.1, e) ⟨_, vPE⟩ = (x.1, (rbMor pr E B hPr hPrP e ⟨eSyn, ve⟩, ())) := by
        have hLiftWf := rawImLift_wf hPr
        have hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
        have hU1 := evalNormOpt_id P hP hPP ⟨_, vp⟩
        rcases (ihPr hPrP).1 e ⟨eSyn, ve⟩ hRelE with ⟨fPr', rPr', hOkPr', _⟩
        rcases evalNormOpt_rawImLift hPr hEP hBP hPrP ve hOkPr' with ⟨ptI', _, hOptLift', _⟩
        have hRawPm := (soundMor_rawProdMap (.id hP) hLiftWf hPP hLiftP hPP hEP hPP hIP hPmWf hPmP
          (x.1, e) ⟨_, vPE⟩ hU1 hOptLift').2
        have hFib2 : fibProj2Pt (⟨rawPair .top P E (NormVal.syn vp) eSyn, vPE⟩ : NormPt (rawProd P E)) = ⟨eSyn, ve⟩ := rfl
        rw [hRawPm, hFib2, rbMor_id_eq hP hPP,
            rbMor_fib_eq (.im hPr) .true hPr (.bang hE) (.imIntro hPr) hPrP hEP hLiftP e ⟨eSyn, ve⟩,
            rbMor_bang_eq hE hEP]
      have hTrArg : rbObsEqTransports (rawProd P (rawImComp E B pr))
          (rbMor (rawImParamMap P E B pr) (rawProd P E) (rawProd P (rawImComp E B pr)) hPmWf hPmP (x.1, e) ⟨_, vPE⟩)
          x (.fibUnique (.id P) (.fibUnique planPr (.id .top))) := by
        rw [hPmValEq]
        exact rbObsEqTransports_fibUnique (rbObsEqTransports_id x.1)
          (rbObsEqTransports_fibUnique hTrPr (by cases x.2.2; exact rbObsEqTransports_id (Y := .top) ()))
      let eqIm := mkImDescParamTier2Eq hE hPr hEP hBP hPrP hVimWf hVimP ve qB eqPr
      let eqVSyn := mkImParamEqVSyn hP hE hPr hPP hEP hBP hPrP hSynWf hSynP vp ve pFst pSnd eqIm
      let eqArg := reTrans (reSym rPm.eq) (reSym eqVSyn)
      let planArg : ObsEq (rawProd P (rawImComp E B pr)) := .fibUnique (.id P) (.fibUnique planPr (.id .top))
      have hTrRho := ((ihRho hRhoP).2 _ x ⟨rPm.wSyn, rPm.val⟩
        ⟨vSyn, .fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp
          (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)
          pFst pSnd compatPI⟩
        eqArg planArg hRelPm hxFull hTrArg .done .done (by rw [rbObsCtxValid_done]; trivial)).1 wPE hRhoPE
      rcases hTrRho with ⟨ft, w', hOkT, hw'⟩
      let fm := max fWit (max fh (max fPm ft))
      refine ⟨fm + 1, w', ?_, hw'⟩
      have hW' := extractFibOmegaWitness_fuel_mono (show fWit ≤ fm from Nat.le_max_left _ _) _ hOkWit
      have hH' := evalProofObs_fuel_mono (show fh ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        h hh hhP vPE .done false .true hOkH
      have hPm' := evalNorm_fuel_mono
        (show fPm ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        (rawImParamMap P E B pr) hPmWf hPmP vPE hOkPm
      have hT' := transportObsPt_fuel_mono
        (show ft ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        hRho hRhoP rPm.val _ eqArg planArg .done true wPE hOkT
      have hRed :
          evalProofObs (fm + 1) 0 (.imElimParam P E B pr ρ h) (.imElimParam hP hPr hRho hh) hIEPP
            (.fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp
              (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)
              pFst pSnd compatPI) .done false .true =
          bindEx (extractFibOmegaWitness fm 0
              (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)) fun wit' =>
            bindOptEx "imElimParam: witness mismatch" (tryCastImWitWf hPr vb.wfSyn wit')
              fun ⟨_, ve', eqPr', planPr'⟩ =>
                let eqIm' := mkImDescParamTier2Eq hE hPr hEP hBP hPrP hVimWf hVimP ve' qB eqPr'
                let vPE' := mkProdPairVal hP hE hPP hEP vp ve'
                bindEx (evalProofObs fm 0 h hh hhP vPE' .done false .true) fun wPE' =>
                  bindEx (evalNorm fm 0 (rawImParamMap P E B pr) hPmWf hPmP vPE') fun rPm' =>
                    let eqVSyn' := mkImParamEqVSyn hP hE hPr hPP hEP hBP hPrP hSynWf hSynP vp ve' pFst pSnd eqIm'
                    let eqArg' := reTrans (reSym rPm'.eq) (reSym eqVSyn')
                    let planArg' : ObsEq (rawProd P (rawImComp E B pr)) := .fibUnique (.id P) (.fibUnique planPr' (.id .top))
                    transportObsPt fm 0 hRho hRhoP rPm'.val
                      (.fib hfP' hgP' hPP' hIP' hTop' hBP1 hBP2 hSynWf hSynP vp
                        (.fib hfI' hgI' hBI' hTopI' hOmI' hImI' hTrueI' hVimWf hVimP vb vTopI qB qTop innerCompat)
                        pFst pSnd compatPI)
                      eqArg' planArg' .done true wPE' := rfl
      rw [hRed]; dsimp only [bindEx, bindOptEx]
      erw [hW']; dsimp only; rw [tryCastImWitWf_eq]; erw [hCastWit]; dsimp only
      rw [hH']; dsimp only; rw [hPm']; dsimp only
      exact hT'

theorem soundProof_imDescParamBeta {P E B Z : RawOb} {pr f : RawMor} {hResp : RawProof}
    (hP : WfOb P) (hZ : WfOb Z) (hPr : WfMor pr E B) (hf : WfMor f (rawProd P E) Z)
    (hRespWf : WfProof hResp (rawProd P (.fib E E B pr pr)) Z
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
      (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
        (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))))
    (ihPr : SoundMor pr E B hPr) (ihF : SoundMor f (rawProd P E) Z hf)
    (ihResp : SoundProof hResp (rawProd P (.fib E E B pr pr)) Z _ _ hRespWf) :
    SoundProof (.imDescParamBeta P E B Z pr f hResp) (rawProd P E) Z
      (.comp (rawProd P E) (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp)
        (rawImParamMap P E B pr))
      f (.imDescParamBeta hP hZ hPr hf hRespWf) := by
  intro hIDBP x pt hx obs ctx hCtx
  have hRespP := bool_and_right' hIDBP
  have h1 := bool_and_left' hIDBP
  have hfP := bool_and_right' h1
  have h2 := bool_and_left' h1
  have hPrP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hZP := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hBP := bool_and_right' h4
  have h5 := bool_and_left' h4
  have hPP := bool_and_left' h5
  have hEP := bool_and_right' h5
  have hE := (wfMor_obs hPr).1
  have hB := (wfMor_obs hPr).2
  have hLhsP := (wfProof_endpoints_isPure (.imDescParamBeta hP hZ hPr hf hRespWf) hIDBP).2.2.1
  have hImDP := bool_and_right' (bool_and_left' hLhsP)
  have hPmWf := rawImParamMap_wf hP hPr
  have hPmP := bool_and_right' hLhsP
  rcases pt with ⟨vSyn, v⟩
  cases v with
  | fib hf' hg' hPP' hEP' hTop' hBP1 hBP2 hSynWf hSynP v₁ v₂ p₁ p₂ compat =>
    let vF : NormVal (rawProd P E) vSyn :=
      .fib hf' hg' hPP' hEP' hTop' hBP1 hBP2 hSynWf hSynP v₁ v₂ p₁ p₂ compat
    have hxFull := hx
    rw [rbRel.eq_def] at hx
    rcases (ihPr hPrP).1 x.2 ⟨NormVal.syn v₂, v₂⟩ hx.2.1 with ⟨fPr, rPr, hOkPr, _⟩
    rcases evalNormOpt_rawImParamMap hP hPr hPP hEP hBP hPrP hSynWf hSynP v₁ v₂ p₁ p₂ compat hOkPr with
      ⟨ptPm, eqPr, hOptPm, hFstPm, hExtPm⟩
    have hLiftWf := rawImLift_wf hPr
    have hLiftP := rawImLift_isPure E B pr hEP hBP hPrP
    have hI := rawImComp_wf hPr
    have hIP := rawImComp_isPure E B pr hEP hBP hPrP
    have hU1 := evalNormOpt_id P hP hPP ⟨_, v₁⟩
    rcases evalNormOpt_rawImLift hPr hEP hBP hPrP v₂ hOkPr with ⟨ptI, _, hOptLift, _⟩
    have hPmValEq : rbMor (rawImParamMap P E B pr) (rawProd P E) (rawProd P (rawImComp E B pr)) hPmWf hPmP x ⟨vSyn, vF⟩ =
        (x.1, (rbMor pr E B hPr hPrP x.2 ⟨NormVal.syn v₂, v₂⟩, ())) := by
      have hRaw := (soundMor_rawProdMap (.id hP) hLiftWf hPP hLiftP hPP hEP hPP hIP hPmWf hPmP x ⟨vSyn, vF⟩ hU1 hOptLift).2
      have hFib2 : fibProj2Pt ⟨vSyn, vF⟩ = ⟨NormVal.syn v₂, v₂⟩ := rfl
      rw [hRaw, hFib2, rbMor_id_eq hP hPP,
          rbMor_fib_eq (.im hPr) .true hPr (.bang hE) (.imIntro hPr) hPrP hEP hLiftP x.2 ⟨NormVal.syn v₂, v₂⟩,
          rbMor_bang_eq hE hEP]
    let e' := Classical.epsilon (fun e0 : RbEl E =>
      ∃ ex', extractImOpt (fibProj2Pt ptPm) = some ex' ∧
        rbRel E e0 ⟨ex'.1, ex'.2.1⟩ ∧
        rbObsEqTransports B (rbMor pr E B hPr hPrP e0 ⟨ex'.1, ex'.2.1⟩) (rbMor pr E B hPr hPrP x.2 ⟨NormVal.syn v₂, v₂⟩) ex'.2.2.2)
    have heEx : ∃ e0 : RbEl E,
        ∃ ex', extractImOpt (fibProj2Pt ptPm) = some ex' ∧
          rbRel E e0 ⟨ex'.1, ex'.2.1⟩ ∧
          rbObsEqTransports B (rbMor pr E B hPr hPrP e0 ⟨ex'.1, ex'.2.1⟩) (rbMor pr E B hPr hPrP x.2 ⟨NormVal.syn v₂, v₂⟩) ex'.2.2.2 :=
      ⟨x.2, ⟨NormVal.syn v₂, ⟨v₂, eqPr, .id B⟩⟩, hExtPm, hx.2.1, rbObsEqTransports_id _⟩
    rcases Classical.epsilon_spec heEx with ⟨ex', hExt', hRelE', hTrE'⟩
    rw [hExtPm] at hExt'
    injection hExt' with hExEq
    subst hExEq
    dsimp only at hRelE' hTrE'
    let vCan := mkProdPairVal hP hE hPP hEP v₁ v₂
    have hLhsEq : rbMor (.comp (rawProd P E) (rawProd P (rawImComp E B pr)) Z (.imDescParam P E B Z pr f hResp)
          (rawImParamMap P E B pr)) (rawProd P E) Z (.comp (.imDescParam hP hZ hPr hf hRespWf) hPmWf) hLhsP x ⟨vSyn, vF⟩ =
        rbMor f (rawProd P E) Z hf hfP (x.1, e') ⟨_, vCan⟩ := by
      rw [rbMor_comp_eq (.imDescParam hP hZ hPr hf hRespWf) hPmWf hImDP hPmP hLhsP x ⟨vSyn, vF⟩,
          hOptPm]; dsimp only
      rw [rbMor_imDescParam_eq hP hZ hPr hf hRespWf hPP hEP hPrP hfP hImDP _ ptPm hExtPm,
          hPmValEq]
      dsimp only
      rw [hFstPm]
    let hK := WfOb.fib hE hE hB hPr hPr
    let hKP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
    let eqB := reRefl (.comp hPr v₂.wfSyn) rfl hBP
      (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' rfl hEP) hBP) hPrP) v₂.pureSyn)
    let kMor := RawMor.fib E E B .top pr pr (NormVal.syn v₂) (NormVal.syn v₂) eqB.raw
    let hkMorWf : WfMor kMor .top (.fib E E B pr pr) := .fib hPr hPr v₂.wfSyn v₂.wfSyn eqB.hWf
    let hkMorP := bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro'
      (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) rfl) hPrP) hPrP) v₂.pureSyn) v₂.pureSyn) eqB.hPure
    let p1K := reFib1 hPr hPr v₂.wfSyn v₂.wfSyn hEP hEP hBP rfl hPrP hPrP v₂.pureSyn v₂.pureSyn eqB
    let p2K := reFib2 hPr hPr v₂.wfSyn v₂.wfSyn hEP hEP hBP rfl hPrP hPrP v₂.pureSyn v₂.pureSyn eqB
    let kVal : NormVal (.fib E E B pr pr) kMor :=
      .fib hPr hPr hEP hEP hBP hPrP hPrP hkMorWf hkMorP v₂ v₂ p1K p2K (.obs (.id B))
    let vPK := mkProdPairVal hP hK hPP hKP v₁ kVal
    have hRelK : rbRel (.fib E E B pr pr) (e', x.2) ⟨kMor, kVal⟩ := by
      rw [rbRel.eq_def]
      refine ⟨hRelE', hx.2.1, fun obsB ctxB hCtxB => ?_⟩
      exact (rbObsEqTransports_eq B _ _ (.id B)).mp hTrE' obsB ctxB hCtxB
    have hRelPK := rbRel_mkProdPairVal hP hK hPP hKP hx.1 hRelK
    have hRespPrf := ihResp hRespP (x.1, (e', x.2)) ⟨_, vPK⟩ hRelPK obs ctx hCtx
    have hPiKP1 : (RawMor.pi1 E E B pr pr).isPure = true :=
      bool_and_intro' (bool_and_intro' (bool_and_intro' (bool_and_intro' hEP hEP) hBP) hPrP) hPrP
    have hPiKP2 : (RawMor.pi2 E E B pr pr).isPure = true := hPiKP1
    have hPm1P := bool_and_right' (wfProof_endpoints_isPure hRespWf hRespP).2.2.1
    have hPm2P := bool_and_right' (wfProof_endpoints_isPure hRespWf hRespP).2.2.2
    have hComp1Eq : rbMor (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr)))
          _ Z (wfProof_wfMor' hRespWf).1 (wfProof_endpoints_isPure hRespWf hRespP).2.2.1 (x.1, (e', x.2)) ⟨_, vPK⟩ =
        rbMor f (rawProd P E) Z hf hfP (x.1, e') ⟨_, vCan⟩ := by
      have hPmOpt1 := evalNormOpt_rawProdMap_id_pi1 hP hE hB hPr hPP hEP hBP hPrP
        v₁ v₂ v₂ p1K p2K hkMorWf hkMorP (.obs (.id B))
      have hRaw1 : rbMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi1 E E B pr pr))
            (rawProd P (.fib E E B pr pr)) (rawProd P E)
            (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hPm1P (x.1, (e', x.2)) ⟨_, vPK⟩ = (x.1, e') := by
        have := (soundMor_rawProdMap (.id hP) (.pi1 hPr hPr) hPP hPiKP1 hPP hKP hPP hEP
          (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hPm1P (x.1, (e', x.2)) ⟨_, vPK⟩
          (evalNormOpt_id P hP hPP ⟨_, v₁⟩) (evalNormOpt_pi1 hPr hPr hPiKP1 ⟨kMor, kVal⟩)).2
        rw [this, rbMor_id_eq hP hPP _ _, rbMor_pi1_eq hPr hPr hPiKP1 _ _]
      rw [rbMor_comp_eq hf (rawProdMap_wf (.id hP) (.pi1 hPr hPr)) hfP hPm1P _ (x.1, (e', x.2)) ⟨_, vPK⟩,
          hPmOpt1]; dsimp only; rw [hRaw1]
    have hComp2Eq : rbMor (.comp (rawProd P (.fib E E B pr pr)) (rawProd P E) Z f
          (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr)))
          _ Z (wfProof_wfMor' hRespWf).2 (wfProof_endpoints_isPure hRespWf hRespP).2.2.2 (x.1, (e', x.2)) ⟨_, vPK⟩ =
        rbMor f (rawProd P E) Z hf hfP (x.1, x.2) ⟨_, vCan⟩ := by
      have hPmOpt2 := evalNormOpt_rawProdMap_id_pi2 hP hE hB hPr hPP hEP hBP hPrP
        v₁ v₂ v₂ p1K p2K hkMorWf hkMorP (.obs (.id B))
      have hRaw2 : rbMor (rawProdMap P (.fib E E B pr pr) P E (.id P) (.pi2 E E B pr pr))
            (rawProd P (.fib E E B pr pr)) (rawProd P E)
            (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hPm2P (x.1, (e', x.2)) ⟨_, vPK⟩ = (x.1, x.2) := by
        have := (soundMor_rawProdMap (.id hP) (.pi2 hPr hPr) hPP hPiKP2 hPP hKP hPP hEP
          (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hPm2P (x.1, (e', x.2)) ⟨_, vPK⟩
          (evalNormOpt_id P hP hPP ⟨_, v₁⟩) (evalNormOpt_pi2 hPr hPr hPiKP2 ⟨kMor, kVal⟩)).2
        rw [this, rbMor_id_eq hP hPP _ _, rbMor_pi2_eq hPr hPr hPiKP2 _ _]
      rw [rbMor_comp_eq hf (rawProdMap_wf (.id hP) (.pi2 hPr hPr)) hfP hPm2P _ (x.1, (e', x.2)) ⟨_, vPK⟩,
          hPmOpt2]; dsimp only; rw [hRaw2]
    rw [hComp1Eq, hComp2Eq] at hRespPrf
    let q₁ := reTrans p₁ (reSym (rePair1 v₁.wfSyn v₂.wfSyn rfl hPP hEP v₁.pureSyn v₂.pureSyn))
    let q₂ := reTrans p₂ (reSym (rePair2 v₁.wfSyn v₂.wfSyn rfl hPP hEP v₁.pureSyn v₂.pureSyn))
    let eqToPair := rePairUnique .top P E hPP hEP rfl hSynWf vCan.wfSyn hSynP vCan.pureSyn q₁ q₂
    have hRelCan := rbRel_mkProdPairVal hP hE hPP hEP hx.1 hx.2.1
    have hTrF := (ihF hfP).2 x (x.1, x.2) ⟨vSyn, vF⟩ ⟨_, vCan⟩ eqToPair (.id _)
      hxFull hRelCan (rbObsEqTransports_id _) obs ctx hCtx
    rw [hLhsEq]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · rcases hRespPrf.1 w hw with ⟨fR, wMid, hOkR, hwMid⟩
      rcases hTrF.2 wMid hwMid with ⟨fT, w', hOkT, hw'⟩
      let fm := max fR fT
      refine ⟨fm + 1, w', ?_, hw'⟩
      have hR' := evalProofObs_fuel_mono (Nat.le_max_left fR fT) hResp hRespWf hRespP vPK obs true w hOkR
      have hT' := transportObsPt_fuel_mono (Nat.le_max_right fR fT) hf hfP vF vCan eqToPair (.id _) obs false wMid hOkT
      have hRedT :
          evalProofObs (fm + 1) 0 (.imDescParamBeta P E B Z pr f hResp) (.imDescParamBeta hP hZ hPr hf hRespWf) hIDBP vF obs true w =
          bindEx (evalProofObs fm 0 hResp hRespWf hRespP vPK obs true w) fun wMid' =>
            transportObsPt fm 0 hf hfP vF vCan eqToPair (.id _) obs false wMid' := rfl
      rw [hRedT]; dsimp only [bindEx]; erw [hR']; dsimp only; exact hT'
    · rcases hTrF.1 w hw with ⟨fT, wMid, hOkT, hwMid⟩
      rcases hRespPrf.2 wMid hwMid with ⟨fR, w', hOkR, hw'⟩
      let fm := max fT fR
      refine ⟨fm + 1, w', ?_, hw'⟩
      have hT' := transportObsPt_fuel_mono (Nat.le_max_left fT fR) hf hfP vF vCan eqToPair (.id _) obs true w hOkT
      have hR' := evalProofObs_fuel_mono (Nat.le_max_right fT fR) hResp hRespWf hRespP vPK obs false wMid hOkR
      have hRedF :
          evalProofObs (fm + 1) 0 (.imDescParamBeta P E B Z pr f hResp) (.imDescParamBeta hP hZ hPr hf hRespWf) hIDBP vF obs false w =
          bindEx (transportObsPt fm 0 hf hfP vF vCan eqToPair (.id _) obs true w) fun wMid' =>
            evalProofObs fm 0 hResp hRespWf hRespP vPK obs false wMid' := rfl
      rw [hRedF]; dsimp only [bindEx]; erw [hT']; dsimp only; exact hR'

theorem soundProof_diagElim {Γ X : RawOb} {mono : RawProof} {t u : RawMor} {h : RawProof}
    (hGamma : WfOb Γ) (hX : WfOb X)
    (hm : WfProof mono (.fib X X (rawProd X X) (rawDiag X) (rawDiag X)) X
      (.pi1 X X (rawProd X X) (rawDiag X) (rawDiag X))
      (.pi2 X X (rawProd X X) (rawDiag X) (rawDiag X)))
    (ht : WfMor t Γ X) (hu : WfMor u Γ X)
    (hh : WfProof h Γ .omega
      (.comp Γ (rawProd X X) .omega (.chi X (rawProd X X) (rawDiag X) mono) (rawPair Γ X X t u))
      (.comp Γ .top .omega .true (.bang Γ)))
    (ihT : SoundMor t Γ X ht) (ihU : SoundMor u Γ X hu) (ihH : SoundProof h Γ .omega _ _ hh) :
    SoundProof (.diagElim Γ X mono t u h) Γ X t u (.diagElim hGamma hX hm ht hu hh) := by
  intro hDEP x pt hx obs ctx hCtx
  have hhP := bool_and_right' hDEP
  have h1 := bool_and_left' hDEP
  have huP := bool_and_right' h1
  have h2 := bool_and_left' h1
  have htP := bool_and_right' h2
  have h3 := bool_and_left' h2
  have hmP := bool_and_right' h3
  have h4 := bool_and_left' h3
  have hXP := bool_and_right' h4
  have hGammaP := bool_and_left' h4
  rcases (ihT htP).1 x pt hx with ⟨ft, rt, hOkT, hRelT⟩
  rcases (ihU huP).1 x pt hx with ⟨fu, ru, hOkU, hRelU⟩
  have hOptT := evalNormOpt_eq_some hOkT
  have hOptU := evalNormOpt_eq_some hOkU
  have hPairWf := rawPair_wf ht hu
  have hPairP := rawPair_isPure Γ X X t u hGammaP hXP hXP htP huP
  have hOptPair := evalNormOpt_prod_fib hX hX hXP hXP hPairWf hPairP hOptT hOptU
  have hCompP := (wfProof_endpoints_isPure hh hhP).2.2.1
  have hChiWf : WfMor (.chi X (rawProd X X) (rawDiag X) mono) (rawProd X X) .omega := .chi (rawDiag_wf hX) hm
  have hChiP := bool_and_right' (bool_and_left' hCompP)
  have hBangH : rbMor (.comp Γ .top .omega .true (.bang Γ)) Γ .omega (.comp .true (.bang hGamma))
      (wfProof_endpoints_isPure hh hhP).2.2.2 x pt .true := by
    rw [rbMor_comp_eq .true (.bang hGamma) rfl hGammaP _ x pt, evalNormOpt_bang Γ hGamma hGammaP pt]; dsimp only
    rw [rbMor_true_eq rfl]
  rcases (ihH hhP x pt hx .done .done (by rw [rbObsCtxValid_done]; trivial)).2 .true hBangH with ⟨fh, wit, hOkH, hLhsWit⟩
  rw [rbMor_comp_eq hChiWf hPairWf hChiP hPairP hCompP x pt, hOptPair] at hLhsWit
  dsimp only [evalObs] at hLhsWit
  rw [rbMor_chi_eq (rawDiag_wf hX) hm (rawDiag_isPure X hXP) hChiP,
      rbMor_fib_eq (.bang hX) (.bang hX) ht hu (.term (.comp (.bang hX) ht) (.comp (.bang hX) hu)) htP huP hPairP x pt] at hLhsWit
  rcases hLhsWit with ⟨a, xSyn, vx, eqDiag, planDiag, hWitEq, _, hTrDiag⟩
  subst hWitEq
  have hDiagValEq : rbMor (rawDiag X) X (rawProd X X) (rawDiag_wf hX) (rawDiag_isPure X hXP) a ⟨xSyn, vx⟩ = (a, a) := by
    rw [rbMor_fib_eq (.bang hX) (.bang hX) (.id hX) (.id hX) (.term (.comp (.bang hX) (.id hX)) (.comp (.bang hX) (.id hX)))
          hXP hXP (rawDiag_isPure X hXP) a ⟨xSyn, vx⟩,
        rbMor_id_eq hX hXP]
  rw [hDiagValEq] at hTrDiag
  have hCastDiag := tryCastChiWit_self X (rawProd X X) (rawDiag X) (rawPair .top X X rt.wSyn ru.wSyn) xSyn mono vx eqDiag planDiag
  let pi1P : ObsEq X := .pi1 (.bang hX) (.bang hX) hXP hXP rfl hXP hXP planDiag
  let pi2P : ObsEq X := .pi2 (.bang hX) (.bang hX) hXP hXP rfl hXP hXP planDiag
  have hTr1 := rbObsEqTransports_pi1 (.bang hX) (.bang hX) hXP hXP rfl hXP hXP hTrDiag
  have hTr2 := rbObsEqTransports_pi2 (.bang hX) (.bang hX) hXP hXP rfl hXP hXP hTrDiag
  have hTrTU := (rbObsEqTransports_eq X _ _ (.trans (.sym pi1P) pi2P)).mp
    (rbObsEqTransports_trans (rbObsEqTransports_sym hTr1) hTr2) obs ctx hCtx
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rcases hTrTU.1 w hw with ⟨fq, w', hOkQ, hw'⟩
    let fm := max fh (max ft (max fu fq))
    refine ⟨fm + 1, w', ?_, hw'⟩
    have hH' := evalProofObs_fuel_mono (show fh ≤ fm from Nat.le_max_left _ _) h hh hhP pt.2 .done false .true hOkH
    have hT' := evalNorm_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) t ht htP pt.2 hOkT
    have hU' := evalNorm_fuel_mono (show fu ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) u hu huP pt.2 hOkU
    have hQ' := evalObsEq_fuel_mono (show fq ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (.trans (.sym pi1P) pi2P) obs true w hOkQ
    dsimp only [evalProofObs, bindEx, bindOptEx]
    rw [hH']; dsimp only; rw [hT']; dsimp only; rw [hU']; dsimp only; rw [tryCastChiWitWf_eq]; erw [hCastDiag]; dsimp only; exact hQ'
  · rcases hTrTU.2 w hw with ⟨fq, w', hOkQ, hw'⟩
    let fm := max fh (max ft (max fu fq))
    refine ⟨fm + 1, w', ?_, hw'⟩
    have hH' := evalProofObs_fuel_mono (show fh ≤ fm from Nat.le_max_left _ _) h hh hhP pt.2 .done false .true hOkH
    have hT' := evalNorm_fuel_mono (show ft ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) t ht htP pt.2 hOkT
    have hU' := evalNorm_fuel_mono (show fu ≤ fm from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) u hu huP pt.2 hOkU
    have hQ' := evalObsEq_fuel_mono (show fq ≤ fm from Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
      (.trans (.sym pi1P) pi2P) obs false w hOkQ
    dsimp only [evalProofObs, bindEx, bindOptEx]
    rw [hH']; dsimp only; rw [hT']; dsimp only; rw [hU']; dsimp only; rw [tryCastChiWitWf_eq]; erw [hCastDiag]; dsimp only; exact hQ'

theorem soundProof_acNat {E Γ : RawOb} {p : RawMor} {hSurj : RawProof}
    (hp : WfMor p E (rawProd Γ .nat))
    (hSurjWf : WfProof hSurj (rawProd Γ .nat) .omega (.im E (rawProd Γ .nat) p)
      (.comp (rawProd Γ .nat) .top .omega .true (.bang (rawProd Γ .nat)))) :
    SoundProof (.acNat E Γ p hSurj) Γ .omega
      (.im (rawSecOb E Γ p) Γ (rawSecProj E Γ p))
      (.comp Γ .top .omega .true (.bang Γ)) (.acNat hp hSurjWf) := by
  intro hAcP
  exact Bool.noConfusion hAcP

-- ============================================================
-- Section 4: Unconditional All-Pure Readback Termination
-- ============================================================

private theorem wfMor_rbSound {f : RawMor} {X Y : RawOb} (hw : WfMor f X Y) :
    SoundMor f X Y hw :=
  @WfMor.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun f X Y hw => SoundMor f X Y hw)
    (motive_3 := fun p X Y f g hp =>
      SoundMor f X Y (wfProof_wfMor' hp).1 ∧ SoundMor g X Y (wfProof_wfMor' hp).2 ∧
      SoundProof p X Y f g hp)
    trivial
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)
    trivial
    trivial
    (fun hX _ => soundMor_id hX)
    (fun hg hh ihG ihH => soundMor_comp hg hh ihG ihH)
    (fun hX _ => soundMor_bang hX)
    (fun hf hg _ _ => soundMor_pi1 hf hg)
    (fun hf hg _ _ => soundMor_pi2 hf hg)
    (fun hf hg hu hw hp _ _ ihU ihW ihP => soundMor_fib hf hg hu hw hp ihU ihW ihP.2.2)
    (fun hX hY _ _ => soundMor_eval hX hY)
    (fun hX hY hZ hf _ _ _ ihF => soundMor_curry hX hY hZ hf ihF)
    soundMor_zero
    soundMor_suc
    (fun hz hs ihZ ihS => soundMor_natRec hz hs ihZ ihS)
    soundMor_true
    (fun hg hm _ _ => soundMor_chi hg hm)
    (fun hg hm _ihG ihM => soundMor_omega hg hm ihM.2.2)
    (fun hPr _ => soundMor_im hPr)
    (fun hP hZ hPr hf hResp _ _ _ ihF ihResp =>
      soundMor_imDescParam hP hZ hPr hf hResp ihF ihResp.2.2)
    (fun hf ihF => ⟨ihF, ihF, soundProof_refl hf⟩)
    (fun hp ihP => ⟨ihP.2.1, ihP.1, soundProof_sym hp ihP.2.2⟩)
    (fun hp hq ihP ihQ => ⟨ihP.1, ihQ.2.1, soundProof_trans hp hq ihP.2.2 ihQ.2.2⟩)
    (fun hp hq ihP ihQ =>
      ⟨soundMor_comp _ _ ihP.1 ihQ.1, soundMor_comp _ _ ihP.2.1 ihQ.2.1,
       soundProof_cong hp hq ihP.2.2 ihQ.2.2 ihP.1 ihP.2.1 ihQ.1 ihQ.2.1⟩)
    (fun hf hg hh ihF ihG ihH =>
      ⟨soundMor_comp _ _ (soundMor_comp _ _ ihF ihG) ihH,
       soundMor_comp _ _ ihF (soundMor_comp _ _ ihG ihH),
       soundProof_ass hf hg hh ihF ihG ihH⟩)
    (fun hf ihF => ⟨soundMor_comp _ _ (soundMor_id (wfMor_obs hf).2) ihF, ihF, soundProof_leftId hf ihF⟩)
    (fun hf ihF => ⟨soundMor_comp _ _ ihF (soundMor_id (wfMor_obs hf).1), ihF, soundProof_rightId hf⟩)
    (fun hf hg ihF ihG => ⟨ihF, ihG, soundProof_term hf hg⟩)
    (fun hf hg ihF ihG =>
      ⟨soundMor_comp _ _ ihF (soundMor_pi1 hf hg), soundMor_comp _ _ ihG (soundMor_pi2 hf hg),
       soundProof_pi1Pi2 hf hg⟩)
    (fun hf hg hu hv hp _ _ ihU ihV ihP =>
      ⟨soundMor_comp _ _ (soundMor_pi1 hf hg) (soundMor_fib hf hg hu hv hp ihU ihV ihP.2.2),
       ihU, soundProof_fib1 hf hg hu hv hp ihU ihV⟩)
    (fun hf hg hu hv hp _ _ ihU ihV ihP =>
      ⟨soundMor_comp _ _ (soundMor_pi2 hf hg) (soundMor_fib hf hg hu hv hp ihU ihV ihP.2.2),
       ihV, soundProof_fib2 hf hg hu hv hp ihU ihV⟩)
    (fun hf hg ha hb hp1 hp2 _ _ ihA ihB ihP1 ihP2 =>
      ⟨ihA, ihB, soundProof_fibUnique hf hg ha hb hp1 hp2 ihA ihB ihP1.2.2 ihP2.2.2⟩)
    (fun hX hY hZ hf hq _ _ _ ihF ihQ =>
      ⟨soundMor_comp _ _ (soundMor_eval hX hY)
        (soundMor_fib (.bang (.exp hY hX)) (.bang hX) _ (.pi2 (.bang hZ) (.bang hX)) hq
          (soundMor_comp _ _ (soundMor_curry hX hY hZ hf ihF) (soundMor_pi1 (.bang hZ) (.bang hX)))
          (soundMor_pi2 (.bang hZ) (.bang hX)) ihQ.2.2),
       ihF, soundProof_curryEval hX hY hZ hf hq ihF⟩)
    (fun hX hY hZ hf hg hq hp _ _ _ ihF ihG _ihQ ihP =>
      ⟨ihG, soundMor_curry hX hY hZ hf ihF, soundProof_curryUnique hX hY hZ hf hg hq hp ihG ihP.2.2⟩)
    (fun hz hs ihZ ihS =>
      ⟨soundMor_comp _ _ (soundMor_natRec hz hs ihZ ihS) soundMor_zero, ihZ, soundProof_recZ hz hs ihZ⟩)
    (fun hz hs ihZ ihS =>
      ⟨soundMor_comp _ _ (soundMor_natRec hz hs ihZ ihS) soundMor_suc,
       soundMor_comp _ _ ihS (soundMor_natRec hz hs ihZ ihS), soundProof_recS hz hs ihZ ihS⟩)
    (fun hz hs hf hpz hps ihZ ihS ihF ihPz ihPs =>
      ⟨ihF, soundMor_natRec hz hs ihZ ihS,
       soundProof_recUnique hz hs hf hpz hps ihZ ihS ihF ihPz.2.2 ihPs.2.2⟩)
    (fun hg hm ihG _ =>
      ⟨soundMor_comp _ _ (soundMor_chi hg hm) ihG,
       soundMor_comp _ _ soundMor_true (soundMor_bang (wfMor_obs hg).1), soundProof_chiComm hg hm ihG⟩)
    (fun hg hm ihG ihM =>
      ⟨soundMor_comp _ _ ihG (soundMor_omega hg hm ihM.2.2),
       soundMor_pi1 (.chi hg hm) .true, soundProof_omegaFactor hg hm⟩)
    (fun hf hg hu hv hp1 hp2 ihF ihG ihU ihV ihP1 ihP2 =>
      ⟨ihF, ihG, soundProof_chiUnique hf hg hu hv hp1 hp2 ihF ihG ihU ihV ihP1.2.2 ihP2.2.2⟩)
    (fun hPr ihPr =>
      ⟨soundMor_comp _ _ (soundMor_im hPr) ihPr,
       soundMor_comp _ _ soundMor_true (soundMor_bang (wfMor_obs hPr).1), soundProof_imIntro hPr ihPr⟩)
    (fun hPr hPsi hh ihPr ihPsi ihH =>
      ⟨soundMor_comp _ _ ihPsi (soundMor_pi1 (.im hPr) .true),
       soundMor_comp _ _ soundMor_true (soundMor_bang (rawImComp_wf hPr)),
       soundProof_imElim hPr hPsi hh ihPr ihPsi ihH.2.2⟩)
    (fun hP hPr hRho hh _ ihPr ihRho ihH =>
      ⟨ihRho, soundMor_comp _ _ soundMor_true (soundMor_bang (rawProd_wf hP (rawImComp_wf hPr))),
       soundProof_imElimParam hP hPr hRho hh ihPr ihRho ihH.2.2⟩)
    (fun hP hZ hPr hf hResp _ _ ihPr ihF ihResp =>
      ⟨soundMor_comp _ _ (soundMor_imDescParam hP hZ hPr hf hResp ihF ihResp.2.2) (soundMor_rawImParamMap hP hPr ihPr),
       ihF, soundProof_imDescParamBeta hP hZ hPr hf hResp ihPr ihF ihResp.2.2⟩)
    (fun hG hX hm ht hu hh _ _ _ihM ihT ihU ihH =>
      ⟨ihT, ihU, soundProof_diagElim hG hX hm ht hu hh ihT ihU ihH.2.2⟩)
    (fun hp hSurj _ _ =>
      let hObsP := wfMor_obs hp
      let hG := (wfOb_fib_inv hObsP.2).1
      let hLhs := WfMor.curry .nat hObsP.2 (.exp hObsP.1 .nat) (WfMor.comp hp (WfMor.eval .nat hObsP.1))
      let hRhs := WfMor.curry .nat hObsP.2 hG (WfMor.id hObsP.2)
      ⟨soundMor_im (WfMor.pi2 hLhs hRhs),
       soundMor_comp _ _ soundMor_true (soundMor_bang hG),
       soundProof_acNat hp hSurj⟩)
    f X Y hw

/-- **Unconditional Termination of Pure Readback Normalization**:
    every closed pure morphism `⊤ ⟶ cod` (including arbitrary `chi`, `omega`,
    `im`, and `imDescParam` terms) normalizes in finite fuel with `evalNorm`. -/
theorem evalNorm_terminates {cod : RawOb} (f : RawMor)
    (hw : WfMor f .top cod) (hfP : f.isPure = true) :
    ∃ fuel res, evalNorm fuel 0 f hw hfP NormVal.top = .ok res := by
  rcases (wfMor_rbSound hw hfP).1 () ⟨.id .top, .top⟩ (by rw [rbRel.eq_def]; trivial) with
    ⟨fuel, res, hOk, _⟩
  exact ⟨fuel, res, hOk⟩

/-- **Unconditional Termination of Certified Nat Readback**:
    every pure syntactic point `pt : ⊤ ⟶ ℕ` terminates under `readbackNat pt fuel 0`
    and produces a certified numeral normal form with an explicit proof object. -/
theorem readbackNat_terminates (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackNat pt fuel 0 = .ok res := by
  rcases evalNorm_terminates pt.raw pt.wf hPure with ⟨fuel, res, hEval⟩
  refine ⟨fuel, ?_⟩
  cases hOut : readbackNat pt fuel 0 with
  | error e =>
    exact False.elim (by
      unfold readbackNat readbackNatPure at hOut
      rw [checkPureMorFast_true pt.wf hPure] at hOut
      dsimp only at hOut
      erw [hEval] at hOut
      cases res with
      | mk _ val _ => cases val with | nat n => cases hOut)
  | ok resRb => exact ⟨resRb, rfl⟩

/-- **Unconditional Termination of Certified Nat-Pair Readback**:
    every pure syntactic point `pt : ⊤ ⟶ ℕ ×ₜ ℕ` terminates under `readbackNatPair pt fuel 0`. -/
theorem readbackNatPair_terminates (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat)) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackNatPair pt fuel 0 = .ok res := by
  have hFstP : (Mor.fst ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure) hPure
  have hSndP : (Mor.snd ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) hPure
  rcases readbackNat_terminates (Mor.fst ∘ pt) hFstP with ⟨f₁, r₁, hOk₁⟩
  rcases readbackNat_terminates (Mor.snd ∘ pt) hSndP with ⟨f₂, r₂, hOk₂⟩
  let fm := max f₁ f₂
  have h1' := readbackNat_fuel_mono (Nat.le_max_left f₁ f₂) hOk₁
  have h2' := readbackNat_fuel_mono (Nat.le_max_right f₁ f₂) hOk₂
  refine ⟨fm, ?_⟩
  cases hOut : readbackNatPair pt fm 0 with
  | error e =>
    exact False.elim (by
      unfold readbackNatPair at hOut
      rw [checkPureMorFast_true pt.wf hPure] at hOut
      dsimp only at hOut
      rw [h1'] at hOut; dsimp only at hOut
      rw [h2'] at hOut; cases hOut)
  | ok resPair => exact ⟨resPair, rfl⟩

/-- **All-Pure Zero-VM Non-`outOfFuel` Error Exclusion (Raw Normalizer)**:
    no pure closed morphism `⊤ ⟶ cod` can ever fail under `evalNorm fuel 0`
    with any error other than `.outOfFuel`. -/
theorem evalNorm_no_nonfuel_error {cod : RawOb} (f : RawMor)
    (hw : WfMor f .top cod) (hfP : f.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : evalNorm fuel 0 f hw hfP NormVal.top = .error e) : e = .outOfFuel := by
  cases e with
  | outOfFuel => rfl
  | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ =>
    exfalso
    rcases evalNorm_terminates f hw hfP with ⟨fuelOk, _, hOk⟩
    have h1 := evalNorm_nonFuel_mono (Nat.le_max_left fuel fuelOk) f hw hfP NormVal.top
      (by intro hc; cases hc) hErr
    have h2 := evalNorm_fuel_mono (Nat.le_max_right fuel fuelOk) f hw hfP NormVal.top hOk
    rw [h1] at h2
    cases h2

/-- **All-Pure Zero-VM Non-`outOfFuel` Error Exclusion (`readbackNat`)**:
    no pure point `pt : ⊤ ⟶ ℕ` can ever fail under `readbackNat pt fuel 0` with
    `.impureTerm`, `.unsupportedMorph`, `.vmError`, or `.proofCheckFailed`. -/
theorem readbackNat_no_nonfuel_error (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : readbackNat pt fuel 0 = .error e) : e = .outOfFuel := by
  unfold readbackNat readbackNatPure at hErr
  rw [checkPureMorFast_true pt.wf hPure] at hErr
  dsimp only at hErr
  cases hEval : evalNorm fuel 0 (dom := .top) (cod := .nat) pt.raw pt.wf hPure NormVal.top with
  | error e' =>
    erw [hEval] at hErr
    cases hErr
    exact evalNorm_no_nonfuel_error pt.raw pt.wf hPure hEval
  | ok res =>
    exfalso
    erw [hEval] at hErr
    cases res with
    | mk _ val _ => cases val with | nat _ => cases hErr

/-- **All-Pure Zero-VM Non-`outOfFuel` Error Exclusion (`readbackNatPair`)**:
    no pure point `pt : ⊤ ⟶ ℕ ×ₜ ℕ` can fail under `readbackNatPair pt fuel 0`
    with any error other than `.outOfFuel`. -/
theorem readbackNatPair_no_nonfuel_error (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat))
    (hPure : pt.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : readbackNatPair pt fuel 0 = .error e) : e = .outOfFuel := by
  have hFstP : (Mor.fst ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure) hPure
  have hSndP : (Mor.snd ∘ pt).isPure = true :=
    Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure) hPure
  unfold readbackNatPair at hErr
  rw [checkPureMorFast_true pt.wf hPure] at hErr
  dsimp only at hErr
  cases h1 : readbackNat (Mor.fst ∘ pt) fuel 0 with
  | error e1 =>
    rw [h1] at hErr
    cases hErr
    exact readbackNat_no_nonfuel_error (Mor.fst ∘ pt) hFstP h1
  | ok _ =>
    rw [h1] at hErr
    dsimp only at hErr
    cases h2 : readbackNat (Mor.snd ∘ pt) fuel 0 with
    | error e2 =>
      rw [h2] at hErr
      cases hErr
      exact readbackNat_no_nonfuel_error (Mor.snd ∘ pt) hSndP h2
    | ok _ =>
      rw [h2] at hErr
      cases hErr

/-- **Unconditional Eventual Success of Doubling-Fuel Certified Nat Readback**:
    for every pure `pt : ⊤ ⟶ ℕ` and any starting fuel, `readbackNatAuto pt startFuel maxRounds`
    succeeds with a certified `NatReadback pt` after finitely many doubling rounds. -/
theorem readbackNatAuto_terminates (pt : Ob.top ⟶ Ob.nat) (hPure : pt.isPure = true)
    (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackNatAuto pt startFuel maxRounds = .ok res := by
  rcases readbackNat_terminates pt hPure with ⟨_, res, hOk⟩
  rcases runDoublingFuel_reaches (fun fuel => readbackNat pt fuel 0)
      (fun _ _ _ hle h => readbackNat_fuel_mono hle h)
      (fun _ _ hErr => readbackNat_no_nonfuel_error pt hPure hErr) hOk startFuel with
    ⟨maxRounds, hAuto⟩
  exact ⟨maxRounds, res, hAuto⟩

/-- **Unconditional Eventual Success of Doubling-Fuel Certified Nat-Pair Readback**:
    for every pure `pt : ⊤ ⟶ ℕ ×ₜ ℕ` and any starting fuel, `readbackNatPairAuto pt startFuel maxRounds`
    succeeds with a certified `NatPairReadback pt` after finitely many doubling rounds. -/
theorem readbackNatPairAuto_terminates (pt : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat))
    (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackNatPairAuto pt startFuel maxRounds = .ok res := by
  rcases readbackNatPair_terminates pt hPure with ⟨_, res, hOk⟩
  rcases runDoublingFuel_reaches (fun fuel => readbackNatPair pt fuel 0)
      (fun _ _ _ hle h => readbackNatPair_fuel_mono hle h)
      (fun _ _ hErr => readbackNatPair_no_nonfuel_error pt hPure hErr) hOk startFuel with
    ⟨maxRounds, hAuto⟩
  exact ⟨maxRounds, res, hAuto⟩

end Protop.Canonicity
