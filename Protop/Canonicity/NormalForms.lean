import Protop.Canonicity.Freyd
import Protop.Internal.Colimits

set_option relaxedAutoImplicit false

namespace Protop.Canonicity

open Protop
open Protop.Internal
open scoped Classical

-- ============================================================
-- 1. Pure Truth / RawPureRel Equivalence & Syntactic Helpers
-- ============================================================

private theorem tt_eq_true_pureRel :
    RawPureRel .top .omega (tt (Γ := Ob.top)).raw .true := by
  have hB := RawPureRel.comp_top_id (.bang .top) rfl
  have hC := RawPureRel.comp_r .true rfl hB
  exact hC.trans (RawPureRel.rightId .true rfl)

private theorem true_eq_tt_pureRel :
    RawPureRel .top .omega .true (tt (Γ := Ob.top)).raw :=
  tt_eq_true_pureRel.sym

theorem valid_iff_rawPureRel {φ : Pred Ob.top} :
    (∃ q : Valid φ, q.isPure = Bool.true) ↔ RawPureRel .top .omega φ.raw .true := by
  constructor
  · rintro ⟨q, hq⟩
    have hqRel : RawPureRel .top .omega φ.raw (tt (Γ := Ob.top)).raw :=
      ⟨q.raw, q.wf, hq⟩
    exact hqRel.trans tt_eq_true_pureRel
  · intro hRel
    have hFull : RawPureRel .top .omega φ.raw (tt (Γ := Ob.top)).raw :=
      hRel.trans true_eq_tt_pureRel
    let q' := Proof.ofPureRawTyped (X := Ob.top) (Y := Ob.omega)
      (f := φ) (g := tt (Γ := Ob.top)) hFull.choose hFull.choose_spec.1 hFull.choose_spec.2
    exact ⟨q'.1, q'.2.2⟩

private theorem pure_and_imp_eq {M N : Pred Ob.top}
    (hM : M.isPure = Bool.true) (hN : N.isPure = Bool.true)
    (hImp : Valid (M ⇒ₜ N)) (hhImp : hImp.isPure = Bool.true) :
    RawPureRel .top .omega (M ∧ₜ N).raw M.raw := by
  let hFwd : (tt (Γ := Ob.top) ∧ₜ (M ∧ₜ N)) ⊢ₜ M :=
    entailsTrans (andElim2 (tt (Γ := Ob.top)) (M ∧ₜ N)) (andElim1 M N)
  have hFwdPure : hFwd.isPure = Bool.true := by
    have _ := @entailsTrans_isPure; have _ := @andElim2_isPure; have _ := @andElim1_isPure
    have _ := @and_isPure; prove_pure
  let hImpCtx : M ⊢ₜ N := impElim (entailsOfValid M hImp) (entailsRefl M)
  have hImpCtxPure : hImpCtx.isPure = Bool.true := by
    have _ := @impElim_isPure; have _ := @entailsOfValid_isPure; have _ := @entailsRefl_isPure
    prove_pure
  let hBwd : (tt (Γ := Ob.top) ∧ₜ M) ⊢ₜ (M ∧ₜ N) :=
    entailsTrans (andElim2 (tt (Γ := Ob.top)) M) (andIntro (entailsRefl M) hImpCtx)
  have hBwdPure : hBwd.isPure = Bool.true := by
    have _ := @entailsTrans_isPure; have _ := @andElim2_isPure; have _ := @andIntro_isPure
    have _ := @entailsRefl_isPure; have _ := hImpCtxPure; prove_pure
  let hIff : Valid ((M ∧ₜ N) ⇔ₜ M) :=
    validOfTtEntails (iffIntro hFwd hBwd)
  have hIffPure : hIff.isPure = Bool.true := by
    have _ := @validOfTtEntails_isPure; have _ := @iffIntro_isPure
    have _ := @and_isPure; have _ := hFwdPure; have _ := hBwdPure
    prove_pure
  let eqP : (M ∧ₜ N) ≅ M := iffToEq hIff
  exact ⟨eqP.raw, eqP.wf, iffToEq_isPure hIffPure⟩

-- ============================================================
-- 2. Gluing Lemmas for `eqOp`, `andOp`, `impOp`, and `forallOp`
-- ============================================================

private theorem wfMor_glueSound_raw {X Y : Ob} (f : X ⟶ Y) (hf : f.isPure = Bool.true) :
    GlueSoundMor f.raw X.raw Y.raw :=
  wfMor_glueSound f.wf hf

private theorem glueMor_rawPair (Γ X Y : RawOb) (u v : RawMor) (z : GlueCarrier Γ) :
    glueMor (rawPair Γ X Y u v) Γ (rawProd X Y) z =
      (.comp .top Γ (rawProd X Y) (rawPair Γ X Y u v) (glueSyn Γ z),
       glueMor u Γ X z, glueMor v Γ Y z) := by
  change glueMor (.fib X Y .top Γ (.bang X) (.bang Y) u v _) Γ (.fib X Y .top (.bang X) (.bang Y)) z = _
  rw [glueMor_fib]

private theorem glueMor_pi1_prod (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y : RawOb} (γ : RawMor) (x : GlueCarrier X) (y : GlueCarrier Y) :
    glueMor (.pi1 X₀ Y₀ S₀ f₀ g₀) (rawProd X Y) X (γ, x, y) = x :=
  glueMor_pi1 X₀ Y₀ S₀ f₀ g₀ γ x y

private theorem glueMor_pi2_prod (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    {X Y : RawOb} (γ : RawMor) (x : GlueCarrier X) (y : GlueCarrier Y) :
    glueMor (.pi2 X₀ Y₀ S₀ f₀ g₀) (rawProd X Y) Y (γ, x, y) = y :=
  glueMor_pi2 X₀ Y₀ S₀ f₀ g₀ γ x y

private theorem glueMor_pi1_ctx (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    (γ : RawMor) (x : GlueCarrier (rawProd .omega .omega)) (y : GlueCarrier .omega) :
    glueMor (.pi1 X₀ Y₀ S₀ f₀ g₀) ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) (γ, x, y) = x :=
  glueMor_pi1 X₀ Y₀ S₀ f₀ g₀ γ x y

private theorem glueMor_pi2_ctx (X₀ Y₀ S₀ : RawOb) (f₀ g₀ : RawMor)
    (γ : RawMor) (x : GlueCarrier (rawProd .omega .omega)) (y : GlueCarrier .omega) :
    glueMor (.pi2 X₀ Y₀ S₀ f₀ g₀) ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega (γ, x, y) = y :=
  glueMor_pi2 X₀ Y₀ S₀ f₀ g₀ γ x y

private theorem glueOb_rawProd_iff (X Y : RawOb)
    (γ₁ : RawMor) (x₁ : GlueCarrier X) (y₁ : GlueCarrier Y)
    (γ₂ : RawMor) (x₂ : GlueCarrier X) (y₂ : GlueCarrier Y) :
    glueOb (rawProd X Y) (γ₁, x₁, y₁) (γ₂, x₂, y₂) ↔
      (RawPureRel .top (rawProd X Y) γ₁ γ₂ ∧
       RawPureRel .top X (.comp .top (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) γ₁) (glueSyn X x₁) ∧
       RawPureRel .top Y (.comp .top (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) γ₁) (glueSyn Y y₁) ∧
       RawPureRel .top X (.comp .top (rawProd X Y) X (.pi1 X Y .top (.bang X) (.bang Y)) γ₂) (glueSyn X x₂) ∧
       RawPureRel .top Y (.comp .top (rawProd X Y) Y (.pi2 X Y .top (.bang X) (.bang Y)) γ₂) (glueSyn Y y₂) ∧
       glueOb X x₁ x₂ ∧
       glueOb Y y₁ y₂ ∧
       glueOb .top (glueMor (.bang X) X .top x₁) (glueMor (.bang Y) Y .top y₁) ∧
       glueOb .top (glueMor (.bang X) X .top x₂) (glueMor (.bang Y) Y .top y₂)) :=
  glueOb_fib X Y .top (.bang X) (.bang Y) γ₁ x₁ y₁ γ₂ x₂ y₂

private theorem glueOb_prod_pair {X Y : Ob}
    (hX : X.isPure = Bool.true) (hY : Y.isPure = Bool.true)
    {x : GlueCarrier X.raw} {y : GlueCarrier Y.raw}
    (hx : glueOb X.raw x x) (hy : glueOb Y.raw y y) :
    glueOb (X ×ₜ Y).raw
      (rawPair .top X.raw Y.raw (glueSyn X.raw x) (glueSyn Y.raw y), x, y)
      (rawPair .top X.raw Y.raw (glueSyn X.raw x) (glueSyn Y.raw y), x, y) := by
  have hxRel := glueOb_pureRel X.raw hx
  have hyRel := glueOb_pureRel Y.raw hy
  have hWfx := hxRel.wf_left
  have hWfy := hyRel.wf_left
  have hPx := hxRel.isPure_left
  have hPy := hyRel.isPure_left
  have hPairWf := RawPureRel.pair_wf hWfx hWfy
  have hPairPure := RawPureRel.pair_isPure (rfl : RawOb.top.isPure = true) hX hY hPx hPy
  have hPRel := RawPureRel.refl hPairWf hPairPure
  have hP1 := RawPureRel.pair1 hWfx hWfy hPx hPy
  have hP2 := RawPureRel.pair2 hWfx hWfy hPx hPy
  have hTop : glueOb .top (glueMor (.bang X.raw) X.raw .top x) (glueMor (.bang Y.raw) Y.raw .top y) :=
    (glueOb_top _ _).mpr trivial
  change glueOb (.fib X.raw Y.raw .top (.bang X.raw) (.bang Y.raw)) _ _
  rw [glueOb_fib]
  exact ⟨hPRel, hP1, hP2, hP1, hP2, hx, hy, hTop, hTop⟩

private theorem glueOb_eqOp_iff {Y : Ob} (hY : Y.isPure = Bool.true)
    {γ : RawMor} {x₁ x₂ : GlueCarrier Y.raw}
    (hSelf : glueOb (rawProd Y.raw Y.raw) (γ, x₁, x₂) (γ, x₁, x₂)) :
    (glueMor (eqOp Y).raw (rawProd Y.raw Y.raw) .omega (γ, x₁, x₂)).2 ↔ glueOb Y.raw x₁ x₂ := by
  change (glueMor (.chi Y.raw (rawProd Y.raw Y.raw) (diag Y).raw (diagMono Y).raw)
    (rawProd Y.raw Y.raw) .omega (γ, x₁, x₂)).2 ↔ _
  rw [glueMor_chi]
  have hDiagMor : (diag Y).raw = rawPair Y.raw Y.raw Y.raw (.id Y.raw) (.id Y.raw) := rfl
  constructor
  · rintro ⟨u, _, hFib⟩
    rw [hDiagMor, glueMor_rawPair, glueMor_id, glueOb_rawProd_iff] at hFib
    rcases hFib with ⟨_, _, _, _, _, hu1, hu2, _⟩
    exact glueOb_trans Y.raw (glueOb_sym Y.raw hu1) hu2
  · intro h12
    have hSelf' := hSelf
    rw [glueOb_rawProd_iff] at hSelf'
    rcases hSelf' with ⟨hγSelf, hγP1, hγP2, _, _, hx1Self, hx2Self, _, _⟩
    have hDiagPure : (diag Y).isPure = Bool.true := diag_isPure hY
    have hDiagGS := wfMor_glueSound_raw (diag Y) hDiagPure x₁ x₁ hx1Self
    have hDiagSelf : glueOb (rawProd Y.raw Y.raw)
        (glueMor (diag Y).raw Y.raw (rawProd Y.raw Y.raw) x₁)
        (glueMor (diag Y).raw Y.raw (rawProd Y.raw Y.raw) x₁) := hDiagGS.1
    rw [hDiagMor, glueMor_rawPair, glueMor_id, glueOb_rawProd_iff] at hDiagSelf
    rcases hDiagSelf with ⟨hdSelf, hdP1, hdP2, _, _, _, _, hdTop, _⟩
    have hSynEq : RawPureRel .top Y.raw (glueSyn Y.raw x₁) (glueSyn Y.raw x₂) :=
      glueOb_pureRel Y.raw h12
    have hObY : WfOb Y.raw := Y.wf
    have hBangWf : WfMor (.bang Y.raw) Y.raw .top := .bang hObY
    have hBangPure : (RawMor.bang Y.raw).isPure = Bool.true := by
      simpa [RawMor.isPure, Ob.isPure] using hY
    have hPi1Eq : RawPureRel .top Y.raw
        (.comp .top (rawProd Y.raw Y.raw) Y.raw (.pi1 Y.raw Y.raw .top (.bang Y.raw) (.bang Y.raw))
          (.comp .top Y.raw (rawProd Y.raw Y.raw)
            (rawPair Y.raw Y.raw Y.raw (.id Y.raw) (.id Y.raw)) (glueSyn Y.raw x₁)))
        (.comp .top (rawProd Y.raw Y.raw) Y.raw (.pi1 Y.raw Y.raw .top (.bang Y.raw) (.bang Y.raw)) γ) :=
      hdP1.trans hγP1.sym
    have hPi2Eq : RawPureRel .top Y.raw
        (.comp .top (rawProd Y.raw Y.raw) Y.raw (.pi2 Y.raw Y.raw .top (.bang Y.raw) (.bang Y.raw))
          (.comp .top Y.raw (rawProd Y.raw Y.raw)
            (rawPair Y.raw Y.raw Y.raw (.id Y.raw) (.id Y.raw)) (glueSyn Y.raw x₁)))
        (.comp .top (rawProd Y.raw Y.raw) Y.raw (.pi2 Y.raw Y.raw .top (.bang Y.raw) (.bang Y.raw)) γ) :=
      (hdP2.trans hSynEq).trans hγP2.sym
    have hFibRel := RawPureRel.fibUnique hBangWf hBangWf
      hdSelf.wf_left hγSelf.wf_left hBangPure hBangPure
      hdSelf.isPure_left hγSelf.isPure_left hPi1Eq hPi2Eq
    refine ⟨x₁, hx1Self, ?_⟩
    rw [hDiagMor, glueMor_rawPair, glueMor_id, glueOb_rawProd_iff]
    exact ⟨hFibRel, hdP1, hdP2, hγP1, hγP2, hx1Self, h12, hdTop, (glueOb_top _ _).mpr trivial⟩

private theorem glueOb_eqOp_omega_iff
    {γ : RawMor} {x₁ x₂ : GlueCarrier .omega}
    (hSelf : glueOb (rawProd .omega .omega) (γ, x₁, x₂) (γ, x₁, x₂)) :
    (glueMor (eqOp Ob.omega).raw (rawProd .omega .omega) .omega (γ, x₁, x₂)).2 ↔ glueOb .omega x₁ x₂ :=
  glueOb_eqOp_iff (Y := Ob.omega) rfl hSelf

private theorem glueOb_andOp_iff
    {γ : RawMor} {γ₁ γ₂ : RawMor} {A B : Prop}
    (hSelf : glueOb (rawProd .omega .omega) (γ, (γ₁, A), (γ₂, B)) (γ, (γ₁, A), (γ₂, B))) :
    (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2 ↔ (A ∧ B) := by
  change (glueMor (.chi .top (rawProd .omega .omega) truePair.raw truePairMono.raw)
    (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2 ↔ _
  rw [glueMor_chi]
  have hTruePairRaw : truePair.raw = rawPair .top .omega .omega .true .true := rfl
  constructor
  · rintro ⟨w, _, hFib⟩
    change Unit at w
    cases w
    rw [hTruePairRaw, glueMor_rawPair, glueMor_true, glueOb_rawProd_iff] at hFib
    rcases hFib with ⟨_, _, _, _, _, hL, hR, _⟩
    rw [glueOb_omega] at hL hR
    exact ⟨hL.2.1.mp trivial, hR.2.1.mp trivial⟩
  · rintro ⟨hA, hB⟩
    have hSelf' := hSelf
    rw [glueOb_rawProd_iff] at hSelf'
    rcases hSelf' with ⟨hγSelf, hγP1, hγP2, _, _, hx1Self, hx2Self, _, _⟩
    have h1 := (glueOb_omega _ _ _ _).mp hx1Self
    have h2 := (glueOb_omega _ _ _ _).mp hx2Self
    have hR1 : RawPureRel .top .omega .true γ₁ := (h1.2.2 hA).sym
    have hR2 : RawPureRel .top .omega .true γ₂ := (h2.2.2 hB).sym
    have hGlueL : glueOb .omega (.true, True) (γ₁, A) := by
      rw [glueOb_omega]
      exact ⟨hR1, ⟨fun _ => hA, fun _ => trivial⟩, fun _ => RawPureRel.refl .true rfl⟩
    have hGlueR : glueOb .omega (.true, True) (γ₂, B) := by
      rw [glueOb_omega]
      exact ⟨hR2, ⟨fun _ => hB, fun _ => trivial⟩, fun _ => RawPureRel.refl .true rfl⟩
    have hTPSelf : glueOb (rawProd .omega .omega)
        (glueMor truePair.raw .top (rawProd .omega .omega) ())
        (glueMor truePair.raw .top (rawProd .omega .omega) ()) :=
      (wfMor_glueSound_raw truePair truePair_isPure () () ((glueOb_top () ()).mpr trivial)).1
    rw [hTruePairRaw, glueMor_rawPair, glueMor_true, glueOb_rawProd_iff] at hTPSelf
    rcases hTPSelf with ⟨htSelf, htP1, htP2, _, _, _, _, htTop, _⟩
    have hPi1Eq : RawPureRel .top .omega
        (.comp .top (rawProd .omega .omega) .omega (.pi1 .omega .omega .top (.bang .omega) (.bang .omega)) _)
        (.comp .top (rawProd .omega .omega) .omega (.pi1 .omega .omega .top (.bang .omega) (.bang .omega)) γ) :=
      (htP1.trans hR1).trans hγP1.sym
    have hPi2Eq : RawPureRel .top .omega
        (.comp .top (rawProd .omega .omega) .omega (.pi2 .omega .omega .top (.bang .omega) (.bang .omega)) _)
        (.comp .top (rawProd .omega .omega) .omega (.pi2 .omega .omega .top (.bang .omega) (.bang .omega)) γ) :=
      (htP2.trans hR2).trans hγP2.sym
    have hBangWf : WfMor (.bang .omega) .omega .top := .bang .omega
    have hFibRel := RawPureRel.fibUnique hBangWf hBangWf
      htSelf.wf_left hγSelf.wf_left rfl rfl
      htSelf.isPure_left hγSelf.isPure_left hPi1Eq hPi2Eq
    refine ⟨(), (glueOb_top () ()).mpr trivial, ?_⟩
    rw [hTruePairRaw, glueMor_rawPair, glueMor_true, glueOb_rawProd_iff]
    exact ⟨hFibRel, htP1, htP2, hγP1, hγP2, hGlueL, hGlueR, htTop, (glueOb_top _ _).mpr trivial⟩

private theorem glueOb_imp_of_syntax_and_prop
    {M N : Pred Ob.top} (hM : M.isPure = Bool.true) (hN : N.isPure = Bool.true)
    {γ₁ γ₂ : RawMor} {A B : Prop}
    (hRelM : RawPureRel .top .omega M.raw γ₁) (hRelN : RawPureRel .top .omega N.raw γ₂)
    (hPropImp : A → B)
    (hImp : Valid (M ⇒ₜ N)) (hhImp : hImp.isPure = Bool.true)
    {γ : RawMor}
    (hSelf : glueOb (rawProd .omega .omega) (γ, (γ₁, A), (γ₂, B)) (γ, (γ₁, A), (γ₂, B))) :
    (glueMor impOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2 := by
  let pairAF : (Ob.omega ×ₜ Ob.omega) ⟶ (Ob.omega ×ₜ Ob.omega) :=
    Mor.pair andOp (Mor.fst (X := Ob.omega) (Y := Ob.omega))
  have hPairAFPure : pairAF.isPure = Bool.true :=
    Mor.pair_isPure andOp_isPure (Mor.fst_isPure rfl rfl)
  have hPAFSelf : glueOb (rawProd .omega .omega)
      (glueMor pairAF.raw (rawProd .omega .omega) (rawProd .omega .omega) (γ, (γ₁, A), (γ₂, B)))
      (glueMor pairAF.raw (rawProd .omega .omega) (rawProd .omega .omega) (γ, (γ₁, A), (γ₂, B))) :=
    (wfMor_glueSound_raw pairAF hPairAFPure (γ, (γ₁, A), (γ₂, B)) (γ, (γ₁, A), (γ₂, B)) hSelf).1
  have hImpComp : impOp.raw = .comp (rawProd .omega .omega) (rawProd .omega .omega) .omega
      (eqOp Ob.omega).raw pairAF.raw := rfl
  have hPairRaw : pairAF.raw =
      rawPair (rawProd .omega .omega) .omega .omega andOp.raw
        (.pi1 .omega .omega .top (.bang .omega) (.bang .omega)) := rfl
  change (glueMor impOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2
  rw [hImpComp, glueMor_comp]
  rw [hPairRaw, glueMor_rawPair, glueMor_pi1_prod] at hPAFSelf ⊢
  rw [glueOb_eqOp_omega_iff hPAFSelf]
  have hAndGS := wfMor_glueSound_raw andOp andOp_isPure
    (γ, (γ₁, A), (γ₂, B)) (γ, (γ₁, A), (γ₂, B)) hSelf
  have hAndSelf : glueOb .omega
      (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B)))
      (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))) := hAndGS.1
  have hAndVal : (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2 ↔ A := by
    rw [glueOb_andOp_iff hSelf]
    exact ⟨fun h => h.1, fun ha => ⟨ha, hPropImp ha⟩⟩
  have hAndSyn : RawPureRel .top .omega
      (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).1 γ₁ := by
    have hγComp := hAndGS.2.1
    change RawPureRel .top .omega
      (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).1
      (.comp .top (rawProd .omega .omega) .omega andOp.raw γ) at hγComp
    have hγPi : RawPureRel .top (rawProd .omega .omega) γ
        (rawPair .top .omega .omega M.raw N.raw) := by
      have hSelf' := hSelf
      rw [glueOb_rawProd_iff] at hSelf'
      rcases hSelf' with ⟨hγS, hγ1, hγ2, _⟩
      have hPMWf := RawPureRel.pair_wf M.wf N.wf
      have hPMPure : (rawPair .top .omega .omega M.raw N.raw).isPure = true :=
        RawPureRel.pair_isPure (Z := .top) (X := .omega) (Y := .omega) rfl rfl rfl hM hN
      have hP1 := RawPureRel.pair1 M.wf N.wf hM hN
      have hP2 := RawPureRel.pair2 M.wf N.wf hM hN
      have hPi1 := (hγ1.trans hRelM.sym).trans hP1.sym
      have hPi2 := (hγ2.trans hRelN.sym).trans hP2.sym
      exact RawPureRel.fibUnique (.bang .omega) (.bang .omega)
        hγS.wf_left hPMWf rfl rfl hγS.isPure_left hPMPure hPi1 hPi2
    have hAndEq := pure_and_imp_eq hM hN hImp hhImp
    have hAndMN : (M ∧ₜ N).raw = .comp .top (rawProd .omega .omega) .omega andOp.raw
        (rawPair .top .omega .omega M.raw N.raw) := rfl
    rw [hAndMN] at hAndEq
    exact hγComp.trans ((RawPureRel.comp_r andOp.wf andOp_isPure hγPi).trans (hAndEq.trans hRelM))
  have hAnd3 : (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).2 →
      RawPureRel .top .omega (glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B))).1 .true := by
    cases hAndV : glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B)) with
    | mk γA PA =>
      rw [hAndV] at hAndSelf
      exact ((glueOb_omega _ _ _ _).mp hAndSelf).2.2
  cases hAndV : glueMor andOp.raw (rawProd .omega .omega) .omega (γ, (γ₁, A), (γ₂, B)) with
  | mk γA PA =>
    rw [hAndV] at hAndSyn hAndVal hAnd3
    rw [glueOb_omega]
    exact ⟨hAndSyn, hAndVal, hAnd3⟩

-- ============================================================
-- 3. Disjunction Property (`pure_disjunction`)
-- ============================================================

theorem pure_disjunction {P Q : Pred Ob.top}
    (hP : P.isPure = Bool.true) (hQ : Q.isPure = Bool.true)
    (hValid : ∃ q : Valid (P ∨ₜ Q), q.isPure = Bool.true) :
    (∃ qP : Valid P, qP.isPure = Bool.true) ∨ (∃ qQ : Valid Q, qQ.isPure = Bool.true) := by
  rcases hValid with ⟨q, hq⟩
  let a := glueMor P.raw .top .omega ()
  let b := glueMor Q.raw .top .omega ()
  have hGS_P := wfMor_glueSound_raw P hP () () ((glueOb_top () ()).mpr trivial)
  have hGS_Q := wfMor_glueSound_raw Q hQ () () ((glueOb_top () ()).mpr trivial)
  have ha : glueOb .omega a a := hGS_P.1
  have hb : glueOb .omega b b := hGS_Q.1
  have hRelP : RawPureRel .top .omega P.raw a.1 :=
    (RawPureRel.rightId P.wf hP).sym.trans hGS_P.2.1.sym
  have hRelQ : RawPureRel .top .omega Q.raw b.1 :=
    (RawPureRel.rightId Q.wf hQ).sym.trans hGS_Q.2.1.sym
  let R : Prop := (∃ qP : Valid P, qP.isPure = Bool.true) ∨ (∃ qQ : Valid Q, qQ.isPure = Bool.true)
  let rStar : GlueCarrier .omega := ((P ∨ₜ Q).raw, R)
  have hrStar : glueOb .omega rStar rStar := by
    rw [glueOb_omega]
    refine ⟨RawPureRel.refl (P ∨ₜ Q).wf (or_isPure hP hQ), Iff.rfl, ?_⟩
    rintro (⟨qP, hqP⟩ | ⟨qQ, hqQ⟩)
    · let hDisj : Valid (P ∨ₜ Q) := orIntro1Valid qP
      have hDisjPure : hDisj.isPure = Bool.true := orIntro1Valid_isPure hqP hQ
      exact valid_iff_rawPureRel.mp ⟨hDisj, hDisjPure⟩
    · let hDisj : Valid (P ∨ₜ Q) := orIntro2Valid qQ
      have hDisjPure : hDisj.isPure = Bool.true := orIntro2Valid_isPure hP hqQ
      exact valid_iff_rawPureRel.mp ⟨hDisj, hDisjPure⟩
  have haR : a.2 → R := by
    intro ha2
    have h3 : a.2 → RawPureRel .top .omega a.1 .true := by
      cases hA : a with
      | mk γA PA =>
        rw [hA] at ha
        exact ((glueOb_omega _ _ _ _).mp ha).2.2
    have hPrRel : RawPureRel .top .omega P.raw .true := hRelP.trans (h3 ha2)
    exact Or.inl (valid_iff_rawPureRel.mpr hPrRel)
  have hbR : b.2 → R := by
    intro hb2
    have h3 : b.2 → RawPureRel .top .omega b.1 .true := by
      cases hB : b with
      | mk γB PB =>
        rw [hB] at hb
        exact ((glueOb_omega _ _ _ _).mp hb).2.2
    have hQrRel : RawPureRel .top .omega Q.raw .true := hRelQ.trans (h3 hb2)
    exact Or.inr (valid_iff_rawPureRel.mpr hQrRel)
  have hQGlue := wfProof_glueSound q.wf hq () () ((glueOb_top () ()).mpr trivial)
  have hOrVal : (glueMor (P ∨ₜ Q).raw .top .omega ()).2 := by
    change glueOb .omega (glueMor (P ∨ₜ Q).raw .top .omega ())
      (glueMor (tt (Γ := Ob.top)).raw .top .omega ()) at hQGlue
    have httRaw : (tt (Γ := Ob.top)).raw = .comp .top .top .omega .true (.bang .top) := rfl
    rw [httRaw, glueMor_comp, glueMor_bang, glueMor_true, glueOb_omega] at hQGlue
    exact hQGlue.2.1.mpr trivial
  -- Unpack `P ∨ₜ Q = (forallOp .omega ∘ curry orBodyU) ∘ pair P Q`
  let pqPair := Mor.pair P Q
  have hPQPairPure : pqPair.isPure = Bool.true := Mor.pair_isPure hP hQ
  let pqCarrier : GlueCarrier (rawProd .omega .omega) := glueMor pqPair.raw .top (rawProd .omega .omega) ()
  have hpqSelf : glueOb (rawProd .omega .omega) pqCarrier pqCarrier :=
    (wfMor_glueSound_raw pqPair hPQPairPure () () ((glueOb_top () ()).mpr trivial)).1
  let curOr := Mor.curry (Z := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega) (X := Ob.omega) orBodyU
  have hCurOrPure : curOr.isPure = Bool.true := by
    have _ := orBodyU_isPure
    exact Mor.curry_isPure (by prove_pure)
  let pairAll := Mor.pair (Mor.id (X := Ob.omega ^ₜ Ob.omega))
    (allTrue Ob.omega ∘ Mor.bang (Ob.omega ^ₜ Ob.omega))
  have hPairAllPure : pairAll.isPure = Bool.true :=
    Mor.pair_isPure (Mor.id_isPure rfl) (Mor.comp_isPure (allTrue_isPure rfl) rfl)
  -- Note: `orOp := forallOp .omega ∘ curOr` associates left, so compute `glueMor` step by step instead of `rfl`:
  have hExpEq : glueOb (Ob.omega ^ₜ Ob.omega).raw
      (glueMor (curOr ∘ pqPair).raw .top (.exp .omega .omega) ())
      (glueMor (allTrue Ob.omega).raw .top (.exp .omega .omega) ()) := by
    have hOrStep1 : (P ∨ₜ Q).raw =
        .comp .top (rawProd .omega .omega) .omega
          (.comp (rawProd .omega .omega) (.exp .omega .omega) .omega
            (.comp (.exp .omega .omega) (rawProd (.exp .omega .omega) (.exp .omega .omega)) .omega
              (eqOp (Ob.omega ^ₜ Ob.omega)).raw pairAll.raw)
            curOr.raw)
          pqPair.raw := rfl
    rw [hOrStep1, glueMor_comp, glueMor_comp, glueMor_comp] at hOrVal
    have hPairAllStep : pairAll.raw =
        rawPair (.exp .omega .omega) (.exp .omega .omega) (.exp .omega .omega)
          (.id (.exp .omega .omega))
          (.comp (.exp .omega .omega) .top (.exp .omega .omega) (allTrue Ob.omega).raw (.bang (.exp .omega .omega))) := rfl
    have hPairSelf : glueOb (rawProd (.exp .omega .omega) (.exp .omega .omega))
        (glueMor pairAll.raw (.exp .omega .omega) (rawProd (.exp .omega .omega) (.exp .omega .omega))
          (glueMor curOr.raw (rawProd .omega .omega) (.exp .omega .omega) pqCarrier))
        (glueMor pairAll.raw (.exp .omega .omega) (rawProd (.exp .omega .omega) (.exp .omega .omega))
          (glueMor curOr.raw (rawProd .omega .omega) (.exp .omega .omega) pqCarrier)) := by
      have hCurGS := (wfMor_glueSound_raw curOr hCurOrPure pqCarrier pqCarrier hpqSelf).1
      exact (wfMor_glueSound_raw pairAll hPairAllPure _ _ hCurGS).1
    simp only [hPairAllStep, rawPair, rawProd, glueMor_fib, glueMor_id, glueMor_comp, glueMor_bang] at hOrVal hPairSelf
    have hEq := (glueOb_eqOp_iff (Y := Ob.omega ^ₜ Ob.omega) rfl hPairSelf).mp hOrVal
    change glueOb (.exp .omega .omega)
      (glueMor (.comp .top (rawProd .omega .omega) (.exp .omega .omega) curOr.raw pqPair.raw)
        .top (.exp .omega .omega) ()) _
    rw [glueMor_comp]
    exact hEq
  let ctx : GlueCarrier ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw :=
    (rawPair .top (rawProd .omega .omega) .omega (glueSyn _ pqCarrier) rStar.1, pqCarrier, rStar)
  have hCtxSelf : glueOb ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw ctx ctx :=
    glueOb_prod_pair (X := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega) rfl rfl hpqSelf hrStar
  have hBodyOmega : glueOb .omega (glueMor orBodyU.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx)
      (.true, True) := by
    have hCurRaw : curOr.raw = .curry .omega .omega (rawProd .omega .omega) orBodyU.raw := rfl
    have hAllTrueRaw : (allTrue Ob.omega).raw =
        .curry .omega .omega .top (.comp (rawProd .top .omega) .top .omega .true (.bang (rawProd .top .omega))) := rfl
    have hCurComp : (curOr ∘ pqPair).raw = .comp .top (rawProd .omega .omega) (.exp .omega .omega) curOr.raw pqPair.raw := rfl
    change glueOb (.exp .omega .omega) _ _ at hExpEq
    rw [hCurComp, glueMor_comp, hCurRaw, glueMor_curry, hAllTrueRaw, glueMor_curry, glueOb_exp] at hExpEq
    have hEvalR := (hExpEq.2 rStar rStar hrStar).2.2.1
    rw [glueMor_comp, glueMor_bang, glueMor_true] at hEvalR
    exact hEvalR
  let P₁ : Pred ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) := (Mor.fst ∘ Mor.fst) ⇒ₜ Mor.snd
  let P₂ : Pred ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) := (Mor.snd ∘ Mor.fst) ⇒ₜ Mor.snd
  let antPred : Pred ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) := P₁ ∧ₜ P₂
  have hAntPure : antPred.isPure = Bool.true := by
    have _ := @imp_isPure; have _ := @and_isPure
    prove_pure
  let ant := glueMor antPred.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx
  have hAntToR : ant.2 → R := by
    intro hAntVal
    have hOrBodyVal : (glueMor orBodyU.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2 := by
      rw [glueOb_omega] at hBodyOmega
      exact hBodyOmega.2.1.mpr trivial
    let pairAR : ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega) ⟶ (Ob.omega ×ₜ Ob.omega) :=
      Mor.pair antPred Mor.snd
    have hPairARPure : pairAR.isPure = Bool.true :=
      Mor.pair_isPure hAntPure (Mor.snd_isPure rfl rfl)
    let pairAF : (Ob.omega ×ₜ Ob.omega) ⟶ (Ob.omega ×ₜ Ob.omega) :=
      Mor.pair andOp (Mor.fst (X := Ob.omega) (Y := Ob.omega))
    have hPairAFPure : pairAF.isPure = Bool.true :=
      Mor.pair_isPure andOp_isPure (Mor.fst_isPure rfl rfl)
    have hOrBodyRaw : orBodyU.raw =
        .comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
          (.comp (rawProd .omega .omega) (rawProd .omega .omega) .omega (eqOp Ob.omega).raw pairAF.raw)
          pairAR.raw := rfl
    rw [hOrBodyRaw, glueMor_comp, glueMor_comp] at hOrBodyVal
    have hPairARGS : glueOb (rawProd .omega .omega)
        (glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx)
        (glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx) :=
      (wfMor_glueSound_raw pairAR hPairARPure ctx ctx hCtxSelf).1
    have hMidSelf : glueOb (rawProd .omega .omega)
        (glueMor pairAF.raw (rawProd .omega .omega) (rawProd .omega .omega)
          (glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx))
        (glueMor pairAF.raw (rawProd .omega .omega) (rawProd .omega .omega)
          (glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx)) :=
      (wfMor_glueSound_raw pairAF hPairAFPure _ _ hPairARGS).1
    have hPairARR : pairAR.raw = rawPair ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega .omega
        antPred.raw (.pi2 (rawProd .omega .omega) .omega .top (.bang (rawProd .omega .omega)) (.bang .omega)) := rfl
    have hPairAFR : pairAF.raw = rawPair (rawProd .omega .omega) .omega .omega
        andOp.raw (.pi1 .omega .omega .top (.bang .omega) (.bang .omega)) := rfl
    have hPairAREq : glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx =
        ((glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx).1, ant, rStar) := by
      dsimp only [ctx]
      rw [hPairARR, glueMor_rawPair, glueMor_pi2_ctx]
    rw [hPairAREq] at hOrBodyVal hMidSelf
    rw [hPairAFR, glueMor_rawPair, glueMor_pi1_prod] at hOrBodyVal hMidSelf
    rw [glueOb_eqOp_omega_iff hMidSelf] at hOrBodyVal
    have hAndValR : (glueMor andOp.raw (rawProd .omega .omega) .omega
        ((glueMor pairAR.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx).1, ant, rStar)).2 := by
      rw [glueOb_omega] at hOrBodyVal
      exact hOrBodyVal.2.1.mpr hAntVal
    rw [hPairAREq] at hPairARGS
    cases ant with
    | mk γAnt PAnt =>
      rw [glueOb_andOp_iff hPairARGS] at hAndValR
      exact hAndValR.2
  -- Verify `ant.2` using `P ⇒ₜ (P ∨ₜ Q)` and `Q ⇒ₜ (P ∨ₜ Q)`
  let hImpLValid : Valid (P ⇒ₜ (P ∨ₜ Q)) := impIntroValid (orIntro1 P Q)
  have hImpLValidPure : hImpLValid.isPure = Bool.true :=
    impIntroValid_isPure (orIntro1_isPure hP hQ)
  let hImpRValid : Valid (Q ⇒ₜ (P ∨ₜ Q)) := impIntroValid (orIntro2 P Q)
  have hImpRValidPure : hImpRValid.isPure = Bool.true :=
    impIntroValid_isPure (orIntro2_isPure hP hQ)
  have hpqSplit : pqCarrier = (pqCarrier.1, a, b) := by
    dsimp only [pqCarrier, pqPair]
    have hPQR : (Mor.pair P Q).raw = rawPair .top .omega .omega P.raw Q.raw := rfl
    rw [hPQR, glueMor_rawPair]
  have hP1Val : (glueMor P₁.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2 := by
    let pPair1 := Mor.pair (Mor.fst (X := Ob.omega) (Y := Ob.omega) ∘
        Mor.fst (X := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega))
      (Mor.snd (X := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega))
    have hpPair1Pure : pPair1.isPure = Bool.true :=
      Mor.pair_isPure (Mor.comp_isPure (Mor.fst_isPure rfl rfl) (Mor.fst_isPure rfl rfl))
        (Mor.snd_isPure rfl rfl)
    have hP1Comp : P₁.raw = .comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
        impOp.raw pPair1.raw := rfl
    change (glueMor P₁.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2
    rw [hP1Comp, glueMor_comp]
    have hpPair1GS : glueOb (rawProd .omega .omega)
        (glueMor pPair1.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx)
        (glueMor pPair1.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx) :=
      (wfMor_glueSound_raw pPair1 hpPair1Pure ctx ctx hCtxSelf).1
    have hpPair1Eq : glueMor pPair1.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx =
        ((glueMor pPair1.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx).1, a, rStar) := by
      have hRaw : pPair1.raw =
          rawPair ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega .omega
            (.comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
              (.pi1 .omega .omega .top (.bang .omega) (.bang .omega))
              (.pi1 (rawProd .omega .omega) .omega .top (.bang (rawProd .omega .omega)) (.bang .omega)))
            (.pi2 (rawProd .omega .omega) .omega .top (.bang (rawProd .omega .omega)) (.bang .omega)) := rfl
      dsimp only [ctx]
      rw [hRaw, glueMor_rawPair, glueMor_comp, glueMor_pi1_ctx, glueMor_pi2_ctx, hpqSplit, glueMor_pi1_prod]
    rw [hpPair1Eq] at hpPair1GS ⊢
    have hRelP' := hRelP; have haR' := haR
    cases hA : a with
    | mk γA PA =>
      rw [hA] at hRelP' haR' hpPair1GS
      exact glueOb_imp_of_syntax_and_prop hP (or_isPure hP hQ) hRelP'
        (RawPureRel.refl (P ∨ₜ Q).wf (or_isPure hP hQ)) haR' hImpLValid hImpLValidPure hpPair1GS
  have hP2Val : (glueMor P₂.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2 := by
    let pPair2 := Mor.pair (Mor.snd (X := Ob.omega) (Y := Ob.omega) ∘
        Mor.fst (X := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega))
      (Mor.snd (X := Ob.omega ×ₜ Ob.omega) (Y := Ob.omega))
    have hpPair2Pure : pPair2.isPure = Bool.true :=
      Mor.pair_isPure (Mor.comp_isPure (Mor.snd_isPure rfl rfl) (Mor.fst_isPure rfl rfl))
        (Mor.snd_isPure rfl rfl)
    have hP2Comp : P₂.raw = .comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
        impOp.raw pPair2.raw := rfl
    change (glueMor P₂.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2
    rw [hP2Comp, glueMor_comp]
    have hpPair2GS : glueOb (rawProd .omega .omega)
        (glueMor pPair2.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx)
        (glueMor pPair2.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx) :=
      (wfMor_glueSound_raw pPair2 hpPair2Pure ctx ctx hCtxSelf).1
    have hpPair2Eq : glueMor pPair2.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx =
        ((glueMor pPair2.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx).1, b, rStar) := by
      have hRaw : pPair2.raw =
          rawPair ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega .omega
            (.comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
              (.pi2 .omega .omega .top (.bang .omega) (.bang .omega))
              (.pi1 (rawProd .omega .omega) .omega .top (.bang (rawProd .omega .omega)) (.bang .omega)))
            (.pi2 (rawProd .omega .omega) .omega .top (.bang (rawProd .omega .omega)) (.bang .omega)) := rfl
      dsimp only [ctx]
      rw [hRaw, glueMor_rawPair, glueMor_comp, glueMor_pi1_ctx, glueMor_pi2_ctx, hpqSplit, glueMor_pi2_prod]
    rw [hpPair2Eq] at hpPair2GS ⊢
    have hRelQ' := hRelQ; have hbR' := hbR
    cases hB : b with
    | mk γB PB =>
      rw [hB] at hRelQ' hbR' hpPair2GS
      exact glueOb_imp_of_syntax_and_prop hQ (or_isPure hP hQ) hRelQ'
        (RawPureRel.refl (P ∨ₜ Q).wf (or_isPure hP hQ)) hbR' hImpRValid hImpRValidPure hpPair2GS
  have hAntVal : ant.2 := by
    let pPair12 := Mor.pair P₁ P₂
    have hP12Pure : pPair12.isPure = Bool.true :=
      Mor.pair_isPure (imp_isPure (Mor.comp_isPure (Mor.fst_isPure rfl rfl) (Mor.fst_isPure rfl rfl)) (Mor.snd_isPure rfl rfl))
        (imp_isPure (Mor.comp_isPure (Mor.snd_isPure rfl rfl) (Mor.fst_isPure rfl rfl)) (Mor.snd_isPure rfl rfl))
    have hAntComp : antPred.raw =
        .comp ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) .omega
          andOp.raw pPair12.raw := rfl
    change (glueMor antPred.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx).2
    rw [hAntComp, glueMor_comp]
    have hP12Self : glueOb (rawProd .omega .omega)
        (glueMor pPair12.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx)
        (glueMor pPair12.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw (rawProd .omega .omega) ctx) :=
      (wfMor_glueSound_raw pPair12 hP12Pure ctx ctx hCtxSelf).1
    have hRaw : pPair12.raw = rawPair ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega .omega P₁.raw P₂.raw := rfl
    rw [hRaw, glueMor_rawPair] at hP12Self ⊢
    cases h1 : glueMor P₁.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx with
    | mk γ1 Q1 =>
      cases h2 : glueMor P₂.raw ((Ob.omega ×ₜ Ob.omega) ×ₜ Ob.omega).raw .omega ctx with
      | mk γ2 Q2 =>
        rw [h1] at hP1Val hP12Self
        rw [h2] at hP2Val hP12Self
        exact (glueOb_andOp_iff hP12Self).mpr ⟨hP1Val, hP2Val⟩
  exact hAntToR hAntVal

-- ============================================================
-- 4. Product, Coproduct, and Disjointness Canonicity Theorems
-- ============================================================

theorem pure_canonicity_prod {X Y : Ob} {pt : Ob.top ⟶ (X ×ₜ Y)}
    (hpt : pt.isPure = Bool.true)
    {a : Ob.top ⟶ X} {b : Ob.top ⟶ Y}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (p₁ : (Mor.fst ∘ pt) ≅ a) (hp₁ : p₁.isPure = Bool.true)
    (p₂ : (Mor.snd ∘ pt) ≅ b) (hp₂ : p₂.isPure = Bool.true) :
    ∃ p : pt ≅ Mor.pair a b, p.isPure = Bool.true := by
  let nf : Ob.top ⟶ (X ×ₜ Y) := Mor.pair a b
  have hnf : nf.isPure = Bool.true := Mor.pair_isPure ha hb
  let q₁ : (Mor.fst ∘ pt) ≅ (Mor.fst ∘ nf) := p₁ ⟫ Proof.sym (Proof.pair1 a b)
  let q₂ : (Mor.snd ∘ pt) ≅ (Mor.snd ∘ nf) := p₂ ⟫ Proof.sym (Proof.pair2 a b)
  have hq₁ : q₁.isPure = Bool.true :=
    Proof.trans_isPure hp₁ (Proof.sym_isPure (Proof.pair1_isPure ha hb))
  have hq₂ : q₂.isPure = Bool.true :=
    Proof.trans_isPure hp₂ (Proof.sym_isPure (Proof.pair2_isPure ha hb))
  exact ⟨Proof.pairUnique q₁ q₂, Proof.pairUnique_isPure hpt hnf hq₁ hq₂⟩

private theorem coprod_endpoints_isPure {X Y : Ob}
    (hCop : (X +ₜ Y).isPure = Bool.true) :
    X.isPure = Bool.true ∧ Y.isPure = Bool.true := by
  have hInc : (compInc (isCoprod X Y)).isPure = Bool.true :=
    (wfMor_endpoints_isPure (Mor.pi1 (isCoprod X Y) Mor.true).wf hCop).1
  have hProd : ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)).isPure = Bool.true :=
    (wfMor_endpoints_isPure (compInc (isCoprod X Y)).wf hInc).2
  have hExpX := Ob.prod_fst_isPure hProd
  have hExpY := Ob.prod_snd_isPure hProd
  have hX : X.isPure = Bool.true := by simpa [Ob.isPure, RawOb.isPure] using hExpX
  have hY : Y.isPure = Bool.true := by simpa [Ob.isPure, RawOb.isPure] using hExpY
  exact ⟨hX, hY⟩

private theorem isLeft_isPure {X Y : Ob} (hX : X.isPure = Bool.true) (hY : Y.isPure = Bool.true) :
    (isLeft X Y).isPure = Bool.true := by
  have _ := singleton_isPure hX
  have _ := emptySet_isPure hY
  prove_pure

private theorem isRight_isPure {X Y : Ob} (hX : X.isPure = Bool.true) (hY : Y.isPure = Bool.true) :
    (isRight X Y).isPure = Bool.true := by
  have _ := emptySet_isPure hX
  have _ := singleton_isPure hY
  prove_pure

private theorem isLeftExtract_isPure {Γ X Y : Ob} {θ : Pred Γ} {s : Γ ⟶ (X +ₜ Y)}
    {hL : θ ⊢ₜ (isLeft X Y ∘ compInc (isCoprod X Y) ∘ s)}
    (hX : X.isPure = Bool.true) (hY : Y.isPure = Bool.true)
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hhL : hL.isPure = Bool.true) :
    (isLeftExtract s hL).isPure = Bool.true := by
  have _ := hθ; have _ := hs; have _ := hhL
  have _ := singleton_isPure hX; have _ := emptySet_isPure hY
  have _ := isLeft_isPure hX hY; have _ := or_isPure (isLeft_isPure hX hY) (isRight_isPure hX hY)
  have _ := inl_isPure hX hY
  have _ := @proofOfEq_isPure; have _ := @validOfEntails_isPure; have _ := @entailsSubst_isPure
  have _ := @andElim1_isPure; have _ := @andElim2_isPure; have _ := @existsMono_isPure
  have _ := @existsSubst_isPure; have _ := @andSubst_isPure; have _ := @eqSubstMap_isPure
  dsimp only [isLeftExtract, isCoprod, coprodOb]
  prove_pure

private theorem isRightExtract_isPure {Γ X Y : Ob} {θ : Pred Γ} {s : Γ ⟶ (X +ₜ Y)}
    {hR : θ ⊢ₜ (isRight X Y ∘ compInc (isCoprod X Y) ∘ s)}
    (hX : X.isPure = Bool.true) (hY : Y.isPure = Bool.true)
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hhR : hR.isPure = Bool.true) :
    (isRightExtract s hR).isPure = Bool.true := by
  have _ := hθ; have _ := hs; have _ := hhR
  have _ := emptySet_isPure hX; have _ := singleton_isPure hY
  have _ := isRight_isPure hX hY; have _ := or_isPure (isLeft_isPure hX hY) (isRight_isPure hX hY)
  have _ := inr_isPure hX hY
  have _ := @proofOfEq_isPure; have _ := @validOfEntails_isPure; have _ := @entailsSubst_isPure
  have _ := @andElim1_isPure; have _ := @andElim2_isPure; have _ := @existsMono_isPure
  have _ := @existsSubst_isPure; have _ := @andSubst_isPure; have _ := @eqSubstMap_isPure
  dsimp only [isRightExtract, isCoprod, coprodOb]
  prove_pure

theorem pure_canonicity_coprod {X Y : Ob} (pt : Ob.top ⟶ (X +ₜ Y))
    (hpt : pt.isPure = Bool.true) :
    (∃ x : Ob.top ⟶ X, x.isPure = Bool.true ∧ ∃ p : pt ≅ (inl ∘ x), p.isPure = Bool.true) ∨
    (∃ y : Ob.top ⟶ Y, y.isPure = Bool.true ∧ ∃ p : pt ≅ (inr ∘ y), p.isPure = Bool.true) := by
  have hCop : (X +ₜ Y).isPure = Bool.true := (wfMor_endpoints_isPure pt.wf hpt).2
  have ⟨hX, hY⟩ := coprod_endpoints_isPure hCop
  have hL : (isLeft X Y).isPure = Bool.true := isLeft_isPure hX hY
  have hR : (isRight X Y).isPure = Bool.true := isRight_isPure hX hY
  have hIsCop : (isCoprod X Y).isPure = Bool.true := or_isPure hL hR
  let σ : Ob.top ⟶ ((Ob.omega ^ₜ X) ×ₜ (Ob.omega ^ₜ Y)) := compInc (isCoprod X Y) ∘ pt
  have hσ : σ.isPure = Bool.true := Mor.comp_isPure (compInc_isPure hIsCop) hpt
  let PL : Pred Ob.top := isLeft X Y ∘ σ
  let PR : Pred Ob.top := isRight X Y ∘ σ
  have hPL : PL.isPure = Bool.true := Mor.comp_isPure hL hσ
  have hPR : PR.isPure = Bool.true := Mor.comp_isPure hR hσ
  let qBase : Valid ((isLeft X Y ∨ₜ isRight X Y) ∘ σ) :=
    validCong (Protop.Proof.ass (isLeft X Y ∨ₜ isRight X Y) (compInc (isCoprod X Y)) pt)
      (validSubst pt (compIncValid (isCoprod X Y)))
  have hqBase : qBase.isPure = Bool.true :=
    validCong_isPure (Proof.ass_isPure hIsCop (compInc_isPure hIsCop) hpt)
      (validSubst_isPure hpt (compIncValid_isPure hIsCop))
  let qOr : Valid (PL ∨ₜ PR) :=
    validCong (orSubst σ (isLeft X Y) (isRight X Y)) qBase
  have hqOr : qOr.isPure = Bool.true :=
    validCong_isPure (orSubst_isPure hσ hL hR) hqBase
  rcases pure_disjunction hPL hPR ⟨qOr, hqOr⟩ with ⟨qL, hqL⟩ | ⟨qR, hqR⟩
  · let hExEnt : tt (Γ := Ob.top) ⊢ₜ existsₜ ((pt ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)) :=
      isLeftExtract pt (entailsOfValid (tt (Γ := Ob.top)) qL)
    have hhExEnt : hExEnt.isPure = Bool.true :=
      isLeftExtract_isPure hX hY rfl hpt (entailsOfValid_isPure (φ := tt (Γ := Ob.top)) rfl hqL)
    let qEx : Valid (existsₜ ((pt ∘ Mor.fst) =ₜ (inl ∘ Mor.snd))) :=
      validOfTtEntails hExEnt
    have hqEx : qEx.isPure = Bool.true := validOfTtEntails_isPure hhExEnt
    let bodyL : Pred (Ob.top ×ₜ X) := (pt ∘ Mor.fst) =ₜ (inl ∘ Mor.snd)
    have hBodyL : bodyL.isPure = Bool.true :=
      eq_isPure (Mor.comp_isPure hpt (Mor.fst_isPure rfl hX))
        (Mor.comp_isPure (inl_isPure hX hY) (Mor.snd_isPure rfl hX))
    rcases pure_exists_witness bodyL hBodyL ⟨qEx, hqEx⟩ with ⟨x, hx, qW, hqW⟩
    let pairIdX := Mor.pair (Mor.id (X := Ob.top)) x
    have hPairIdX : pairIdX.isPure = Bool.true := Mor.pair_isPure rfl hx
    let qSubst := validCong
      (eqSubstMap pairIdX (pt ∘ Mor.fst) (inl ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass pt Mor.fst pairIdX ⟫ Proof.compCongR pt (Protop.Proof.pair1 Mor.id x) ⟫ Protop.Proof.rightId pt)
         (Protop.Proof.ass inl Mor.snd pairIdX ⟫ Proof.compCongR inl (Protop.Proof.pair2 Mor.id x)))
      qW
    have hqSubst : qSubst.isPure = Bool.true :=
      validCong_isPure
        (Proof.trans_isPure
          (eqSubstMap_isPure hPairIdX (Mor.comp_isPure hpt (Mor.fst_isPure rfl hX))
            (Mor.comp_isPure (inl_isPure hX hY) (Mor.snd_isPure rfl hX)))
          (eqCongTerm_isPure
            (Proof.trans_isPure (Proof.ass_isPure hpt (Mor.fst_isPure rfl hX) hPairIdX)
              (Proof.trans_isPure (Proof.compCongR_isPure hpt (Proof.pair1_isPure rfl hx))
                (Proof.rightId_isPure hpt)))
            (Proof.trans_isPure (Proof.ass_isPure (inl_isPure hX hY) (Mor.snd_isPure rfl hX) hPairIdX)
              (Proof.compCongR_isPure (inl_isPure hX hY) (Proof.pair2_isPure rfl hx)))))
        hqW
    let p : pt ≅ (inl ∘ x) := proofOfEq qSubst
    exact Or.inl ⟨x, hx, p, proofOfEq_isPure hqSubst⟩
  · let hExEnt : tt (Γ := Ob.top) ⊢ₜ existsₜ ((pt ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)) :=
      isRightExtract pt (entailsOfValid (tt (Γ := Ob.top)) qR)
    have hhExEnt : hExEnt.isPure = Bool.true :=
      isRightExtract_isPure hX hY rfl hpt (entailsOfValid_isPure (φ := tt (Γ := Ob.top)) rfl hqR)
    let qEx : Valid (existsₜ ((pt ∘ Mor.fst) =ₜ (inr ∘ Mor.snd))) :=
      validOfTtEntails hExEnt
    have hqEx : qEx.isPure = Bool.true := validOfTtEntails_isPure hhExEnt
    let bodyR : Pred (Ob.top ×ₜ Y) := (pt ∘ Mor.fst) =ₜ (inr ∘ Mor.snd)
    have hBodyR : bodyR.isPure = Bool.true :=
      eq_isPure (Mor.comp_isPure hpt (Mor.fst_isPure rfl hY))
        (Mor.comp_isPure (inr_isPure hX hY) (Mor.snd_isPure rfl hY))
    rcases pure_exists_witness bodyR hBodyR ⟨qEx, hqEx⟩ with ⟨y, hy, qW, hqW⟩
    let pairIdY := Mor.pair (Mor.id (X := Ob.top)) y
    have hPairIdY : pairIdY.isPure = Bool.true := Mor.pair_isPure rfl hy
    let qSubst := validCong
      (eqSubstMap pairIdY (pt ∘ Mor.fst) (inr ∘ Mor.snd) ⟫
       eqCongTerm
         (Protop.Proof.ass pt Mor.fst pairIdY ⟫ Proof.compCongR pt (Protop.Proof.pair1 Mor.id y) ⟫ Protop.Proof.rightId pt)
         (Protop.Proof.ass inr Mor.snd pairIdY ⟫ Proof.compCongR inr (Protop.Proof.pair2 Mor.id y)))
      qW
    have hqSubst : qSubst.isPure = Bool.true :=
      validCong_isPure
        (Proof.trans_isPure
          (eqSubstMap_isPure hPairIdY (Mor.comp_isPure hpt (Mor.fst_isPure rfl hY))
            (Mor.comp_isPure (inr_isPure hX hY) (Mor.snd_isPure rfl hY)))
          (eqCongTerm_isPure
            (Proof.trans_isPure (Proof.ass_isPure hpt (Mor.fst_isPure rfl hY) hPairIdY)
              (Proof.trans_isPure (Proof.compCongR_isPure hpt (Proof.pair1_isPure rfl hy))
                (Proof.rightId_isPure hpt)))
            (Proof.trans_isPure (Proof.ass_isPure (inr_isPure hX hY) (Mor.snd_isPure rfl hY) hPairIdY)
              (Proof.compCongR_isPure (inr_isPure hX hY) (Proof.pair2_isPure rfl hy)))))
        hqW
    let p : pt ≅ (inr ∘ y) := proofOfEq qSubst
    exact Or.inr ⟨y, hy, p, proofOfEq_isPure hqSubst⟩

theorem pure_canonicity_nat_coprod (pt : Ob.top ⟶ (Ob.nat +ₜ Ob.nat))
    (hpt : pt.isPure = Bool.true) :
    (∃ n : Nat, ∃ p : pt ≅ (inl ∘ Mor.numeral n), p.isPure = Bool.true) ∨
    (∃ n : Nat, ∃ p : pt ≅ (inr ∘ Mor.numeral n), p.isPure = Bool.true) := by
  rcases pure_canonicity_coprod pt hpt with ⟨x, hx, px, hpx⟩ | ⟨y, hy, py, hpy⟩
  · rcases pure_canonicity_nat x hx with ⟨n, pn, hpn⟩
    let p := px ⟫ Proof.compCongR (inl (X := Ob.nat) (Y := Ob.nat)) pn
    exact Or.inl ⟨n, p, Proof.trans_isPure hpx (Proof.compCongR_isPure (inl_isPure rfl rfl) hpn)⟩
  · rcases pure_canonicity_nat y hy with ⟨n, pn, hpn⟩
    let p := py ⟫ Proof.compCongR (inr (X := Ob.nat) (Y := Ob.nat)) pn
    exact Or.inr ⟨n, p, Proof.trans_isPure hpy (Proof.compCongR_isPure (inr_isPure rfl rfl) hpn)⟩

theorem pure_coprod_disjoint {X Y : Ob} (x : Ob.top ⟶ X) (y : Ob.top ⟶ Y) :
    ¬ Nonempty ((inl (X := X) (Y := Y) ∘ x) ≅ (inr (X := X) (Y := Y) ∘ y)) := by
  rintro ⟨p⟩
  let iL := inl (X := X) (Y := Y)
  let iR := inr (X := X) (Y := Y)
  let σ : Ob.top ⟶ (X ×ₜ Y) := Mor.pair x y
  let eqSub : (((iL ∘ Mor.fst) =ₜ (iR ∘ Mor.snd)) ∘ σ) ≅ ((iL ∘ x) =ₜ (iR ∘ y)) :=
    eqSubstMap σ (iL ∘ Mor.fst) (iR ∘ Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass iL Mor.fst σ ⟫ Proof.compCongR iL (Protop.Proof.pair1 x y))
      (Protop.Proof.ass iR Mor.snd σ ⟫ Proof.compCongR iR (Protop.Proof.pair2 x y))
  let hFf : Valid (ff (Γ := Ob.top)) :=
    validOfEntails (validCong (Protop.Proof.sym eqSub) (eqOfProof p))
      (entailsCong (Protop.Proof.refl _) (ffSubst σ) (entailsSubst σ (inlNeInr (X := X) (Y := Y))))
  let hContra : Mor.numeral 0 ≅ Mor.numeral 1 :=
    proofOfEq (validOfEntails hFf (ffElim (Mor.numeral 0 =ₜ Mor.numeral 1)))
  exact Protop.Eff.consistent ⟨hContra⟩

end Protop.Canonicity
