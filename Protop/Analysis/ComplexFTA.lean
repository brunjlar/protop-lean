/-
  Protop/Analysis/ComplexFTA.lean — Internal complex polynomials, dyadic roots
  of unity, linear division/factorization, constructive Kneser local descent,
  and pure constructive approximate Fundamental Theorem of Algebra (FTA).
  All constructions and proofs are strictly pure (`isPure = true`) with zero Lean axioms.
  Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.Complex

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop Protop.Internal

-- ============================================================
-- 0. Pure `Nat` / `ℝ_C` / `ℂ` Prerequisites
-- ============================================================

private theorem andIntro_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (hφ : θ ⊢ₜ φ) (hψ : θ ⊢ₜ ψ) :
    (andIntro hφ hψ).extEq = false := by
  dsimp only [andIntro, andIntroValid]
  exact validCong_extEq_of_h _ _
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _)))))

private def transMid {X Y : Ob} {a b c d : X ⟶ Y} (p₁ : a ≅ b) (p₂ : b ≅ c) (p₃ : c ≅ d) : a ≅ d :=
  (p₁ ⟫ p₂) ⟫ p₃

private theorem transMid_extEq {X Y : Ob} {a b c d : X ⟶ Y}
    {p₁ : a ≅ b} {p₂ : b ≅ c} {p₃ : c ≅ d}
    (hY : Y.kind.isDiscrete = false) (hp₂ : p₂.extEq = false) :
    (transMid p₁ p₂ p₃).extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ hY (Protop.Proof.trans_extEq_of_right _ _ hY hp₂)

private theorem entailsRefl_extEq {Γ : Ob} (φ : Pred Γ) :
    (entailsRefl φ).extEq = false := by
  dsimp only [entailsRefl]
  exact Protop.Proof.trans_extEq_of_left _ _ rfl rfl

private theorem validOfTt_extEq {Γ : Ob} {φ : Pred Γ} {h : (tt (Γ := Γ)) ⊢ₜ φ}
    (hh : h.extEq = false) : (validOfTt h).extEq = false := by
  dsimp only [validOfTt]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl hh))))

private theorem natIndClosed_extEq {P : Pred Ob.nat}
    (h0 : Valid (P ∘ Mor.zero)) (hS : P ⊢ₜ (P ∘ Mor.suc)) :
    (natIndClosed h0 hS).extEq = false := by
  dsimp only [natIndClosed]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (entailsRefl_extEq P)))))

private theorem natIndValid_extEq {Γ : Ob} {φ : Pred (Γ ×ₜ Ob.nat)}
    (hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hs : φ ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))) :
    (natIndValid hz hs).extEq = false := by
  dsimp only [natIndValid]
  exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _)

private theorem natInd_extEq {Γ : Ob} {θ : Pred Γ} (φ : Pred (Γ ×ₜ Ob.nat))
    (hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc))) :
    (natInd φ hz hs).extEq = false := by
  dsimp only [natInd, entailsOfImpValid]
  exact impElim_extEq _ _

private theorem natStrongInd_extEq {Γ : Ob} (P : Pred (Γ ×ₜ Ob.nat))
    (hStep : natStrongIndHyp P ⊢ₜ P) :
    (natStrongInd P hStep).extEq = false := by
  dsimp only [natStrongInd]
  exact impElimValid_extEq _ _

private theorem complexPowAdd_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {m n : Γ ⟶ Ob.nat}
    (hz : z.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPowAdd z m n).isPure = Bool.true :=
  (complexPowLaws_isPure.2.2.2.2 hz hm hn).1

private theorem complexPowMul_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {m n : Γ ⟶ Ob.nat}
    (hz : z.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPowMul z m n).isPure = Bool.true :=
  (complexPowLaws_isPure.2.2.2.2 hz hm hn).2

private theorem realCSqrtUnique_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((y *c y) =ₜ x)}
    (h1 : hy.isPure = Bool.true) (h2 : hsq.isPure = Bool.true) :
    (realCSqrtUnique hy hsq).isPure = Bool.true :=
  realCSqrtLaws_isPure.2.2.2.1 h1 h2

private theorem realCPowNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} (n : Γ ⟶ Ob.nat)
    (hhx : hx.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowNonneg hx n).isPure = Bool.true :=
  realCPowLaws_isPure.2.2.2.2.2.1 n hhx hn

private theorem realCPowPos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} (n : Γ ⟶ Ob.nat)
    (hhx : hx.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowPos hx n).isPure = Bool.true :=
  realCPowLaws_isPure.2.2.2.2.2.2 n hhx hn

private theorem complexISq_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexISq (Γ := Γ)).isPure = Bool.true :=
  (complexAlgebraLaws_isPure.1 hΓ).1

private theorem realCHalfAddHalf_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfAddHalf x).isPure = Bool.true :=
  realCHalfLaws_isPure.1 x hx

private theorem realCHalfNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} (hhx : hx.isPure = Bool.true) :
    (realCHalfNonneg hx).isPure = Bool.true :=
  realCHalfLaws_isPure.2.1 hhx

private theorem realCHalfPos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} (hhx : hx.isPure = Bool.true) :
    (realCHalfPos hx).isPure = Bool.true :=
  realCHalfLaws_isPure.2.2.1 hhx

private theorem realCHalfZero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCHalfZero (Γ := Γ)).isPure = Bool.true :=
  realCHalfLaws_isPure.2.2.2 hΓ

private theorem realCAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C) (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (realCAddLtMonoR h c).isPure = Bool.true :=
  (realCOrderTransfers_isPure.1 c hh hc).1

private theorem realCAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} (c : Γ ⟶ ℝ_C) {a b : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (a <c b)} (hc : c.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realCAddLtMonoL c h).isPure = Bool.true :=
  (realCOrderTransfers_isPure.1 c hh hc).2

private theorem realCAddLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a <c b)} {hcd : θ ⊢ₜ (c <c d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (realCAddLtMono hab hcd).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.1 h1 h2

private theorem realCSubPosIff_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCSubPosIff a b).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.1 ha hb).1

private theorem realCSubNonnegIff_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCSubNonnegIff a b).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.1 ha hb).2.1

private theorem realCSqPosIffApartZero_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCSqPosIffApartZero x).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.1 hx

private theorem realCSqNonneg_isPure {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_C)
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCSqNonneg θ x).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.1 x hθ hx

private theorem realCMulPos_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} {hy : θ ⊢ₜ (realCZeroT <c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) :
    (realCMulPos hx hy).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.1 h1 h2

private theorem realCMulNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) :
    (realCMulNonneg hx hy).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.1 h1 h2

private theorem realCMulLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (realCMulLtMonoR hab hc).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.1 h1 h2).1

private theorem realCMulLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hc : θ ⊢ₜ (realCZeroT <c c)} {hab : θ ⊢ₜ (a <c b)}
    (h1 : hc.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (realCMulLtMonoL hc hab).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.1 h2 h1).2

private theorem realCMulLeMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a ≤c b)} {hc : θ ⊢ₜ (realCZeroT ≤c c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (realCMulLeMonoR hab hc).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.1 h1 h2).1

private theorem realCMulLeMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hc : θ ⊢ₜ (realCZeroT ≤c c)} {hab : θ ⊢ₜ (a ≤c b)}
    (h1 : hc.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (realCMulLeMonoL hc hab).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.1 h2 h1).2

private theorem realCLtOfSqLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) <c (y *c y))}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) (h3 : hsq.isPure = Bool.true) :
    (realCLtOfSqLt hx hy hsq).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.2.2.2.2.1 h1 h2 h3

private theorem realCLeOfSqLe_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) (h3 : hsq.isPure = Bool.true) :
    (realCLeOfSqLe hx hy hsq).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.2.2.2.2.2 h1 h2 h3

private def isComplexSlit_subst_loc {Γ : Ob} (z : Γ ⟶ ℂ) :
    (isComplexSlit ∘ z) ≅ (realCZeroT <c (complexAbs z +c complexRe z)) :=
  realCLtSubst z realCZeroT (complexAbs (Mor.id (X := ℂ)) +c complexRe (Mor.id (X := ℂ))) ⟫
  realCLtCong (realCZeroSubst z)
    (binComp realCAdd z (complexAbs (Mor.id (X := ℂ))) (complexRe (Mor.id (X := ℂ))) ⟫
     binCong realCAdd
       (complexAbsSubst z (Mor.id (X := ℂ)) ⟫ complexAbsCong (Protop.Proof.leftId z))
       (complexReSubst z (Mor.id (X := ℂ)) ⟫ complexReCong (Protop.Proof.leftId z)))

private theorem isComplexSlit_subst_loc_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (isComplexSlit_subst_loc z).isPure = Bool.true := by
  have _ := hz; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure
  prove_pure

private theorem pair_shape_other_of_left {Γ X Y : Ob} (u : Γ ⟶ X) (v : Γ ⟶ Y)
    (hu : u.shape = .other) : (Mor.pair u v).shape = .other := by
  change VM.fibMorShape Ob.top.kind (Mor.bang X).shapeT (Mor.bang Y).shapeT u.shapeT v.shapeT = .other
  dsimp only [VM.fibMorShape]
  have hu' : u.shapeT.get = .other := hu
  rw [hu']
  rfl

private theorem pair_shape_other_of_right {Γ X Y : Ob} (u : Γ ⟶ X) (v : Γ ⟶ Y)
    (hv : v.shape = .other) : (Mor.pair u v).shape = .other := by
  change VM.fibMorShape Ob.top.kind (Mor.bang X).shapeT (Mor.bang Y).shapeT u.shapeT v.shapeT = .other
  dsimp only [VM.fibMorShape]
  have hv' : v.shapeT.get = .other := hv
  rw [hv']
  cases u.shapeT.get <;> rfl

private theorem entails_ant_isPure {Γ : Ob} {θ ψ : Pred Γ} {h : θ ⊢ₜ ψ} (hh : h.isPure = Bool.true) :
    θ.isPure = Bool.true :=
  Ob.fib_f_isPure (Proof.dom_isPure hh)

private theorem entails_cons_isPure {Γ : Ob} {θ ψ : Pred Γ} {h : θ ⊢ₜ ψ} (hh : h.isPure = Bool.true) :
    ψ.isPure = Bool.true :=
  Mor.comp_lhs_isPure (Proof.lhs_isPure hh)

private def existsIntroCtxAt {Δ Γ X : Ob} {θ : Pred Δ} {φ : Pred (Γ ×ₜ X)}
    (σ : Δ ⟶ Γ) (t : Δ ⟶ X) (h : θ ⊢ₜ (φ ∘ Mor.pair σ t)) :
    θ ⊢ₜ (existsₜ φ ∘ σ) :=
  let eqSub : ((φ ∘ (σ ×ₘ Mor.id)) ∘ Mor.pair Mor.id t) ≅ (φ ∘ Mor.pair σ t) :=
    Protop.Proof.ass φ (σ ×ₘ Mor.id) (Mor.pair Mor.id t) ⟫
    Proof.compCongR φ
      (Proof.prodMapPair σ Mor.id Mor.id t ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId t))
  predCong (Protop.Proof.sym (existsSubst σ φ)) (existsIntroCtx t (predCong (Protop.Proof.sym eqSub) h))

private theorem existsIntroCtxAt_isPure {Δ Γ X : Ob} {θ : Pred Δ} {φ : Pred (Γ ×ₜ X)}
    {σ : Δ ⟶ Γ} {t : Δ ⟶ X} {h : θ ⊢ₜ (φ ∘ Mor.pair σ t)}
    (hσ : σ.isPure = Bool.true) (ht : t.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (existsIntroCtxAt σ t h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh
  have _ := Mor.comp_lhs_isPure (entails_cons_isPure hh)
  prove_pure

private def realCLtEqL {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (h : θ ⊢ₜ (a₁ <c b)) : θ ⊢ₜ (a₂ <c b) :=
  predEqCongL realCLtOp ha b h

private def realCLtEqR {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_C}
    (hb : θ ⊢ₜ (b₁ =ₜ b₂)) (h : θ ⊢ₜ (a <c b₁)) : θ ⊢ₜ (a <c b₂) :=
  predEqCongR realCLtOp a hb h

private def realCLeEqL {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (h : θ ⊢ₜ (a₁ ≤c b)) : θ ⊢ₜ (a₂ ≤c b) :=
  predEqCongL realCLeOp ha b h

private def realCLeEqR {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_C}
    (hb : θ ⊢ₜ (b₁ =ₜ b₂)) (h : θ ⊢ₜ (a ≤c b₁)) : θ ⊢ₜ (a ≤c b₂) :=
  predEqCongR realCLeOp a hb h

private def natLeEqL {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (h : θ ⊢ₜ (a₁ ≤ₙ b)) : θ ⊢ₜ (a₂ ≤ₙ b) :=
  eqTrans (eqSymm (eqBinCong monus ha (eqReflEntails θ b))) h

private def natLeEqR {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ Ob.nat}
    (hb : θ ⊢ₜ (b₁ =ₜ b₂)) (h : θ ⊢ₜ (a ≤ₙ b₁)) : θ ⊢ₜ (a ≤ₙ b₂) :=
  eqTrans (eqSymm (eqBinCong monus (eqReflEntails θ a) hb)) h

private def natLtEqL {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (h : θ ⊢ₜ (a₁ <ₙ b)) : θ ⊢ₜ (a₂ <ₙ b) :=
  natLeEqL (eqCong Mor.suc ha) h

private def natLtEqR {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ Ob.nat}
    (hb : θ ⊢ₜ (b₁ =ₜ b₂)) (h : θ ⊢ₜ (a <ₙ b₁)) : θ ⊢ₜ (a <ₙ b₂) :=
  natLeEqR hb h

private theorem realCEqTransports_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ ℝ_C} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {h : θ ⊢ₜ (a₁ <c b)},
      ha.isPure = Bool.true → h.isPure = Bool.true → (realCLtEqL ha h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_C} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (a <c b₁)},
      hb.isPure = Bool.true → h.isPure = Bool.true → (realCLtEqR hb h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ ℝ_C} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {h : θ ⊢ₜ (a₁ ≤c b)},
      ha.isPure = Bool.true → h.isPure = Bool.true → (realCLeEqL ha h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_C} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (a ≤c b₁)},
      hb.isPure = Bool.true → h.isPure = Bool.true → (realCLeEqR hb h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {h : θ ⊢ₜ (a₁ ≤ₙ b)},
      ha.isPure = Bool.true → h.isPure = Bool.true → (natLeEqL ha h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ Ob.nat} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (a ≤ₙ b₁)},
      hb.isPure = Bool.true → h.isPure = Bool.true → (natLeEqR hb h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {h : θ ⊢ₜ (a₁ <ₙ b)},
      ha.isPure = Bool.true → h.isPure = Bool.true → (natLtEqL ha h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ Ob.nat} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (a <ₙ b₁)},
      hb.isPure = Bool.true → h.isPure = Bool.true → (natLtEqR hb h).isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ θ a₁ a₂ b ha h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
    prove_pure
  · intro Γ θ a b₁ b₂ hb h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
    prove_pure
  · intro Γ θ a₁ a₂ b ha h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
    prove_pure
  · intro Γ θ a b₁ b₂ hb h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
    prove_pure
  · intro Γ θ a₁ a₂ b ha h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))))
    prove_pure
  · intro Γ θ a b₁ b₂ hb h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))))
    prove_pure
  · intro Γ θ a₁ a₂ b ha h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))))
    prove_pure
  · intro Γ θ a b₁ b₂ hb h h1 h2
    have _ := entails_ant_isPure h2
    have _ := Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2)))))
    prove_pure

private def natLeOfSucLeSuc {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natSucT a ≤ₙ natSucT b)) : θ ⊢ₜ (a ≤ₙ b) :=
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusSucSuc_cong a b)))) h

private theorem natLeOfSucLeSuc_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natSucT a ≤ₙ natSucT b)} (hh : h.isPure = Bool.true) :
    (natLeOfSucLeSuc h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh
  have hPair := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
  have _ := Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hPair))
  have _ := Mor.comp_rhs_isPure (Mor.pair_snd_isPure (Mor.comp_rhs_isPure hPair))
  have _ := @monusSucSuc_cong_isPure
  prove_pure

private theorem realCAddLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a ≤c b)} {hcd : θ ⊢ₜ (c ≤c d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (realCAddLeMono hab hcd).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindAdd_isPure
  have _ := @realDAddLeMono_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @predCong_isPure; have _ := cauchyToDedekind_isPure; have _ := realCAdd_isPure
  have _ := realCLeOp_isPure; have _ := realDAdd_isPure; have _ := realDLeOp_isPure
  prove_pure

private def realCAddLeMonoL {Γ : Ob} {θ : Pred Γ} (c : Γ ⟶ ℝ_C) {a b : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (a ≤c b)) : θ ⊢ₜ ((c +c a) ≤c (c +c b)) :=
  realCAddLeMono (realCLeRefl θ c) h

private def realCAddLeMonoR {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (a ≤c b)) (c : Γ ⟶ ℝ_C) : θ ⊢ₜ ((a +c c) ≤c (b +c c)) :=
  realCAddLeMono h (realCLeRefl θ c)

private theorem realCAddLeMonoLR_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} (c : Γ ⟶ ℝ_C) {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a ≤c b)},
      c.isPure = Bool.true → h.isPure = Bool.true → (realCAddLeMonoL c h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a ≤c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLeMonoR h c).isPure = Bool.true) := by
  have _ := @realCAddLeMono_isPure; have _ := @realCLeRefl_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ c a b h hc hh
    have _ := entails_ant_isPure hh
    have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
    prove_pure
  · intro Γ θ a b h c hh hc
    have _ := entails_ant_isPure hh
    have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
    have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
    prove_pure

private def realCScaleNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_C) :
    (realCScaleNatT k x ∘ σ) ≅ realCScaleNatT (k ∘ σ) (x ∘ σ) :=
  binComp realCScaleNat σ k x

private def realCScaleNatCong {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} {x₁ x₂ : Γ ⟶ ℝ_C}
    (hk : k₁ ≅ k₂) (hx : x₁ ≅ x₂) :
    realCScaleNatT k₁ x₁ ≅ realCScaleNatT k₂ x₂ :=
  binCong realCScaleNat hk hx

private theorem realCScaleNatLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_C},
      σ.isPure = Bool.true → k.isPure = Bool.true → x.isPure = Bool.true → (realCScaleNatSubst σ k x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} {x₁ x₂ : Γ ⟶ ℝ_C} {hk : k₁ ≅ k₂} {hx : x₁ ≅ x₂},
      hk.isPure = Bool.true → hx.isPure = Bool.true → (realCScaleNatCong hk hx).isPure = Bool.true) := by
  have _ := realCScaleNat_isPure
  exact ⟨fun hσ hk hx => by prove_pure, fun h1 h2 => by prove_pure⟩

private def natZeroLtTwo {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (natZeroT <ₙ natNumT 2) :=
  predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 1))) (natZeroLtSuc θ (natNumT 1))

private theorem natZeroLtTwo_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (natZeroLtTwo θ).isPure = Bool.true := by
  prove_pure

private def realCSubLeSelf {Γ : Ob} {θ : Pred Γ} (A E : Γ ⟶ ℝ_C)
    (hE : θ ⊢ₜ (realCZeroT ≤c E)) : θ ⊢ₜ ((A -c E) ≤c A) :=
  predCong
    (realCLeCong (rAddZeroR_cong realCRingOps (A -c E))
      (realCPoly2 A E (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
    (realCAddLeMonoL (A -c E) hE)

private theorem realCSubLeSelf_isPure {Γ : Ob} {θ : Pred Γ} {A E : Γ ⟶ ℝ_C}
    {hE : θ ⊢ₜ (realCZeroT ≤c E)} (hA : A.isPure = Bool.true) (hhE : hE.isPure = Bool.true) :
    (realCSubLeSelf A E hE).isPure = Bool.true := by
  have _ := hA; have _ := hhE; have _ := entails_ant_isPure hhE
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhE))
  have ⟨hAddLeL, _⟩ := realCAddLeMonoLR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure
  prove_pure

/-- Every positive natural `k > 0` factors as `2^a * (2b + 1)`. -/
private def natFactorPow2OddUniv :
    Valid ((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⇒ₜ
      existsₜ (X := Ob.nat ×ₜ Ob.nat)
        ((Mor.fst =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := Ob.top
    let ctx := Γ₀ ×ₜ Ob.nat
    let k : ctx ⟶ Ob.nat := Mor.snd
    let facPred (kTerm : (ctx ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ Ob.nat) : Pred (ctx ×ₜ (Ob.nat ×ₜ Ob.nat)) :=
      kTerm =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1))
    let facBody : Pred (ctx ×ₜ (Ob.nat ×ₜ Ob.nat)) := facPred (k ∘ Mor.fst)
    let P : Pred ctx := (natZeroT <ₙ k) ⇒ₜ existsₜ facBody
    let IH := natStrongIndHyp P
    let hStep : IH ⊢ₜ P :=
      let θ1 : Pred ctx := IH ∧ₜ (natZeroT <ₙ k)
      let hkPos1 : θ1 ⊢ₜ (natZeroT <ₙ k) := andElim2 _ _
      let hDM := natDivModSpec k (natNumT 2) (natZeroLtTwo θ1)
      let q : ctx ⟶ Ob.nat := natDivT k (natNumT 2)
      let r : ctx ⟶ Ob.nat := natModT k (natNumT 2)
      let hkEq1 : θ1 ⊢ₜ (k =ₜ ((q *ₙ natNumT 2) +ₙ r)) := andElim1Ctx hDM
      let hrLt2_1 : θ1 ⊢ₜ (r <ₙ natNumT 2) := andElim2Ctx hDM
      let hCaseZero : (θ1 ∧ₜ (r =ₜ natZeroT)) ⊢ₜ existsₜ facBody :=
        let θ0 := θ1 ∧ₜ (r =ₜ natZeroT)
        let hk2q : θ0 ⊢ₜ (k =ₜ (q +ₙ q)) :=
          eqTrans (entailsTrans (andElim1 _ _) hkEq1)
            (eqTrans (eqBinCong add (eqReflEntails θ0 (q *ₙ natNumT 2)) (andElim2 _ _))
              (entailsOfValid θ0 (eqOfProof (natPoly1 q (.add (.mul (.atom 0) (.num 2)) (.lit 0)) (.add (.atom 0) (.atom 0)) rfl))))
        let hkPos0 : θ0 ⊢ₜ (natZeroT <ₙ k) := entailsTrans (andElim1 _ _) hkPos1
        let hqPos : θ0 ⊢ₜ (natZeroT <ₙ q) :=
          natCaseAtInd q
            (let θ0z := θ0 ∧ₜ (q =ₜ natZeroT)
             let hK0 : θ0z ⊢ₜ (k =ₜ natZeroT) :=
               eqTrans (entailsTrans (andElim1 _ _) hk2q)
                 (eqTrans (eqBinCong add (andElim2 _ _) (andElim2 _ _))
                   (entailsOfValid θ0z (eqOfProof (addZeroL_cong natZeroT))))
             let hLt0 := natLtEqR hK0 (entailsTrans (andElim1 _ _) hkPos0)
             ffElimCtx (natLtIrrefl hLt0) (natZeroT <ₙ q))
            (predCong (Protop.Proof.sym (natLtSubst Mor.fst natZeroT q ⟫ natLtCong (natZeroSubst Mor.fst) (Protop.Proof.refl _)))
              (natLtEqR (eqSymm (andElim2 _ _)) (natZeroLtSuc _ Mor.snd)))
        let hqLtK : θ0 ⊢ₜ (q <ₙ k) :=
          natCaseAtInd q
            (ffElimCtx (natLtIrrefl (natLtEqR (andElim2 _ _) (entailsTrans (andElim1 _ _) hqPos))) (q <ₙ k))
            (let θ0s := (θ0 ∘ Mor.fst) ∧ₜ ((q ∘ Mor.fst) =ₜ natSucT Mor.snd)
             let qs : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := q ∘ Mor.fst
             let q' : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
             let eqHK2Q : ((k =ₜ (q +ₙ q)) ∘ Mor.fst) ≅ ((k ∘ Mor.fst) =ₜ (qs +ₙ qs)) :=
               eqSubstMap Mor.fst k (q +ₙ q) ⟫ eqCongTerm (Protop.Proof.refl _) (binComp add Mor.fst q q)
             let hK2Qs : θ0s ⊢ₜ ((k ∘ Mor.fst) =ₜ (qs +ₙ qs)) :=
               predCong eqHK2Q (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hk2q))
             let hKSum : θ0s ⊢ₜ ((natSucT qs +ₙ q') =ₜ (k ∘ Mor.fst)) :=
               eqTrans
                 (entailsOfValid θ0s (eqOfProof (addSucL_cong qs q' ⟫ Protop.Proof.sym (addSucR_cong qs q'))))
                 (eqTrans (eqBinCong add (eqReflEntails θ0s qs) (eqSymm (andElim2 _ _)))
                   (eqSymm hK2Qs))
             predCong (Protop.Proof.sym (natLtSubst Mor.fst q k)) (natLeOfAdd (natSucT qs) (k ∘ Mor.fst) q' hKSum))
        let hIH0 : θ0 ⊢ₜ IH := entailsTrans (andElim1 _ _) (andElim1 _ _)
        let hImpQ := entailsCong (Protop.Proof.refl θ0)
          (impSubst (Mor.pair Mor.id q) ((Mor.snd : (ctx ×ₜ Ob.nat) ⟶ Ob.nat) <ₙ (k ∘ Mor.fst))
             (P ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ⟫
           impCong
             (natLtSubst (Mor.pair Mor.id q) Mor.snd (k ∘ Mor.fst) ⟫
              natLtCong (Protop.Proof.pair2 Mor.id q)
                (Protop.Proof.ass k Mor.fst _ ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId k))
             (Protop.Proof.ass P (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.pair Mor.id q) ⟫
              Proof.compCongR P
                (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd (Mor.pair Mor.id q) ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId Mor.fst)
                   (Protop.Proof.pair2 Mor.id q))))
          (forallElim hIH0 q)
        let σq : ctx ⟶ ctx := Mor.pair Mor.fst q
        let hPQ : θ0 ⊢ₜ (P ∘ σq) := impElim hImpQ hqLtK
        let eqPσq : (P ∘ σq) ≅ ((natZeroT <ₙ q) ⇒ₜ existsₜ (facPred (q ∘ Mor.fst))) :=
          let m := σq ×ₘ Mor.id (X := Ob.nat ×ₜ Ob.nat)
          impSubst σq (natZeroT <ₙ k) (existsₜ facBody) ⟫
          impCong
            (natLtSubst σq natZeroT k ⟫ natLtCong (natZeroSubst σq) (Protop.Proof.pair2 Mor.fst q))
            (existsSubst σq facBody ⟫
             existsCong
               (eqSubstMap m (k ∘ Mor.fst) _ ⟫
                eqCongTerm
                  (Protop.Proof.ass k Mor.fst m ⟫ Proof.compCongR k (Proof.fstProdMap σq Mor.id) ⟫
                   Protop.Proof.sym (Protop.Proof.ass k σq Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 Mor.fst q) Mor.fst)
                  (binComp mul m _ _ ⟫ binCong mul
                    (Protop.Proof.ass pow2 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR pow2
                      (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σq Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                    (binComp add m _ _ ⟫ binCong add
                      (binComp mul m _ _ ⟫ binCong mul (natNumSubst 2 m)
                        (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σq Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                      (natNumSubst 1 m)))))
        let hExQ : θ0 ⊢ₜ existsₜ (facPred (q ∘ Mor.fst)) :=
          impElim (predCong eqPσq hPQ) hqPos
        let ab := Mor.snd (X := ctx) (Y := Ob.nat ×ₜ Ob.nat)
        let a' := Mor.fst ∘ ab
        let b' := Mor.snd ∘ ab
        let wit : (ctx ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair (natSucT a') b'
        let θqBody := (θ0 ∘ Mor.fst) ∧ₜ facPred (q ∘ Mor.fst)
        let eqK : θqBody ⊢ₜ ((k ∘ Mor.fst) =ₜ (natPow2T (natSucT a') *ₙ ((natNumT 2 *ₙ b') +ₙ natNumT 1))) :=
          let hK2Q : θqBody ⊢ₜ ((k ∘ Mor.fst) =ₜ (q ∘ Mor.fst +ₙ q ∘ Mor.fst)) :=
            predCong (eqSubstMap Mor.fst k (q +ₙ q) ⟫ eqCongTerm (Protop.Proof.refl _) (binComp add Mor.fst q q))
              (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hk2q))
          let hQFac := andElim2 _ _
          let o := (natNumT 2 *ₙ b') +ₙ natNumT 1
          let alg : ((natPow2T a' *ₙ o) +ₙ (natPow2T a' *ₙ o)) ≅ (natPow2T (natSucT a') *ₙ o) :=
            natPoly2 (natPow2T a') o (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
              (.mul (.mul (.num 2) (.atom 0)) (.atom 1)) rfl ⟫
            Protop.Proof.sym (binCong mul (pow2SucMul_cong a') (Protop.Proof.refl o))
          eqTrans hK2Q (eqTrans (eqBinCong add hQFac hQFac) (entailsOfValid θqBody (eqOfProof alg)))
        let σW := Mor.pair (Mor.fst (X := ctx) (Y := Ob.nat ×ₜ Ob.nat)) wit
        let eqSub : (facBody ∘ σW) ≅ ((k ∘ Mor.fst) =ₜ (natPow2T (natSucT a') *ₙ ((natNumT 2 *ₙ b') +ₙ natNumT 1))) :=
          eqSubstMap σW (k ∘ Mor.fst) _ ⟫
          eqCongTerm
            (Protop.Proof.ass k Mor.fst σW ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.fst wit))
            (binComp mul σW _ _ ⟫ binCong mul
              (Protop.Proof.ass pow2 (Mor.fst ∘ Mor.snd) σW ⟫ Proof.compCongR pow2
                (Protop.Proof.ass Mor.fst Mor.snd σW ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.fst wit) ⟫ Protop.Proof.pair1 (natSucT a') b'))
              (binComp add σW _ _ ⟫ binCong add
                (binComp mul σW _ _ ⟫ binCong mul (natNumSubst 2 σW)
                  (Protop.Proof.ass Mor.snd Mor.snd σW ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.fst wit) ⟫ Protop.Proof.pair2 (natSucT a') b'))
                (natNumSubst 1 σW)))
        existsElimCtx hExQ (existsIntroCtxAt Mor.fst wit (entailsCong (Protop.Proof.refl θqBody) (Protop.Proof.sym eqSub) eqK))
      let hCaseSuc : ((θ1 ∘ Mor.fst) ∧ₜ ((r ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (existsₜ facBody ∘ Mor.fst) :=
        let θs := (θ1 ∘ Mor.fst) ∧ₜ ((r ∘ Mor.fst) =ₜ natSucT Mor.snd)
        let r' : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
        let hrLt2s : θs ⊢ₜ (natSucT r' <ₙ natNumT 2) :=
          natLtEqL (andElim2 _ _)
            (predCong (natLtSubst Mor.fst r (natNumT 2) ⟫ natLtCong (Protop.Proof.refl _) (natNumSubst 2 Mor.fst))
              (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hrLt2_1)))
        let hrLe0 : θs ⊢ₜ (r' ≤ₙ natZeroT) :=
          natLeOfSucLeSuc
            (natLeOfSucLeSuc
              (predCong (natLeCong (Protop.Proof.refl _) (natNumSucc_cong 1 ⟫ Proof.compCongR Mor.suc (natNumSucc_cong 0)))
                hrLt2s))
        let hr'Eq0 : θs ⊢ₜ (r' =ₜ natZeroT) := natLeAntisym hrLe0 (natZeroLe θs r')
        let hrEq1 : θs ⊢ₜ ((r ∘ Mor.fst) =ₜ natNumT 1) :=
          eqTrans (andElim2 _ _)
            (eqTrans (eqCong Mor.suc hr'Eq0) (entailsOfValid θs (eqOfProof (Protop.Proof.sym (natNumSucc_cong 0)))))
        let qs := q ∘ Mor.fst (X := ctx) (Y := Ob.nat)
        let wit : (ctx ×ₜ Ob.nat) ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair natZeroT qs
        let hkWit : θs ⊢ₜ ((k ∘ Mor.fst) =ₜ (natPow2T natZeroT *ₙ ((natNumT 2 *ₙ qs) +ₙ natNumT 1))) :=
          let eqHKDM : ((k =ₜ ((q *ₙ natNumT 2) +ₙ r)) ∘ Mor.fst) ≅ ((k ∘ Mor.fst) =ₜ ((qs *ₙ natNumT 2) +ₙ (r ∘ Mor.fst))) :=
            eqSubstMap Mor.fst k ((q *ₙ natNumT 2) +ₙ r) ⟫ eqCongTerm (Protop.Proof.refl _)
              (binComp add Mor.fst (q *ₙ natNumT 2) r ⟫ binCong add
                (binComp mul Mor.fst q (natNumT 2) ⟫ binCong mul (Protop.Proof.refl _) (natNumSubst 2 Mor.fst))
                (Protop.Proof.refl _))
          let hKDM : θs ⊢ₜ ((k ∘ Mor.fst) =ₜ ((qs *ₙ natNumT 2) +ₙ (r ∘ Mor.fst))) :=
            predCong eqHKDM (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hkEq1))
          let alg : ((qs *ₙ natNumT 2) +ₙ natNumT 1) ≅ (natPow2T natZeroT *ₙ ((natNumT 2 *ₙ qs) +ₙ natNumT 1)) :=
            natPoly1 qs (.add (.mul (.atom 0) (.num 2)) (.num 1)) (.mul (.num 1) (.add (.mul (.num 2) (.atom 0)) (.num 1))) rfl ⟫
            Protop.Proof.sym (binCong mul pow2Zero_cong (Protop.Proof.refl _))
          eqTrans hKDM
            (eqTrans (eqBinCong add (eqReflEntails θs (qs *ₙ natNumT 2)) hrEq1)
              (entailsOfValid θs (eqOfProof alg)))
        let σW := Mor.pair (Mor.fst (X := ctx) (Y := Ob.nat)) wit
        let eqSub : (facBody ∘ σW) ≅ ((k ∘ Mor.fst) =ₜ (natPow2T natZeroT *ₙ ((natNumT 2 *ₙ qs) +ₙ natNumT 1))) :=
          eqSubstMap σW (k ∘ Mor.fst) _ ⟫
          eqCongTerm
            (Protop.Proof.ass k Mor.fst σW ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.fst wit))
            (binComp mul σW _ _ ⟫ binCong mul
              (Protop.Proof.ass pow2 (Mor.fst ∘ Mor.snd) σW ⟫ Proof.compCongR pow2
                (Protop.Proof.ass Mor.fst Mor.snd σW ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.fst wit) ⟫
                 Protop.Proof.pair1 natZeroT qs))
              (binComp add σW _ _ ⟫ binCong add
                (binComp mul σW _ _ ⟫ binCong mul (natNumSubst 2 σW)
                  (Protop.Proof.ass Mor.snd Mor.snd σW ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.fst wit) ⟫ Protop.Proof.pair2 natZeroT qs))
                (natNumSubst 1 σW)))
        existsIntroCtxAt Mor.fst wit (entailsCong (Protop.Proof.refl θs) (Protop.Proof.sym eqSub) hkWit)
      impIntro (natCaseAtInd r hCaseZero hCaseSuc)
    let hAll := natStrongInd P hStep
    let σNat : Ob.nat ⟶ ctx := Mor.pair (Mor.bang Ob.nat) Mor.id
    let eqP : (P ∘ σNat) ≅
        ((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⇒ₜ
          existsₜ (X := Ob.nat ×ₜ Ob.nat)
            ((Mor.fst =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1))))) :=
      let m := σNat ×ₘ Mor.id (X := Ob.nat ×ₜ Ob.nat)
      impSubst σNat (natZeroT <ₙ k) (existsₜ facBody) ⟫
      impCong
        (natLtSubst σNat natZeroT k ⟫ natLtCong (natZeroSubst σNat) (Protop.Proof.pair2 (Mor.bang Ob.nat) Mor.id))
        (existsSubst σNat facBody ⟫
         existsCong
           (eqSubstMap m (k ∘ Mor.fst) _ ⟫
            eqCongTerm
              (Protop.Proof.ass k Mor.fst m ⟫ Proof.compCongR k (Proof.fstProdMap σNat Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass k σNat Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 (Mor.bang Ob.nat) Mor.id) Mor.fst ⟫
               Protop.Proof.leftId Mor.fst)
              (binComp mul m _ _ ⟫ binCong mul
                (Protop.Proof.ass pow2 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR pow2
                  (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σNat Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                (binComp add m _ _ ⟫ binCong add
                  (binComp mul m _ _ ⟫ binCong mul (natNumSubst 2 m)
                    (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σNat Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                  (natNumSubst 1 m)))))
    validCong eqP (validSubst σNat hAll))
  (by exact validCong_extEq_of_h _ _ (validSubst_extEq _ _ (natStrongInd_extEq _ _)))

private theorem natFactorPow2OddUniv_isPure : natFactorPow2OddUniv.isPure = Bool.true := by
  have _ := @natZeroLtSuc_isPure; have _ := @natZeroLtTwo_isPure
  have _ := @natDivModSpec_isPure; have _ := @natCaseAtInd_isPure
  have _ := @natStrongInd_isPure; have _ := @natStrongIndHyp_isPure
  have _ := @realCEqTransports_isPure; have _ := @natLtIrrefl_isPure
  have _ := @natZeroLe_isPure; have _ := @natLeAntisym_isPure; have _ := @natLeOfAdd_isPure
  have _ := @natLeOfSucLeSuc_isPure
  have _ := @pow2SucMul_cong_isPure; have _ := @pow2Zero_cong_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @monusSucSuc_cong_isPure
  have _ := @addSucL_cong_isPure; have _ := @addSucR_cong_isPure; have _ := @addZeroL_cong_isPure
  have _ := @natPoly1_isPure; have _ := @natPoly2_isPure
  have _ := @existsIntroCtxAt_isPure; have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure
  have _ := @eqReflEntails_isPure; have _ := @eqSubstMap_isPure; have _ := @eqCongTerm_isPure
  have _ := @eqBinCong_isPure; have _ := @eqSymm_isPure; have _ := @eqTrans_isPure
  have _ := @eqCong_isPure; have _ := @predCong_isPure; have _ := @ffElimCtx_isPure
  have _ := @entailsOfValid_isPure; have _ := @eqOfProof_isPure
  have _ := pow2_isPure; have _ := natDiv_isPure; have _ := natMod_isPure
  dsimp only [natFactorPow2OddUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def natFactorPow2Odd {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) :
    θ ⊢ₜ existsₜ (X := Ob.nat ×ₜ Ob.nat)
      ((k ∘ Mor.fst) =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1))) :=
  let m := k ×ₘ Mor.id (X := Ob.nat ×ₜ Ob.nat)
  let eqSub :
      (((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⇒ₜ
         existsₜ (X := Ob.nat ×ₜ Ob.nat)
           ((Mor.fst =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1))))) ∘ k) ≅
      ((natZeroT <ₙ k) ⇒ₜ
        existsₜ (X := Ob.nat ×ₜ Ob.nat)
          ((k ∘ Mor.fst) =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1)))) :=
    impSubst k (natZeroT <ₙ Mor.id) _ ⟫
    impCong
      (natLtSubst k natZeroT Mor.id ⟫ natLtCong (natZeroSubst k) (Protop.Proof.leftId k))
      (existsSubst k _ ⟫
       existsCong
         (eqSubstMap m Mor.fst _ ⟫
          eqCongTerm (Proof.fstProdMap k Mor.id)
            (binComp mul m _ _ ⟫ binCong mul
              (Protop.Proof.ass pow2 (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR pow2
                (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap k Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
              (binComp add m _ _ ⟫ binCong add
                (binComp mul m _ _ ⟫ binCong mul (natNumSubst 2 m)
                  (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap k Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
                (natNumSubst 1 m)))))
  impElim (entailsOfValid θ (validCong eqSub (validSubst k natFactorPow2OddUniv))) hk

theorem natFactorPow2Odd_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    {hk : θ ⊢ₜ (natZeroT <ₙ k)} (hhk : hk.isPure = Bool.true) :
    (natFactorPow2Odd hk).isPure = Bool.true := by
  have _ := entails_ant_isPure hhk
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhk))))
  have _ := natFactorPow2OddUniv_isPure; have _ := pow2_isPure
  prove_pure

def realCOfNatAdd_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (realCOfNat m +c realCOfNat n) ≅ realCOfNat (m +ₙ n) :=
  binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor m) (Protop.Proof.ass realCOfRatMor ratOfNatMor n) ⟫
  realCOfRatAdd_cong (ratOfNat m) (ratOfNat n) ⟫
  Proof.compCongR realCOfRatMor (ratOfNatAdd_cong m n) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (m +ₙ n))

theorem realCOfNatAdd_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatAdd_cong m n).isPure = Bool.true := by
  have _ := hm; have _ := hn; have _ := realCOfRatMor_isPure; have _ := realCAdd_isPure
  prove_pure

def realCOfNatMul_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (realCOfNat m *c realCOfNat n) ≅ realCOfNat (m *ₙ n) :=
  binCong realCMul (Protop.Proof.ass realCOfRatMor ratOfNatMor m) (Protop.Proof.ass realCOfRatMor ratOfNatMor n) ⟫
  realCOfRatMul_cong (ratOfNat m) (ratOfNat n) ⟫
  Proof.compCongR realCOfRatMor (ratOfNatMul_cong m n) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (m *ₙ n))

theorem realCOfNatMul_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatMul_cong m n).isPure = Bool.true := by
  have _ := hm; have _ := hn; have _ := realCOfRatMor_isPure; have _ := realCMul_isPure
  prove_pure

private def realCPowMulBaseUniv :
    Valid (realCPow ((Mor.fst ∘ Mor.fst) *c (Mor.snd ∘ Mor.fst)) Mor.snd =ₜ
      (realCPow (Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (X := ℝ_C ×ₜ ℝ_C) (Y := Ob.nat)) Mor.snd *c
       realCPow (Mor.snd (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (X := ℝ_C ×ₜ ℝ_C) (Y := Ob.nat)) Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := ℝ_C ×ₜ ℝ_C
    let ctx := Γ ×ₜ Ob.nat
    let x0 : Γ ⟶ ℝ_C := Mor.fst; let y0 : Γ ⟶ ℝ_C := Mor.snd
    let x : ctx ⟶ ℝ_C := x0 ∘ Mor.fst; let y : ctx ⟶ ℝ_C := y0 ∘ Mor.fst; let n : ctx ⟶ Ob.nat := Mor.snd
    let φ : Pred ctx := realCPow (x *c y) n =ₜ (realCPow x n *c realCPow y n)
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let hxS : (x ∘ σ) ≅ x0 := Protop.Proof.ass x0 Mor.fst σ ⟫ Proof.compCongR x0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x0
      let hyS : (y ∘ σ) ≅ y0 := Protop.Proof.ass y0 Mor.fst σ ⟫ Proof.compCongR y0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y0
      let hnS : (n ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := realCPowSubst σ (x *c y) n ⟫
        realCPowCong (binComp realCMul σ x y ⟫ binCong realCMul hxS hyS) hnS ⟫
        realCPowZero (x0 *c y0)
      let pR := binComp realCMul σ (realCPow x n) (realCPow y n) ⟫
        binCong realCMul
          (realCPowSubst σ x n ⟫ realCPowCong hxS hnS ⟫ realCPowZero x0)
          (realCPowSubst σ y n ⟫ realCPowCong hyS hnS ⟫ realCPowZero y0) ⟫
        realCPoly1 (realCOneT (Γ := Γ)) (.mul .one .one) .one rfl
      entailsOfValid tt (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl (realCOneT (Γ := Γ))))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let hxS : (x ∘ σ) ≅ x := Protop.Proof.ass x0 Mor.fst σ ⟫ Proof.compCongR x0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let hyS : (y ∘ σ) ≅ y := Protop.Proof.ass y0 Mor.fst σ ⟫ Proof.compCongR y0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let hnS : (n ∘ σ) ≅ natSucT n := Proof.sndProdMap Mor.id Mor.suc
      let pL := realCPowSubst σ (x *c y) n ⟫
        realCPowCong (binComp realCMul σ x y ⟫ binCong realCMul hxS hyS) hnS ⟫
        realCPowSuc (x *c y) n
      let pR := binComp realCMul σ (realCPow x n) (realCPow y n) ⟫
        binCong realCMul (realCPowSubst σ x n ⟫ realCPowCong hxS hnS ⟫ realCPowSuc x n)
          (realCPowSubst σ y n ⟫ realCPowCong hyS hnS ⟫ realCPowSuc y n) ⟫
        realCPoly4 x y (realCPow x n) (realCPow y n)
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
          (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong realCMul (eqReflEntails _ (x *c y)) (andElim2 _ _))
    validOfTt (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs)))
  (by exact validOfTt_extEq (entailsCong_extEq_of_h _ _ _ (natInd_extEq _ _ _)))

private theorem realCPowMulBaseUniv_isPure : realCPowMulBaseUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCPowMor_isPure; have _ := realCMul_isPure
  have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly4_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  have _ := @realCPowZero_isPure; have _ := @realCPowSuc_isPure
  have _ := @natInd_isPure; have _ := @validOfTt_isPure
  dsimp only [realCPowMulBaseUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCPowMulBase {Γ : Ob} (x y : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) :
    realCPow (x *c y) n ≅ (realCPow x n *c realCPow y n) :=
  Protop.Proof.delayFalse (fun () =>
    let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ Ob.nat) := Mor.pair (Mor.pair x y) n
    let hxS : ((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (X := ℝ_C ×ₜ ℝ_C) (Y := Ob.nat)) ∘ σ) ≅ x :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 x y
    let hyS : ((Mor.snd (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (X := ℝ_C ×ₜ ℝ_C) (Y := Ob.nat)) ∘ σ) ≅ y :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 x y
    let hnS : (Mor.snd ∘ σ) ≅ n := Protop.Proof.pair2 (Mor.pair x y) n
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
      (realCPowSubst σ _ Mor.snd ⟫ realCPowCong (binComp realCMul σ _ _ ⟫ binCong realCMul hxS hyS) hnS)
      (binComp realCMul σ _ _ ⟫ binCong realCMul
        (realCPowSubst σ _ Mor.snd ⟫ realCPowCong hxS hnS)
        (realCPowSubst σ _ Mor.snd ⟫ realCPowCong hyS hnS))
    proofOfEq (validCong eqSub (validSubst σ realCPowMulBaseUniv)))
  (by exact proofOfEq_extEq _ rfl)

theorem realCPowMulBase_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowMulBase x y n).isPure = Bool.true := by
  have _ := hx; have _ := hy; have _ := hn
  have _ := realCPowMulBaseUniv_isPure; have _ := realCPowMor_isPure; have _ := realCMul_isPure; have _ := realCOb_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  dsimp only [realCPowMulBase]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realCOfRatPow2InvPowUniv :
    Valid (realCPow (realCOfRat (ratPow2InvT (Mor.fst (X := Ob.nat) (Y := Ob.nat)))) Mor.snd =ₜ
      realCOfRat (ratPow2InvT (Mor.fst *ₙ Mor.snd))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := Ob.nat
    let ctx := Γ ×ₜ Ob.nat
    let m : ctx ⟶ Ob.nat := Mor.fst; let j : ctx ⟶ Ob.nat := Mor.snd
    let φ : Pred ctx := realCPow (realCOfRat (ratPow2InvT m)) j =ₜ realCOfRat (ratPow2InvT (m *ₙ j))
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let hmS : (m ∘ σ) ≅ Mor.id := Protop.Proof.pair1 Mor.id natZeroT
      let hjS : (j ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := realCPowSubst σ (realCOfRat (ratPow2InvT m)) j ⟫
        realCPowCong (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σ m ⟫ ratPow2InvCong hmS)) hjS ⟫
        realCPowZero (realCOfRat (ratPow2InvT Mor.id))
      let pR := realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor
        (ratPow2InvSubst σ (m *ₙ j) ⟫ ratPow2InvCong (binComp mul σ m j ⟫ binCong mul hmS hjS ⟫ mulZeroR_cong Mor.id) ⟫
         ratPow2InvZero_cong) ⟫
        Protop.Proof.sym realCOne_eq_ofRat
      entailsOfValid tt (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl (realCOneT (Γ := Γ))))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let hmS : (m ∘ σ) ≅ m := Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst
      let hjS : (j ∘ σ) ≅ natSucT j := Proof.sndProdMap Mor.id Mor.suc
      let pL := realCPowSubst σ _ j ⟫
        realCPowCong (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σ m ⟫ ratPow2InvCong hmS)) hjS ⟫
        realCPowSuc (realCOfRat (ratPow2InvT m)) j
      let pR := realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor
        (ratPow2InvSubst σ (m *ₙ j) ⟫ ratPow2InvCong (binComp mul σ m j ⟫ binCong mul hmS hjS ⟫ mulSucR_cong m j) ⟫
         Protop.Proof.sym (ratPow2InvAdd_cong (m *ₙ j) m) ⟫
         rMulComm_cong ratRingOps (ratPow2InvT (m *ₙ j)) (ratPow2InvT m)) ⟫
        Protop.Proof.sym (realCOfRatMul_cong (ratPow2InvT m) (ratPow2InvT (m *ₙ j)))
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong realCMul (eqReflEntails _ (realCOfRat (ratPow2InvT m))) (andElim2 _ _))
    validOfTt (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs)))
  (by exact validOfTt_extEq (entailsCong_extEq_of_h _ _ _ (natInd_extEq _ _ _)))

private theorem realCOfRatPow2InvPowUniv_isPure : realCOfRatPow2InvPowUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCPowMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := realCOneUniv_isPure; have _ := realCMul_isPure; have _ := ratRingOps_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCPowZero_isPure; have _ := @realCPowSuc_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @realCOfRatMul_cong_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @natInd_isPure; have _ := @validOfTt_isPure
  dsimp only [realCOfRatPow2InvPowUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCOfRatPow2InvPow {Γ : Ob} (m j : Γ ⟶ Ob.nat) :
    realCPow (realCOfRat (ratPow2InvT m)) j ≅ realCOfRat (ratPow2InvT (m *ₙ j)) :=
  Protop.Proof.delayFalse (fun () =>
    let σ := Mor.pair m j
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
      (realCPowSubst σ _ Mor.snd ⟫
       realCPowCong (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σ Mor.fst ⟫ ratPow2InvCong (Protop.Proof.pair1 m j))) (Protop.Proof.pair2 m j))
      (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong (binComp mul σ Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 m j) (Protop.Proof.pair2 m j))))
    proofOfEq (validCong eqSub (validSubst σ realCOfRatPow2InvPowUniv)))
  (by exact proofOfEq_extEq _ rfl)

theorem realCOfRatPow2InvPow_isPure {Γ : Ob} {m j : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hj : j.isPure = Bool.true) :
    (realCOfRatPow2InvPow m j).isPure = Bool.true := by
  have _ := hm; have _ := hj; have _ := realCOfRatPow2InvPowUniv_isPure
  have _ := realCOb_isPure; have _ := realCPowMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  dsimp only [realCOfRatPow2InvPow]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realCOfNatPow2PowUniv :
    Valid (realCPow (realCOfNat (natPow2T (Mor.fst (X := Ob.nat) (Y := Ob.nat)))) Mor.snd =ₜ
      realCOfNat (natPow2T (Mor.fst *ₙ Mor.snd))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := Ob.nat; let ctx := Γ ×ₜ Ob.nat
    let m : ctx ⟶ Ob.nat := Mor.fst; let j : ctx ⟶ Ob.nat := Mor.snd
    let φ : Pred ctx := realCPow (realCOfNat (natPow2T m)) j =ₜ realCOfNat (natPow2T (m *ₙ j))
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let hmS : (m ∘ σ) ≅ Mor.id := Protop.Proof.pair1 Mor.id natZeroT
      let hjS : (j ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := realCPowSubst σ _ j ⟫
        realCPowCong (realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 m σ ⟫ Proof.compCongR pow2 hmS)) hjS ⟫
        realCPowZero (realCOfNat (natPow2T Mor.id))
      let pR := realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor
        (Protop.Proof.ass pow2 (m *ₙ j) σ ⟫ Proof.compCongR pow2 (binComp mul σ m j ⟫ binCong mul hmS hjS ⟫ mulZeroR_cong Mor.id) ⟫
         pow2Zero_cong) ⟫
        realCOfNatOne_cong
      entailsOfValid tt (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl (realCOneT (Γ := Γ))))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let hmS : (m ∘ σ) ≅ m := Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst
      let hjS : (j ∘ σ) ≅ natSucT j := Proof.sndProdMap Mor.id Mor.suc
      let pL := realCPowSubst σ _ j ⟫
        realCPowCong (realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 m σ ⟫ Proof.compCongR pow2 hmS)) hjS ⟫
        realCPowSuc (realCOfNat (natPow2T m)) j
      let pR := realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor
        (Protop.Proof.ass pow2 (m *ₙ j) σ ⟫ Proof.compCongR pow2 (binComp mul σ m j ⟫ binCong mul hmS hjS ⟫ mulSucR_cong m j) ⟫
         pow2Add_cong (m *ₙ j) m ⟫ mulComm_cong (natPow2T (m *ₙ j)) (natPow2T m)) ⟫
        Protop.Proof.sym (realCOfNatMul_cong (natPow2T m) (natPow2T (m *ₙ j)))
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong realCMul (eqReflEntails _ (realCOfNat (natPow2T m))) (andElim2 _ _))
    validOfTt (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs)))
  (by exact validOfTt_extEq (entailsCong_extEq_of_h _ _ _ (natInd_extEq _ _ _)))

private theorem realCOfNatPow2PowUniv_isPure : realCOfNatPow2PowUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCPowMor_isPure; have _ := realCOfNatMor_isPure; have _ := pow2_isPure
  have _ := realCOneUniv_isPure; have _ := realCMul_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCPowZero_isPure; have _ := @realCPowSuc_isPure
  have _ := @realCOfNatSubst_isPure; have _ := @realCOfNatMul_cong_isPure
  have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure Ob.nat_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2Add_cong_isPure
  have _ := @natInd_isPure; have _ := @validOfTt_isPure
  dsimp only [realCOfNatPow2PowUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCOfNatPow2Pow {Γ : Ob} (m j : Γ ⟶ Ob.nat) :
    realCPow (realCOfNat (natPow2T m)) j ≅ realCOfNat (natPow2T (m *ₙ j)) :=
  Protop.Proof.delayFalse (fun () =>
    let σ := Mor.pair m j
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
      (realCPowSubst σ _ Mor.snd ⟫
       realCPowCong (realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 Mor.fst σ ⟫ Proof.compCongR pow2 (Protop.Proof.pair1 m j))) (Protop.Proof.pair2 m j))
      (realCOfNatSubst σ _ ⟫ Proof.compCongR realCOfNatMor
        (Protop.Proof.ass pow2 _ σ ⟫ Proof.compCongR pow2 (binComp mul σ Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 m j) (Protop.Proof.pair2 m j))))
    proofOfEq (validCong eqSub (validSubst σ realCOfNatPow2PowUniv)))
  (by exact proofOfEq_extEq _ rfl)

theorem realCOfNatPow2Pow_isPure {Γ : Ob} {m j : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hj : j.isPure = Bool.true) :
    (realCOfNatPow2Pow m j).isPure = Bool.true := by
  have _ := hm; have _ := hj; have _ := realCOfNatPow2PowUniv_isPure
  have _ := realCOb_isPure; have _ := realCPowMor_isPure; have _ := realCOfNatMor_isPure; have _ := pow2_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCOfNatSubst_isPure
  dsimp only [realCOfNatPow2Pow]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCPow2MulInv {Γ : Ob} (m : Γ ⟶ Ob.nat) :
    (realCOfNat (natPow2T m) *c realCOfRat (ratPow2InvT m)) ≅ realCOneT :=
  binCong realCMul (Protop.Proof.ass realCOfRatMor ratOfNatMor (natPow2T m)) (Protop.Proof.refl _) ⟫
  realCOfRatMul_cong (ratOfNat (natPow2T m)) (ratPow2InvT m) ⟫
  Proof.compCongR realCOfRatMor
    (rMulComm_cong ratRingOps _ _ ⟫ ratPow2InvMulPow2_cong m) ⟫
  Protop.Proof.sym realCOne_eq_ofRat

theorem realCPow2MulInv_isPure {Γ : Ob} {m : Γ ⟶ Ob.nat} (hm : m.isPure = Bool.true) :
    (realCPow2MulInv m).isPure = Bool.true := by
  have _ := hm; have _ := realCOb_isPure; have _ := realCOfRatMor_isPure; have _ := realCMul_isPure
  have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure; have _ := ratRingOps_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure; have _ := @realCOne_eq_ofRat_isPure
  prove_pure

def realCUpperNat {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) :
    θ ⊢ₜ existsₜ (X := Ob.nat) ((x ∘ Mor.fst) <c realCOfNat Mor.snd) :=
  let hU : θ ⊢ₜ existsₜ (X := ℚₜ) (cutU ((cauchyToDedekind ∘ x) ∘ Mor.fst) Mor.snd) :=
    realDInhabitedU θ (cauchyToDedekind ∘ x)
  let eqBodyU : cutU ((cauchyToDedekind ∘ x) ∘ Mor.fst) (Mor.snd (X := Γ) (Y := ℚₜ)) ≅
      ((x ∘ Mor.fst) <c realCOfRat Mor.snd) :=
    cutUCong (Protop.Proof.ass cauchyToDedekind x Mor.fst) (Protop.Proof.refl _) ⟫
    cauchyToDedekindU_cong (x ∘ Mor.fst) Mor.snd
  let θ1 := (θ ∘ Mor.fst) ∧ₜ ((x ∘ Mor.fst) <c realCOfRat (Mor.snd (X := Γ) (Y := ℚₜ)))
  let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let hArch : θ1 ⊢ₜ existsₜ (X := Ob.nat) ((q ∘ Mor.fst) <ᵣ ratOfNat Mor.snd) :=
    ratArchimedean θ1 q
  let θ2 := (θ1 ∘ Mor.fst) ∧ₜ ((q ∘ Mor.fst) <ᵣ ratOfNat (Mor.snd (X := Γ ×ₜ ℚₜ) (Y := Ob.nat)))
  let m : ((Γ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let q2 := q ∘ Mor.fst (Y := Ob.nat)
  let x2 := (x ∘ Mor.fst (Y := ℚₜ)) ∘ Mor.fst (Y := Ob.nat)
  let hX2LtQ2 : θ2 ⊢ₜ (x2 <c realCOfRat q2) :=
    predCong (realCLtSubst Mor.fst (x ∘ Mor.fst) (realCOfRat q) ⟫ realCLtCong (Protop.Proof.refl _) (realCOfRatSubst Mor.fst q))
      (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _)))
  let hQ2LtM : θ2 ⊢ₜ (realCOfRat q2 <c realCOfNat m) :=
    predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor m)))
      (iffValidBwd (realCOfRatLtIff q2 (ratOfNat m)) (andElim2 _ _))
  let hX2LtM : θ2 ⊢ₜ (x2 <c realCOfNat m) := realCLtTrans hX2LtQ2 hQ2LtM
  let σ : ((Γ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Γ := Mor.fst ∘ Mor.fst
  let eqSub : (((x ∘ Mor.fst) <c realCOfNat Mor.snd) ∘ Mor.pair σ m) ≅ (x2 <c realCOfNat m) :=
    realCLtSubst (Mor.pair σ m) (x ∘ Mor.fst) (realCOfNat Mor.snd) ⟫
    realCLtCong
      (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 σ m) ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
      (realCOfNatSubst (Mor.pair σ m) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 σ m))
  let hExStep : θ1 ⊢ₜ (existsₜ (X := Ob.nat) ((x ∘ Mor.fst) <c realCOfNat Mor.snd) ∘ Mor.fst) :=
    existsElimCtx hArch
      (predCong (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst))
        (existsIntroCtxAt σ m (predCong (Protop.Proof.sym eqSub) hX2LtM)))
  existsElimCtx (entailsCong (Protop.Proof.refl θ) (existsCong eqBodyU) hU) hExStep

theorem realCUpperNat_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCUpperNat θ x).isPure = Bool.true := by
  have _ := hθ; have _ := hx
  have _ := cauchyToDedekind_isPure; have _ := @realDInhabitedU_isPure
  have _ := @cauchyToDedekindU_cong_isPure; have _ := @ratArchimedean_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @iffValidBwd_isPure; have _ := @realCLtTrans_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @existsIntroCtxAt_isPure; have _ := @cutUCong_isPure
  have _ := realCOfRatMor_isPure; have _ := ratOfNatMor_isPure; have _ := realCLtOp_isPure
  have _ := realCOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  prove_pure

def realCLowerPow2Inv {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) :
    θ ⊢ₜ existsₜ (X := Ob.nat) (realCOfRat (ratPow2InvT Mor.snd) <c (x ∘ Mor.fst)) :=
  let hxD : θ ⊢ₜ ((cauchyToDedekind ∘ realCZeroT) <d (cauchyToDedekind ∘ x)) :=
    iffValidBwd (cauchyToDedekindLtIff realCZeroT x) hx
  let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let eqZ0 : ((cauchyToDedekind ∘ realCZeroT (Γ := Γ)) ∘ Mor.fst (Y := ℚₜ)) ≅ (cauchyToDedekind ∘ realCZeroT (Γ := Γ ×ₜ ℚₜ)) :=
    Protop.Proof.ass cauchyToDedekind realCZeroT Mor.fst ⟫ Proof.compCongR cauchyToDedekind (realCZeroSubst Mor.fst)
  realDLtElim hxD
    (let θ1 := (θ ∘ Mor.fst) ∧ₜ (cutU ((cauchyToDedekind ∘ realCZeroT) ∘ Mor.fst) Mor.snd ∧ₜ cutL ((cauchyToDedekind ∘ x) ∘ Mor.fst) Mor.snd)
     let hZU : θ1 ⊢ₜ (realCZeroT <c realCOfRat q) :=
       predCong (cutUCong eqZ0 (Protop.Proof.refl q) ⟫ cauchyToDedekindU_cong realCZeroT q) (andElim1Ctx (andElim2 _ _))
     let h0LtQ : θ1 ⊢ₜ (ratZeroT <ᵣ q) :=
       iffValidFwd (realCOfRatLtIff ratZeroT q)
         (predCong (realCLtCong realCZero_eq_ofRat (Protop.Proof.refl _)) hZU)
     let hQLtX : θ1 ⊢ₜ (realCOfRat q <c (x ∘ Mor.fst)) :=
       predCong (cutLCong (Protop.Proof.ass cauchyToDedekind x Mor.fst) (Protop.Proof.refl q) ⟫ cauchyToDedekindL_cong (x ∘ Mor.fst) q)
         (andElim2Ctx (andElim2 _ _))
     let hPow := ratPow2InvLtEx h0LtQ
     let θ2 := (θ1 ∘ Mor.fst) ∧ₜ (ratPow2InvT (Mor.snd (X := Γ ×ₜ ℚₜ) (Y := Ob.nat)) <ᵣ (q ∘ Mor.fst))
     let k : ((Γ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
     let hK2LtQ2 : θ2 ⊢ₜ (realCOfRat (ratPow2InvT k) <c realCOfRat (q ∘ Mor.fst)) :=
       iffValidBwd (realCOfRatLtIff (ratPow2InvT k) (q ∘ Mor.fst)) (andElim2 _ _)
     let hQ2LtX2 : θ2 ⊢ₜ (realCOfRat (q ∘ Mor.fst) <c ((x ∘ Mor.fst) ∘ Mor.fst)) :=
       predCong (realCLtSubst Mor.fst (realCOfRat q) (x ∘ Mor.fst) ⟫
         realCLtCong (realCOfRatSubst Mor.fst q) (Protop.Proof.refl _))
         (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hQLtX))
     let hKLtX2 := realCLtTrans hK2LtQ2 hQ2LtX2
     let σ := Mor.fst (X := Γ) (Y := ℚₜ) ∘ Mor.fst (X := Γ ×ₜ ℚₜ) (Y := Ob.nat)
     let eqSub : ((realCOfRat (ratPow2InvT Mor.snd) <c (x ∘ Mor.fst)) ∘ Mor.pair σ k) ≅
         (realCOfRat (ratPow2InvT k) <c ((x ∘ Mor.fst) ∘ Mor.fst)) :=
       realCLtSubst (Mor.pair σ k) (realCOfRat (ratPow2InvT Mor.snd)) (x ∘ Mor.fst) ⟫
       realCLtCong
         (realCOfRatSubst (Mor.pair σ k) (ratPow2InvT Mor.snd) ⟫
          Proof.compCongR realCOfRatMor (ratPow2InvSubst (Mor.pair σ k) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 σ k)))
         (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 σ k) ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
     existsElimCtx hPow
       (predCong (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst))
         (existsIntroCtxAt σ k (predCong (Protop.Proof.sym eqSub) hKLtX2))))

theorem realCLowerPow2Inv_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} (hhx : hx.isPure = Bool.true) :
    (realCLowerPow2Inv hx).isPure = Bool.true := by
  have _ := entails_ant_isPure hhx
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhx))
  have _ := cauchyToDedekind_isPure; have _ := @cauchyToDedekindLtIff_isPure
  have _ := @realDLtElim_isPure; have _ := @cauchyToDedekindU_cong_isPure; have _ := @cauchyToDedekindL_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCZeroSubst_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @ratPow2InvLtEx_isPure; have _ := @realCLtTrans_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @existsIntroCtxAt_isPure; have _ := @cutUCong_isPure; have _ := @cutLCong_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure
  have _ := realCOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure; have _ := realCLtOp_isPure; have _ := realDLtOp_isPure
  prove_pure

def realCArchimedean {Γ : Ob} {θ : Pred Γ} (B ε : Γ ⟶ ℝ_C)
    (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ existsₜ (X := Ob.nat) ((B ∘ Mor.fst) <c realCScaleNatT Mor.snd (ε ∘ Mor.fst)) :=
  let hExK := realCLowerPow2Inv hε
  let θ1 := (θ ∘ Mor.fst) ∧ₜ (realCOfRat (ratPow2InvT Mor.snd) <c (ε ∘ Mor.fst))
  let K : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hExL := realCUpperNat θ1 (B ∘ Mor.fst)
  let θ2 := (θ1 ∘ Mor.fst) ∧ₜ (((B ∘ Mor.fst) ∘ Mor.fst) <c realCOfNat Mor.snd)
  let L : ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let K2 := K ∘ Mor.fst (Y := Ob.nat)
  let B2 := (B ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := Ob.nat)
  let ε2 := (ε ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := Ob.nat)
  let hBLtSuc : θ2 ⊢ₜ (B2 <c realCOfNat (natSucT L)) :=
    realCLtTrans (andElim2 _ _)
      (iffValidBwd (realCOfNatLtIff L (natSucT L)) (natLtSelfSuc θ2 L))
  let M := natSucT L *ₙ natPow2T K2
  let h0LtPow2K : θ2 ⊢ₜ (realCZeroT <c realCOfNat (natPow2T K2)) :=
    predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _))
      (iffValidBwd (realCOfNatLtIff natZeroT (natPow2T K2)) (pow2Pos θ2 K2))
  let h0LtM : θ2 ⊢ₜ (realCZeroT <c realCOfNat M) :=
    let h0LtSucL : θ2 ⊢ₜ (realCZeroT <c realCOfNat (natSucT L)) :=
      predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _))
        (iffValidBwd (realCOfNatLtIff natZeroT (natSucT L)) (natZeroLtSuc θ2 L))
    realCLtEqR (entailsOfValid θ2 (eqOfProof (realCOfNatMul_cong (natSucT L) (natPow2T K2))))
      (realCMulPos h0LtSucL h0LtPow2K)
  let eqSucLToM : realCOfNat (natSucT L) ≅ (realCOfNat M *c realCOfRat (ratPow2InvT K2)) :=
    Protop.Proof.sym
      (binCong realCMul (Protop.Proof.sym (realCOfNatMul_cong (natSucT L) (natPow2T K2))) (Protop.Proof.refl _) ⟫
       realCPoly3 (realCOfNat (natSucT L)) (realCOfNat (natPow2T K2)) (realCOfRat (ratPow2InvT K2))
         (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
       binCong realCMul (Protop.Proof.refl _) (realCPow2MulInv K2) ⟫
       realCPoly1 (realCOfNat (natSucT L)) (.mul (.atom 0) .one) (.atom 0) rfl)
  let hKLtEps : θ2 ⊢ₜ (realCOfRat (ratPow2InvT K2) <c ε2) :=
    predCong (realCLtSubst Mor.fst (realCOfRat (ratPow2InvT K)) (ε ∘ Mor.fst) ⟫
      realCLtCong (realCOfRatSubst Mor.fst (ratPow2InvT K) ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst K)) (Protop.Proof.refl _))
      (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _)))
  let hMLtScale :=
    realCLtEqR (entailsOfValid θ2 (eqOfProof (Protop.Proof.sym (realCScaleNatEqMul M ε2))))
      (realCMulLtMonoL h0LtM hKLtEps)
  let hFinal : θ2 ⊢ₜ (B2 <c realCScaleNatT M ε2) :=
    realCLtTrans (predCong (realCLtCong (Protop.Proof.refl _) eqSucLToM) hBLtSuc) hMLtScale
  let σ : ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Γ := Mor.fst ∘ Mor.fst
  let eqSub : (((B ∘ Mor.fst) <c realCScaleNatT Mor.snd (ε ∘ Mor.fst)) ∘ Mor.pair σ M) ≅ (B2 <c realCScaleNatT M ε2) :=
    realCLtSubst (Mor.pair σ M) _ _ ⟫
    realCLtCong
      (Protop.Proof.ass B Mor.fst _ ⟫ Proof.compCongR B (Protop.Proof.pair1 σ M) ⟫ Protop.Proof.sym (Protop.Proof.ass B Mor.fst Mor.fst))
      (realCScaleNatSubst (Mor.pair σ M) Mor.snd (ε ∘ Mor.fst) ⟫
       realCScaleNatCong (Protop.Proof.pair2 σ M)
         (Protop.Proof.ass ε Mor.fst _ ⟫ Proof.compCongR ε (Protop.Proof.pair1 σ M) ⟫ Protop.Proof.sym (Protop.Proof.ass ε Mor.fst Mor.fst)))
  existsElimCtx hExK
    (existsElimCtx hExL
      (predCong (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst))
        (existsIntroCtxAt σ M (predCong (Protop.Proof.sym eqSub) hFinal))))

theorem realCArchimedean_isPure {Γ : Ob} {θ : Pred Γ} {B ε : Γ ⟶ ℝ_C}
    {hε : θ ⊢ₜ (realCZeroT <c ε)} (hB : B.isPure = Bool.true) (hhε : hε.isPure = Bool.true) :
    (realCArchimedean B ε hε).isPure = Bool.true := by
  have _ := hB; have _ := entails_ant_isPure hhε
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhε))
  have _ := @realCLowerPow2Inv_isPure; have _ := @realCUpperNat_isPure
  have _ := @realCOfNatLtIff_isPure; have _ := @natLtSelfSuc_isPure
  have _ := @realCOfNatMul_cong_isPure; have _ := @pow2Pos_isPure; have _ := @natZeroLtSuc_isPure
  have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure (Γ := ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat)) (by prove_pure)
  have _ := @realCPow2MulInv_isPure; have _ := @realCScaleNatEqMul_isPure
  have ⟨_, _⟩ := realCScaleNatLaws_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := realCRingOps_isPure
  have _ := @realCEqTransports_isPure; have ⟨_, _, _, _, _, hMPos, _, hMLt, _, _⟩ := realCOrderTransfers_isPure
  have _ := @realCLtTrans_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := pow2_isPure; have _ := realCScaleNat_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  prove_pure

private def realCBernoulliUniv :
    Valid (((realCZeroT (Γ := ℝ_C ×ₜ Ob.nat) ≤c Mor.fst) ∧ₜ (Mor.fst ≤c realCOneT)) ⇒ₜ
      (((realCOneT +c realCScaleNatT Mor.snd Mor.fst) *c realCPow (realCOneT -c Mor.fst) Mor.snd) ≤c realCOneT)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := ℝ_C; let ctx := Γ ×ₜ Ob.nat
    let c0 : Γ ⟶ ℝ_C := Mor.id
    let c : ctx ⟶ ℝ_C := Mor.fst; let M : ctx ⟶ Ob.nat := Mor.snd
    let invPred : Pred ctx := ((realCOneT +c realCScaleNatT M c) *c realCPow (realCOneT -c c) M) ≤c realCOneT
    let θ := (realCZeroT (Γ := Γ) ≤c c0) ∧ₜ (c0 ≤c realCOneT)
    let hz : θ ⊢ₜ (invPred ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let hcS : (c ∘ σ) ≅ c0 := Protop.Proof.pair1 Mor.id natZeroT
      let hMS : (M ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let eqScale : (realCScaleNatT M c ∘ σ) ≅ realCZeroT :=
        realCScaleNatSubst σ M c ⟫ realCScaleNatCong hMS hcS ⟫ realCScaleNatEqMul natZeroT c0 ⟫
        binCong realCMul realCOfNatZero_cong (Protop.Proof.refl c0) ⟫
        realCPoly1 c0 (.mul .zero (.atom 0)) .zero rfl
      let eqPow : (realCPow (realCOneT -c c) M ∘ σ) ≅ realCOneT :=
        realCPowSubst σ (realCOneT -c c) M ⟫
        realCPowCong (binComp realCAdd σ realCOneT (realCNegT c) ⟫ binCong realCAdd (realCOneSubst σ) (Protop.Proof.ass realCNeg c σ ⟫ Proof.compCongR realCNeg hcS)) hMS ⟫
        realCPowZero (realCOneT -c c0)
      let eqL := realCLeSubst σ _ realCOneT ⟫
        realCLeCong
          (binComp realCMul σ _ _ ⟫ binCong realCMul
            (binComp realCAdd σ _ _ ⟫ binCong realCAdd (realCOneSubst σ) eqScale) eqPow ⟫
           realCPoly1 c0 (.mul (.add .one .zero) .one) .one rfl)
          (realCOneSubst σ)
      predCong (Protop.Proof.sym eqL) (realCLeRefl θ realCOneT)
    let hs : ((θ ∘ Mor.fst) ∧ₜ invPred) ⊢ₜ (invPred ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let θs := (θ ∘ Mor.fst) ∧ₜ invPred
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let hcS : (c ∘ σ) ≅ c := Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst
      let hMS : (M ∘ σ) ≅ natSucT M := Proof.sndProdMap Mor.id Mor.suc
      let hCLe1 : θs ⊢ₜ (c ≤c realCOneT) :=
        entailsTrans (andElim1 _ _) (entailsTrans (entailsSubst Mor.fst (andElim2 _ _))
          (predCong (realCLeSubst Mor.fst c0 realCOneT ⟫ realCLeCong (Protop.Proof.leftId Mor.fst) (realCOneSubst Mor.fst)) (entailsRefl _)))
      let h0LeOneSubC : θs ⊢ₜ (realCZeroT ≤c (realCOneT -c c)) := iffValidFwd (realCSubNonnegIff c realCOneT) hCLe1
      let h0LePow : θs ⊢ₜ (realCZeroT ≤c realCPow (realCOneT -c c) M) := realCPowNonneg h0LeOneSubC M
      let mR := realCOfNat M
      let eqM1 : realCOfNat (natSucT M) ≅ (mR +c realCOneT) :=
        Protop.Proof.sym (binCong realCAdd (Protop.Proof.refl mR) (Protop.Proof.sym realCOfNatOne_cong) ⟫
          realCOfNatAdd_cong M (natNumT 1) ⟫
          Proof.compCongR realCOfNatMor (binCong add (Protop.Proof.refl M) (natNumSucc_cong 0) ⟫
            addSucR_cong M natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong M)))
      let hM1NN : θs ⊢ₜ (realCZeroT ≤c (mR +c realCOneT)) :=
        predCong (realCLeCong realCOfNatZero_cong eqM1)
          (iffValidBwd (realCOfNatLeIff natZeroT (natSucT M)) (natLeOfLt (natZeroLtSuc θs M)))
      let hErrNN : θs ⊢ₜ (realCZeroT ≤c ((mR +c realCOneT) *c (c *c c))) :=
        realCMulNonneg hM1NN (realCSqNonneg θs c)
      let lhsAlg : ((realCOneT +c ((mR +c realCOneT) *c c)) *c (realCOneT -c c)) ≅
          ((realCOneT +c (mR *c c)) -c ((mR +c realCOneT) *c (c *c c))) :=
        realCPoly2 mR c
          (.mul (.add .one (.mul (.add (.atom 0) .one) (.atom 1))) (.sub .one (.atom 1)))
          (.sub (.add .one (.mul (.atom 0) (.atom 1))) (.mul (.add (.atom 0) .one) (.mul (.atom 1) (.atom 1)))) rfl
      let hAlgLe : θs ⊢ₜ (((realCOneT +c ((mR +c realCOneT) *c c)) *c (realCOneT -c c)) ≤c (realCOneT +c (mR *c c))) :=
        predCong (realCLeCong (Protop.Proof.sym lhsAlg) (Protop.Proof.refl _))
          (realCSubLeSelf (realCOneT +c (mR *c c)) ((mR +c realCOneT) *c (c *c c)) hErrNN)
      let hMulLe : θs ⊢ₜ ((((realCOneT +c ((mR +c realCOneT) *c c)) *c (realCOneT -c c)) *c realCPow (realCOneT -c c) M) ≤c
          ((realCOneT +c (mR *c c)) *c realCPow (realCOneT -c c) M)) :=
        realCMulLeMonoR hAlgLe h0LePow
      let hStepLe : θs ⊢ₜ ((((realCOneT +c ((mR +c realCOneT) *c c)) *c (realCOneT -c c)) *c realCPow (realCOneT -c c) M) ≤c realCOneT) :=
        realCLeTrans hMulLe
          (predCong (realCLeCong (binCong realCMul (binCong realCAdd (Protop.Proof.refl _) (realCScaleNatEqMul M c)) (Protop.Proof.refl _)) (Protop.Proof.refl _))
            (andElim2 _ _))
      let eqPowSuc : realCPow (realCOneT -c c) (natSucT M) ≅ ((realCOneT -c c) *c realCPow (realCOneT -c c) M) :=
        realCPowSuc (realCOneT -c c) M
      let eqScaleSuc : realCScaleNatT (natSucT M) c ≅ ((mR +c realCOneT) *c c) :=
        realCScaleNatEqMul (natSucT M) c ⟫ binCong realCMul eqM1 (Protop.Proof.refl c)
      let eqRearr : ((realCOneT +c realCScaleNatT (natSucT M) c) *c realCPow (realCOneT -c c) (natSucT M)) ≅
          (((realCOneT +c ((mR +c realCOneT) *c c)) *c (realCOneT -c c)) *c realCPow (realCOneT -c c) M) :=
        binCong realCMul (binCong realCAdd (Protop.Proof.refl _) eqScaleSuc) eqPowSuc ⟫
        realCPoly3 (realCOneT +c ((mR +c realCOneT) *c c)) (realCOneT -c c) (realCPow (realCOneT -c c) M)
          (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
      let eqSub : (invPred ∘ σ) ≅ ((realCOneT +c realCScaleNatT (natSucT M) c) *c realCPow (realCOneT -c c) (natSucT M) ≤c realCOneT) :=
        realCLeSubst σ _ realCOneT ⟫
        realCLeCong
          (binComp realCMul σ _ _ ⟫ binCong realCMul
            (binComp realCAdd σ _ _ ⟫ binCong realCAdd (realCOneSubst σ) (realCScaleNatSubst σ M c ⟫ realCScaleNatCong hMS hcS))
            (realCPowSubst σ _ M ⟫ realCPowCong (binComp realCAdd σ realCOneT (realCNegT c) ⟫ binCong realCAdd (realCOneSubst σ) (Protop.Proof.ass realCNeg c σ ⟫ Proof.compCongR realCNeg hcS)) hMS))
          (realCOneSubst σ)
      predCong (Protop.Proof.sym eqSub) (predCong (realCLeCong (Protop.Proof.sym eqRearr) (Protop.Proof.refl _)) hStepLe)
    let hInd := natInd invPred hz hs
    let eqAnt : (θ ∘ Mor.fst (Y := Ob.nat)) ≅ ((realCZeroT (Γ := ctx) ≤c c) ∧ₜ (c ≤c realCOneT)) :=
      andSubst Mor.fst _ _ ⟫
      andCong (realCLeSubst Mor.fst realCZeroT c0 ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.leftId Mor.fst))
        (realCLeSubst Mor.fst c0 realCOneT ⟫ realCLeCong (Protop.Proof.leftId Mor.fst) (realCOneSubst Mor.fst))
    impIntroValid (entailsCong eqAnt (Protop.Proof.refl invPred) hInd))
  (by exact impIntroValid_extEq _)

private theorem realCBernoulliUniv_isPure : realCBernoulliUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCScaleNat_isPure; have _ := realCPowMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLeOp_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have ⟨_, _⟩ := realCScaleNatLaws_isPure; have _ := @realCScaleNatEqMul_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCPowZero_isPure
  have _ := @realCPowSuc_isPure; have _ := @realCPowNonneg_isPure
  have hCtx : (ℝ_C ×ₜ Ob.nat).isPure = Bool.true := by prove_pure
  have _ := @realCOfNatAdd_cong_isPure; have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure hCtx
  have _ := @realCOfNatLeIff_isPure; have _ := @natZeroLtSuc_isPure; have _ := @realCSubLeSelf_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeRefl_isPure
  have _ := @realCLeTrans_isPure; have _ := @realCOneSubst_isPure; have _ := @realCZeroSubst_isPure
  have _ := @natInd_isPure
  have _ := @realCSubNonnegIff_isPure; have _ := @realCSqNonneg_isPure
  have _ := @realCMulNonneg_isPure; have _ := @realCMulLeMonoR_isPure
  have _ := @rAddZeroR_cong_isPure
  dsimp only [realCBernoulliUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCBernoulli {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ ℝ_C}
    (hc0 : θ ⊢ₜ (realCZeroT ≤c c)) (hc1 : θ ⊢ₜ (c ≤c realCOneT)) (M : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((realCOneT +c realCScaleNatT M c) *c realCPow (realCOneT -c c) M) ≤c realCOneT) :=
  let σ : Γ ⟶ (ℝ_C ×ₜ Ob.nat) := Mor.pair c M
  let hcS : (Mor.fst (X := ℝ_C) (Y := Ob.nat) ∘ σ) ≅ c := Protop.Proof.pair1 c M
  let hMS : (Mor.snd (X := ℝ_C) (Y := Ob.nat) ∘ σ) ≅ M := Protop.Proof.pair2 c M
  let eqSub := impSubst σ _ _ ⟫ impCong
    (andSubst σ _ _ ⟫ andCong
      (realCLeSubst σ realCZeroT Mor.fst ⟫ realCLeCong (realCZeroSubst σ) hcS)
      (realCLeSubst σ Mor.fst realCOneT ⟫ realCLeCong hcS (realCOneSubst σ)))
    (realCLeSubst σ _ realCOneT ⟫ realCLeCong
      (binComp realCMul σ _ _ ⟫ binCong realCMul
        (binComp realCAdd σ _ _ ⟫ binCong realCAdd (realCOneSubst σ) (realCScaleNatSubst σ Mor.snd Mor.fst ⟫ realCScaleNatCong hMS hcS))
        (realCPowSubst σ _ Mor.snd ⟫ realCPowCong (binComp realCAdd σ realCOneT (realCNegT Mor.fst) ⟫
          binCong realCAdd (realCOneSubst σ) (Protop.Proof.ass realCNeg Mor.fst σ ⟫ Proof.compCongR realCNeg hcS)) hMS))
      (realCOneSubst σ))
  impElim (entailsOfValid θ (validCong eqSub (validSubst σ realCBernoulliUniv))) (andIntro hc0 hc1)

theorem realCBernoulli_isPure {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ ℝ_C}
    {hc0 : θ ⊢ₜ (realCZeroT ≤c c)} {hc1 : θ ⊢ₜ (c ≤c realCOneT)} {M : Γ ⟶ Ob.nat}
    (h1 : hc0.isPure = Bool.true) (h2 : hc1.isPure = Bool.true) (hM : M.isPure = Bool.true) :
    (realCBernoulli hc0 hc1 M).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := h2; have _ := hM; have _ := realCBernoulliUniv_isPure
  have ⟨_, _⟩ := realCScaleNatLaws_isPure
  have _ := realCOb_isPure; have _ := realCScaleNat_isPure; have _ := realCPowMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLeOp_isPure
  prove_pure

def complexOneApartZero {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (complexOneT #ℂ complexZeroT) :=
  orIntro1Ctx
    (orIntro2Ctx
      (predCong (realCLtCong (Protop.Proof.sym complexReZero) (Protop.Proof.sym complexReOne))
        (realCZeroLtOne θ)))

theorem complexOneApartZero_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (complexOneApartZero θ).isPure = Bool.true := by
  have _ := hθ; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, hO, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := @realCZeroLtOne_isPure
  prove_pure

private def realCHalfEqMulHalf {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    realCHalfT x ≅ (realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1)) *c x) :=
  Protop.Proof.ass realCMul (Mor.pair (realCOfRat (ratPow2InvT (Γ := ℝ_C) (natNumT 1))) Mor.id) x ⟫
  Proof.compCongR realCMul
    (Protop.Proof.pairComp _ Mor.id x ⟫
     Protop.Proof.pairCong
       (realCOfRatSubst x (ratPow2InvT (natNumT 1)) ⟫
        Proof.compCongR realCOfRatMor (ratPow2InvSubst x (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 x)))
       (Protop.Proof.leftId x))

private theorem realCHalfEqMulHalf_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfEqMulHalf x).isPure = Bool.true := by
  have _ := hx; have _ := realCOb_isPure; have _ := realCMul_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def realCHalfDouble {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    realCHalfT (x +c x) ≅ x :=
  realCHalfEqMulHalf (x +c x) ⟫
  realCPoly2 (realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1))) x
    (.mul (.atom 0) (.add (.atom 1) (.atom 1)))
    (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
  binCong realCMul
    (realCOfRatAdd_cong (ratPow2InvT (natNumT 1)) (ratPow2InvT (natNumT 1)) ⟫
     Proof.compCongR realCOfRatMor ratHalfAddHalf_cong ⟫
     Protop.Proof.sym realCOne_eq_ofRat)
    (Protop.Proof.refl x) ⟫
  realCPoly1 x (.mul .one (.atom 0)) (.atom 0) rfl

private theorem realCHalfDouble_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfDouble x).isPure = Bool.true := by
  have _ := hx; have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCRingOps_isPure
  have _ := @realCHalfEqMulHalf_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @ratHalfAddHalf_cong_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure
  prove_pure

private def realCMulHalfOne {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    (x *c realCHalfT (realCOneT (Γ := Γ))) ≅ realCHalfT x :=
  binCong realCMul (Protop.Proof.refl x) (realCHalfEqMulHalf realCOneT) ⟫
  realCPoly2 (realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1))) x
    (.mul (.atom 1) (.mul (.atom 0) .one)) (.mul (.atom 0) (.atom 1)) rfl ⟫
  Protop.Proof.sym (realCHalfEqMulHalf x)

private theorem realCMulHalfOne_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCMulHalfOne x).isPure = Bool.true := by
  have _ := hx; have _ := realCOb_isPure; have _ := realCOneUniv_isPure; have _ := realCMul_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCRingOps_isPure
  have _ := @realCHalfEqMulHalf_isPure; have _ := @realCPoly2_isPure
  prove_pure

def complexAbsOneAddLe {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hRe : θ ⊢ₜ (complexRe z ≤c realCNegT (realCHalfT (complexAbs z))))
    (hAbs : θ ⊢ₜ (complexAbs z ≤c realCHalfT realCOneT)) :
    θ ⊢ₜ (complexAbs (complexOneT +ℂ z) ≤c (realCOneT -c realCHalfT (realCHalfT (complexAbs z)))) :=
  let a := complexRe z; let b := complexIm z; let r := complexAbs z
  let h := realCHalfT r; let q := realCHalfT h
  let w := complexOneT +ℂ z
  let y := realCOneT -c q
  let hrNN : θ ⊢ₜ (realCZeroT ≤c r) := complexAbsNonneg θ z
  let hHNN : θ ⊢ₜ (realCZeroT ≤c h) := realCHalfNonneg hrNN
  let hQNN : θ ⊢ₜ (realCZeroT ≤c q) := realCHalfNonneg hHNN
  let hQLeH : θ ⊢ₜ (q ≤c h) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps q) (realCHalfAddHalf h)) (realCAddLeMonoL q hQNN)
  let hHLeR : θ ⊢ₜ (h ≤c r) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps h) (realCHalfAddHalf r)) (realCAddLeMonoL h hHNN)
  let h0LeHalf1 : θ ⊢ₜ (realCZeroT ≤c realCHalfT (realCOneT (Γ := Γ))) :=
    realCHalfNonneg (realCLeOfLt (realCZeroLtOne θ))
  let hHalf1Le1 : θ ⊢ₜ (realCHalfT (realCOneT (Γ := Γ)) ≤c realCOneT) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps _) (realCHalfAddHalf realCOneT))
      (realCAddLeMonoL (realCHalfT realCOneT) h0LeHalf1)
  let hQLe1 : θ ⊢ₜ (q ≤c realCOneT) :=
    realCLeTrans hQLeH (realCLeTrans hHLeR (realCLeTrans hAbs hHalf1Le1))
  let hYNN : θ ⊢ₜ (realCZeroT ≤c y) := iffValidFwd (realCSubNonnegIff q realCOneT) hQLe1
  let hWSqEq : θ ⊢ₜ ((complexAbs w *c complexAbs w) =ₜ ((realCOneT +c (a +c a)) +c (r *c r))) :=
    let eqN : complexNormSq w ≅ ((realCOneT +c (a +c a)) +c ((a *c a) +c (b *c b))) :=
      complexNormSqDef_cong w ⟫
      binCong realCAdd
        (binCong realCMul (complexReAdd complexOneT z ⟫ binCong realCAdd complexReOne (Protop.Proof.refl a))
                          (complexReAdd complexOneT z ⟫ binCong realCAdd complexReOne (Protop.Proof.refl a)))
        (binCong realCMul (complexImAdd complexOneT z ⟫ binCong realCAdd complexImOne (Protop.Proof.refl b) ⟫
                            rAddZeroL_cong realCRingOps b)
                          (complexImAdd complexOneT z ⟫ binCong realCAdd complexImOne (Protop.Proof.refl b) ⟫
                            rAddZeroL_cong realCRingOps b)) ⟫
      realCPoly2 a b
        (.add (.mul (.add .one (.atom 0)) (.add .one (.atom 0))) (.mul (.atom 1) (.atom 1)))
        (.add (.add .one (.add (.atom 0) (.atom 0))) (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))) rfl
    eqTrans (complexAbsSq (θ := θ) w)
      (eqTrans (entailsOfValid θ (eqOfProof eqN))
        (eqBinCong realCAdd (eqReflEntails θ (realCOneT +c (a +c a)))
          (eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexNormSqDef_cong z)))) (eqSymm (complexAbsSq (θ := θ) z)))))
  let hTwoALe : θ ⊢ₜ ((a +c a) ≤c realCNegT r) :=
    predCong (realCLeCong (Protop.Proof.refl _)
      (realCPoly1 h (.add (.neg (.atom 0)) (.neg (.atom 0))) (.neg (.add (.atom 0) (.atom 0))) rfl ⟫
       Proof.compCongR realCNeg (realCHalfAddHalf r)))
      (realCAddLeMono hRe hRe)
  let hRSqLe : θ ⊢ₜ ((r *c r) ≤c h) :=
    predCong (realCLeCong (Protop.Proof.refl _) (realCMulHalfOne r)) (realCMulLeMonoL hrNN hAbs)
  let hSumLe : θ ⊢ₜ (((realCOneT +c (a +c a)) +c (r *c r)) ≤c ((realCOneT -c r) +c h)) :=
    realCAddLeMono (realCAddLeMonoL realCOneT hTwoALe) hRSqLe
  let eqRHSMid : ((realCOneT -c r) +c h) ≅ (realCOneT -c h) :=
    binCong realCAdd (binCong realCAdd (Protop.Proof.refl _) (Proof.compCongR realCNeg (Protop.Proof.sym (realCHalfAddHalf r)))) (Protop.Proof.refl _) ⟫
    realCPoly1 h (.add (.sub .one (.add (.atom 0) (.atom 0))) (.atom 0)) (.sub .one (.atom 0)) rfl
  let eqYSq : (realCOneT -c h) ≅ ((y *c y) -c (q *c q)) :=
    binCong realCAdd (Protop.Proof.refl _) (Proof.compCongR realCNeg (Protop.Proof.sym (realCHalfAddHalf h))) ⟫
    realCPoly1 q (.sub .one (.add (.atom 0) (.atom 0)))
      (.sub (.mul (.sub .one (.atom 0)) (.sub .one (.atom 0))) (.mul (.atom 0) (.atom 0))) rfl
  let hMidLeYSq : θ ⊢ₜ ((realCOneT -c h) ≤c (y *c y)) :=
    predCong (realCLeCong (Protop.Proof.sym eqYSq) (Protop.Proof.refl _))
      (realCSubLeSelf (y *c y) (q *c q) (realCSqNonneg θ q))
  let hSqLe : θ ⊢ₜ ((complexAbs w *c complexAbs w) ≤c (y *c y)) :=
    realCLeEqL (eqSymm hWSqEq)
      (realCLeTrans (predCong (realCLeCong (Protop.Proof.refl _) eqRHSMid) hSumLe) hMidLeYSq)
  realCLeOfSqLeNonneg hYNN hSqLe

theorem complexAbsOneAddLe_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {hRe : θ ⊢ₜ (complexRe z ≤c realCNegT (realCHalfT (complexAbs z)))}
    {hAbs : θ ⊢ₜ (complexAbs z ≤c realCHalfT realCOneT)}
    (h1 : hRe.isPure = Bool.true) (h2 : hAbs.isPure = Bool.true) :
    (complexAbsOneAddLe hRe hAbs).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := realCOb_isPure; have _ := complexOb_isPure
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, hCA, _, _⟩ := complexOps_isPure
  have _ := complexAbsMor_isPure; have _ := realCHalfMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure
  have _ := realCOneUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure
  have _ := @realCAddLtMonoR_isPure; have _ := @realCSubNonnegIff_isPure
  have _ := @realCSqNonneg_isPure; have _ := @realCMulLeMonoR_isPure
  have _ := @realCHalfAddHalf_isPure; have _ := @realCHalfNonneg_isPure
  have _ := @realCMulHalfOne_isPure; have _ := @realCSubLeSelf_isPure; have _ := @realCZeroLtOne_isPure
  have _ := @complexAbsNonneg_isPure; have _ := @complexAbsSq_isPure; have _ := @complexNormSqLaws_isPure
  have _ := @realCLeOfSqLeNonneg_isPure; have _ := @realCEqTransports_isPure
  have _ := @realCAddLeMono_isPure; have ⟨hAddLeL, _⟩ := realCAddLeMonoLR_isPure; have _ := @hAddLeL
  have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @realCLeTrans_isPure; have _ := h2
  prove_pure

-- ============================================================
-- 1. Dyadic Roots of Unity (`rootOfUnityPow2`) & 4-Direction Lemma (`complexUnitDir`)
-- ============================================================

/-- Closed-form square-root endomorphism on the slit plane `ℂ \ (-∞, 0]`. -/
def slitSqrtEndo : ComplexSlit ⟶ ComplexSlit :=
  compLift isComplexSlit complexSlitSqrt
    (validCong (Protop.Proof.sym (isComplexSlit_subst_loc complexSlitSqrt))
      (complexSlitOfRealPos complexSlitSqrt complexSlitSqrtRePos))

theorem slitSqrtEndo_isPure : slitSqrtEndo.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure
  have _ := complexSlitSqrt_isPure
  have _ := complexSlitSqrtRePos_isPure
  have _ := complexSlitOfRealPos_isPure complexSlitSqrt_isPure complexSlitSqrtRePos_isPure
  have _ := @isComplexSlit_subst_loc_isPure
  prove_pure

def slitSqrtEndoSpec : (complexSlitInc ∘ slitSqrtEndo) ≅ complexSlitSqrt :=
  compLiftComm isComplexSlit complexSlitSqrt
    (validCong (Protop.Proof.sym (isComplexSlit_subst_loc complexSlitSqrt))
      (complexSlitOfRealPos complexSlitSqrt complexSlitSqrtRePos))

theorem slitSqrtEndoSpec_isPure : slitSqrtEndoSpec.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure
  have _ := complexSlitSqrt_isPure
  have _ := complexSlitOfRealPos_isPure complexSlitSqrt_isPure complexSlitSqrtRePos_isPure
  have _ := @isComplexSlit_subst_loc_isPure
  prove_pure

/-- Direct `CauchySeq` positivity `0 <c 1` without routing through `DedekindReal`. -/
private def hOnePosDirect : Valid (realCZeroT (Γ := Ob.top) <c realCOneT) :=
  let θ := tt (Γ := Ob.top)
  let n2 := natNumT (Γ := Ob.top) 2
  let s0 := realCOfRatSeqMor ∘ ratZeroT (Γ := Ob.top)
  let s1 := realCOfRatSeqMor ∘ ratOneT (Γ := Ob.top)
  let e := ratPow2InvT (Γ := Ob.top) n2
  let hPos2 := ratPow2InvPos θ n2
  let h1 : θ ⊢ₜ (e <ᵣ (e +ᵣ e)) :=
    predCong (ratLtCong (ratAddZeroR_cong e) (Protop.Proof.refl _)) (ratAddLtMonoR e hPos2)
  let h2 : θ ⊢ₜ (((e +ᵣ e) +ᵣ e) <ᵣ ((e +ᵣ e) +ᵣ (e +ᵣ e))) := ratAddLtMonoR (e +ᵣ e) h1
  let eqE2 : (e +ᵣ e) ≅ ratPow2InvT (natNumT 1) :=
    binCong ratAdd (ratPow2InvCong (natNumSucc_cong 1)) (ratPow2InvCong (natNumSucc_cong 1)) ⟫
    ratPow2InvHalf_cong (natNumT 1)
  let eq4E : ((e +ᵣ e) +ᵣ (e +ᵣ e)) ≅ ratOneT :=
    binCong ratAdd eqE2 eqE2 ⟫
    binCong ratAdd (ratPow2InvCong (natNumSucc_cong 0)) (ratPow2InvCong (natNumSucc_cong 0)) ⟫
    ratPow2InvHalf_cong natZeroT ⟫
    ratPow2InvZero_cong
  let eqAt :
      ((cauchyAt s0 n2 +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ cauchyAt s1 n2) ≅
      (((e +ᵣ e) +ᵣ e) <ᵣ ((e +ᵣ e) +ᵣ (e +ᵣ e))) :=
    ratLtCong
      (binCong ratAdd (realCOfRatSeqAt_cong ratZeroT n2) (Protop.Proof.refl _) ⟫
       ratAddZeroL_cong _ ⟫
       ratPoly1 e (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.add (.add (.atom 0) (.atom 0)) (.atom 0)) rfl)
      (realCOfRatSeqAt_cong ratOneT n2 ⟫ Protop.Proof.sym eq4E)
  let hCauchy := cauchyLtRelIntro n2 (predCong (Protop.Proof.sym eqAt) h2)
  let eqPred : (cauchyLtRel ∘ Mor.pair s0 s1) ≅ (realCZeroT (Γ := Ob.top) <c realCOneT) :=
    Protop.Proof.sym (realCLtProj_cong s0 s1) ⟫
    realCLtCong (Protop.Proof.sym (realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT))
      (Protop.Proof.sym (realCOne_eq_ofRat ⟫ realCOfRatAsProj ratOneT))
  validOfTt (predCong eqPred hCauchy)

private theorem hOnePosDirect_isPure : hOnePosDirect.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := cauchySeq_isPure; have _ := realCOfRatSeqMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure; have _ := cauchyLtRel_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvZero_cong_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @cauchyLtRelIntro_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOne_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  prove_pure

/-- Imaginary unit `i` lifted into the slit plane `ComplexSlit`. -/
def complexISlit : Ob.top ⟶ ComplexSlit :=
  let eqI : complexIUniv ≅ complexIT (Γ := Ob.top) :=
    Protop.Proof.sym (Protop.Proof.rightId complexIUniv) ⟫
    Proof.compCongR complexIUniv (Protop.Proof.term Mor.id (Mor.bang Ob.top))
  let hApart : Valid (complexIm complexIUniv #c realCZeroT) :=
    orIntro2Valid (validCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Proof.compCongR Mor.snd eqI ⟫ complexImI))) hOnePosDirect)
  compLift isComplexSlit complexIUniv
    (validCong (Protop.Proof.sym (isComplexSlit_subst_loc complexIUniv))
      (complexSlitOfImApart complexIUniv hApart))

theorem complexISlit_isPure : complexISlit.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := hOnePosDirect_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := @complexSlitOfImApart_isPure; have _ := @isComplexSlit_subst_loc_isPure
  prove_pure

def complexISlitSpec : (complexSlitInc ∘ complexISlit) ≅ complexIUniv :=
  let eqI : complexIUniv ≅ complexIT (Γ := Ob.top) :=
    Protop.Proof.sym (Protop.Proof.rightId complexIUniv) ⟫
    Proof.compCongR complexIUniv (Protop.Proof.term Mor.id (Mor.bang Ob.top))
  let hApart : Valid (complexIm complexIUniv #c realCZeroT) :=
    orIntro2Valid (validCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Proof.compCongR Mor.snd eqI ⟫ complexImI))) hOnePosDirect)
  compLiftComm isComplexSlit complexIUniv
    (validCong (Protop.Proof.sym (isComplexSlit_subst_loc complexIUniv))
      (complexSlitOfImApart complexIUniv hApart))

theorem complexISlitSpec_isPure : complexISlitSpec.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := hOnePosDirect_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := @complexSlitOfImApart_isPure; have _ := @isComplexSlit_subst_loc_isPure
  prove_pure

/-- `rootOfUnitySlit a` produces `ζ_a` in `ComplexSlit` with `ζ_0 = i` and `ζ_{a+1}^2 = ζ_a`. -/
def rootOfUnitySlit : Ob.nat ⟶ ComplexSlit :=
  Mor.natRec complexISlit slitSqrtEndo

theorem rootOfUnitySlit_isPure : rootOfUnitySlit.isPure = Bool.true := by
  have _ := complexISlit_isPure; have _ := slitSqrtEndo_isPure; prove_pure

def rootOfUnityPow2Mor : Ob.nat ⟶ ℂ :=
  complexSlitInc ∘ rootOfUnitySlit

theorem rootOfUnityPow2Mor_isPure : rootOfUnityPow2Mor.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := rootOfUnitySlit_isPure; prove_pure

def rootOfUnityPow2 {Γ : Ob} (a : Γ ⟶ Ob.nat) : Γ ⟶ ℂ :=
  rootOfUnityPow2Mor ∘ a

theorem rootOfUnityPow2_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (rootOfUnityPow2 a).isPure = Bool.true := by
  have _ := ha; have _ := rootOfUnityPow2Mor_isPure; prove_pure

def rootOfUnityPow2Zero {Γ : Ob} :
    rootOfUnityPow2 (natZeroT (Γ := Γ)) ≅ complexIT :=
  Protop.Proof.ass complexSlitInc rootOfUnitySlit natZeroT ⟫
  Proof.compCongR complexSlitInc
    (Protop.Proof.sym (Protop.Proof.ass rootOfUnitySlit Mor.zero (Mor.bang Γ)) ⟫
     Proof.compCongL (Protop.Proof.recZ complexISlit slitSqrtEndo) (Mor.bang Γ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass complexSlitInc complexISlit (Mor.bang Γ)) ⟫
  Proof.compCongL complexISlitSpec (Mor.bang Γ)

theorem rootOfUnityPow2Zero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (rootOfUnityPow2Zero (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ; have ⟨_, _, _⟩ := complexSlitDefs_isPure
  have _ := complexISlit_isPure; have _ := complexISlitSpec_isPure
  have _ := slitSqrtEndo_isPure; have _ := rootOfUnitySlit_isPure
  prove_pure

def rootOfUnityPow2Suc {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    (rootOfUnityPow2 (natSucT a) *ℂ rootOfUnityPow2 (natSucT a)) ≅ rootOfUnityPow2 a :=
  let u : Γ ⟶ ComplexSlit := rootOfUnitySlit ∘ a
  let eqStep : rootOfUnityPow2 (natSucT a) ≅ (complexSlitSqrt ∘ u) :=
    Protop.Proof.ass complexSlitInc rootOfUnitySlit (natSucT a) ⟫
    Proof.compCongR complexSlitInc
      (Protop.Proof.sym (Protop.Proof.ass rootOfUnitySlit Mor.suc a) ⟫
       Proof.compCongL (Protop.Proof.recS complexISlit slitSqrtEndo) a ⟫
       Protop.Proof.ass slitSqrtEndo rootOfUnitySlit a) ⟫
    Protop.Proof.sym (Protop.Proof.ass complexSlitInc slitSqrtEndo u) ⟫
    Proof.compCongL slitSqrtEndoSpec u
  let hSqValid : Valid (((complexSlitSqrt *ℂ complexSlitSqrt) ∘ u) =ₜ (complexSlitInc ∘ u)) :=
    validCong (eqSubstMap u (complexSlitSqrt *ℂ complexSlitSqrt) complexSlitInc) (validSubst u complexSlitSqrtSpec)
  let hEq : ((complexSlitSqrt ∘ u) *ℂ (complexSlitSqrt ∘ u)) ≅ (complexSlitInc ∘ u) :=
    Protop.Proof.sym (binComp complexMul u complexSlitSqrt complexSlitSqrt) ⟫ proofOfEq hSqValid
  binCong complexMul eqStep eqStep ⟫ hEq ⟫ Protop.Proof.sym (Protop.Proof.ass complexSlitInc rootOfUnitySlit a)

theorem rootOfUnityPow2Suc_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (rootOfUnityPow2Suc a).isPure = Bool.true := by
  have _ := ha; have ⟨_, _, _⟩ := complexSlitDefs_isPure
  have _ := complexISlit_isPure; have _ := slitSqrtEndo_isPure; have _ := slitSqrtEndoSpec_isPure
  have _ := rootOfUnitySlit_isPure; have _ := complexSlitSqrt_isPure; have _ := complexSlitSqrtSpec_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure
  prove_pure

def rootOfUnityPow2Pow {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (complexPow (rootOfUnityPow2 a) (natPow2T a) =ₜ complexIT) :=
  let φ : Pred Ob.nat := complexPow (rootOfUnityPow2 Mor.id) (natPow2T Mor.id) =ₜ complexIT
  let hz : Valid (φ ∘ Mor.zero) :=
    let σ := Mor.zero
    let eqZ : (Mor.zero : Ob.top ⟶ Ob.nat) ≅ natZeroT :=
      Protop.Proof.sym (Protop.Proof.rightId Mor.zero) ⟫
      Proof.compCongR Mor.zero (Protop.Proof.term Mor.id (Mor.bang Ob.top))
    let eqP := eqSubstMap σ _ complexIT ⟫ eqCongTerm
      (complexPowSubst σ _ _ ⟫
       complexPowCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id σ ⟫ Proof.compCongR rootOfUnityPow2Mor (Protop.Proof.leftId σ ⟫ eqZ) ⟫
         rootOfUnityPow2Zero)
         (Protop.Proof.ass pow2 Mor.id σ ⟫ Proof.compCongR pow2 (Protop.Proof.leftId σ ⟫ eqZ) ⟫
          pow2Zero_cong) ⟫
       complexPowOne complexIT)
      (complexISubst σ)
    validCong (Protop.Proof.sym eqP) (eqRefl (complexIT (Γ := Ob.top)))
  let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
    let p : Ob.nat ⟶ Ob.nat := Mor.id
    let lhs := rootOfUnityPow2 (natSucT p)
    let eqStep : complexPow lhs (natPow2T (natSucT p)) ≅
        complexPow (rootOfUnityPow2 p) (natPow2T p) :=
      complexPowCong (Protop.Proof.refl lhs) (pow2SucMul_cong p) ⟫
      complexPowMul lhs (natNumT 2) (natPow2T p) ⟫
      complexPowCong
        (complexPowCong (Protop.Proof.refl lhs) (natNumSucc_cong 1) ⟫
         complexPowSuc lhs (natNumT 1) ⟫
         binCong complexMul (Protop.Proof.refl lhs) (complexPowOne lhs) ⟫
         rootOfUnityPow2Suc p)
        (Protop.Proof.refl (natPow2T p))
    let eqS : (Mor.id ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
      Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
    let eqP : (φ ∘ Mor.suc) ≅ (complexPow lhs (natPow2T (natSucT p)) =ₜ complexIT) :=
      eqSubstMap Mor.suc _ complexIT ⟫ eqCongTerm
        (complexPowSubst Mor.suc _ _ ⟫
         complexPowCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id Mor.suc ⟫ Proof.compCongR rootOfUnityPow2Mor eqS)
           (Protop.Proof.ass pow2 Mor.id Mor.suc ⟫ Proof.compCongR pow2 eqS))
        (complexISubst Mor.suc)
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqP)
      (eqTrans (entailsOfValid φ (eqOfProof eqStep)) (entailsRefl φ))
  let hAll := natIndClosed hz hs
  let eqSub : (φ ∘ a) ≅ (complexPow (rootOfUnityPow2 a) (natPow2T a) =ₜ complexIT) :=
    eqSubstMap a _ complexIT ⟫ eqCongTerm
      (complexPowSubst a _ _ ⟫
       complexPowCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id a ⟫ Proof.compCongR rootOfUnityPow2Mor (Protop.Proof.leftId a))
         (Protop.Proof.ass pow2 Mor.id a ⟫ Proof.compCongR pow2 (Protop.Proof.leftId a)))
      (complexISubst a)
  entailsOfValid θ (validCong eqSub (validSubst a hAll))

theorem rootOfUnityPow2Pow_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rootOfUnityPow2Pow θ a).isPure = Bool.true := by
  have _ := hθ; have _ := ha
  have _ := complexOb_isPure; have _ := rootOfUnityPow2Mor_isPure; have _ := complexPowMor_isPure
  have _ := pow2_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := @rootOfUnityPow2Zero_isPure; have _ := @rootOfUnityPow2Suc_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2SucMul_cong_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowOne_isPure
  have _ := @complexPowSuc_isPure; have _ := @complexPowMul_isPure; have _ := @natIndClosed_isPure
  prove_pure

def rootOfUnityPow2Abs {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (complexAbs (rootOfUnityPow2 a) =ₜ realCOneT) :=
  let φ : Pred Ob.nat := complexAbs (rootOfUnityPow2 Mor.id) =ₜ realCOneT
  let hz : Valid (φ ∘ Mor.zero) :=
    let eqZ : (Mor.zero : Ob.top ⟶ Ob.nat) ≅ natZeroT :=
      Protop.Proof.sym (Protop.Proof.rightId Mor.zero) ⟫
      Proof.compCongR Mor.zero (Protop.Proof.term Mor.id (Mor.bang Ob.top))
    let eqP := eqSubstMap Mor.zero _ realCOneT ⟫ eqCongTerm
      (complexAbsSubst Mor.zero _ ⟫
       complexAbsCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id Mor.zero ⟫ Proof.compCongR rootOfUnityPow2Mor
         (Protop.Proof.leftId Mor.zero ⟫ eqZ) ⟫ rootOfUnityPow2Zero))
      (realCOneSubst Mor.zero)
    validCong (Protop.Proof.sym eqP) (validOfTt (complexAbsI tt))
  let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
    let p : Ob.nat ⟶ Ob.nat := Mor.id
    let z1 := rootOfUnityPow2 (natSucT p)
    let r1 := complexAbs z1
    let hSq1 : φ ⊢ₜ ((r1 *c r1) =ₜ realCOneT) :=
      eqTrans (eqSymm (complexAbsMul φ z1 z1))
        (eqTrans (entailsOfValid φ (eqOfProof (complexAbsCong (rootOfUnityPow2Suc p)))) (entailsRefl φ))
    let hUq1 := realCSqrtUnique (complexAbsNonneg φ z1) hSq1
    let hUq2 := realCSqrtUnique (realCLeOfLt (realCZeroLtOne φ))
      (entailsOfValid φ (eqOfProof (realCPoly1 (realCOneT (Γ := Ob.nat)) (.mul .one .one) .one rfl)))
    let eqS : (Mor.id ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
      Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
    let eqP := eqSubstMap Mor.suc _ realCOneT ⟫ eqCongTerm
      (complexAbsSubst Mor.suc _ ⟫
       complexAbsCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id Mor.suc ⟫ Proof.compCongR rootOfUnityPow2Mor eqS))
      (realCOneSubst Mor.suc)
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqP) (eqTrans hUq1 (eqSymm hUq2))
  let hAll := natIndClosed hz hs
  let eqSub := eqSubstMap a _ realCOneT ⟫ eqCongTerm
    (complexAbsSubst a _ ⟫ complexAbsCong (Protop.Proof.ass rootOfUnityPow2Mor Mor.id a ⟫ Proof.compCongR rootOfUnityPow2Mor (Protop.Proof.leftId a)))
    (realCOneSubst a)
  entailsOfValid θ (validCong eqSub (validSubst a hAll))

theorem rootOfUnityPow2Abs_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rootOfUnityPow2Abs θ a).isPure = Bool.true := by
  have _ := hθ; have _ := ha
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := rootOfUnityPow2Mor_isPure
  have _ := complexAbsMor_isPure; have _ := realCOneUniv_isPure; have _ := realCMul_isPure; have _ := realCSqrt_isPure
  have _ := @rootOfUnityPow2Zero_isPure; have _ := @rootOfUnityPow2Suc_isPure
  have _ := @complexAbsI_isPure; have _ := @complexAbsMul_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCSqrtUnique_isPure; have _ := @realCZeroLtOne_isPure; have _ := @realCPoly1_isPure; have _ := realCRingOps_isPure
  have _ := @natIndClosed_isPure
  prove_pure

private def complexSlitPow2Curried : Ob.nat ⟶ (ComplexSlit ^ₜ ComplexSlit) :=
  Mor.natRec (Mor.curry Mor.snd) (Mor.curry (slitSqrtEndo ∘ Mor.eval))

private theorem complexSlitPow2Curried_isPure : complexSlitPow2Curried.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := slitSqrtEndo_isPure; prove_pure

def complexSlitPow2RootMor : (Ob.nat ×ₜ ComplexSlit) ⟶ ℂ :=
  complexSlitInc ∘ (Mor.eval ∘ Mor.pair (complexSlitPow2Curried ∘ Mor.fst) Mor.snd)

theorem complexSlitPow2RootMor_isPure : complexSlitPow2RootMor.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitPow2Curried_isPure; prove_pure

def complexSlitPow2Root {Γ : Ob} (m : Γ ⟶ Ob.nat) (z : Γ ⟶ ComplexSlit) : Γ ⟶ ℂ :=
  complexSlitPow2RootMor ∘ Mor.pair m z

theorem complexSlitPow2Root_isPure {Γ : Ob} {m : Γ ⟶ Ob.nat} {z : Γ ⟶ ComplexSlit}
    (hm : m.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexSlitPow2Root m z).isPure = Bool.true := by
  have _ := hm; have _ := hz; have _ := complexSlitPow2RootMor_isPure; prove_pure

def complexSlitPow2RootZero {Γ : Ob} (z : Γ ⟶ ComplexSlit) :
    complexSlitPow2Root (natZeroT (Γ := Γ)) z ≅ (complexSlitInc ∘ z) :=
  Protop.Proof.ass complexSlitInc _ (Mor.pair natZeroT z) ⟫
  Proof.compCongR complexSlitInc
    (Protop.Proof.ass Mor.eval _ (Mor.pair natZeroT z) ⟫
     Proof.compCongR Mor.eval
       (Protop.Proof.pairComp (complexSlitPow2Curried ∘ Mor.fst) Mor.snd (Mor.pair natZeroT z) ⟫
        Protop.Proof.pairCong
          (Protop.Proof.ass complexSlitPow2Curried Mor.fst (Mor.pair natZeroT z) ⟫
           Proof.compCongR complexSlitPow2Curried (Protop.Proof.pair1 natZeroT z) ⟫
           Protop.Proof.sym (Protop.Proof.ass complexSlitPow2Curried Mor.zero (Mor.bang Γ)) ⟫
           Proof.compCongL (Protop.Proof.recZ (Mor.curry Mor.snd) (Mor.curry (slitSqrtEndo ∘ Mor.eval))) (Mor.bang Γ))
          (Protop.Proof.pair2 natZeroT z)) ⟫
     Protop.Proof.betaExp Mor.snd (Mor.bang Γ) z ⟫
     Protop.Proof.pair2 (Mor.bang Γ) z)

def complexSlitPow2RootSuc {Γ : Ob} (m : Γ ⟶ Ob.nat) (z : Γ ⟶ ComplexSlit) :
    (complexSlitPow2Root (natSucT m) z *ℂ complexSlitPow2Root (natSucT m) z) ≅ complexSlitPow2Root m z :=
  let u : Γ ⟶ ComplexSlit := Mor.eval ∘ Mor.pair (complexSlitPow2Curried ∘ m) z
  let eqStep : complexSlitPow2Root (natSucT m) z ≅ (complexSlitSqrt ∘ u) :=
    Protop.Proof.ass complexSlitInc _ (Mor.pair (natSucT m) z) ⟫
    Proof.compCongR complexSlitInc
      (Protop.Proof.ass Mor.eval _ (Mor.pair (natSucT m) z) ⟫
       Proof.compCongR Mor.eval
         (Protop.Proof.pairComp (complexSlitPow2Curried ∘ Mor.fst) Mor.snd (Mor.pair (natSucT m) z) ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass complexSlitPow2Curried Mor.fst (Mor.pair (natSucT m) z) ⟫
             Proof.compCongR complexSlitPow2Curried (Protop.Proof.pair1 (natSucT m) z) ⟫
             Protop.Proof.sym (Protop.Proof.ass complexSlitPow2Curried Mor.suc m) ⟫
             Proof.compCongL (Protop.Proof.recS (Mor.curry Mor.snd) (Mor.curry (slitSqrtEndo ∘ Mor.eval))) m ⟫
             Protop.Proof.ass (Mor.curry (slitSqrtEndo ∘ Mor.eval)) complexSlitPow2Curried m)
            (Protop.Proof.pair2 (natSucT m) z)) ⟫
       Protop.Proof.betaExp (slitSqrtEndo ∘ Mor.eval) (complexSlitPow2Curried ∘ m) z ⟫
       Protop.Proof.ass slitSqrtEndo Mor.eval (Mor.pair (complexSlitPow2Curried ∘ m) z)) ⟫
    Protop.Proof.sym (Protop.Proof.ass complexSlitInc slitSqrtEndo u) ⟫
    Proof.compCongL slitSqrtEndoSpec u
  let hSqValid : Valid (((complexSlitSqrt *ℂ complexSlitSqrt) ∘ u) =ₜ (complexSlitInc ∘ u)) :=
    validCong (eqSubstMap u (complexSlitSqrt *ℂ complexSlitSqrt) complexSlitInc) (validSubst u complexSlitSqrtSpec)
  let hEq : ((complexSlitSqrt ∘ u) *ℂ (complexSlitSqrt ∘ u)) ≅ (complexSlitInc ∘ u) :=
    Protop.Proof.sym (binComp complexMul u complexSlitSqrt complexSlitSqrt) ⟫ proofOfEq hSqValid
  let eqBack : complexSlitPow2Root m z ≅ (complexSlitInc ∘ u) :=
    Protop.Proof.ass complexSlitInc _ (Mor.pair m z) ⟫
    Proof.compCongR complexSlitInc
      (Protop.Proof.ass Mor.eval _ (Mor.pair m z) ⟫
       Proof.compCongR Mor.eval
         (Protop.Proof.pairComp (complexSlitPow2Curried ∘ Mor.fst) Mor.snd (Mor.pair m z) ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass complexSlitPow2Curried Mor.fst (Mor.pair m z) ⟫
             Proof.compCongR complexSlitPow2Curried (Protop.Proof.pair1 m z))
            (Protop.Proof.pair2 m z)))
  binCong complexMul eqStep eqStep ⟫ hEq ⟫ Protop.Proof.sym eqBack

theorem complexSlitPow2RootBeta_isPure :
    (∀ {Γ : Ob} {z : Γ ⟶ ComplexSlit}, z.isPure = Bool.true → (complexSlitPow2RootZero z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {m : Γ ⟶ Ob.nat} {z : Γ ⟶ ComplexSlit},
      m.isPure = Bool.true → z.isPure = Bool.true → (complexSlitPow2RootSuc m z).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitPow2Curried_isPure
  have _ := slitSqrtEndo_isPure; have _ := slitSqrtEndoSpec_isPure
  have _ := complexSlitSqrt_isPure; have _ := complexSlitSqrtSpec_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  exact ⟨fun hz => by prove_pure, fun hm hz => by prove_pure⟩

def complexSlitPow2RootSpec {Γ : Ob} (θ : Pred Γ) (m : Γ ⟶ Ob.nat) (z : Γ ⟶ ComplexSlit) :
    θ ⊢ₜ (complexPow (complexSlitPow2Root m z) (natPow2T m) =ₜ (complexSlitInc ∘ z)) :=
  let φ : Pred (ComplexSlit ×ₜ Ob.nat) :=
    complexPow (complexSlitPow2Root Mor.snd Mor.fst) (natPow2T Mor.snd) =ₜ (complexSlitInc ∘ Mor.fst)
  let hz : Valid (φ ∘ Mor.pair Mor.id (natZeroT (Γ := ComplexSlit))) :=
    let σ := Mor.pair Mor.id (natZeroT (Γ := ComplexSlit))
    let eqP := eqSubstMap σ _ _ ⟫ eqCongTerm
      (complexPowSubst σ _ _ ⟫
       complexPowCong
         (Protop.Proof.ass complexSlitPow2RootMor _ σ ⟫
          Proof.compCongR complexSlitPow2RootMor (Protop.Proof.pairComp Mor.snd Mor.fst σ ⟫
            Protop.Proof.pairCong (Protop.Proof.pair2 Mor.id natZeroT) (Protop.Proof.pair1 Mor.id natZeroT)) ⟫
          complexSlitPow2RootZero Mor.id)
         (Protop.Proof.ass pow2 Mor.snd σ ⟫ Proof.compCongR pow2 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ pow2Zero_cong) ⟫
       complexPowOne (complexSlitInc ∘ Mor.id))
      (Protop.Proof.ass complexSlitInc Mor.fst σ ⟫ Proof.compCongR complexSlitInc (Protop.Proof.pair1 Mor.id natZeroT))
    validCong (Protop.Proof.sym eqP) (eqRefl (complexSlitInc ∘ Mor.id))
  let hs : φ ⊢ₜ (φ ∘ (Mor.id (X := ComplexSlit) ×ₘ Mor.suc)) :=
    let σ := Mor.id (X := ComplexSlit) ×ₘ Mor.suc
    let z' := Mor.fst (X := ComplexSlit) (Y := Ob.nat)
    let m' := Mor.snd (X := ComplexSlit) (Y := Ob.nat)
    let lhs := complexSlitPow2Root (natSucT m') z'
    let eqStep : complexPow lhs (natPow2T (natSucT m')) ≅ complexPow (complexSlitPow2Root m' z') (natPow2T m') :=
      complexPowCong (Protop.Proof.refl lhs) (pow2SucMul_cong m') ⟫
      complexPowMul lhs (natNumT 2) (natPow2T m') ⟫
      complexPowCong
        (complexPowCong (Protop.Proof.refl lhs) (natNumSucc_cong 1) ⟫
         complexPowSuc lhs (natNumT 1) ⟫
         binCong complexMul (Protop.Proof.refl lhs) (complexPowOne lhs) ⟫
         complexSlitPow2RootSuc m' z')
        (Protop.Proof.refl (natPow2T m'))
    let eqP := eqSubstMap σ _ _ ⟫ eqCongTerm
      (complexPowSubst σ _ _ ⟫
       complexPowCong
         (Protop.Proof.ass complexSlitPow2RootMor _ σ ⟫
          Proof.compCongR complexSlitPow2RootMor (Protop.Proof.pairComp m' z' σ ⟫
            Protop.Proof.pairCong (Proof.sndProdMap Mor.id Mor.suc) (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId z')))
         (Protop.Proof.ass pow2 m' σ ⟫ Proof.compCongR pow2 (Proof.sndProdMap Mor.id Mor.suc)))
      (Protop.Proof.ass complexSlitInc z' σ ⟫ Proof.compCongR complexSlitInc (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId z'))
    entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqP)
      (eqTrans (entailsOfValid φ (eqOfProof eqStep)) (entailsRefl φ))
  let hAll := natIndValid hz hs
  let σ : Γ ⟶ (ComplexSlit ×ₜ Ob.nat) := Mor.pair z m
  let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
    (complexPowSubst σ _ _ ⟫
     complexPowCong
       (Protop.Proof.ass complexSlitPow2RootMor _ σ ⟫
        Proof.compCongR complexSlitPow2RootMor (Protop.Proof.pairComp Mor.snd Mor.fst σ ⟫
          Protop.Proof.pairCong (Protop.Proof.pair2 z m) (Protop.Proof.pair1 z m)))
       (Protop.Proof.ass pow2 Mor.snd σ ⟫ Proof.compCongR pow2 (Protop.Proof.pair2 z m)))
    (Protop.Proof.ass complexSlitInc Mor.fst σ ⟫ Proof.compCongR complexSlitInc (Protop.Proof.pair1 z m))
  entailsOfValid θ (validCong eqSub (validSubst σ hAll))

theorem complexSlitPow2RootSpec_isPure {Γ : Ob} {θ : Pred Γ} {m : Γ ⟶ Ob.nat} {z : Γ ⟶ ComplexSlit}
    (hθ : θ.isPure = Bool.true) (hm : m.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexSlitPow2RootSpec θ m z).isPure = Bool.true := by
  have _ := hθ; have _ := hm; have _ := hz
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitPow2RootMor_isPure
  have _ := complexPowMor_isPure; have _ := pow2_isPure; have ⟨_, _, hM, _⟩ := complexOps_isPure
  have ⟨_, _⟩ := complexSlitPow2RootBeta_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2SucMul_cong_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowOne_isPure
  have _ := @complexPowSuc_isPure; have _ := @complexPowMul_isPure; have _ := @natIndValid_isPure
  prove_pure

private def complexSqApartLeft {Γ : Ob} {θ : Pred Γ} {s z : Γ ⟶ ℂ}
    (hSq : θ ⊢ₜ ((s *ℂ s) =ₜ z)) (hz : θ ⊢ₜ (z #ℂ complexZeroT)) :
    θ ⊢ₜ (s #ℂ complexZeroT) :=
  let hNormZ : θ ⊢ₜ (realCZeroT <c complexNormSq z) :=
    iffValidFwd (complexApartZeroIffNormSqPos z) hz
  let nS := complexNormSq s
  let hNSqPos : θ ⊢ₜ (realCZeroT <c (nS *c nS)) :=
    realCLtEqR (eqTrans (eqCong complexNormSqMor (eqSymm hSq)) (entailsOfValid θ (eqOfProof (complexNormSqMul s s)))) hNormZ
  let hNSApart : θ ⊢ₜ (nS #c realCZeroT) := iffValidFwd (realCSqPosIffApartZero nS) hNSqPos
  let h0LtNS : θ ⊢ₜ (realCZeroT <c nS) :=
    orElimCtx hNSApart
      (ffElimCtx (realCLtIrrefl (realCLtOfLtOfLe (andElim2 _ _) (complexNormSqNonneg _ _))) (realCZeroT <c nS))
      (andElim2 _ _)
  iffValidBwd (complexApartZeroIffNormSqPos s) h0LtNS

private theorem complexSqApartLeft_isPure {Γ : Ob} {θ : Pred Γ} {s z : Γ ⟶ ℂ}
    {hSq : θ ⊢ₜ ((s *ℂ s) =ₜ z)} {hz : θ ⊢ₜ (z #ℂ complexZeroT)}
    (h1 : hSq.isPure = Bool.true) (h2 : hz.isPure = Bool.true) :
    (complexSqApartLeft hSq hz).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))))
  have _ := h2
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCZeroUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCMul_isPure; have _ := complexNormSqMor_isPure
  have _ := @complexApartZeroIffNormSqPos_isPure; have _ := @complexNormSqMul_isPure
  have _ := @realCEqTransports_isPure; have _ := @realCSqPosIffApartZero_isPure
  have _ := @complexNormSqNonneg_isPure; have _ := @realCLtIrrefl_isPure; have _ := @realCLtOfLtOfLe_isPure
  prove_pure

private def complexPow2RootExistsUniv :
    Valid (forallₜ (X := ℂ) ((Mor.snd #ℂ complexZeroT) ⇒ₜ
      existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (Mor.fst ∘ Mor.fst)) =ₜ (Mor.snd ∘ Mor.fst)))) :=
  Protop.Proof.delayFalse (fun () =>
    let φ : Pred Ob.nat :=
      forallₜ (X := ℂ) ((Mor.snd #ℂ complexZeroT) ⇒ₜ
        existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (Mor.fst ∘ Mor.fst)) =ₜ (Mor.snd ∘ Mor.fst)))
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ : Ob.top ⟶ Ob.nat := Mor.zero
      let z0 : (Ob.top ×ₜ ℂ) ⟶ ℂ := Mor.snd
      let θz : Pred (Ob.top ×ₜ ℂ) := z0 #ℂ complexZeroT
      let σW := Mor.pair (Mor.id (X := Ob.top ×ₜ ℂ)) z0
      let eq1 : (complexPow Mor.snd (natPow2T (σ ∘ Mor.fst ∘ Mor.fst)) ∘ σW) ≅ z0 :=
        complexPowSubst σW _ _ ⟫ complexPowCong (Protop.Proof.pair2 _ z0)
          (Protop.Proof.ass pow2 _ σW ⟫ Proof.compCongR pow2
            (Protop.Proof.ass σ (Mor.fst ∘ Mor.fst) σW ⟫ Proof.compCongR σ (Protop.Proof.term _ (Mor.bang _))) ⟫ pow2Zero_cong) ⟫
        complexPowOne z0
      let eq2 : ((z0 ∘ Mor.fst) ∘ σW) ≅ z0 :=
        Protop.Proof.ass z0 Mor.fst σW ⟫ Proof.compCongR z0 (Protop.Proof.pair1 _ z0) ⟫ Protop.Proof.rightId z0
      let hEx := existsIntroCtx z0 (predCong (Protop.Proof.sym (eqSubstMap σW _ _ ⟫ eqCongTerm eq1 eq2)) (eqReflEntails θz z0))
      let m := σ ×ₘ Mor.id (X := ℂ)
      let eqBody : (((Mor.snd #ℂ complexZeroT) ⇒ₜ existsₜ (complexPow Mor.snd (natPow2T (Mor.fst ∘ Mor.fst)) =ₜ (Mor.snd ∘ Mor.fst))) ∘ m) ≅
          ((z0 #ℂ complexZeroT) ⇒ₜ existsₜ (complexPow Mor.snd (natPow2T (σ ∘ Mor.fst ∘ Mor.fst)) =ₜ (z0 ∘ Mor.fst))) :=
        impSubst m _ _ ⟫ impCong
          (complexApartSubst m Mor.snd complexZeroT ⟫ complexApartCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId _) (complexZeroSubst m))
          (existsSubst m _ ⟫ existsCong
            (eqSubstMap (m ×ₘ Mor.id) _ _ ⟫ eqCongTerm
              (complexPowSubst (m ×ₘ Mor.id) _ _ ⟫ complexPowCong (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                (Protop.Proof.ass pow2 _ (m ×ₘ Mor.id) ⟫ Proof.compCongR pow2
                  (Protop.Proof.ass Mor.fst Mor.fst (m ×ₘ Mor.id) ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m Mor.id) ⟫
                   Protop.Proof.sym (Protop.Proof.ass Mor.fst m Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap σ Mor.id) Mor.fst ⟫
                   Protop.Proof.ass σ Mor.fst Mor.fst)))
              (Protop.Proof.ass Mor.snd Mor.fst (m ×ₘ Mor.id) ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId _) Mor.fst)))
      validCong (Protop.Proof.sym (forallSubst σ _ ⟫ forallCong eqBody)) (forallIntroValid (impIntroValid hEx))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := ℂ)
      let n : (Ob.nat ×ₜ ℂ) ⟶ Ob.nat := Mor.fst
      let z : (Ob.nat ×ₜ ℂ) ⟶ ℂ := Mor.snd
      let ctx := Ob.nat ×ₜ ℂ
      let θ1 := (φ ∘ Mor.fst) ∧ₜ (z #ℂ complexZeroT)
      let hSqrt : θ1 ⊢ₜ existsₜ (X := ℂ) ((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst)) :=
        complexSqrtExistsOfApart (andElim2 _ _)
      let θ2 := (θ1 ∘ Mor.fst) ∧ₜ ((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst))
      let s : (ctx ×ₜ ℂ) ⟶ ℂ := Mor.snd
      let z2 := z ∘ Mor.fst (Y := ℂ)
      let n2 := n ∘ Mor.fst (Y := ℂ)
      let hSApart : θ2 ⊢ₜ (s #ℂ complexZeroT) :=
        complexSqApartLeft (andElim2 _ _)
          (predCong (complexApartSubst Mor.fst z complexZeroT ⟫ complexApartCong (Protop.Proof.refl _) (complexZeroSubst Mor.fst))
            (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))))
      let hΦ2 : θ2 ⊢ₜ (φ ∘ n2) :=
        entailsCong (Protop.Proof.refl _) (Protop.Proof.ass φ Mor.fst Mor.fst)
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))
      let hElim := forallElim (entailsCong (Protop.Proof.refl θ2) (forallSubst n2 _) hΦ2) s
      let eqInst :
          ((((Mor.snd #ℂ complexZeroT) ⇒ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (Mor.fst ∘ Mor.fst)) =ₜ (Mor.snd ∘ Mor.fst))) ∘ (n2 ×ₘ Mor.id)) ∘ Mor.pair Mor.id s) ≅
          ((s #ℂ complexZeroT) ⇒ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (n2 ∘ Mor.fst)) =ₜ (s ∘ Mor.fst))) :=
        Protop.Proof.ass _ (n2 ×ₘ Mor.id) (Mor.pair Mor.id s) ⟫
        Proof.compCongR _ (Proof.prodMapPair n2 Mor.id Mor.id s ⟫ Protop.Proof.pairCong (Protop.Proof.rightId n2) (Protop.Proof.leftId s)) ⟫
        impSubst (Mor.pair n2 s) _ _ ⟫ impCong
          (complexApartSubst (Mor.pair n2 s) Mor.snd complexZeroT ⟫ complexApartCong (Protop.Proof.pair2 n2 s) (complexZeroSubst _))
          (existsSubst (Mor.pair n2 s) _ ⟫ existsCong
            (eqSubstMap ((Mor.pair n2 s) ×ₘ Mor.id) _ _ ⟫ eqCongTerm
              (complexPowSubst _ _ _ ⟫ complexPowCong (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                (Protop.Proof.ass pow2 _ _ ⟫ Proof.compCongR pow2
                  (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap _ Mor.id) ⟫
                   Protop.Proof.sym (Protop.Proof.ass Mor.fst _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 n2 s) Mor.fst)))
              (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap _ Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass Mor.snd _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 n2 s) Mor.fst)))
      let hAll : θ2 ⊢ₜ ((s #ℂ complexZeroT) ⇒ₜ existsₜ (X := ℂ)
          (complexPow Mor.snd (natPow2T (n2 ∘ Mor.fst)) =ₜ (s ∘ Mor.fst))) :=
        entailsCong (Protop.Proof.refl θ2) eqInst hElim
      let hExR : θ2 ⊢ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (n2 ∘ Mor.fst)) =ₜ (s ∘ Mor.fst)) :=
        impElim hAll hSApart
      let θ3 := (θ2 ∘ Mor.fst) ∧ₜ (complexPow (Mor.snd (X := ctx ×ₜ ℂ) (Y := ℂ)) (natPow2T (n2 ∘ Mor.fst)) =ₜ (s ∘ Mor.fst))
      let w : ((ctx ×ₜ ℂ) ×ₜ ℂ) ⟶ ℂ := Mor.snd
      let hPowSuc : θ3 ⊢ₜ (complexPow w (natPow2T (natSucT (n2 ∘ Mor.fst))) =ₜ (z2 ∘ Mor.fst)) :=
        let n3 := n2 ∘ Mor.fst (Y := ℂ)
        let s3 := s ∘ Mor.fst (Y := ℂ)
        let z3 := z2 ∘ Mor.fst (Y := ℂ)
        let eqPow2 : complexPow w (natPow2T (natSucT n3)) ≅
            (complexPow w (natPow2T n3) *ℂ complexPow w (natPow2T n3)) :=
          complexPowCong (Protop.Proof.refl w) (pow2SucMul_cong n3 ⟫ mulComm_cong (natNumT 2) (natPow2T n3)) ⟫
          complexPowMul w (natPow2T n3) (natNumT 2) ⟫
          complexPowCong (Protop.Proof.refl _) (natNumSucc_cong 1) ⟫
          complexPowSuc _ (natNumT 1) ⟫
          binCong complexMul (Protop.Proof.refl _) (complexPowOne _)
        let hW2Eq : θ3 ⊢ₜ ((complexPow w (natPow2T n3) *ℂ complexPow w (natPow2T n3)) =ₜ (s3 *ℂ s3)) :=
          eqBinCong complexMul (andElim2 _ _) (andElim2 _ _)
        let hS2Eq : θ3 ⊢ₜ ((s3 *ℂ s3) =ₜ z3) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (eqSubstMap Mor.fst (Mor.snd *ℂ Mor.snd) (z ∘ Mor.fst) ⟫
             eqCongTerm (binComp complexMul Mor.fst Mor.snd Mor.snd) (Protop.Proof.refl z3))
            (entailsSubst Mor.fst (andElim2 _ _)))
        eqTrans (entailsOfValid θ3 (eqOfProof eqPow2)) (eqTrans hW2Eq hS2Eq)
      let σFin : ((ctx ×ₜ ℂ) ×ₜ ℂ) ⟶ ctx := Mor.fst ∘ Mor.fst
      let eqSubFin : ((complexPow Mor.snd (natPow2T (natSucT (n ∘ Mor.fst))) =ₜ (z ∘ Mor.fst)) ∘ Mor.pair σFin w) ≅
          (complexPow w (natPow2T (natSucT (n2 ∘ Mor.fst))) =ₜ (z2 ∘ Mor.fst)) :=
        eqSubstMap (Mor.pair σFin w) _ _ ⟫ eqCongTerm
          (complexPowSubst _ _ _ ⟫ complexPowCong (Protop.Proof.pair2 σFin w)
            (Protop.Proof.ass pow2 _ _ ⟫ Proof.compCongR pow2
              (Protop.Proof.ass Mor.suc _ _ ⟫ Proof.compCongR Mor.suc
                (Protop.Proof.ass n Mor.fst _ ⟫ Proof.compCongR n (Protop.Proof.pair1 σFin w) ⟫
                 Protop.Proof.sym (Protop.Proof.ass n Mor.fst Mor.fst)))))
          (Protop.Proof.ass z Mor.fst _ ⟫ Proof.compCongR z (Protop.Proof.pair1 σFin w) ⟫
           Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst))
      let hExFin : θ2 ⊢ₜ (existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (natSucT (n ∘ Mor.fst))) =ₜ (z ∘ Mor.fst)) ∘ Mor.fst) :=
        existsElimCtx hExR (predCong (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst))
          (existsIntroCtxAt σFin w (predCong (Protop.Proof.sym eqSubFin) hPowSuc)))
      let eqPhiS : (φ ∘ Mor.suc) ≅
          forallₜ (X := ℂ) ((z #ℂ complexZeroT) ⇒ₜ
            existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (natSucT (n ∘ Mor.fst))) =ₜ (z ∘ Mor.fst))) :=
        forallSubst Mor.suc _ ⟫ forallCong
          (impSubst m _ _ ⟫ impCong
            (complexApartSubst m Mor.snd complexZeroT ⟫ complexApartCong (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _) (complexZeroSubst m))
            (existsSubst m _ ⟫ existsCong
              (eqSubstMap (m ×ₘ Mor.id) _ _ ⟫ eqCongTerm
                (complexPowSubst (m ×ₘ Mor.id) _ _ ⟫ complexPowCong (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd)
                  (Protop.Proof.ass pow2 _ (m ×ₘ Mor.id) ⟫ Proof.compCongR pow2
                    (Protop.Proof.ass Mor.fst Mor.fst (m ×ₘ Mor.id) ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m Mor.id) ⟫
                     Protop.Proof.sym (Protop.Proof.ass Mor.fst m Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap Mor.suc Mor.id) Mor.fst ⟫
                     Protop.Proof.ass Mor.suc n Mor.fst)))
                (Protop.Proof.ass Mor.snd Mor.fst (m ×ₘ Mor.id) ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
                 Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _) Mor.fst))))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqPhiS) (forallIntro (impIntro (existsElimCtx hSqrt hExFin)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem complexPow2RootExistsUniv_isPure : complexPow2RootExistsUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexPowMor_isPure; have _ := pow2_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowOne_isPure
  have _ := @complexPowSuc_isPure; have _ := @complexPowMul_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2SucMul_cong_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @complexApartSubst_isPure; have _ := @complexApartCong_isPure; have _ := @complexZeroSubst_isPure
  have _ := @complexSqrtExistsOfApart_isPure; have _ := @complexSqApartLeft_isPure
  have _ := @existsIntroCtxAt_isPure; have _ := @natIndClosed_isPure
  dsimp only [complexPow2RootExistsUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexPow2RootExistsOfApart {Γ : Ob} {θ : Pred Γ} (m : Γ ⟶ Ob.nat) {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ complexZeroT)) :
    θ ⊢ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (m ∘ Mor.fst)) =ₜ (z ∘ Mor.fst)) :=
  let hP := entailsOfValid θ (validSubst m complexPow2RootExistsUniv)
  let hElim := forallElim (entailsCong (Protop.Proof.refl θ) (forallSubst m _) hP) z
  let eqSub :
      ((((Mor.snd #ℂ complexZeroT) ⇒ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (Mor.fst ∘ Mor.fst)) =ₜ (Mor.snd ∘ Mor.fst))) ∘ (m ×ₘ Mor.id)) ∘ Mor.pair Mor.id z) ≅
      ((z #ℂ complexZeroT) ⇒ₜ existsₜ (X := ℂ) (complexPow Mor.snd (natPow2T (m ∘ Mor.fst)) =ₜ (z ∘ Mor.fst))) :=
    Protop.Proof.ass _ (m ×ₘ Mor.id) (Mor.pair Mor.id z) ⟫
    Proof.compCongR _ (Proof.prodMapPair m Mor.id Mor.id z ⟫ Protop.Proof.pairCong (Protop.Proof.rightId m) (Protop.Proof.leftId z)) ⟫
    impSubst (Mor.pair m z) _ _ ⟫ impCong
      (complexApartSubst (Mor.pair m z) Mor.snd complexZeroT ⟫ complexApartCong (Protop.Proof.pair2 m z) (complexZeroSubst _))
      (existsSubst (Mor.pair m z) _ ⟫ existsCong
        (eqSubstMap ((Mor.pair m z) ×ₘ Mor.id) _ _ ⟫ eqCongTerm
          (complexPowSubst _ _ _ ⟫ complexPowCong (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass pow2 _ _ ⟫ Proof.compCongR pow2
              (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap _ Mor.id) ⟫
               Protop.Proof.sym (Protop.Proof.ass Mor.fst _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 m z) Mor.fst)))
          (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap _ Mor.id) ⟫
           Protop.Proof.sym (Protop.Proof.ass Mor.snd _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 m z) Mor.fst)))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) h

theorem complexPow2RootExistsOfApart_isPure {Γ : Ob} {θ : Pred Γ} {m : Γ ⟶ Ob.nat} {z : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ complexZeroT)} (hm : m.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexPow2RootExistsOfApart m h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh; have _ := hm
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
  have _ := complexPow2RootExistsUniv_isPure; have _ := complexOb_isPure
  have _ := complexPowMor_isPure; have _ := pow2_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  prove_pure

private def complexPowOneBaseUniv :
    Valid (complexPow (complexOneT (Γ := Ob.nat)) Mor.id =ₜ complexOneT) :=
  Protop.Proof.delayFalse (fun () =>
    let φ : Pred Ob.nat := complexPow (complexOneT (Γ := Ob.nat)) Mor.id =ₜ complexOneT
    let hz : Valid (φ ∘ Mor.zero) :=
      let eqZ : (Mor.zero : Ob.top ⟶ Ob.nat) ≅ natZeroT :=
        Protop.Proof.sym (Protop.Proof.rightId Mor.zero) ⟫
        Proof.compCongR Mor.zero (Protop.Proof.term Mor.id (Mor.bang Ob.top))
      validCong (Protop.Proof.sym (eqSubstMap Mor.zero _ _ ⟫ eqCongTerm
        (complexPowSubst Mor.zero _ _ ⟫ complexPowCong (complexOneSubst Mor.zero) (Protop.Proof.leftId Mor.zero ⟫ eqZ) ⟫
         complexPowZero complexOneT)
        (complexOneSubst Mor.zero))) (eqRefl complexOneT)
    let eqS : (Mor.id ∘ Mor.suc) ≅ (Mor.suc ∘ Mor.id) :=
      Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let eqP := eqSubstMap Mor.suc _ _ ⟫ eqCongTerm
        (complexPowSubst Mor.suc _ _ ⟫ complexPowCong (complexOneSubst Mor.suc) eqS ⟫
         complexPowSuc complexOneT Mor.id)
        (complexOneSubst Mor.suc)
      let step := eqTrans (entailsOfValid φ (eqOfProof (complexPoly1 (complexPow complexOneT Mor.id) (.mul .one (.atom 0)) (.atom 0) rfl))) (entailsRefl φ)
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym eqP) step
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem complexPowOneBaseUniv_isPure : complexPowOneBaseUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexPowMor_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowZero_isPure; have _ := @complexPowSuc_isPure
  have _ := @complexOneSubst_isPure; have _ := @complexPoly1_isPure; have _ := complexRingOps_isPure; have _ := @natIndClosed_isPure
  dsimp only [complexPowOneBaseUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexPowOneBase {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    complexPow (complexOneT (Γ := Γ)) n ≅ complexOneT :=
  proofOfEq (validCong (eqSubstMap n _ _ ⟫ eqCongTerm
    (complexPowSubst n _ _ ⟫ complexPowCong (complexOneSubst n) (Protop.Proof.leftId n))
    (complexOneSubst n)) (validSubst n complexPowOneBaseUniv))

theorem complexPowOneBase_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (complexPowOneBase n).isPure = Bool.true := by
  have _ := hn; have _ := complexPowOneBaseUniv_isPure; have _ := complexOb_isPure
  have _ := complexPowMor_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  prove_pure

private def complexPowMulBaseUniv :
    Valid (complexPow ((Mor.fst ∘ Mor.fst) *ℂ (Mor.snd ∘ Mor.fst)) Mor.snd =ₜ
      (complexPow (Mor.fst (X := ℂ) (Y := ℂ) ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := Ob.nat)) Mor.snd *ℂ
       complexPow (Mor.snd (X := ℂ) (Y := ℂ) ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := Ob.nat)) Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := ℂ ×ₜ ℂ; let ctx := Γ ×ₜ Ob.nat
    let x0 : Γ ⟶ ℂ := Mor.fst; let y0 : Γ ⟶ ℂ := Mor.snd
    let x : ctx ⟶ ℂ := x0 ∘ Mor.fst; let y : ctx ⟶ ℂ := y0 ∘ Mor.fst; let n : ctx ⟶ Ob.nat := Mor.snd
    let φ : Pred ctx := complexPow (x *ℂ y) n =ₜ (complexPow x n *ℂ complexPow y n)
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let hxS : (x ∘ σ) ≅ x0 := Protop.Proof.ass x0 Mor.fst σ ⟫ Proof.compCongR x0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x0
      let hyS : (y ∘ σ) ≅ y0 := Protop.Proof.ass y0 Mor.fst σ ⟫ Proof.compCongR y0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y0
      let hnS : (n ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := complexPowSubst σ (x *ℂ y) n ⟫
        complexPowCong (binComp complexMul σ x y ⟫ binCong complexMul hxS hyS) hnS ⟫
        complexPowZero (x0 *ℂ y0)
      let pR := binComp complexMul σ (complexPow x n) (complexPow y n) ⟫
        binCong complexMul
          (complexPowSubst σ x n ⟫ complexPowCong hxS hnS ⟫ complexPowZero x0)
          (complexPowSubst σ y n ⟫ complexPowCong hyS hnS ⟫ complexPowZero y0) ⟫
        complexPoly1 (complexOneT (Γ := Γ)) (.mul .one .one) .one rfl
      entailsOfValid tt (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl (complexOneT (Γ := Γ))))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let hxS : (x ∘ σ) ≅ x := Protop.Proof.ass x0 Mor.fst σ ⟫ Proof.compCongR x0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let hyS : (y ∘ σ) ≅ y := Protop.Proof.ass y0 Mor.fst σ ⟫ Proof.compCongR y0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let hnS : (n ∘ σ) ≅ natSucT n := Proof.sndProdMap Mor.id Mor.suc
      let pL := complexPowSubst σ (x *ℂ y) n ⟫
        complexPowCong (binComp complexMul σ x y ⟫ binCong complexMul hxS hyS) hnS ⟫
        complexPowSuc (x *ℂ y) n
      let pR := binComp complexMul σ (complexPow x n) (complexPow y n) ⟫
        binCong complexMul (complexPowSubst σ x n ⟫ complexPowCong hxS hnS ⟫ complexPowSuc x n)
          (complexPowSubst σ y n ⟫ complexPowCong hyS hnS ⟫ complexPowSuc y n) ⟫
        complexPoly4 x y (complexPow x n) (complexPow y n)
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
          (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong complexMul (eqReflEntails _ (x *ℂ y)) (andElim2 _ _))
    validOfTt (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs)))
  (by exact validOfTt_extEq (entailsCong_extEq_of_h _ _ _ (natInd_extEq _ _ _)))

private theorem complexPowMulBaseUniv_isPure : complexPowMulBaseUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexPowMor_isPure; have ⟨_, _, hM, _⟩ := complexOps_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have _ := complexRingOps_isPure
  have _ := @complexPoly1_isPure; have _ := @complexPoly4_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  have _ := @complexPowZero_isPure; have _ := @complexPowSuc_isPure
  have _ := @natInd_isPure; have _ := @validOfTt_isPure
  dsimp only [complexPowMulBaseUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexPowMulBase {Γ : Ob} (x y : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) :
    complexPow (x *ℂ y) n ≅ (complexPow x n *ℂ complexPow y n) :=
  Protop.Proof.delayFalse (fun () =>
    let σ : Γ ⟶ ((ℂ ×ₜ ℂ) ×ₜ Ob.nat) := Mor.pair (Mor.pair x y) n
    let hxS : ((Mor.fst (X := ℂ) (Y := ℂ) ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := Ob.nat)) ∘ σ) ≅ x :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 x y
    let hyS : ((Mor.snd (X := ℂ) (Y := ℂ) ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := Ob.nat)) ∘ σ) ≅ y :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 x y
    let hnS : (Mor.snd ∘ σ) ≅ n := Protop.Proof.pair2 (Mor.pair x y) n
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
      (complexPowSubst σ _ Mor.snd ⟫ complexPowCong (binComp complexMul σ _ _ ⟫ binCong complexMul hxS hyS) hnS)
      (binComp complexMul σ _ _ ⟫ binCong complexMul
        (complexPowSubst σ _ Mor.snd ⟫ complexPowCong hxS hnS)
        (complexPowSubst σ _ Mor.snd ⟫ complexPowCong hyS hnS))
    proofOfEq (validCong eqSub (validSubst σ complexPowMulBaseUniv)))
  (by exact proofOfEq_extEq _ rfl)

theorem complexPowMulBase_isPure {Γ : Ob} {x y : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPowMulBase x y n).isPure = Bool.true := by
  have _ := hx; have _ := hy; have _ := hn; have _ := complexPowMulBaseUniv_isPure
  have _ := complexPowMor_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure; have _ := complexOb_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  dsimp only [complexPowMulBase]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def complexIPow4 {Γ : Ob} (m : Γ ⟶ Ob.nat) :
    complexPow (complexIT (Γ := Γ)) (natNumT 4 *ₙ m) ≅ complexOneT :=
  let i : Γ ⟶ ℂ := complexIT
  let eqI2 : complexPow i (natNumT 2) ≅ complexNegT complexOneT :=
    complexPowCong (Protop.Proof.refl i) (natNumSucc_cong 1) ⟫
    complexPowSuc i (natNumT 1) ⟫ binCong complexMul (Protop.Proof.refl i) (complexPowOne i) ⟫ complexISq
  let eq4 : (natNumT (Γ := Γ) 4) ≅ (natNumT 2 +ₙ natNumT 2) := Protop.Proof.sym (natNumAdd_cong 2 2)
  let eqI4 : complexPow i (natNumT 4) ≅ complexOneT :=
    complexPowCong (Protop.Proof.refl i) eq4 ⟫
    complexPowAdd i (natNumT 2) (natNumT 2) ⟫
    binCong complexMul eqI2 eqI2 ⟫
    complexPoly1 (complexOneT (Γ := Γ)) (.mul (.neg .one) (.neg .one)) .one rfl
  complexPowMul i (natNumT 4) m ⟫
  complexPowCong eqI4 (Protop.Proof.refl m) ⟫
  complexPowOneBase m

private theorem complexIPow4_isPure {Γ : Ob} {m : Γ ⟶ Ob.nat} (hm : m.isPure = Bool.true) :
    (complexIPow4 m).isPure = Bool.true := by
  have _ := hm; have _ := complexOb_isPure; have _ := complexPowMor_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := @complexPowCong_isPure; have _ := @complexPowOne_isPure; have _ := @complexPowSuc_isPure
  have _ := @complexPowAdd_isPure; have _ := @complexPowMul_isPure; have _ := @complexPowOneBase_isPure
  have _ := complexAlgebraLaws_isPure.1 (Ob.dom_isPure_of_mor hm)
  have _ := @complexPoly1_isPure; have _ := complexRingOps_isPure
  prove_pure

private def complexIPowOdd {Γ : Ob} (θ : Pred Γ) (b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((complexPow (complexIT (Γ := Γ)) ((natNumT 2 *ₙ b) +ₙ natNumT 1) =ₜ complexIT) ∨ₜ
          (complexPow (complexIT (Γ := Γ)) ((natNumT 2 *ₙ b) +ₙ natNumT 1) =ₜ complexNegT complexIT)) :=
  let hDM := natDivModSpec b (natNumT 2) (natZeroLtTwo θ)
  let m := natDivT b (natNumT 2); let r := natModT b (natNumT 2)
  let hbEq : θ ⊢ₜ (b =ₜ ((m *ₙ natNumT 2) +ₙ r)) := andElim1Ctx hDM
  let hrLt2 : θ ⊢ₜ (r <ₙ natNumT 2) := andElim2Ctx hDM
  let hZero : (θ ∧ₜ (r =ₜ natZeroT)) ⊢ₜ _ :=
    let θ0 := θ ∧ₜ (r =ₜ natZeroT)
    let hOdd : θ0 ⊢ₜ (((natNumT 2 *ₙ b) +ₙ natNumT 1) =ₜ ((natNumT 4 *ₙ m) +ₙ natNumT 1)) :=
      let hB : θ0 ⊢ₜ (b =ₜ (m *ₙ natNumT 2)) :=
        eqTrans (entailsTrans (andElim1 _ _) hbEq)
          (eqTrans (eqBinCong add (eqReflEntails θ0 _) (andElim2 _ _))
            (entailsOfValid θ0 (eqOfProof (addZeroR_cong (m *ₙ natNumT 2)))))
      eqTrans (eqBinCong add (eqBinCong mul (eqReflEntails θ0 (natNumT 2)) hB) (eqReflEntails θ0 (natNumT 1)))
        (entailsOfValid θ0 (eqOfProof (natPoly1 m (.add (.mul (.num 2) (.mul (.atom 0) (.num 2))) (.num 1))
          (.add (.mul (.num 4) (.atom 0)) (.num 1)) rfl)))
    let alg : complexPow complexIT ((natNumT 4 *ₙ m) +ₙ natNumT 1) ≅ complexIT :=
      complexPowAdd complexIT (natNumT 4 *ₙ m) (natNumT 1) ⟫
      binCong complexMul (complexIPow4 m) (complexPowOne complexIT) ⟫
      complexPoly1 (complexIT (Γ := Γ)) (.mul .one (.atom 0)) (.atom 0) rfl
    orIntro1Ctx (eqTrans (eqCong complexPowMor (eqPairIntro (eqReflEntails θ0 complexIT) hOdd))
      (entailsOfValid θ0 (eqOfProof alg)))
  let hSuc : ((θ ∘ Mor.fst) ∧ₜ ((r ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ _ :=
    let θs := (θ ∘ Mor.fst) ∧ₜ ((r ∘ Mor.fst) =ₜ natSucT Mor.snd)
    let r' := Mor.snd (X := Γ) (Y := Ob.nat)
    let hrLt2s : θs ⊢ₜ (natSucT r' <ₙ natNumT 2) :=
      natLtEqL (andElim2 _ _)
        (predCong (natLtSubst Mor.fst r (natNumT 2) ⟫ natLtCong (Protop.Proof.refl _) (natNumSubst 2 Mor.fst))
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hrLt2)))
    let hrLe0 : θs ⊢ₜ (r' ≤ₙ natZeroT) :=
      natLeOfSucLeSuc
        (natLeOfSucLeSuc
          (predCong (natLeCong (Protop.Proof.refl _) (natNumSucc_cong 1 ⟫ Proof.compCongR Mor.suc (natNumSucc_cong 0)))
            hrLt2s))
    let hrEq1 : θs ⊢ₜ ((r ∘ Mor.fst) =ₜ natNumT 1) :=
      eqTrans (andElim2 _ _) (eqTrans (eqCong Mor.suc (natLeAntisym hrLe0 (natZeroLe θs r')))
        (entailsOfValid θs (eqOfProof (Protop.Proof.sym (natNumSucc_cong 0)))))
    let m' := m ∘ Mor.fst (Y := Ob.nat); let b' := b ∘ Mor.fst (Y := Ob.nat)
    let hOdd : θs ⊢ₜ (((natNumT 2 *ₙ b') +ₙ natNumT 1) =ₜ ((natNumT 4 *ₙ m') +ₙ natNumT 3)) :=
      let eqHB : ((b =ₜ ((m *ₙ natNumT 2) +ₙ r)) ∘ Mor.fst) ≅ (b' =ₜ ((m' *ₙ natNumT 2) +ₙ (r ∘ Mor.fst))) :=
        eqSubstMap Mor.fst b ((m *ₙ natNumT 2) +ₙ r) ⟫ eqCongTerm (Protop.Proof.refl _)
          (binComp add Mor.fst (m *ₙ natNumT 2) r ⟫ binCong add
            (binComp mul Mor.fst m (natNumT 2) ⟫ binCong mul (Protop.Proof.refl _) (natNumSubst 2 Mor.fst))
            (Protop.Proof.refl _))
      let hB : θs ⊢ₜ (b' =ₜ ((m' *ₙ natNumT 2) +ₙ natNumT 1)) :=
        eqTrans (predCong eqHB (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hbEq)))
          (eqBinCong add (eqReflEntails θs (m' *ₙ natNumT 2)) hrEq1)
      eqTrans (eqBinCong add (eqBinCong mul (eqReflEntails θs (natNumT 2)) hB) (eqReflEntails θs (natNumT 1)))
        (entailsOfValid θs (eqOfProof (natPoly1 m' (.add (.mul (.num 2) (.add (.mul (.atom 0) (.num 2)) (.num 1))) (.num 1))
          (.add (.mul (.num 4) (.atom 0)) (.num 3)) rfl)))
    let i3 := complexPow (complexIT (Γ := Γ ×ₜ Ob.nat)) (natNumT 3)
    let alg3 : i3 ≅ complexNegT complexIT :=
      complexPowCong (Protop.Proof.refl complexIT) (natNumSucc_cong 2) ⟫
      complexPowSuc complexIT (natNumT 2) ⟫
      binCong complexMul (Protop.Proof.refl complexIT)
        (complexPowCong (Protop.Proof.refl complexIT) (natNumSucc_cong 1) ⟫
         complexPowSuc complexIT (natNumT 1) ⟫
         binCong complexMul (Protop.Proof.refl complexIT) (complexPowOne complexIT) ⟫ complexISq) ⟫
      complexPoly1 (complexIT (Γ := Γ ×ₜ Ob.nat)) (.mul (.atom 0) (.neg .one)) (.neg (.atom 0)) rfl
    let alg : complexPow complexIT ((natNumT 4 *ₙ m') +ₙ natNumT 3) ≅ complexNegT complexIT :=
      complexPowAdd complexIT (natNumT 4 *ₙ m') (natNumT 3) ⟫
      binCong complexMul (complexIPow4 m') alg3 ⟫
      complexPoly1 (complexIT (Γ := Γ ×ₜ Ob.nat)) (.mul .one (.neg (.atom 0))) (.neg (.atom 0)) rfl
    let hPowNeg : θs ⊢ₜ (complexPow complexIT ((natNumT 2 *ₙ b') +ₙ natNumT 1) =ₜ complexNegT complexIT) :=
      eqTrans (eqCong complexPowMor (eqPairIntro (eqReflEntails θs complexIT) hOdd))
        (entailsOfValid θs (eqOfProof alg))
    let eqOrSub := orSubst Mor.fst
      (complexPow complexIT ((natNumT 2 *ₙ b) +ₙ natNumT 1) =ₜ complexIT)
      (complexPow complexIT ((natNumT 2 *ₙ b) +ₙ natNumT 1) =ₜ complexNegT complexIT) ⟫
      orCong
        (eqSubstMap Mor.fst _ _ ⟫ eqCongTerm
          (complexPowSubst Mor.fst _ _ ⟫ complexPowCong (complexISubst Mor.fst)
            (binComp add Mor.fst _ _ ⟫ binCong add (binComp mul Mor.fst _ _ ⟫ binCong mul (natNumSubst 2 Mor.fst) (Protop.Proof.refl _)) (natNumSubst 1 Mor.fst)))
          (complexISubst Mor.fst))
        (eqSubstMap Mor.fst _ _ ⟫ eqCongTerm
          (complexPowSubst Mor.fst _ _ ⟫ complexPowCong (complexISubst Mor.fst)
            (binComp add Mor.fst _ _ ⟫ binCong add (binComp mul Mor.fst _ _ ⟫ binCong mul (natNumSubst 2 Mor.fst) (Protop.Proof.refl _)) (natNumSubst 1 Mor.fst)))
          (Protop.Proof.ass complexNeg _ Mor.fst ⟫ Proof.compCongR complexNeg (complexISubst Mor.fst)))
    predCong (Protop.Proof.sym eqOrSub) (orIntro2Ctx hPowNeg)
  natCaseAtInd r hZero hSuc

private theorem complexIPowOdd_isPure {Γ : Ob} {θ : Pred Γ} {b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (complexIPowOdd θ b).isPure = Bool.true := by
  have _ := hθ; have _ := hb
  have _ := @natDivModSpec_isPure; have _ := @natZeroLtTwo_isPure; have _ := @natCaseAtInd_isPure
  have _ := natDiv_isPure; have _ := natMod_isPure
  have _ := complexOb_isPure; have _ := complexPowMor_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have _ := @complexIPow4_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowAdd_isPure
  have _ := @complexPowSuc_isPure; have _ := @complexPowOne_isPure; have _ := @complexISubst_isPure
  have _ := @complexPoly1_isPure; have _ := complexRingOps_isPure
  have _ := @natZeroLe_isPure; have _ := @natLeAntisym_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @natLeOfSucLeSuc_isPure; have _ := @addZeroR_cong_isPure; have _ := @natPoly1_isPure
  have _ := @realCEqTransports_isPure; have _ := @complexISq_isPure
  have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure; have _ := @eqSubstMap_isPure
  prove_pure

private def complexHalfSqSplit {Γ : Ob} {θ : Pred Γ} {w : Γ ⟶ ℂ} (hw : θ ⊢ₜ (w #ℂ complexZeroT)) :
    θ ⊢ₜ ((realCHalfT (complexAbs w) *c realCHalfT (complexAbs w)) <c (complexRe w *c complexRe w) ∨ₜ
          (realCHalfT (complexAbs w) *c realCHalfT (complexAbs w)) <c (complexIm w *c complexIm w)) :=
  let N := complexAbs w; let h := realCHalfT N
  let x := complexRe w; let y := complexIm w
  let hPosN : θ ⊢ₜ (realCZeroT <c N) := iffValidFwd (complexApartZeroIffAbsPos w) hw
  let hPosH : θ ⊢ₜ (realCZeroT <c h) := realCHalfPos hPosN
  let hPosHSq : θ ⊢ₜ (realCZeroT <c (h *c h)) := realCMulPos hPosH hPosH
  let hPos2HSq : θ ⊢ₜ (realCZeroT <c ((h *c h) +c (h *c h))) :=
    predCong (realCLtCong (rAddZeroL_cong realCRingOps realCZeroT) (Protop.Proof.refl _)) (realCAddLtMono hPosHSq hPosHSq)
  let hNSqEq : θ ⊢ₜ ((N *c N) =ₜ ((x *c x) +c (y *c y))) :=
    eqTrans (complexAbsSq (θ := θ) w) (entailsOfValid θ (eqOfProof (complexNormSqDef_cong w)))
  let eqH4 : ((N *c N) -c ((h *c h) +c (h *c h))) ≅ ((h *c h) +c (h *c h)) :=
    binCong realCAdd (binCong realCMul (Protop.Proof.sym (realCHalfAddHalf N)) (Protop.Proof.sym (realCHalfAddHalf N))) (Protop.Proof.refl _) ⟫
    realCPoly1 h (.sub (.mul (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0))))
      (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0))) rfl
  let hSumPos : θ ⊢ₜ (realCZeroT <c (((x *c x) -c (h *c h)) +c ((y *c y) -c (h *c h)))) :=
    let hDiffPos : θ ⊢ₜ (realCZeroT <c ((N *c N) -c ((h *c h) +c (h *c h)))) :=
      predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqH4)) hPos2HSq
    realCLtEqR
      (eqTrans (eqBinCong realCAdd hNSqEq (eqReflEntails θ (realCNegT ((h *c h) +c (h *c h)))))
        (entailsOfValid θ (eqOfProof (realCPoly3 (x *c x) (y *c y) (h *c h)
          (.sub (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 2)))
          (.add (.sub (.atom 0) (.atom 2)) (.sub (.atom 1) (.atom 2))) rfl))))
      hDiffPos
  orElimCtx (realCAddPosOr hSumPos)
    (orIntro1Ctx (iffValidBwd (realCSubPosIff (h *c h) (x *c x)) (andElim2 _ _)))
    (orIntro2Ctx (iffValidBwd (realCSubPosIff (h *c h) (y *c y)) (andElim2 _ _)))

private theorem complexHalfSqSplit_isPure {Γ : Ob} {θ : Pred Γ} {w : Γ ⟶ ℂ}
    {hw : θ ⊢ₜ (w #ℂ complexZeroT)} (hhw : hw.isPure = Bool.true) :
    (complexHalfSqSplit hw).isPure = Bool.true := by
  have _ := entails_ant_isPure hhw
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhw))
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexAbsMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCNeg_isPure; have _ := complexNormSqMor_isPure
  have _ := @complexApartZeroIffAbsPos_isPure
  have _ := @realCHalfAddHalf_isPure; have _ := @realCHalfPos_isPure
  have _ := @complexAbsSq_isPure; have _ := @complexNormSqDef_cong_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := realCRingOps_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @realCAddPosOr_isPure
  have _ := @realCAddLtMono_isPure; have _ := @realCSubPosIff_isPure; have _ := @realCMulPos_isPure
  have _ := @realCEqTransports_isPure
  prove_pure

private def realCQuarterSplit {Γ : Ob} {θ : Pred Γ} {x h : Γ ⟶ ℝ_C}
    (hhNN : θ ⊢ₜ (realCZeroT ≤c h))
    (hSq : θ ⊢ₜ ((h *c h) <c (x *c x))) :
    θ ⊢ₜ ((x ≤c realCNegT h) ∨ₜ (h ≤c x)) :=
  let hSqPos : θ ⊢ₜ (realCZeroT <c (x *c x)) :=
    realCLtOfLeOfLt (realCSqNonneg θ h) hSq
  let hXApart : θ ⊢ₜ (x #c realCZeroT) := iffValidFwd (realCSqPosIffApartZero x) hSqPos
  orElimCtx hXApart
    (let θn := θ ∧ₜ (x <c realCZeroT)
     let hx : θn ⊢ₜ (x <c realCZeroT) := andElim2 _ _
     let h0LtNegX : θn ⊢ₜ (realCZeroT <c realCNegT x) :=
       predCong (realCLtCong (realCPoly1 x (.add (.atom 0) (.neg (.atom 0))) .zero rfl) (rAddZeroL_cong realCRingOps (realCNegT x)))
         (realCAddLtMonoR hx (realCNegT x))
     let hSqNeg : θn ⊢ₜ ((h *c h) <c (realCNegT x *c realCNegT x)) :=
       predCong (realCLtCong (Protop.Proof.refl _) (realCPoly1 x (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl))
         (entailsTrans (andElim1 _ _) hSq)
     let hLt : θn ⊢ₜ (h <c realCNegT x) :=
       realCLtOfSqLt (entailsTrans (andElim1 _ _) hhNN) (realCLeOfLt h0LtNegX) hSqNeg
     let hXLtNegH : θn ⊢ₜ (x <c realCNegT h) :=
       predCong
         (realCLtCong
           (realCPoly2 x h (.add (.atom 1) (.sub (.atom 0) (.atom 1))) (.atom 0) rfl)
           (realCPoly2 x h (.add (.neg (.atom 0)) (.sub (.atom 0) (.atom 1))) (.neg (.atom 1)) rfl))
         (realCAddLtMonoR hLt (x -c h))
     orIntro1Ctx (realCLeOfLt hXLtNegH))
    (let hLt := realCLtOfSqLt (entailsTrans (andElim1 _ _) hhNN) (realCLeOfLt (andElim2 _ _)) (entailsTrans (andElim1 _ _) hSq)
     orIntro2Ctx (realCLeOfLt hLt))

private theorem realCQuarterSplit_isPure {Γ : Ob} {θ : Pred Γ} {x h : Γ ⟶ ℝ_C}
    {hhNN : θ ⊢ₜ (realCZeroT ≤c h)} {hSq : θ ⊢ₜ ((h *c h) <c (x *c x))}
    (h1 : hhNN.isPure = Bool.true) (h2 : hSq.isPure = Bool.true) :
    (realCQuarterSplit hhNN hSq).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))))
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCMul_isPure; have _ := realCNeg_isPure
  have _ := realCAdd_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLeOfLt_isPure
  have _ := @realCSqPosIffApartZero_isPure; have _ := @realCAddLtMonoR_isPure
  have _ := @realCSqNonneg_isPure; have _ := @realCLtOfSqLt_isPure
  prove_pure

/-- 4-direction unit alignment: for `k > 0` and `w #ℂ 0`, there exists `u` with `|u| = 1`
and `Re(w * u^k) ≤ - |w|/2`. -/
def complexUnitDir {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) (hw : θ ⊢ₜ (w #ℂ complexZeroT)) :
    θ ⊢ₜ existsₜ (X := ℂ)
      ((complexAbs Mor.snd =ₜ realCOneT) ∧ₜ
       (complexRe ((w ∘ Mor.fst) *ℂ complexPow Mor.snd (k ∘ Mor.fst)) ≤c
         realCNegT (realCHalfT (complexAbs (w ∘ Mor.fst))))) :=
  let hExFac := natFactorPow2Odd hk
  let θ1 := (θ ∘ Mor.fst) ∧ₜ
    ((k ∘ Mor.fst) =ₜ (natPow2T (Mor.fst ∘ Mor.snd) *ₙ ((natNumT 2 *ₙ (Mor.snd ∘ Mor.snd)) +ₙ natNumT 1)))
  let Γ1 := Γ ×ₜ (Ob.nat ×ₜ Ob.nat)
  let a : Γ1 ⟶ Ob.nat := Mor.fst ∘ Mor.snd
  let b : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.snd
  let k1 : Γ1 ⟶ Ob.nat := k ∘ Mor.fst
  let w1 : Γ1 ⟶ ℂ := w ∘ Mor.fst
  let hk1Eq : θ1 ⊢ₜ (k1 =ₜ (natPow2T a *ₙ ((natNumT 2 *ₙ b) +ₙ natNumT 1))) := andElim2 _ _
  let hw1 : θ1 ⊢ₜ (w1 #ℂ complexZeroT) :=
    predCong (complexApartSubst Mor.fst w complexZeroT ⟫ complexApartCong (Protop.Proof.refl _) (complexZeroSubst Mor.fst))
      (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hw))
  let ζ := rootOfUnityPow2 a
  let oddB := (natNumT 2 *ₙ b) +ₙ natNumT 1
  let hζPowA : θ1 ⊢ₜ (complexPow ζ (natPow2T a) =ₜ complexIT) := rootOfUnityPow2Pow θ1 a
  let hζPowK : θ1 ⊢ₜ (complexPow ζ k1 =ₜ complexPow complexIT oddB) :=
    eqTrans (eqCong complexPowMor (eqPairIntro (eqReflEntails θ1 ζ) hk1Eq))
      (eqTrans (entailsOfValid θ1 (eqOfProof (complexPowMul ζ (natPow2T a) oddB)))
        (eqCong complexPowMor (eqPairIntro hζPowA (eqReflEntails θ1 oddB))))
  let hIOdd := complexIPowOdd θ1 b
  let hζPowKOr : θ1 ⊢ₜ ((complexPow ζ k1 =ₜ complexIT) ∨ₜ (complexPow ζ k1 =ₜ complexNegT complexIT)) :=
    orElimCtx hIOdd
      (orIntro1Ctx (eqTrans (entailsTrans (andElim1 _ _) hζPowK) (andElim2 _ _)))
      (orIntro2Ctx (eqTrans (entailsTrans (andElim1 _ _) hζPowK) (andElim2 _ _)))
  let u₀ : Γ1 ⟶ ℂ := complexOneT
  let u₁ : Γ1 ⟶ ℂ := ζ
  let u₂ : Γ1 ⟶ ℂ := ζ *ℂ ζ
  let u₃ : Γ1 ⟶ ℂ := ζ *ℂ u₂
  let hAbs0 : θ1 ⊢ₜ (complexAbs u₀ =ₜ realCOneT) := complexAbsOne θ1
  let hAbs1 : θ1 ⊢ₜ (complexAbs u₁ =ₜ realCOneT) := rootOfUnityPow2Abs θ1 a
  let hAbs2 : θ1 ⊢ₜ (complexAbs u₂ =ₜ realCOneT) :=
    eqTrans (complexAbsMul θ1 ζ ζ)
      (eqTrans (eqBinCong realCMul hAbs1 hAbs1) (entailsOfValid θ1 (eqOfProof (realCPoly1 (realCOneT (Γ := Γ1)) (.mul .one .one) .one rfl))))
  let hAbs3 : θ1 ⊢ₜ (complexAbs u₃ =ₜ realCOneT) :=
    eqTrans (complexAbsMul θ1 ζ u₂)
      (eqTrans (eqBinCong realCMul hAbs1 hAbs2) (entailsOfValid θ1 (eqOfProof (realCPoly1 (realCOneT (Γ := Γ1)) (.mul .one .one) .one rfl))))
  let hPow0 : θ1 ⊢ₜ (complexPow u₀ k1 =ₜ complexOneT) :=
    entailsOfValid θ1 (eqOfProof (complexPowOneBase k1))
  let hPow2 : θ1 ⊢ₜ (complexPow u₂ k1 =ₜ complexNegT complexOneT) :=
    orElimCtx hζPowKOr
      (let eqP := entailsTrans (andElim1 _ _) (entailsOfValid θ1 (eqOfProof (complexPowMulBase ζ ζ k1)))
       eqTrans eqP (eqTrans (eqBinCong complexMul (andElim2 _ _) (andElim2 _ _)) (entailsOfValid _ (eqOfProof complexISq))))
      (let eqP := entailsTrans (andElim1 _ _) (entailsOfValid θ1 (eqOfProof (complexPowMulBase ζ ζ k1)))
       let alg : (complexNegT (complexIT (Γ := Γ1)) *ℂ complexNegT complexIT) ≅ complexNegT complexOneT :=
         complexPoly1 (complexIT (Γ := Γ1)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl ⟫ complexISq
       eqTrans eqP (eqTrans (eqBinCong complexMul (andElim2 _ _) (andElim2 _ _)) (entailsOfValid _ (eqOfProof alg))))
  let hPow3 : θ1 ⊢ₜ (complexPow u₃ k1 =ₜ complexNegT (complexPow ζ k1)) :=
    eqTrans (entailsOfValid θ1 (eqOfProof (complexPowMulBase ζ u₂ k1)))
      (eqTrans (eqBinCong complexMul (eqReflEntails θ1 (complexPow ζ k1)) hPow2)
        (entailsOfValid θ1 (eqOfProof (complexPoly1 (complexPow ζ k1) (.mul (.atom 0) (.neg .one)) (.neg (.atom 0)) rfl))))
  let x := complexRe w1; let y := complexIm w1; let N := complexAbs w1; let h := realCHalfT N
  let hHNN : θ1 ⊢ₜ (realCZeroT ≤c h) := realCHalfNonneg (complexAbsNonneg θ1 w1)
  let dirPred (u : Γ1 ⟶ ℂ) : Pred Γ1 :=
    (complexAbs u =ₜ realCOneT) ∧ₜ (complexRe (w1 *ℂ complexPow u k1) ≤c realCNegT h)
  let witEx (u : Γ1 ⟶ ℂ) {θd : Pred Γ1} (hDir : θd ⊢ₜ dirPred u) :
      θd ⊢ₜ (existsₜ (X := ℂ) ((complexAbs Mor.snd =ₜ realCOneT) ∧ₜ
               (complexRe ((w ∘ Mor.fst) *ℂ complexPow Mor.snd (k ∘ Mor.fst)) ≤c
                 realCNegT (realCHalfT (complexAbs (w ∘ Mor.fst))))) ∘ Mor.fst) :=
    let σW : Γ1 ⟶ (Γ ×ₜ ℂ) := Mor.pair Mor.fst u
    let eqW1 : ((w ∘ Mor.fst) ∘ σW) ≅ w1 :=
      Protop.Proof.ass w Mor.fst σW ⟫ Proof.compCongR w (Protop.Proof.pair1 Mor.fst u)
    let eqK1 : ((k ∘ Mor.fst) ∘ σW) ≅ k1 :=
      Protop.Proof.ass k Mor.fst σW ⟫ Proof.compCongR k (Protop.Proof.pair1 Mor.fst u)
    let eqU : (Mor.snd ∘ σW) ≅ u := Protop.Proof.pair2 Mor.fst u
    let eqDir : (((complexAbs Mor.snd =ₜ realCOneT) ∧ₜ
        (complexRe ((w ∘ Mor.fst) *ℂ complexPow Mor.snd (k ∘ Mor.fst)) ≤c
          realCNegT (realCHalfT (complexAbs (w ∘ Mor.fst))))) ∘ σW) ≅ dirPred u :=
      andSubst σW _ _ ⟫ andCong
        (eqSubstMap σW _ _ ⟫ eqCongTerm (complexAbsSubst σW _ ⟫ complexAbsCong eqU) (realCOneSubst σW))
        (realCLeSubst σW _ _ ⟫ realCLeCong
          (Protop.Proof.ass Mor.fst _ σW ⟫ Proof.compCongR Mor.fst
            (binComp complexMul σW _ _ ⟫ binCong complexMul eqW1 (complexPowSubst σW _ _ ⟫ complexPowCong eqU eqK1)))
          (Protop.Proof.ass realCNeg _ σW ⟫ Proof.compCongR realCNeg
            (realCHalfSubst σW _ ⟫ realCHalfCong (complexAbsSubst σW _ ⟫ complexAbsCong eqW1))))
    existsIntroCtxAt Mor.fst u (predCong (Protop.Proof.sym eqDir) hDir)
  let hXY := complexHalfSqSplit hw1
  let hCaseX : (θ1 ∧ₜ ((h *c h) <c (x *c x))) ⊢ₜ _ :=
    let θx := θ1 ∧ₜ ((h *c h) <c (x *c x))
    let hXSplit := realCQuarterSplit (entailsTrans (andElim1 _ _) hHNN) (andElim2 _ _)
    orElimCtx hXSplit
      (let θxN := θx ∧ₜ (x ≤c realCNegT h)
       let hRe : θxN ⊢ₜ (complexRe (w1 *ℂ complexPow u₀ k1) ≤c realCNegT h) :=
         realCLeEqL
           (eqSymm (eqTrans (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θxN w1) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hPow0))))
             (entailsOfValid θxN (eqOfProof (complexReCong (complexPoly1 w1 (.mul (.atom 0) .one) (.atom 0) rfl))))))
           (andElim2 _ _)
       witEx u₀ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs0)) hRe))
      (let θxP := θx ∧ₜ (h ≤c x)
       let hNegXLe : θxP ⊢ₜ (realCNegT x ≤c realCNegT h) :=
         predCong
           (realCLeCong
             (realCPoly2 x h (.add (.atom 1) (.neg (.add (.atom 0) (.atom 1)))) (.neg (.atom 0)) rfl)
             (realCPoly2 x h (.add (.atom 0) (.neg (.add (.atom 0) (.atom 1)))) (.neg (.atom 1)) rfl))
           (realCAddLeMonoR (andElim2 _ _) (realCNegT (x +c h)))
       let hPow2' := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hPow2)
       let hReEq : θxP ⊢ₜ (complexRe (w1 *ℂ complexPow u₂ k1) =ₜ realCNegT x) :=
         eqTrans (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θxP w1) hPow2'))
           (entailsOfValid θxP (eqOfProof
             (complexReCong (complexPoly1 w1 (.mul (.atom 0) (.neg .one)) (.neg (.atom 0)) rfl) ⟫ complexReNeg w1)))
       let hRe : θxP ⊢ₜ (complexRe (w1 *ℂ complexPow u₂ k1) ≤c realCNegT h) := realCLeEqL (eqSymm hReEq) hNegXLe
       witEx u₂ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs2)) hRe))
  let hCaseY : (θ1 ∧ₜ ((h *c h) <c (y *c y))) ⊢ₜ _ :=
    let θy := θ1 ∧ₜ ((h *c h) <c (y *c y))
    let hYSplit := realCQuarterSplit (entailsTrans (andElim1 _ _) hHNN) (andElim2 _ _)
    orElimCtx hYSplit
      (let θyN := θy ∧ₜ (y ≤c realCNegT h)
       let hIm : θyN ⊢ₜ (complexRe (w1 *ℂ complexNegT complexIT) ≤c realCNegT h) :=
         let eqRe : complexRe (w1 *ℂ complexNegT complexIT) ≅ y :=
           complexReMul w1 (complexNegT complexIT) ⟫
           binCong realCAdd
             (binCong realCMul (Protop.Proof.refl x) (complexReNeg complexIT ⟫ Proof.compCongR realCNeg complexReI))
             (Proof.compCongR realCNeg (binCong realCMul (Protop.Proof.refl y) (complexImNeg complexIT ⟫ Proof.compCongR realCNeg complexImI))) ⟫
           realCPoly2 x y (.sub (.mul (.atom 0) (.neg .zero)) (.mul (.atom 1) (.neg .one))) (.atom 1) rfl
         predCong (realCLeCong (Protop.Proof.sym eqRe) (Protop.Proof.refl _)) (andElim2 _ _)
       orElimCtx (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hζPowKOr))
         (let θi := θyN ∧ₜ (complexPow ζ k1 =ₜ complexIT)
          let hPow3NegI : θi ⊢ₜ (complexPow u₃ k1 =ₜ complexNegT complexIT) :=
            eqTrans (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hPow3)))
              (eqCong complexNeg (andElim2 _ _))
          let hRe := realCLeEqL
            (eqSymm (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θi w1) hPow3NegI)))
            (entailsTrans (andElim1 _ _) hIm)
          witEx u₃ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs3))) hRe))
         (let θni := θyN ∧ₜ (complexPow ζ k1 =ₜ complexNegT complexIT)
          let hRe := realCLeEqL
            (eqSymm (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θni w1) (andElim2 _ _))))
            (entailsTrans (andElim1 _ _) hIm)
          witEx u₁ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs1))) hRe)))
      (let θyP := θy ∧ₜ (h ≤c y)
       let hNegYLe : θyP ⊢ₜ (realCNegT y ≤c realCNegT h) :=
         predCong
           (realCLeCong
             (realCPoly2 y h (.add (.atom 1) (.neg (.add (.atom 0) (.atom 1)))) (.neg (.atom 0)) rfl)
             (realCPoly2 y h (.add (.atom 0) (.neg (.add (.atom 0) (.atom 1)))) (.neg (.atom 1)) rfl))
           (realCAddLeMonoR (andElim2 _ _) (realCNegT (y +c h)))
       let hIm : θyP ⊢ₜ (complexRe (w1 *ℂ complexIT) ≤c realCNegT h) :=
         let eqRe : complexRe (w1 *ℂ complexIT) ≅ realCNegT y :=
           complexReMul w1 complexIT ⟫
           binCong realCAdd (binCong realCMul (Protop.Proof.refl x) complexReI)
             (Proof.compCongR realCNeg (binCong realCMul (Protop.Proof.refl y) complexImI)) ⟫
           realCPoly2 x y (.sub (.mul (.atom 0) .zero) (.mul (.atom 1) .one)) (.neg (.atom 1)) rfl
         predCong (realCLeCong (Protop.Proof.sym eqRe) (Protop.Proof.refl _)) hNegYLe
       orElimCtx (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hζPowKOr))
         (let θi := θyP ∧ₜ (complexPow ζ k1 =ₜ complexIT)
          let hRe := realCLeEqL
            (eqSymm (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θi w1) (andElim2 _ _))))
            (entailsTrans (andElim1 _ _) hIm)
          witEx u₁ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs1))) hRe))
         (let θni := θyP ∧ₜ (complexPow ζ k1 =ₜ complexNegT complexIT)
          let hPow3I : θni ⊢ₜ (complexPow u₃ k1 =ₜ complexIT) :=
            eqTrans (eqTrans (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hPow3)))
              (eqCong complexNeg (andElim2 _ _)))
              (entailsOfValid θni (eqOfProof (complexPoly1 (complexIT (Γ := Γ1)) (.neg (.neg (.atom 0))) (.atom 0) rfl)))
          let hRe := realCLeEqL
            (eqSymm (eqCong (Mor.fst (X := ℝ_C) (Y := ℝ_C)) (eqBinCong complexMul (eqReflEntails θni w1) hPow3I)))
            (entailsTrans (andElim1 _ _) hIm)
          witEx u₃ (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hAbs3))) hRe)))
  existsElimCtx hExFac (orElimCtx hXY hCaseX hCaseY)

theorem complexUnitDir_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ}
    {hk : θ ⊢ₜ (natZeroT <ₙ k)} {hw : θ ⊢ₜ (w #ℂ complexZeroT)}
    (hhk : hk.isPure = Bool.true) (hhw : hw.isPure = Bool.true) :
    (complexUnitDir hk hw).isPure = Bool.true := by
  have _ := entails_ant_isPure hhk
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhk))))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhw))
  have _ := hhw
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := complexPowMor_isPure; have _ := pow2_isPure; have _ := complexAbsMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCAdd_isPure
  have _ := realCOneUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := @natFactorPow2Odd_isPure; have _ := @rootOfUnityPow2_isPure
  have _ := @rootOfUnityPow2Pow_isPure; have _ := @rootOfUnityPow2Abs_isPure
  have _ := @complexPowOneBase_isPure; have _ := @complexPowMulBase_isPure; have _ := @complexIPowOdd_isPure
  have _ := @complexAbsOne_isPure; have _ := @complexAbsMul_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @complexHalfSqSplit_isPure; have _ := @realCQuarterSplit_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowMul_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @realCHalfNonneg_isPure; have _ := @realCHalfAddHalf_isPure
  have _ := @realCEqTransports_isPure; have _ := @realCAddLtMonoR_isPure
  have ⟨_, _⟩ := realCAddLeMonoLR_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @complexPoly1_isPure; have _ := complexRingOps_isPure
  have _ := @existsIntroCtxAt_isPure; have _ := @complexISq_isPure
  prove_pure




-- ============================================================
-- 2. Complex Polynomial Sequences (`ComplexSeq`), Evaluation, Division, & Shift
-- ============================================================

abbrev ComplexSeq : Ob := ℂ ^ₜ Ob.nat

theorem complexSeqOb_isPure : ComplexSeq.isPure = Bool.true := by
  have _ := complexOb_isPure; prove_pure

def cAt {Γ : Ob} (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) : Γ ⟶ ℂ :=
  Mor.eval ∘ Mor.pair c i

theorem cAt_isPure {Γ : Ob} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat}
    (hc : c.isPure = Bool.true) (hi : i.isPure = Bool.true) :
    (cAt c i).isPure = Bool.true := by
  have _ := hc; have _ := hi; prove_pure

def cAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    (cAt c i ∘ σ) ≅ cAt (c ∘ σ) (i ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair c i) σ ⟫ Proof.compCongR Mor.eval (Protop.Proof.pairComp c i σ)

def cAtCong {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq} {i₁ i₂ : Γ ⟶ Ob.nat}
    (hc : c₁ ≅ c₂) (hi : i₁ ≅ i₂) : cAt c₁ i₁ ≅ cAt c₂ i₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hc hi)

theorem cAtLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (cAtSubst σ c i).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq} {i₁ i₂ : Γ ⟶ Ob.nat} {hc : c₁ ≅ c₂} {hi : i₁ ≅ i₂},
      hc.isPure = Bool.true → hi.isPure = Bool.true → (cAtCong hc hi).isPure = Bool.true) := by
  exact ⟨fun hσ hc hi => by prove_pure, fun h1 h2 => by prove_pure⟩

def cShiftMor : ComplexSeq ⟶ ComplexSeq :=
  Mor.curry (Mor.eval ∘ Mor.pair Mor.fst (Mor.suc ∘ Mor.snd))

theorem cShiftMor_isPure : cShiftMor.isPure = Bool.true := by
  have _ := complexSeqOb_isPure; prove_pure

def cShift {Γ : Ob} (c : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cShiftMor ∘ c

theorem cShift_isPure {Γ : Ob} {c : Γ ⟶ ComplexSeq} (hc : c.isPure = Bool.true) :
    (cShift c).isPure = Bool.true := by
  have _ := hc; have _ := cShiftMor_isPure; prove_pure

def cShiftSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c : Γ ⟶ ComplexSeq) :
    (cShift c ∘ σ) ≅ cShift (c ∘ σ) :=
  Protop.Proof.ass cShiftMor c σ

def cShiftCong {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq} (hc : c₁ ≅ c₂) :
    cShift c₁ ≅ cShift c₂ :=
  Proof.compCongR cShiftMor hc

def cAtShift {Γ : Ob} (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cShift c) i ≅ cAt c (natSucT i) :=
  let body := Mor.eval ∘ Mor.pair (Mor.fst (X := ComplexSeq) (Y := Ob.nat)) (Mor.suc ∘ Mor.snd)
  Protop.Proof.betaExp body c i ⟫
  Protop.Proof.ass Mor.eval _ (Mor.pair c i) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp Mor.fst (Mor.suc ∘ Mor.snd) (Mor.pair c i) ⟫
     Protop.Proof.pairCong (Protop.Proof.pair1 c i)
       (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair c i) ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 c i)))

theorem cAtShift_isPure {Γ : Ob} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat}
    (hc : c.isPure = Bool.true) (hi : i.isPure = Bool.true) :
    (cAtShift c i).isPure = Bool.true := by
  have _ := hc; have _ := hi; have _ := cShiftMor_isPure; prove_pure

def cZeroMor : Ob.top ⟶ ComplexSeq :=
  Mor.curry (complexZeroT (Γ := Ob.top ×ₜ Ob.nat))

theorem cZeroMor_isPure : cZeroMor.isPure = Bool.true := by
  have _ := complexSeqOb_isPure; have ⟨_, _, _⟩ := complexConsts_isPure Ob.top_isPure; prove_pure

def cZeroT {Γ : Ob} : Γ ⟶ ComplexSeq :=
  cZeroMor ∘ Mor.bang Γ

theorem cZeroT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (cZeroT (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ; have _ := cZeroMor_isPure; prove_pure

def cZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (cZeroT (Γ := Γ) ∘ σ) ≅ cZeroT :=
  Protop.Proof.ass cZeroMor (Mor.bang Γ) σ ⟫ Proof.compCongR cZeroMor (Proof.bangComp σ)

def cAtZero {Γ : Ob} (i : Γ ⟶ Ob.nat) :
    cAt (cZeroT (Γ := Γ)) i ≅ complexZeroT :=
  Protop.Proof.betaExp (complexZeroT (Γ := Ob.top ×ₜ Ob.nat)) (Mor.bang Γ) i ⟫
  complexZeroSubst (Mor.pair (Mor.bang Γ) i)

theorem cAtZero_isPure {Γ : Ob} {i : Γ ⟶ Ob.nat} (hi : i.isPure = Bool.true) :
    (cAtZero i).isPure = Bool.true := by
  have _ := hi; have _ := cZeroMor_isPure; have _ := @complexZeroSubst_isPure; prove_pure

def cConsMor : (ℂ ×ₜ ComplexSeq) ⟶ ComplexSeq :=
  Mor.curry (natCaseT Mor.snd (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)))

theorem cConsMor_isPure : cConsMor.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := natCaseMor_isPure complexOb_isPure; have _ := predRaw_isPure
  prove_pure

def cCons {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cConsMor ∘ Mor.pair a c

theorem cCons_isPure {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cCons a c).isPure = Bool.true := by
  have _ := ha; have _ := hc; have _ := cConsMor_isPure; prove_pure

def cConsSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    (cCons a c ∘ σ) ≅ cCons (a ∘ σ) (c ∘ σ) :=
  binComp cConsMor σ a c

def cConsCong {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (ha : a₁ ≅ a₂) (hc : c₁ ≅ c₂) : cCons a₁ c₁ ≅ cCons a₂ c₂ :=
  binCong cConsMor ha hc

def cAtConsZero {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cAt (cCons a c) natZeroT ≅ a :=
  let σ := Mor.pair (Mor.pair a c) (natZeroT (Γ := Γ))
  let body := natCaseT (Mor.snd (X := ℂ ×ₜ ComplexSeq) (Y := Ob.nat)) (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd))
  Protop.Proof.betaExp body (Mor.pair a c) natZeroT ⟫
  natCaseSubst σ Mor.snd (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)) ⟫
  natCaseCong (Protop.Proof.pair2 (Mor.pair a c) natZeroT)
    (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ natZeroT) ⟫ Protop.Proof.pair1 a c)
    (Protop.Proof.refl _) ⟫
  natCaseZero_cong a _

def cAtConsSuc {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cCons a c) (natSucT i) ≅ cAt c i :=
  let σ := Mor.pair (Mor.pair a c) (natSucT i)
  let body := natCaseT (Mor.snd (X := ℂ ×ₜ ComplexSeq) (Y := Ob.nat)) (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd))
  let eqTail : (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd) ∘ σ) ≅ cAt c i :=
    cAtSubst σ (Mor.snd ∘ Mor.fst) (natPredT Mor.snd) ⟫
    cAtCong
      (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ (natSucT i)) ⟫ Protop.Proof.pair2 a c)
      (Protop.Proof.ass predRaw Mor.snd σ ⟫ Proof.compCongR predRaw (Protop.Proof.pair2 (Mor.pair a c) (natSucT i)) ⟫ predSuc_cong i)
  Protop.Proof.betaExp body (Mor.pair a c) (natSucT i) ⟫
  natCaseSubst σ Mor.snd (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)) ⟫
  natCaseCong (Protop.Proof.pair2 (Mor.pair a c) (natSucT i)) (Protop.Proof.refl _) eqTail ⟫
  natCaseSuc_cong i _ (cAt c i)

theorem cAtConsBeta_isPure :
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      a.isPure = Bool.true → c.isPure = Bool.true → (cAtConsZero a c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat},
      a.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (cAtConsSuc a c i).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cConsMor_isPure; have _ := @natCaseSubst_isPure; have _ := @natCaseCong_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := predRaw_isPure; have _ := @predSuc_cong_isPure; have _ := natCaseMor_isPure complexOb_isPure
  exact ⟨fun ha hc => by prove_pure, fun ha hc hi => by prove_pure⟩

def cShiftCons {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cShift (cCons a c) ≅ c :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (cShift (cCons a c) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (c ∘ Mor.fst) Mor.snd)) :=
    let pL := cAtCong (cShiftSubst Mor.fst (cCons a c) ⟫ cShiftCong (cConsSubst Mor.fst a c)) (Protop.Proof.refl Mor.snd) ⟫
      cAtShift (cCons (a ∘ Mor.fst) (c ∘ Mor.fst)) Mor.snd ⟫
      cAtConsSuc (a ∘ Mor.fst) (c ∘ Mor.fst) Mor.snd
    eqOfProof pL
  funExt hPt

theorem cShiftCons_isPure {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cShiftCons a c).isPure = Bool.true := by
  have _ := ha; have _ := hc; have _ := cShiftMor_isPure; have _ := cConsMor_isPure
  have _ := @cAtShift_isPure; have ⟨_, hSuc⟩ := cAtConsBeta_isPure; have _ := @hSuc
  have ⟨_, hAC⟩ := cAtLaws_isPure; have _ := @hAC; have _ := @funExt_isPure
  prove_pure

def cShiftZero {Γ : Ob} : cShift (cZeroT (Γ := Γ)) ≅ cZeroT :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (cShift (cZeroT (Γ := Γ)) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cZeroT (Γ := Γ) ∘ Mor.fst) Mor.snd)) :=
    let pL := cAtCong (cShiftSubst Mor.fst cZeroT ⟫ cShiftCong (cZeroSubst Mor.fst)) (Protop.Proof.refl Mor.snd) ⟫
      cAtShift cZeroT Mor.snd ⟫ cAtZero (natSucT Mor.snd)
    let pR := cAtCong (cZeroSubst Mor.fst) (Protop.Proof.refl Mor.snd) ⟫ cAtZero Mor.snd
    eqOfProof (pL ⟫ Protop.Proof.sym pR)
  funExt hPt

theorem cShiftZero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (cShiftZero (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ; have _ := cShiftMor_isPure; have _ := cZeroMor_isPure
  have _ := @cAtShift_isPure; have _ := @cAtZero_isPure
  have ⟨_, hAC⟩ := cAtLaws_isPure; have _ := @hAC; have _ := @funExt_isPure
  prove_pure

def cAddMor : (ComplexSeq ×ₜ ComplexSeq) ⟶ ComplexSeq :=
  Mor.curry (cAt (Mor.fst ∘ Mor.fst) Mor.snd +ℂ cAt (Mor.snd ∘ Mor.fst) Mor.snd)

theorem cAddMor_isPure : cAddMor.isPure = Bool.true := by
  have _ := complexSeqOb_isPure; have ⟨_, hA, _, _⟩ := complexOps_isPure; prove_pure

def cAdd {Γ : Ob} (c₁ c₂ : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cAddMor ∘ Mor.pair c₁ c₂

theorem cAdd_isPure {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (h1 : c₁.isPure = Bool.true) (h2 : c₂.isPure = Bool.true) :
    (cAdd c₁ c₂).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := cAddMor_isPure; prove_pure

def cAddSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c₁ c₂ : Γ ⟶ ComplexSeq) :
    (cAdd c₁ c₂ ∘ σ) ≅ cAdd (c₁ ∘ σ) (c₂ ∘ σ) :=
  binComp cAddMor σ c₁ c₂

def cAddCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ComplexSeq} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    cAdd a₁ b₁ ≅ cAdd a₂ b₂ :=
  binCong cAddMor ha hb

def cAtAdd {Γ : Ob} (c₁ c₂ : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cAdd c₁ c₂) i ≅ (cAt c₁ i +ℂ cAt c₂ i) :=
  let σ := Mor.pair (Mor.pair c₁ c₂) i
  Protop.Proof.betaExp (cAt (Mor.fst ∘ Mor.fst) Mor.snd +ℂ cAt (Mor.snd ∘ Mor.fst) Mor.snd) (Mor.pair c₁ c₂) i ⟫
  binComp complexAdd σ (cAt (Mor.fst ∘ Mor.fst) Mor.snd) (cAt (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
  binCong complexAdd
    (cAtSubst σ (Mor.fst ∘ Mor.fst) Mor.snd ⟫
     cAtCong (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ i) ⟫ Protop.Proof.pair1 c₁ c₂)
       (Protop.Proof.pair2 (Mor.pair c₁ c₂) i))
    (cAtSubst σ (Mor.snd ∘ Mor.fst) Mor.snd ⟫
     cAtCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ i) ⟫ Protop.Proof.pair2 c₁ c₂)
       (Protop.Proof.pair2 (Mor.pair c₁ c₂) i))

theorem cAtAdd_isPure {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat}
    (h1 : c₁.isPure = Bool.true) (h2 : c₂.isPure = Bool.true) (hi : i.isPure = Bool.true) :
    (cAtAdd c₁ c₂ i).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := hi; have _ := cAddMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure; have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  prove_pure

def cShiftAdd {Γ : Ob} (c₁ c₂ : Γ ⟶ ComplexSeq) :
    cShift (cAdd c₁ c₂) ≅ cAdd (cShift c₁) (cShift c₂) :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (cShift (cAdd c₁ c₂) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cAdd (cShift c₁) (cShift c₂) ∘ Mor.fst) Mor.snd)) :=
    let pL := cAtCong (cShiftSubst Mor.fst (cAdd c₁ c₂) ⟫ cShiftCong (cAddSubst Mor.fst c₁ c₂)) (Protop.Proof.refl Mor.snd) ⟫
      cAtShift (cAdd (c₁ ∘ Mor.fst) (c₂ ∘ Mor.fst)) Mor.snd ⟫
      cAtAdd (c₁ ∘ Mor.fst) (c₂ ∘ Mor.fst) (natSucT Mor.snd)
    let pR := cAtCong (cAddSubst Mor.fst (cShift c₁) (cShift c₂) ⟫ cAddCong (cShiftSubst Mor.fst c₁) (cShiftSubst Mor.fst c₂))
        (Protop.Proof.refl Mor.snd) ⟫
      cAtAdd (cShift (c₁ ∘ Mor.fst)) (cShift (c₂ ∘ Mor.fst)) Mor.snd ⟫
      binCong complexAdd (cAtShift (c₁ ∘ Mor.fst) Mor.snd) (cAtShift (c₂ ∘ Mor.fst) Mor.snd)
    eqOfProof (pL ⟫ Protop.Proof.sym pR)
  funExt hPt

theorem cShiftAdd_isPure {Γ : Ob} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (h1 : c₁.isPure = Bool.true) (h2 : c₂.isPure = Bool.true) :
    (cShiftAdd c₁ c₂).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := cShiftMor_isPure; have _ := cAddMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure; have _ := @cAtShift_isPure; have _ := @cAtAdd_isPure
  have ⟨_, hAC⟩ := cAtLaws_isPure; have _ := @hAC; have _ := @funExt_isPure
  prove_pure

def cScaleMor : (ℂ ×ₜ ComplexSeq) ⟶ ComplexSeq :=
  Mor.curry ((Mor.fst ∘ Mor.fst) *ℂ cAt (Mor.snd ∘ Mor.fst) Mor.snd)

theorem cScaleMor_isPure : cScaleMor.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; prove_pure

def cScale {Γ : Ob} (r : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cScaleMor ∘ Mor.pair r c

theorem cScale_isPure {Γ : Ob} {r : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hr : r.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cScale r c).isPure = Bool.true := by
  have _ := hr; have _ := hc; have _ := cScaleMor_isPure; prove_pure

def cScaleSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (r : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    (cScale r c ∘ σ) ≅ cScale (r ∘ σ) (c ∘ σ) :=
  binComp cScaleMor σ r c

def cScaleCong {Γ : Ob} {r₁ r₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (hr : r₁ ≅ r₂) (hc : c₁ ≅ c₂) : cScale r₁ c₁ ≅ cScale r₂ c₂ :=
  binCong cScaleMor hr hc

def cAtScale {Γ : Ob} (r : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cScale r c) i ≅ (r *ℂ cAt c i) :=
  let σ := Mor.pair (Mor.pair r c) i
  Protop.Proof.betaExp ((Mor.fst ∘ Mor.fst) *ℂ cAt (Mor.snd ∘ Mor.fst) Mor.snd) (Mor.pair r c) i ⟫
  binComp complexMul σ (Mor.fst ∘ Mor.fst) (cAt (Mor.snd ∘ Mor.fst) Mor.snd) ⟫
  binCong complexMul
    (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ i) ⟫ Protop.Proof.pair1 r c)
    (cAtSubst σ (Mor.snd ∘ Mor.fst) Mor.snd ⟫
     cAtCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ i) ⟫ Protop.Proof.pair2 r c)
       (Protop.Proof.pair2 (Mor.pair r c) i))

theorem cAtScale_isPure {Γ : Ob} {r : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat}
    (hr : r.isPure = Bool.true) (hc : c.isPure = Bool.true) (hi : i.isPure = Bool.true) :
    (cAtScale r c i).isPure = Bool.true := by
  have _ := hr; have _ := hc; have _ := hi; have _ := cScaleMor_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  prove_pure

def cShiftScale {Γ : Ob} (r : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cShift (cScale r c) ≅ cScale r (cShift c) :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (cShift (cScale r c) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cScale r (cShift c) ∘ Mor.fst) Mor.snd)) :=
    let pL := cAtCong (cShiftSubst Mor.fst (cScale r c) ⟫ cShiftCong (cScaleSubst Mor.fst r c)) (Protop.Proof.refl Mor.snd) ⟫
      cAtShift (cScale (r ∘ Mor.fst) (c ∘ Mor.fst)) Mor.snd ⟫
      cAtScale (r ∘ Mor.fst) (c ∘ Mor.fst) (natSucT Mor.snd)
    let pR := cAtCong (cScaleSubst Mor.fst r (cShift c) ⟫ cScaleCong (Protop.Proof.refl _) (cShiftSubst Mor.fst c))
        (Protop.Proof.refl Mor.snd) ⟫
      cAtScale (r ∘ Mor.fst) (cShift (c ∘ Mor.fst)) Mor.snd ⟫
      binCong complexMul (Protop.Proof.refl _) (cAtShift (c ∘ Mor.fst) Mor.snd)
    eqOfProof (pL ⟫ Protop.Proof.sym pR)
  funExt hPt

theorem cShiftScale_isPure {Γ : Ob} {r : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hr : r.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cShiftScale r c).isPure = Bool.true := by
  have _ := hr; have _ := hc; have _ := cShiftMor_isPure; have _ := cScaleMor_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; have _ := @cAtShift_isPure; have _ := @cAtScale_isPure
  have ⟨_, hAC⟩ := cAtLaws_isPure; have _ := @hAC; have _ := @funExt_isPure
  prove_pure

def cAddConst {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cCons (a +ℂ cAt c natZeroT) (cShift c)

theorem cAddConst_isPure {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cAddConst a c).isPure = Bool.true := by
  have _ := ha; have _ := hc; have ⟨_, hA, _, _⟩ := complexOps_isPure
  have _ := cConsMor_isPure; have _ := cShiftMor_isPure; prove_pure

def cAddConstSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    (cAddConst a c ∘ σ) ≅ cAddConst (a ∘ σ) (c ∘ σ) :=
  cConsSubst σ _ _ ⟫ cConsCong
    (binComp complexAdd σ a (cAt c natZeroT) ⟫ binCong complexAdd (Protop.Proof.refl _)
      (cAtSubst σ c natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst σ)))
    (cShiftSubst σ c)

def cAtAddConstZero {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cAt (cAddConst a c) natZeroT ≅ (a +ℂ cAt c natZeroT) :=
  cAtConsZero (a +ℂ cAt c natZeroT) (cShift c)

def cAtAddConstSuc {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cAddConst a c) (natSucT i) ≅ cAt c (natSucT i) :=
  cAtConsSuc (a +ℂ cAt c natZeroT) (cShift c) i ⟫ cAtShift c i

def cShiftAddConst {Γ : Ob} (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cShift (cAddConst a c) ≅ cShift c :=
  cShiftCons (a +ℂ cAt c natZeroT) (cShift c)

def cMulLinear {Γ : Ob} (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cAdd (cScale w c) (cCons complexZeroT c)

theorem cMulLinear_isPure {Γ : Ob} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hw : w.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cMulLinear w c).isPure = Bool.true := by
  have _ := hw; have _ := hc; have _ := cAddMor_isPure; have _ := cScaleMor_isPure; have _ := cConsMor_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hw); prove_pure

def cMulLinearSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    (cMulLinear w c ∘ σ) ≅ cMulLinear (w ∘ σ) (c ∘ σ) :=
  cAddSubst σ _ _ ⟫ cAddCong (cScaleSubst σ w c) (cConsSubst σ complexZeroT c ⟫ cConsCong (complexZeroSubst σ) (Protop.Proof.refl _))

def cAtMulLinearZero {Γ : Ob} (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) :
    cAt (cMulLinear w c) natZeroT ≅ (w *ℂ cAt c natZeroT) :=
  cAtAdd (cScale w c) (cCons complexZeroT c) natZeroT ⟫
  binCong complexAdd (cAtScale w c natZeroT) (cAtConsZero complexZeroT c) ⟫
  complexPoly1 (w *ℂ cAt c natZeroT) (.add (.atom 0) .zero) (.atom 0) rfl

def cAtMulLinearSuc {Γ : Ob} (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (cMulLinear w c) (natSucT i) ≅ ((w *ℂ cAt c (natSucT i)) +ℂ cAt c i) :=
  cAtAdd (cScale w c) (cCons complexZeroT c) (natSucT i) ⟫
  binCong complexAdd (cAtScale w c (natSucT i)) (cAtConsSuc complexZeroT c i)

theorem cAddConstMulLinearBeta_isPure :
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      a.isPure = Bool.true → c.isPure = Bool.true → (cAtAddConstZero a c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat},
      a.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (cAtAddConstSuc a c i).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      a.isPure = Bool.true → c.isPure = Bool.true → (cShiftAddConst a c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      w.isPure = Bool.true → c.isPure = Bool.true → (cAtMulLinearZero w c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {i : Γ ⟶ Ob.nat},
      w.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (cAtMulLinearSuc w c i).isPure = Bool.true) := by
  have ⟨hZ, hS⟩ := cAtConsBeta_isPure; have _ := @hZ; have _ := @hS
  have _ := @cShiftCons_isPure; have _ := @cAtShift_isPure
  have _ := @cAtAdd_isPure; have _ := @cAtScale_isPure; have _ := @complexPoly1_isPure
  have _ := complexRingOps_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := cScaleMor_isPure; have _ := cAddMor_isPure
  refine ⟨fun ha hc => ?_, fun ha hc hi => ?_, fun ha hc => ?_, fun hw hc => ?_, fun hw hc hi => ?_⟩
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor ha); prove_pure
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor ha); prove_pure
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor ha); prove_pure
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hw); prove_pure
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hw); prove_pure

-- Polynomial evaluation `polyEval d c z := ∑_{j=0}^d c_j z^j` (Horner form)
private def polyEvalCurried : Ob.nat ⟶ (ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ :=
    cAt (Mor.fst ∘ Mor.snd) natZeroT
  let sBody : ((ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ :=
    let p : ((ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ (ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) := Mor.fst
    let c := Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    let z := Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    cAt c natZeroT +ℂ (z *ℂ (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c) z)))
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem polyEvalCurried_isPure : polyEvalCurried.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cShiftMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  prove_pure

def polyEvalMor : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ := Mor.delay fun () =>
  Mor.uncurry polyEvalCurried

theorem polyEvalMor_isPure : polyEvalMor.isPure = Bool.true := by
  have _ := polyEvalCurried_isPure
  dsimp only [polyEvalMor]; exact Mor.delay_isPure (by prove_pure)

def polyEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) : Γ ⟶ ℂ :=
  polyEvalMor ∘ Mor.pair d (Mor.pair c z)

theorem polyEval_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEval d c z).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := polyEvalMor_isPure; prove_pure

def polyEvalSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    (polyEval d c z ∘ σ) ≅ polyEval (d ∘ σ) (c ∘ σ) (z ∘ σ) :=
  Protop.Proof.ass polyEvalMor (Mor.pair d (Mor.pair c z)) σ ⟫
  Proof.compCongR polyEvalMor
    (Protop.Proof.pairComp d (Mor.pair c z) σ ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.pairComp c z σ))

def polyEvalCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {z₁ z₂ : Γ ⟶ ℂ}
    (hd : d₁ ≅ d₂) (hc : c₁ ≅ c₂) (hz : z₁ ≅ z₂) :
    polyEval d₁ c₁ z₁ ≅ polyEval d₂ c₂ z₂ :=
  Proof.compCongR polyEvalMor (Protop.Proof.pairCong hd (Protop.Proof.pairCong hc hz))

private def polyEvalEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval d c z ≅ (Mor.eval ∘ Mor.pair (polyEvalCurried ∘ d) (Mor.pair c z)) :=
  Protop.Proof.ass Mor.eval (Mor.pair (polyEvalCurried ∘ Mor.fst) Mor.snd) (Mor.pair d (Mor.pair c z)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (polyEvalCurried ∘ Mor.fst) Mor.snd (Mor.pair d (Mor.pair c z)) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass polyEvalCurried Mor.fst (Mor.pair d (Mor.pair c z)) ⟫ Proof.compCongR polyEvalCurried (Protop.Proof.pair1 d (Mor.pair c z)))
       (Protop.Proof.pair2 d (Mor.pair c z)))

def polyEvalZero {Γ : Ob} (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval natZeroT c z ≅ cAt c natZeroT :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ := cAt (Mor.fst ∘ Mor.snd) natZeroT
  let sBody : ((ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ :=
    let p := Mor.fst (X := ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) (Y := ComplexSeq ×ₜ ℂ)
    let c0 := Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    let z0 := Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    cAt c0 natZeroT +ℂ (z0 *ℂ (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c0) z0)))
  let σ := Mor.pair (Mor.bang Γ) (Mor.pair c z)
  polyEvalEval natZeroT c z ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass polyEvalCurried Mor.zero (Mor.bang Γ)) ⟫
       Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry sBody)) (Mor.bang Γ))
      (Protop.Proof.refl (Mor.pair c z))) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) (Mor.pair c z) ⟫
  cAtSubst σ (Mor.fst ∘ Mor.snd) natZeroT ⟫
  cAtCong (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 (Mor.bang Γ) (Mor.pair c z)) ⟫ Protop.Proof.pair1 c z)
    (natZeroSubst σ)

def polyEvalSuc {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval (natSucT d) c z ≅ (cAt c natZeroT +ℂ (z *ℂ polyEval d (cShift c) z)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ := cAt (Mor.fst ∘ Mor.snd) natZeroT
  let sBody : ((ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ :=
    let p := Mor.fst (X := ℂ ^ₜ (ComplexSeq ×ₜ ℂ)) (Y := ComplexSeq ×ₜ ℂ)
    let c0 := Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    let z0 := Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    cAt c0 natZeroT +ℂ (z0 *ℂ (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c0) z0)))
  let σ := Mor.pair (polyEvalCurried ∘ d) (Mor.pair c z)
  let eqC : ((Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c z)) ⟫ Protop.Proof.pair1 c z
  let eqZ : ((Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd) ∘ σ) ≅ z :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ (Mor.pair c z)) ⟫ Protop.Proof.pair2 c z
  polyEvalEval (natSucT d) c z ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass polyEvalCurried Mor.suc d) ⟫
       Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry sBody)) d ⟫
       Protop.Proof.ass (Mor.curry sBody) polyEvalCurried d)
      (Protop.Proof.refl (Mor.pair c z))) ⟫
  Protop.Proof.betaExp sBody (polyEvalCurried ∘ d) (Mor.pair c z) ⟫
  binComp complexAdd σ _ _ ⟫
  binCong complexAdd
    (cAtSubst σ _ natZeroT ⟫ cAtCong eqC (natZeroSubst σ))
    (binComp complexMul σ _ _ ⟫
     binCong complexMul eqZ
       (Protop.Proof.ass Mor.eval _ σ ⟫
        Proof.compCongR Mor.eval
          (Protop.Proof.pairComp Mor.fst _ σ ⟫
           Protop.Proof.pairCong (Protop.Proof.pair1 (polyEvalCurried ∘ d) (Mor.pair c z))
             (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (cShiftSubst σ _ ⟫ cShiftCong eqC) eqZ)) ⟫
        Protop.Proof.sym (polyEvalEval d (cShift c) z)))

theorem polyEvalLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      σ.isPure = Bool.true → d.isPure = Bool.true → c.isPure = Bool.true → z.isPure = Bool.true →
      (polyEvalSubst σ d c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {z₁ z₂ : Γ ⟶ ℂ}
      {hd : d₁ ≅ d₂} {hc : c₁ ≅ c₂} {hz : z₁ ≅ z₂},
      hd.isPure = Bool.true → hc.isPure = Bool.true → hz.isPure = Bool.true → (polyEvalCong hd hc hz).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      c.isPure = Bool.true → z.isPure = Bool.true → (polyEvalZero c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      d.isPure = Bool.true → c.isPure = Bool.true → z.isPure = Bool.true → (polyEvalSuc d c z).isPure = Bool.true) := by
  have _ := polyEvalMor_isPure; have _ := polyEvalCurried_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cShiftMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ d c z hσ hd hc hz; prove_pure
  · intro Γ d₁ d₂ c₁ c₂ z₁ z₂ hd hc hz h1 h2 h3; prove_pure
  · intro Γ c z hc hz
    have _ := Ob.dom_isPure_of_mor hc
    dsimp only [polyEvalZero, polyEvalEval, polyEvalMor]; prove_pure
  · intro Γ d c z hd hc hz
    dsimp only [polyEvalSuc, polyEvalEval, polyEvalMor]; prove_pure

def polyEvalCons {Γ : Ob} (d : Γ ⟶ Ob.nat) (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval (natSucT d) (cCons a c) z ≅ (a +ℂ (z *ℂ polyEval d c z)) :=
  polyEvalSuc d (cCons a c) z ⟫
  binCong complexAdd (cAtConsZero a c) (binCong complexMul (Protop.Proof.refl z) (polyEvalCong (Protop.Proof.refl d) (cShiftCons a c) (Protop.Proof.refl z)))

theorem polyEvalCons_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalCons d a c z).isPure = Bool.true := by
  have _ := hd; have _ := ha; have _ := hc; have _ := hz
  have ⟨_, _, _, hS⟩ := polyEvalLaws_isPure; have _ := @hS
  have ⟨_, hC⟩ := polyEvalLaws_isPure; have _ := @hC
  have ⟨hCZ, _⟩ := cAtConsBeta_isPure; have _ := @hCZ; have _ := @cShiftCons_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have _ := cConsMor_isPure
  prove_pure

private def polyEvalDropLastUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ ℂ)
      (polyEval (natSucT Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) =ₜ
        (polyEval Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) +ℂ
         (cAt (Mor.fst ∘ Mor.snd) (natSucT Mor.fst) *ℂ complexPow (Mor.snd ∘ Mor.snd) (natSucT Mor.fst))))) :=
  Protop.Proof.delayFalse (fun () =>
    let d0 : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) :=
      polyEval (natSucT d0) c0 z0 =ₜ (polyEval d0 c0 z0 +ℂ (cAt c0 (natSucT d0) *ℂ complexPow z0 (natSucT d0)))
    let φ : Pred Ob.nat := forallₜ (X := ComplexSeq ×ₜ ℂ) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)
      let cz : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ (ComplexSeq ×ₜ ℂ) := Mor.snd
      let c' := Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ cz
      let z' := Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ cz
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId cz)
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId cz)
      let oneEq : natSucT (natZeroT (Γ := Ob.top ×ₜ (ComplexSeq ×ₜ ℂ))) ≅ natNumT 1 := Protop.Proof.sym (natNumSucc_cong 0)
      let pL := polyEvalSubst m _ _ _ ⟫
        polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hzM ⟫
        polyEvalSuc natZeroT c' z' ⟫
        binCong complexAdd (Protop.Proof.refl _)
          (binCong complexMul (Protop.Proof.refl _) (polyEvalZero (cShift c') z' ⟫ cAtShift c' natZeroT ⟫ cAtCong (Protop.Proof.refl _) oneEq))
      let pR := binComp complexAdd m _ _ ⟫ binCong complexAdd
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM hcM hzM ⟫ polyEvalZero c' z')
        (binComp complexMul m _ _ ⟫ binCong complexMul
          (cAtSubst m _ _ ⟫ cAtCong hcM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM ⟫ oneEq))
          (complexPowSubst m _ _ ⟫ complexPowCong hzM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM ⟫ oneEq) ⟫
           complexPowOne z')) ⟫
        complexPoly3 (cAt c' natZeroT) z' (cAt c' (natNumT 1))
          (.add (.atom 0) (.mul (.atom 2) (.atom 1))) (.add (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR))
          (eqRefl (cAt c' natZeroT +ℂ (z' *ℂ cAt c' (natNumT 1))))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)
      let d := d0; let c := c0; let z := z0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (cShift c) z)
      let σIH : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) :=
        Mor.pair d (Mor.pair (cShift c) z)
      let eqArg : ((d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)) ∘ Mor.pair Mor.id (Mor.pair (cShift c) z)) ≅ σIH :=
        Proof.prodMapPair d Mor.id Mor.id (Mor.pair (cShift c) z) ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)
      let hdIH : (d0 ∘ σIH) ≅ d := Protop.Proof.pair1 d (Mor.pair (cShift c) z)
      let hcIH : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (cShift c) z
      let hzIH : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (cShift c) z
      let eqSubIH : ((body ∘ (d ×ₘ Mor.id)) ∘ Mor.pair Mor.id (Mor.pair (cShift c) z)) ≅
          (polyEval (natSucT d) (cShift c) z =ₜ (polyEval d (cShift c) z +ℂ (cAt (cShift c) (natSucT d) *ℂ complexPow z (natSucT d)))) :=
        Protop.Proof.ass body (d ×ₘ Mor.id) (Mor.pair Mor.id (Mor.pair (cShift c) z)) ⟫ Proof.compCongR body eqArg ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc hdIH) hcIH hzIH)
          (binComp complexAdd σIH _ _ ⟫ binCong complexAdd
            (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong hdIH hcIH hzIH)
            (binComp complexMul σIH _ _ ⟫ binCong complexMul
              (cAtSubst σIH _ _ ⟫ cAtCong hcIH (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc hdIH))
              (complexPowSubst σIH _ _ ⟫ complexPowCong hzIH (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc hdIH))))
      let hIH : (φ ∘ Mor.fst) ⊢ₜ
          (polyEval (natSucT d) (cShift c) z =ₜ (polyEval d (cShift c) z +ℂ (cAt (cShift c) (natSucT d) *ℂ complexPow z (natSucT d)))) :=
        entailsCong (Protop.Proof.refl _) eqSubIH hElim
      let pStepL : polyEval (natSucT (natSucT d)) c z ≅ (cAt c natZeroT +ℂ (z *ℂ polyEval (natSucT d) (cShift c) z)) :=
        polyEvalSuc (natSucT d) c z
      let hExpanded := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof pStepL))
        (eqBinCong complexAdd (eqReflEntails (φ ∘ Mor.fst) _) (eqBinCong complexMul (eqReflEntails (φ ∘ Mor.fst) z) hIH))
      let eqAlg :
          (cAt c natZeroT +ℂ (z *ℂ (polyEval d (cShift c) z +ℂ (cAt (cShift c) (natSucT d) *ℂ complexPow z (natSucT d))))) ≅
          (polyEval (natSucT d) c z +ℂ (cAt c (natSucT (natSucT d)) *ℂ complexPow z (natSucT (natSucT d)))) :=
        complexPoly4 (cAt c natZeroT) z (polyEval d (cShift c) z) (cAt (cShift c) (natSucT d) *ℂ complexPow z (natSucT d))
          (.add (.atom 0) (.mul (.atom 1) (.add (.atom 2) (.atom 3))))
          (.add (.add (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.atom 3))) rfl ⟫
        binCong complexAdd (Protop.Proof.sym (polyEvalSuc d c z))
          (complexPoly3 z (cAt (cShift c) (natSucT d)) (complexPow z (natSucT d))
             (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl ⟫
           binCong complexMul (cAtShift c (natSucT d)) (Protop.Proof.sym (complexPowSuc z (natSucT d))))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hzM)
        (binComp complexAdd m _ _ ⟫ binCong complexAdd
          (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM hcM hzM)
          (binComp complexMul m _ _ ⟫ binCong complexMul
            (cAtSubst m _ _ ⟫ cAtCong hcM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM))
            (complexPowSubst m _ _ ⟫ complexPowCong hzM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM))))
      let hStep := entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM)
        (eqTrans hExpanded (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqAlg)))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body)) (forallIntro hStep)
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyEvalDropLastUniv_isPure : polyEvalDropLastUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cShiftMor_isPure; have _ := complexPowMor_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @cAtShift_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  have _ := @complexPowOne_isPure; have _ := @complexPowSuc_isPure
  have _ := @natIndClosed_isPure
  dsimp only [polyEvalDropLastUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalDropLast {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval (natSucT d) c z ≅ (polyEval d c z +ℂ (cAt c (natSucT d) *ℂ complexPow z (natSucT d))) :=
  let hP := entailsOfValid (tt (Γ := Γ)) (validSubst d polyEvalDropLastUniv)
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) hP) (Mor.pair c z)
  let m := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)
  let eqArg : (m ∘ Mor.pair Mor.id (Mor.pair c z)) ≅ Mor.pair d (Mor.pair c z) :=
    Proof.prodMapPair d Mor.id Mor.id (Mor.pair c z) ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId (Mor.pair c z))
  let σ := Mor.pair d (Mor.pair c z)
  let hcS : ((Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd (X := Ob.nat)) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d (Mor.pair c z)) ⟫ Protop.Proof.pair1 c z
  let hzS : ((Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd (X := Ob.nat)) ∘ σ) ≅ z :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d (Mor.pair c z)) ⟫ Protop.Proof.pair2 c z
  let hdS : (Mor.fst (X := Ob.nat) (Y := ComplexSeq ×ₜ ℂ) ∘ σ) ≅ d := Protop.Proof.pair1 d (Mor.pair c z)
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id (Mor.pair c z)) ⟫ Proof.compCongR _ eqArg ⟫ eqSubstMap σ _ _ ⟫ eqCongTerm
    (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc Mor.fst σ ⟫ Proof.compCongR Mor.suc hdS) hcS hzS)
    (binComp complexAdd σ _ _ ⟫ binCong complexAdd
      (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS hcS hzS)
      (binComp complexMul σ _ _ ⟫ binCong complexMul
        (cAtSubst σ _ _ ⟫ cAtCong hcS (Protop.Proof.ass Mor.suc Mor.fst σ ⟫ Proof.compCongR Mor.suc hdS))
        (complexPowSubst σ _ _ ⟫ complexPowCong hzS (Protop.Proof.ass Mor.suc Mor.fst σ ⟫ Proof.compCongR Mor.suc hdS))))
  proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim)

theorem polyEvalDropLast_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalDropLast d c z).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := polyEvalDropLastUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := complexPowMor_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  prove_pure

def polyEvalAtZero {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) :
    polyEval d c complexZeroT ≅ cAt c natZeroT :=
  Protop.Proof.delayFalse (fun () =>
    proofOfTtEq (natCaseAt d
      (let θ0 := (tt (Γ := Γ)) ∧ₜ (d =ₜ natZeroT)
       eqTrans (eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θ0 (Mor.pair c complexZeroT))))
         (entailsOfValid θ0 (eqOfProof (polyEvalZero c complexZeroT))))
      (let θs := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ ((d ∘ Mor.fst) =ₜ natSucT Mor.snd)
       let d' := Mor.snd (X := Γ) (Y := Ob.nat); let c' := c ∘ Mor.fst (Y := Ob.nat)
       let eqS : polyEval (natSucT d') c' complexZeroT ≅ cAt c' natZeroT :=
         polyEvalSuc d' c' complexZeroT ⟫
         binCong complexAdd (Protop.Proof.refl _)
           (complexPoly1 (polyEval d' (cShift c') complexZeroT) (.mul .zero (.atom 0)) .zero rfl) ⟫
         complexPoly1 (cAt c' natZeroT) (.add (.atom 0) .zero) (.atom 0) rfl
       let hSub := eqSubstMap Mor.fst (polyEval d c complexZeroT) (cAt c natZeroT) ⟫ eqCongTerm
         (polyEvalSubst Mor.fst d c complexZeroT ⟫ polyEvalCong (Protop.Proof.refl _) (Protop.Proof.refl c') (complexZeroSubst Mor.fst))
         (cAtSubst Mor.fst c natZeroT ⟫ cAtCong (Protop.Proof.refl c') (natZeroSubst Mor.fst))
       entailsCong (Protop.Proof.refl θs) (Protop.Proof.sym hSub)
         (eqTrans (eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θs (Mor.pair c' complexZeroT))))
           (entailsOfValid θs (eqOfProof eqS))))))
  (by exact proofOfEq_extEq _ rfl)

theorem polyEvalAtZero_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (polyEvalAtZero d c).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cShiftMor_isPure; have _ := complexRingOps_isPure
  have hΓ := Ob.dom_isPure_of_mor hd
  have hΓN : (Γ ×ₜ Ob.nat).isPure = Bool.true := by have _ := hΓ; prove_pure
  have ⟨_, _, _⟩ := complexConsts_isPure hΓ; have ⟨_, _, _⟩ := complexConsts_isPure hΓN
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @complexPoly1_isPure; have _ := @complexZeroSubst_isPure; have _ := @natCaseAt_isPure
  have _ := @proofOfTtEq_isPure
  dsimp only [polyEvalAtZero]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def complexSubSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z w : Γ ⟶ ℂ) :
    ((z -ℂ w) ∘ σ) ≅ ((z ∘ σ) -ℂ (w ∘ σ)) :=
  binComp complexAdd σ z (complexNegT w) ⟫
  binCong complexAdd (Protop.Proof.refl (z ∘ σ)) (Protop.Proof.ass complexNeg w σ)

private def complexSubCong {Γ : Ob} {z₁ z₂ w₁ w₂ : Γ ⟶ ℂ} (hz : z₁ ≅ z₂) (hw : w₁ ≅ w₂) :
    (z₁ -ℂ w₁) ≅ (z₂ -ℂ w₂) :=
  binCong complexAdd hz (Proof.compCongR complexNeg hw)

private theorem complexSubSubstCong_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z w : Γ ⟶ ℂ},
      σ.isPure = Bool.true → z.isPure = Bool.true → w.isPure = Bool.true →
      (complexSubSubst σ z w).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z₁ z₂ w₁ w₂ : Γ ⟶ ℂ} {hz : z₁ ≅ z₂} {hw : w₁ ≅ w₂},
      hz.isPure = Bool.true → hw.isPure = Bool.true →
      (complexSubCong hz hw).isPure = Bool.true) := by
  have ⟨hN, hA, _, _⟩ := complexOps_isPure
  exact ⟨fun hσ hz hw => by prove_pure, fun hz hw => by prove_pure⟩

private theorem complexSubSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z w : Γ ⟶ ℂ}
    (hσ : σ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexSubSubst σ z w).isPure = Bool.true :=
  complexSubSubstCong_isPure.1 hσ hz hw

private theorem complexSubCong_isPure {Γ : Ob} {z₁ z₂ w₁ w₂ : Γ ⟶ ℂ} {hz : z₁ ≅ z₂} {hw : w₁ ≅ w₂}
    (h1 : hz.isPure = Bool.true) (h2 : hw.isPure = Bool.true) :
    (complexSubCong hz hw).isPure = Bool.true :=
  complexSubSubstCong_isPure.2 h1 h2

private theorem cSeqSubstCong_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ}, σ.isPure = Bool.true → (cZeroSubst σ).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → a.isPure = Bool.true → c.isPure = Bool.true → (cConsSubst σ a c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {ha : a₁ ≅ a₂} {hc : c₁ ≅ c₂},
      ha.isPure = Bool.true → hc.isPure = Bool.true → (cConsCong ha hc).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {c₁ c₂ : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → c₁.isPure = Bool.true → c₂.isPure = Bool.true → (cAddSubst σ c₁ c₂).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ComplexSeq} {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂},
      ha.isPure = Bool.true → hb.isPure = Bool.true → (cAddCong ha hb).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {r : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → r.isPure = Bool.true → c.isPure = Bool.true → (cScaleSubst σ r c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {r₁ r₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {hr : r₁ ≅ r₂} {hc : c₁ ≅ c₂},
      hr.isPure = Bool.true → hc.isPure = Bool.true → (cScaleCong hr hc).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → a.isPure = Bool.true → c.isPure = Bool.true → (cAddConstSubst σ a c).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cZeroMor_isPure; have _ := cConsMor_isPure; have _ := cAddMor_isPure; have _ := cScaleMor_isPure
  have _ := cShiftMor_isPure; have ⟨_, hA, _, _⟩ := complexOps_isPure
  refine ⟨fun hσ => by prove_pure, fun hσ ha hc => by prove_pure, fun ha hc => by prove_pure,
    fun hσ h1 h2 => by prove_pure, fun ha hb => by prove_pure, fun hσ hr hc => by prove_pure,
    fun hr hc => by prove_pure, fun hσ ha hc => ?_⟩
  have hΓ := Ob.dom_isPure_of_mor ha
  have ⟨_, _, _⟩ := complexConsts_isPure hΓ
  have hΔ := Ob.dom_isPure_of_mor hσ
  have ⟨_, _, _⟩ := complexConsts_isPure hΔ
  prove_pure

private theorem cZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (cZeroSubst σ).isPure = Bool.true := cSeqSubstCong_isPure.1 hσ
private theorem cConsSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cConsSubst σ a c).isPure = Bool.true := cSeqSubstCong_isPure.2.1 hσ ha hc
private theorem cConsCong_isPure {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {ha : a₁ ≅ a₂} {hc : c₁ ≅ c₂}
    (h1 : ha.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (cConsCong ha hc).isPure = Bool.true := cSeqSubstCong_isPure.2.2.1 h1 h2
private theorem cAddSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (hσ : σ.isPure = Bool.true) (h1 : c₁.isPure = Bool.true) (h2 : c₂.isPure = Bool.true) :
    (cAddSubst σ c₁ c₂).isPure = Bool.true := cSeqSubstCong_isPure.2.2.2.1 hσ h1 h2
private theorem cAddCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ComplexSeq} {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (cAddCong ha hb).isPure = Bool.true := cSeqSubstCong_isPure.2.2.2.2.1 h1 h2
private theorem cScaleSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {r : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hσ : σ.isPure = Bool.true) (hr : r.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cScaleSubst σ r c).isPure = Bool.true := cSeqSubstCong_isPure.2.2.2.2.2.1 hσ hr hc
private theorem cScaleCong_isPure {Γ : Ob} {r₁ r₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {hr : r₁ ≅ r₂} {hc : c₁ ≅ c₂}
    (h1 : hr.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (cScaleCong hr hc).isPure = Bool.true := cSeqSubstCong_isPure.2.2.2.2.2.2.1 h1 h2
private theorem cAddConstSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cAddConstSubst σ a c).isPure = Bool.true := cSeqSubstCong_isPure.2.2.2.2.2.2.2 hσ ha hc

private def polyEvalZeroSeqUniv :
    Valid (forallₜ (X := ℂ) (polyEval Mor.fst cZeroT Mor.snd =ₜ complexZeroT)) :=
  Protop.Proof.delayFalse (fun () =>
    let d0 : (Ob.nat ×ₜ ℂ) ⟶ Ob.nat := Mor.fst
    let z0 : (Ob.nat ×ₜ ℂ) ⟶ ℂ := Mor.snd
    let body : Pred (Ob.nat ×ₜ ℂ) := polyEval d0 cZeroT z0 =ₜ complexZeroT
    let φ : Pred Ob.nat := forallₜ (X := ℂ) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := ℂ)
      let cz : (Ob.top ×ₜ ℂ) ⟶ ℂ := Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hzM : (z0 ∘ m) ≅ cz := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId cz
      let pL := polyEvalSubst m d0 cZeroT z0 ⟫ polyEvalCong hdM (cZeroSubst m) hzM ⟫ polyEvalZero cZeroT cz ⟫ cAtZero natZeroT
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL (complexZeroSubst m))) (eqRefl complexZeroT)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := ℂ)
      let d := d0; let z := z0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) z
      let σIH := Mor.pair d z
      let hSubIH := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id z) ⟫
        Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id z ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId z)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH d0 cZeroT z0 ⟫ polyEvalCong (Protop.Proof.pair1 d z) (cZeroSubst σIH) (Protop.Proof.pair2 d z))
          (complexZeroSubst σIH)
      let hIH : (φ ∘ Mor.fst) ⊢ₜ (polyEval d cZeroT z =ₜ complexZeroT) := entailsCong (Protop.Proof.refl _) hSubIH hElim
      let eqExpanded := polyEvalSuc d cZeroT z ⟫
        binCong complexAdd (cAtZero natZeroT) (binCong complexMul (Protop.Proof.refl z) (polyEvalCong (Protop.Proof.refl d) cShiftZero (Protop.Proof.refl z)))
      let hReduced := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqExpanded))
        (eqBinCong complexAdd (eqReflEntails _ complexZeroT) (eqBinCong complexMul (eqReflEntails _ z) hIH))
      let hZeroed := eqTrans hReduced (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (complexPoly1 z (.add .zero (.mul (.atom 0) .zero)) .zero rfl)))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hzM : (z0 ∘ m) ≅ z := Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId z
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm (polyEvalSubst m d0 cZeroT z0 ⟫ polyEvalCong hdM (cZeroSubst m) hzM) (complexZeroSubst m)
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hZeroed))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyEvalZeroSeqUniv_isPure : polyEvalZeroSeqUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure; have _ := cZeroMor_isPure
  have _ := cShiftMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have _ := @complexZeroSubst_isPure; have _ := @cZeroSubst_isPure; have _ := @cShiftZero_isPure
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have _ := @cAtZero_isPure; have _ := @complexPoly1_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyEvalZeroSeqUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalZeroSeq {Γ : Ob} (d : Γ ⟶ Ob.nat) (z : Γ ⟶ ℂ) :
    polyEval d cZeroT z ≅ complexZeroT :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyEvalZeroSeqUniv))) z
    let m := d ×ₘ Mor.id (X := ℂ)
    let σ := Mor.pair d z
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id z) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id z ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId z)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d z) (cZeroSubst σ) (Protop.Proof.pair2 d z)) (complexZeroSubst σ)
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyEvalZeroSeq_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalZeroSeq d z).isPure = Bool.true := by
  have _ := hd; have _ := hz; have _ := polyEvalZeroSeqUniv_isPure
  have _ := complexOb_isPure; have _ := polyEvalMor_isPure; have _ := cZeroMor_isPure
  have _ := @cZeroSubst_isPure; have _ := @complexZeroSubst_isPure
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have _ := @proofOfTtEq_isPure
  dsimp only [polyEvalZeroSeq]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def polyEvalAddUniv :
    Valid (forallₜ (X := (ComplexSeq ×ₜ ComplexSeq) ×ₜ ℂ)
      (polyEval Mor.fst (cAdd (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd) =ₜ
       (polyEval Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) +ℂ
        polyEval Mor.fst (Mor.snd ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (ComplexSeq ×ₜ ComplexSeq) ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c10 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let c20 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) :=
      polyEval d0 (cAdd c10 c20) z0 =ₜ (polyEval d0 c10 z0 +ℂ polyEval d0 c20 z0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let c1' := Mor.fst (X := ComplexSeq) ∘ Mor.fst ∘ p
      let c2' := Mor.snd (X := ComplexSeq) ∘ Mor.fst ∘ p
      let z' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hc1M : (c10 ∘ m) ≅ c1' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hc2M : (c20 ∘ m) ≅ c2' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let pL := polyEvalSubst m d0 (cAdd c10 c20) z0 ⟫ polyEvalCong hdM (cAddSubst m c10 c20 ⟫ cAddCong hc1M hc2M) hzM ⟫ polyEvalZero (cAdd c1' c2') z' ⟫ cAtAdd c1' c2' natZeroT
      let pR := binComp complexAdd m _ _ ⟫ binCong complexAdd (polyEvalSubst m d0 c10 z0 ⟫ polyEvalCong hdM hc1M hzM ⟫ polyEvalZero c1' z') (polyEvalSubst m d0 c20 z0 ⟫ polyEvalCong hdM hc2M hzM ⟫ polyEvalZero c2' z')
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (cAt c1' natZeroT +ℂ cAt c2' natZeroT))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c1 := c10; let c2 := c20; let z := z0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (Mor.pair (cShift c1) (cShift c2)) z)
      let σIH := Mor.pair d (Mor.pair (Mor.pair (cShift c1) (cShift c2)) z)
      let hc1S : (c10 ∘ σIH) ≅ cShift c1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c1) (cShift c2)) z) ⟫ Protop.Proof.pair1 (cShift c1) (cShift c2)
      let hc2S : (c20 ∘ σIH) ≅ cShift c2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c1) (cShift c2)) z) ⟫ Protop.Proof.pair2 (cShift c1) (cShift c2)
      let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair (cShift c1) (cShift c2)) z
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH d0 (cAdd c10 c20) z0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) (cAddSubst σIH c10 c20 ⟫ cAddCong hc1S hc2S) hzS)
          (binComp complexAdd σIH _ _ ⟫ binCong complexAdd (polyEvalSubst σIH d0 c10 z0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc1S hzS) (polyEvalSubst σIH d0 c20 z0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc2S hzS))
      let hIH : (φ ∘ Mor.fst) ⊢ₜ (polyEval d (cAdd (cShift c1) (cShift c2)) z =ₜ (polyEval d (cShift c1) z +ℂ polyEval d (cShift c2) z)) :=
        entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let a1 := cAt c1 natZeroT; let a2 := cAt c2 natZeroT
      let p1 := polyEval d (cShift c1) z; let p2 := polyEval d (cShift c2) z
      let eqExp := polyEvalSuc d (cAdd c1 c2) z ⟫ binCong complexAdd (cAtAdd c1 c2 natZeroT) (binCong complexMul (Protop.Proof.refl z) (polyEvalCong (Protop.Proof.refl d) (cShiftAdd c1 c2) (Protop.Proof.refl z)))
      let hStep1 := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqExp))
        (eqBinCong complexAdd (eqReflEntails _ (a1 +ℂ a2)) (eqBinCong complexMul (eqReflEntails _ z) hIH))
      let eqDist := complexPoly3 z p1 p2 (.mul (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl
      let eqReassoc := complexPoly4 a1 a2 (z *ℂ p1) (z *ℂ p2) (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))) (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3))) rfl
      let eqBack := binCong complexAdd (Protop.Proof.sym (polyEvalSuc d c1 z)) (Protop.Proof.sym (polyEvalSuc d c2 z))
      let eqAlg := binCong complexAdd (Protop.Proof.refl (a1 +ℂ a2)) eqDist ⟫ eqReassoc ⟫ eqBack
      let hRes := eqTrans hStep1 (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqAlg))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hc1M : (c10 ∘ m) ≅ c1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hc2M : (c20 ∘ m) ≅ c2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (polyEvalSubst m d0 (cAdd c10 c20) z0 ⟫ polyEvalCong hdM (cAddSubst m c10 c20 ⟫ cAddCong hc1M hc2M) hzM)
        (binComp complexAdd m _ _ ⟫ binCong complexAdd (polyEvalSubst m d0 c10 z0 ⟫ polyEvalCong hdM hc1M hzM) (polyEvalSubst m d0 c20 z0 ⟫ polyEvalCong hdM hc2M hzM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyEvalAddUniv_isPure : polyEvalAddUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure
  have _ := cAddMor_isPure; have _ := cShiftMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure; have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have _ := @cAddSubst_isPure; have _ := @cAddCong_isPure; have _ := @cAtAdd_isPure; have _ := @cShiftAdd_isPure
  have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyEvalAddUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalAdd {Γ : Ob} (d : Γ ⟶ Ob.nat) (c₁ c₂ : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval d (cAdd c₁ c₂) z ≅ (polyEval d c₁ z +ℂ polyEval d c₂ z) :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyEvalAddUniv))) (Mor.pair (Mor.pair c₁ c₂) z)
    let m := d ×ₘ Mor.id (X := (ComplexSeq ×ₜ ComplexSeq) ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair (Mor.pair c₁ c₂) z)
    let hc1 : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c₁ :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c₁ c₂) z) ⟫ Protop.Proof.pair1 c₁ c₂
    let hc2 : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c₂ :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c₁ c₂) z) ⟫ Protop.Proof.pair2 c₁ c₂
    let hzS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ z :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair c₁ c₂) z
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) (cAddSubst σ _ _ ⟫ cAddCong hc1 hc2) hzS)
        (binComp complexAdd σ _ _ ⟫ binCong complexAdd (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc1 hzS) (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc2 hzS))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyEvalAdd_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc1 : c₁.isPure = Bool.true) (hc2 : c₂.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalAdd d c₁ c₂ z).isPure = Bool.true := by
  have _ := hd; have _ := hc1; have _ := hc2; have _ := hz; have _ := polyEvalAddUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure; have _ := cAddMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure; have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @cAddSubst_isPure; have _ := @cAddCong_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [polyEvalAdd]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def polyEvalScaleUniv :
    Valid (forallₜ (X := (ℂ ×ₜ ComplexSeq) ×ₜ ℂ)
      (polyEval Mor.fst (cScale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd) =ₜ
       ((Mor.fst ∘ Mor.fst ∘ Mor.snd) *ℂ polyEval Mor.fst (Mor.snd ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (ℂ ×ₜ ComplexSeq) ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let w0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := polyEval d0 (cScale w0 c0) z0 =ₜ (w0 *ℂ polyEval d0 c0 z0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let w' := Mor.fst (X := ℂ) ∘ Mor.fst ∘ p; let c' := Mor.snd (X := ℂ) ∘ Mor.fst ∘ p; let z' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hwM : (w0 ∘ m) ≅ w' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let pL := polyEvalSubst m d0 (cScale w0 c0) z0 ⟫ polyEvalCong hdM (cScaleSubst m w0 c0 ⟫ cScaleCong hwM hcM) hzM ⟫ polyEvalZero (cScale w' c') z' ⟫ cAtScale w' c' natZeroT
      let pR := binComp complexMul m w0 (polyEval d0 c0 z0) ⟫ binCong complexMul hwM (polyEvalSubst m d0 c0 z0 ⟫ polyEvalCong hdM hcM hzM ⟫ polyEvalZero c' z')
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (w' *ℂ cAt c' natZeroT))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let w := w0; let c := c0; let z := z0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (Mor.pair w (cShift c)) z)
      let σIH := Mor.pair d (Mor.pair (Mor.pair w (cShift c)) z)
      let hwS : (w0 ∘ σIH) ≅ w := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair w (cShift c)) z) ⟫ Protop.Proof.pair1 w (cShift c)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair w (cShift c)) z) ⟫ Protop.Proof.pair2 w (cShift c)
      let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair w (cShift c)) z
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH d0 (cScale w0 c0) z0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) (cScaleSubst σIH w0 c0 ⟫ cScaleCong hwS hcS) hzS)
          (binComp complexMul σIH _ _ ⟫ binCong complexMul hwS (polyEvalSubst σIH d0 c0 z0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) hcS hzS))
      let hIH : (φ ∘ Mor.fst) ⊢ₜ (polyEval d (cScale w (cShift c)) z =ₜ (w *ℂ polyEval d (cShift c) z)) :=
        entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let a := cAt c natZeroT; let p := polyEval d (cShift c) z
      let eqExp := polyEvalSuc d (cScale w c) z ⟫ binCong complexAdd (cAtScale w c natZeroT) (binCong complexMul (Protop.Proof.refl z) (polyEvalCong (Protop.Proof.refl d) (cShiftScale w c) (Protop.Proof.refl z)))
      let hStep1 := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqExp))
        (eqBinCong complexAdd (eqReflEntails _ (w *ℂ a)) (eqBinCong complexMul (eqReflEntails _ z) hIH))
      let eqAlg := complexPoly4 w a z p (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.mul (.atom 0) (.atom 3)))) (.mul (.atom 0) (.add (.atom 1) (.mul (.atom 2) (.atom 3)))) rfl ⟫
        binCong complexMul (Protop.Proof.refl w) (Protop.Proof.sym (polyEvalSuc d c z))
      let hRes := eqTrans hStep1 (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqAlg))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hwM : (w0 ∘ m) ≅ w := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (polyEvalSubst m d0 (cScale w0 c0) z0 ⟫ polyEvalCong hdM (cScaleSubst m w0 c0 ⟫ cScaleCong hwM hcM) hzM)
        (binComp complexMul m _ _ ⟫ binCong complexMul hwM (polyEvalSubst m d0 c0 z0 ⟫ polyEvalCong hdM hcM hzM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyEvalScaleUniv_isPure : polyEvalScaleUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure
  have _ := cScaleMor_isPure; have _ := cShiftMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure; have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have _ := @cScaleSubst_isPure; have _ := @cScaleCong_isPure; have _ := @cAtScale_isPure; have _ := @cShiftScale_isPure
  have _ := @complexPoly4_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyEvalScaleUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalScale {Γ : Ob} (d : Γ ⟶ Ob.nat) (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval d (cScale w c) z ≅ (w *ℂ polyEval d c z) :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyEvalScaleUniv))) (Mor.pair (Mor.pair w c) z)
    let m := d ×ₘ Mor.id (X := (ℂ ×ₜ ComplexSeq) ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair (Mor.pair w c) z)
    let hw : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ w :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair w c) z) ⟫ Protop.Proof.pair1 w c
    let hc : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair w c) z) ⟫ Protop.Proof.pair2 w c
    let hzS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ z :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair w c) z
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) (cScaleSubst σ _ _ ⟫ cScaleCong hw hc) hzS)
        (binComp complexMul σ _ _ ⟫ binCong complexMul hw (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc hzS))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyEvalScale_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hw : w.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalScale d w c z).isPure = Bool.true := by
  have _ := hd; have _ := hw; have _ := hc; have _ := hz; have _ := polyEvalScaleUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure; have _ := cScaleMor_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @cScaleSubst_isPure; have _ := @cScaleCong_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [polyEvalScale]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalAddConst {Γ : Ob} (d : Γ ⟶ Ob.nat) (a : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval d (cAddConst a c) z ≅ (a +ℂ polyEval d c z) :=
  Protop.Proof.delayFalse (fun () =>
    proofOfTtEq (natCaseAt d
      (let θ0 := (tt (Γ := Γ)) ∧ₜ (d =ₜ natZeroT)
       let eq0 : polyEval natZeroT (cAddConst a c) z ≅ (a +ℂ polyEval natZeroT c z) :=
         polyEvalZero (cAddConst a c) z ⟫ cAtAddConstZero a c ⟫ binCong complexAdd (Protop.Proof.refl a) (Protop.Proof.sym (polyEvalZero c z))
       let hL := eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θ0 (Mor.pair (cAddConst a c) z)))
       let hR := eqBinCong complexAdd (eqReflEntails θ0 a) (eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θ0 (Mor.pair c z))))
       eqTrans (eqTrans hL (entailsOfValid θ0 (eqOfProof eq0))) (eqSymm hR))
      (let θs := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ ((d ∘ Mor.fst) =ₜ natSucT Mor.snd)
       let d' := Mor.snd (X := Γ) (Y := Ob.nat); let a' := a ∘ Mor.fst (Y := Ob.nat); let c' := c ∘ Mor.fst (Y := Ob.nat); let z' := z ∘ Mor.fst (Y := Ob.nat)
       let eqS : polyEval (natSucT d') (cAddConst a' c') z' ≅ (a' +ℂ polyEval (natSucT d') c' z') :=
         polyEvalSuc d' (cAddConst a' c') z' ⟫
         binCong complexAdd (cAtAddConstZero a' c') (binCong complexMul (Protop.Proof.refl z') (polyEvalCong (Protop.Proof.refl d') (cShiftAddConst a' c') (Protop.Proof.refl z'))) ⟫
         complexPoly3 a' (cAt c' natZeroT) (z' *ℂ polyEval d' (cShift c') z') (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl ⟫
         binCong complexAdd (Protop.Proof.refl a') (Protop.Proof.sym (polyEvalSuc d' c' z'))
       let hSub := eqSubstMap Mor.fst (polyEval d (cAddConst a c) z) (a +ℂ polyEval d c z) ⟫ eqCongTerm
         (polyEvalSubst Mor.fst d (cAddConst a c) z ⟫ polyEvalCong (Protop.Proof.refl _) (cAddConstSubst Mor.fst a c) (Protop.Proof.refl _))
         (binComp complexAdd Mor.fst a (polyEval d c z) ⟫ binCong complexAdd (Protop.Proof.refl a') (polyEvalSubst Mor.fst d c z))
       let hL := eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θs (Mor.pair (cAddConst a' c') z')))
       let hR := eqBinCong complexAdd (eqReflEntails θs a') (eqCong polyEvalMor (eqPairIntro (andElim2 _ _) (eqReflEntails θs (Mor.pair c' z'))))
       entailsCong (Protop.Proof.refl θs) (Protop.Proof.sym hSub) (eqTrans (eqTrans hL (entailsOfValid θs (eqOfProof eqS))) (eqSymm hR)))))
  (by exact proofOfEq_extEq _ rfl)

theorem polyEvalAddConst_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {a : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalAddConst d a c z).isPure = Bool.true := by
  have _ := hd; have _ := ha; have _ := hc; have _ := hz
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure
  have _ := cShiftMor_isPure; have _ := complexRingOps_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hAZ, _, hSA, _, _⟩ := cAddConstMulLinearBeta_isPure; have _ := @hAZ; have _ := @hSA
  have _ := @cAddConstSubst_isPure
  have _ := @complexPoly3_isPure; have _ := @natCaseAt_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [polyEvalAddConst]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalMulLinearRaw {Γ : Ob} (d : Γ ⟶ Ob.nat) (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyEval (natSucT d) (cMulLinear w c) z ≅
      (((z +ℂ w) *ℂ polyEval d c z) +ℂ ((w *ℂ cAt c (natSucT d)) *ℂ complexPow z (natSucT d))) :=
  let eqL := polyEvalAdd (natSucT d) (cScale w c) (cCons complexZeroT c) z ⟫
    binCong complexAdd
      (polyEvalScale (natSucT d) w c z ⟫ binCong complexMul (Protop.Proof.refl w) (polyEvalDropLast d c z))
      (polyEvalCons d complexZeroT c z)
  let p := polyEval d c z
  let t := cAt c (natSucT d) *ℂ complexPow z (natSucT d)
  eqL ⟫
  complexPoly4 p z w t (.add (.mul (.atom 2) (.add (.atom 0) (.atom 3))) (.add .zero (.mul (.atom 1) (.atom 0))))
    (.add (.mul (.add (.atom 1) (.atom 2)) (.atom 0)) (.mul (.atom 2) (.atom 3))) rfl ⟫
  binCong complexAdd (Protop.Proof.refl ((z +ℂ w) *ℂ p))
    (complexPoly3 w (cAt c (natSucT d)) (complexPow z (natSucT d))
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl)

theorem polyEvalMulLinearRaw_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hw : w.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyEvalMulLinearRaw d w c z).isPure = Bool.true := by
  have _ := hd; have _ := hw; have _ := hc; have _ := hz
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cScaleMor_isPure; have _ := cConsMor_isPure
  have _ := polyEvalMor_isPure; have _ := complexPowMor_isPure
  have hΓ := Ob.dom_isPure_of_mor hd; have ⟨_, _, _⟩ := complexConsts_isPure hΓ
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have _ := polyEvalAdd_isPure (by prove_pure : (natSucT d).isPure = Bool.true)
    (by prove_pure : (cScale w c).isPure = Bool.true) (by prove_pure : (cCons complexZeroT c).isPure = Bool.true) hz
  have _ := polyEvalScale_isPure (by prove_pure : (natSucT d).isPure = Bool.true) hw hc hz
  have _ := polyEvalDropLast_isPure hd hc hz
  have _ := polyEvalCons_isPure hd (by prove_pure : (complexZeroT (Γ := Γ)).isPure = Bool.true) hc hz
  have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure
  prove_pure

def polyEvalMulLinearOfZero {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (w : Γ ⟶ ℂ) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ)
    (hLead : θ ⊢ₜ (cAt c (natSucT d) =ₜ complexZeroT)) :
    θ ⊢ₜ (polyEval (natSucT d) (cMulLinear w c) z =ₜ ((z +ℂ w) *ℂ polyEval d c z)) :=
  let h0 := entailsOfValid θ (eqOfProof (polyEvalMulLinearRaw d w c z))
  let h1 := eqTrans h0 (eqBinCong complexAdd (eqReflEntails θ ((z +ℂ w) *ℂ polyEval d c z))
    (eqBinCong complexMul (eqBinCong complexMul (eqReflEntails θ w) hLead) (eqReflEntails θ (complexPow z (natSucT d)))))
  let h2 := eqTrans h1 (entailsOfValid θ (eqOfProof (complexPoly3 ((z +ℂ w) *ℂ polyEval d c z) w (complexPow z (natSucT d))
    (.add (.atom 0) (.mul (.mul (.atom 1) .zero) (.atom 2))) (.atom 0) rfl)))
  h2

theorem polyEvalMulLinearOfZero_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    {hLead : θ ⊢ₜ (cAt c (natSucT d) =ₜ complexZeroT)}
    (hd : d.isPure = Bool.true) (hw : w.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true)
    (hh : hLead.isPure = Bool.true) :
    (polyEvalMulLinearOfZero d w c z hLead).isPure = Bool.true := by
  have _ := hd; have _ := hw; have _ := hc; have _ := hz; have _ := hh
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cAddMor_isPure; have _ := cScaleMor_isPure; have _ := cConsMor_isPure
  have _ := polyEvalMor_isPure; have _ := complexPowMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have hΓ := Ob.dom_isPure_of_mor hd; have ⟨_, _, _⟩ := complexConsts_isPure hΓ
  have _ := entails_ant_isPure hh; have _ := polyEvalMulLinearRaw_isPure hd hw hc hz; have _ := @complexPoly3_isPure
  prove_pure

private abbrev DivLinearState : Ob := Ob.nat ×ₜ (ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ))

private def polyDivLinearState : Ob.nat ⟶ DivLinearState :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cShift (Mor.fst ∘ Mor.snd)
  let zPair : Ob.top ⟶ DivLinearState := Mor.pair natZeroT (Mor.curry zBody)
  let sBody : (DivLinearState ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    let d'' := Mor.fst (X := Ob.nat) ∘ Mor.fst
    let p := Mor.snd (X := Ob.nat) ∘ Mor.fst
    let c := Mor.fst (X := ComplexSeq) ∘ Mor.snd
    let r := Mor.snd (X := ComplexSeq) ∘ Mor.snd
    cCons (polyEval (natSucT d'') (cShift c) r) (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c) r))
  let sPair : DivLinearState ⟶ DivLinearState := Mor.pair (natSucT Mor.fst) (Mor.curry sBody)
  Mor.natRec zPair sPair

private theorem polyDivLinearState_isPure : polyDivLinearState.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := polyEvalMor_isPure
  prove_pure

def polyDivLinearCurried : Ob.nat ⟶ (ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) :=
  Mor.snd ∘ polyDivLinearState

theorem polyDivLinearCurried_isPure : polyDivLinearCurried.isPure = Bool.true := by
  have _ := polyDivLinearState_isPure; prove_pure

def polyDivLinear {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℂ) : Γ ⟶ ComplexSeq :=
  Mor.eval ∘ Mor.pair (polyDivLinearCurried ∘ d) (Mor.pair c r)

theorem polyDivLinear_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (polyDivLinear d c r).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hr; have _ := polyDivLinearCurried_isPure; prove_pure

def polyDivLinearSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℂ) :
    (polyDivLinear d c r ∘ σ) ≅ polyDivLinear (d ∘ σ) (c ∘ σ) (r ∘ σ) :=
  Protop.Proof.ass Mor.eval _ σ ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp _ _ σ ⟫
    Protop.Proof.pairCong (Protop.Proof.ass polyDivLinearCurried d σ) (Protop.Proof.pairComp c r σ))

def polyDivLinearCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℂ}
    (hd : d₁ ≅ d₂) (hc : c₁ ≅ c₂) (hr : r₁ ≅ r₂) :
    polyDivLinear d₁ c₁ r₁ ≅ polyDivLinear d₂ c₂ r₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong (Proof.compCongR polyDivLinearCurried hd) (Protop.Proof.pairCong hc hr))

private def polyDivLinearStateFst : (Mor.fst (X := Ob.nat) ∘ polyDivLinearState) ≅ Mor.id :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cShift (Mor.fst ∘ Mor.snd)
  let zPair : Ob.top ⟶ DivLinearState := Mor.pair natZeroT (Mor.curry zBody)
  let sBody : (DivLinearState ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cCons (polyEval (natSucT (Mor.fst ∘ Mor.fst)) (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))
      (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd)))
  let sPair : DivLinearState ⟶ DivLinearState := Mor.pair (natSucT Mor.fst) (Mor.curry sBody)
  let pz : ((Mor.fst ∘ polyDivLinearState) ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass Mor.fst polyDivLinearState Mor.zero ⟫
    Proof.compCongR Mor.fst (Protop.Proof.recZ zPair sPair) ⟫
    Protop.Proof.pair1 natZeroT (Mor.curry zBody) ⟫
    Proof.compCongR Mor.zero (Protop.Proof.term _ _) ⟫ Protop.Proof.rightId Mor.zero
  let ps : ((Mor.fst ∘ polyDivLinearState) ∘ Mor.suc) ≅ (Mor.suc ∘ (Mor.fst ∘ polyDivLinearState)) :=
    Protop.Proof.ass Mor.fst polyDivLinearState Mor.suc ⟫
    Proof.compCongR Mor.fst (Protop.Proof.recS zPair sPair) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst sPair polyDivLinearState) ⟫
    Proof.compCongL (Protop.Proof.pair1 (natSucT Mor.fst) (Mor.curry sBody)) polyDivLinearState ⟫
    Protop.Proof.ass Mor.suc Mor.fst polyDivLinearState
  Protop.Proof.recUnique Mor.zero Mor.suc (Mor.fst ∘ polyDivLinearState) pz ps ⟫
  Protop.Proof.sym (Protop.Proof.recUnique Mor.zero Mor.suc Mor.id (Protop.Proof.leftId Mor.zero)
    (Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)))

private theorem polyDivLinearStateFst_isPure : polyDivLinearStateFst.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyDivLinearState_isPure; have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := polyEvalMor_isPure
  dsimp only [polyDivLinearStateFst]
  have _ := @Proof.recUnique_isPure
  prove_pure

def polyDivLinearZero {Γ : Ob} (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℂ) :
    polyDivLinear natZeroT c r ≅ cShift c :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cShift (Mor.fst ∘ Mor.snd)
  let zPair : Ob.top ⟶ DivLinearState := Mor.pair natZeroT (Mor.curry zBody)
  let sBody : (DivLinearState ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cCons (polyEval (natSucT (Mor.fst ∘ Mor.fst)) (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))
      (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd)))
  let sPair : DivLinearState ⟶ DivLinearState := Mor.pair (natSucT Mor.fst) (Mor.curry sBody)
  let eqZ : (polyDivLinearCurried ∘ natZeroT (Γ := Γ)) ≅ (Mor.curry zBody ∘ Mor.bang Γ) :=
    Protop.Proof.ass Mor.snd polyDivLinearState natZeroT ⟫
    Proof.compCongR Mor.snd (Protop.Proof.sym (Protop.Proof.ass polyDivLinearState Mor.zero (Mor.bang Γ)) ⟫
      Proof.compCongL (Protop.Proof.recZ zPair sPair) (Mor.bang Γ)) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd zPair (Mor.bang Γ)) ⟫
    Proof.compCongL (Protop.Proof.pair2 natZeroT (Mor.curry zBody)) (Mor.bang Γ)
  let σ := Mor.pair (Mor.bang Γ) (Mor.pair c r)
  let eqC : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair1 c r
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqZ (Protop.Proof.refl (Mor.pair c r))) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) (Mor.pair c r) ⟫
  cShiftSubst σ _ ⟫ cShiftCong eqC

def polyDivLinearSuc {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℂ) :
    polyDivLinear (natSucT d) c r ≅ cCons (polyEval (natSucT d) (cShift c) r) (polyDivLinear d (cShift c) r) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cShift (Mor.fst ∘ Mor.snd)
  let zPair : Ob.top ⟶ DivLinearState := Mor.pair natZeroT (Mor.curry zBody)
  let sBody : (DivLinearState ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cCons (polyEval (natSucT (Mor.fst ∘ Mor.fst)) (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))
      (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd)))
  let sPair : DivLinearState ⟶ DivLinearState := Mor.pair (natSucT Mor.fst) (Mor.curry sBody)
  let eqS : (polyDivLinearCurried ∘ natSucT d) ≅ (Mor.curry sBody ∘ (polyDivLinearState ∘ d)) :=
    Protop.Proof.ass Mor.snd polyDivLinearState (natSucT d) ⟫
    Proof.compCongR Mor.snd (Protop.Proof.sym (Protop.Proof.ass polyDivLinearState Mor.suc d) ⟫
      Proof.compCongL (Protop.Proof.recS zPair sPair) d ⟫ Protop.Proof.ass sPair polyDivLinearState d) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd sPair (polyDivLinearState ∘ d)) ⟫
    Proof.compCongL (Protop.Proof.pair2 (natSucT Mor.fst) (Mor.curry sBody)) (polyDivLinearState ∘ d)
  let σ := Mor.pair (polyDivLinearState ∘ d) (Mor.pair c r)
  let eqD : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ d :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ (Mor.pair c r)) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst polyDivLinearState d) ⟫ Proof.compCongL polyDivLinearStateFst d ⟫ Protop.Proof.leftId d
  let eqP : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ (polyDivLinearCurried ∘ d) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ (Mor.pair c r)) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd polyDivLinearState d)
  let eqC : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair1 c r
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair2 c r
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqS (Protop.Proof.refl (Mor.pair c r))) ⟫
  Protop.Proof.betaExp sBody (polyDivLinearState ∘ d) (Mor.pair c r) ⟫
  cConsSubst σ _ _ ⟫ cConsCong
    (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc eqD) (cShiftSubst σ _ ⟫ cShiftCong eqC) eqR)
    (Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqP (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (cShiftSubst σ _ ⟫ cShiftCong eqC) eqR)))

theorem polyDivLinearLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℂ},
      σ.isPure = Bool.true → d.isPure = Bool.true → c.isPure = Bool.true → r.isPure = Bool.true →
      (polyDivLinearSubst σ d c r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℂ}
      {hd : d₁ ≅ d₂} {hc : c₁ ≅ c₂} {hr : r₁ ≅ r₂},
      hd.isPure = Bool.true → hc.isPure = Bool.true → hr.isPure = Bool.true →
      (polyDivLinearCong hd hc hr).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℂ},
      c.isPure = Bool.true → r.isPure = Bool.true → (polyDivLinearZero c r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℂ},
      d.isPure = Bool.true → c.isPure = Bool.true → r.isPure = Bool.true → (polyDivLinearSuc d c r).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyDivLinearCurried_isPure; have _ := polyDivLinearState_isPure; have _ := polyDivLinearStateFst_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := polyEvalMor_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ d c r hσ hd hc hr; prove_pure
  · intro Γ d₁ d₂ c₁ c₂ r₁ r₂ hd hc hr h1 h2 h3; prove_pure
  · intro Γ c r hc hr; have _ := Ob.dom_isPure_of_mor hc; dsimp only [polyDivLinearZero]; prove_pure
  · intro Γ d c r hd hc hr; dsimp only [polyDivLinearSuc]; prove_pure

private def polyDivLinearLeadUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ ℂ)
      (cAt (polyDivLinear Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)) Mor.fst =ₜ
       cAt (Mor.fst ∘ Mor.snd) (natSucT Mor.fst))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd
    let r0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := cAt (polyDivLinear d0 c0 r0) d0 =ₜ cAt c0 (natSucT d0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let c' := Mor.fst (X := ComplexSeq) ∘ Mor.snd; let r' := Mor.snd (X := ComplexSeq) ∘ Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hrM : (r0 ∘ m) ≅ r' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let pL := cAtSubst m _ _ ⟫ cAtCong (polyDivLinearSubst m d0 c0 r0 ⟫ polyDivLinearCong hdM hcM hrM ⟫ polyDivLinearZero c' r') hdM
      let pR := cAtSubst m _ _ ⟫ cAtCong hcM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) ⟫ Protop.Proof.sym (cAtShift c' natZeroT)
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (cAt (cShift c') natZeroT))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let r := r0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (cShift c) r)
      let σIH := Mor.pair d (Mor.pair (cShift c) r)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (cShift c) r
      let hrS : (r0 ∘ σIH) ≅ r := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (cShift c) r
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (cAtSubst σIH _ _ ⟫ cAtCong (polyDivLinearSubst σIH d0 c0 r0 ⟫ polyDivLinearCong (Protop.Proof.pair1 d _) hcS hrS) (Protop.Proof.pair1 d _))
          (cAtSubst σIH _ _ ⟫ cAtCong hcS (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _)))
      let hIH := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let eq1 := cAtCong (polyDivLinearSuc d c r) (Protop.Proof.refl (natSucT d)) ⟫
        cAtConsSuc (polyEval (natSucT d) (cShift c) r) (polyDivLinear d (cShift c) r) d
      let hRes := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eq1))
        (eqTrans hIH (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (cAtShift c (natSucT d)))))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hrM : (r0 ∘ m) ≅ r := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (cAtSubst m _ _ ⟫ cAtCong (polyDivLinearSubst m d0 c0 r0 ⟫ polyDivLinearCong hdM hcM hrM) hdM)
        (cAtSubst m _ _ ⟫ cAtCong hcM (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyDivLinearLeadUniv_isPure : polyDivLinearLeadUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyDivLinearCurried_isPure; have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := polyEvalMor_isPure
  have ⟨hDLS, hDLC, hDLZ, hDLSu⟩ := polyDivLinearLaws_isPure
  have _ := @hDLS; have _ := @hDLC; have _ := @hDLZ; have _ := @hDLSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @cAtShift_isPure; have ⟨_, hCS⟩ := cAtConsBeta_isPure; have _ := @hCS
  have _ := @natIndClosed_isPure
  dsimp only [polyDivLinearLeadUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyDivLinearLead {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℂ) :
    cAt (polyDivLinear d c r) d ≅ cAt c (natSucT d) :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyDivLinearLeadUniv))) (Mor.pair c r)
    let m := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair c r)
    let hc : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ c := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 c r
    let hr : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ r := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 c r
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (cAtSubst σ _ _ ⟫ cAtCong (polyDivLinearSubst σ _ _ _ ⟫ polyDivLinearCong (Protop.Proof.pair1 d _) hc hr) (Protop.Proof.pair1 d _))
        (cAtSubst σ _ _ ⟫ cAtCong hc (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _)))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyDivLinearLead_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (polyDivLinearLead d c r).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hr; have _ := polyDivLinearLeadUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyDivLinearCurried_isPure
  have ⟨hDLS, hDLC, _, _⟩ := polyDivLinearLaws_isPure; have _ := @hDLS; have _ := @hDLC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @proofOfTtEq_isPure
  dsimp only [polyDivLinearLead]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def polyDivLinearSpecUniv :
    Valid (forallₜ (X := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ)
      (polyEval (natSucT Mor.fst) (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) =ₜ
       (((Mor.snd ∘ Mor.snd -ℂ (Mor.snd ∘ Mor.fst ∘ Mor.snd)) *ℂ
         polyEval Mor.fst (polyDivLinear Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd)) +ℂ
        polyEval (natSucT Mor.fst) (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let r0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) :=
      polyEval (natSucT d0) c0 z0 =ₜ
        (((z0 -ℂ r0) *ℂ polyEval d0 (polyDivLinear d0 c0 r0) z0) +ℂ polyEval (natSucT d0) c0 r0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let c' := Mor.fst (X := ComplexSeq) ∘ Mor.fst ∘ p; let r' := Mor.snd (X := ComplexSeq) ∘ Mor.fst ∘ p; let z' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hrM : (r0 ∘ m) ≅ r' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let a0 := cAt c' natZeroT; let a1 := cAt c' (natSucT natZeroT)
      let eval1 (u : (Ob.top ×ₜ Param) ⟶ ℂ) : polyEval (natSucT natZeroT) c' u ≅ (a0 +ℂ (u *ℂ a1)) :=
        polyEvalSuc natZeroT c' u ⟫ binCong complexAdd (Protop.Proof.refl a0) (binCong complexMul (Protop.Proof.refl u) (polyEvalZero (cShift c') u ⟫ cAtShift c' natZeroT))
      let pL := polyEvalSubst m _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hzM ⟫ eval1 z'
      let pR := binComp complexAdd m _ _ ⟫ binCong complexAdd
        (binComp complexMul m _ _ ⟫ binCong complexMul (complexSubSubst m z0 r0 ⟫ complexSubCong hzM hrM)
          (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM (polyDivLinearSubst m d0 c0 r0 ⟫ polyDivLinearCong hdM hcM hrM ⟫ polyDivLinearZero c' r') hzM ⟫ polyEvalZero (cShift c') z' ⟫ cAtShift c' natZeroT))
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hrM ⟫ eval1 r') ⟫
        Protop.Proof.sym (complexPoly4 a0 a1 z' r' (.add (.atom 0) (.mul (.atom 2) (.atom 1))) (.add (.mul (.sub (.atom 2) (.atom 3)) (.atom 1)) (.add (.atom 0) (.mul (.atom 3) (.atom 1)))) rfl)
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (a0 +ℂ (z' *ℂ a1)))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let r := r0; let z := z0
      let c' := cShift c
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (Mor.pair c' r) z)
      let σIH := Mor.pair d (Mor.pair (Mor.pair c' r) z)
      let hcS : (c0 ∘ σIH) ≅ c' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c' r) z) ⟫ Protop.Proof.pair1 c' r
      let hrS : (r0 ∘ σIH) ≅ r := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c' r) z) ⟫ Protop.Proof.pair2 c' r
      let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair c' r) z
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _)) hcS hzS)
          (binComp complexAdd σIH _ _ ⟫ binCong complexAdd
            (binComp complexMul σIH _ _ ⟫ binCong complexMul (complexSubSubst σIH z0 r0 ⟫ complexSubCong hzS hrS)
              (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) (polyDivLinearSubst σIH d0 c0 r0 ⟫ polyDivLinearCong (Protop.Proof.pair1 d _) hcS hrS) hzS))
            (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _)) hcS hrS))
      let q' := polyEval d (polyDivLinear d c' r) z
      let Pr' := polyEval (natSucT d) c' r; let Pz' := polyEval (natSucT d) c' z
      let c0Term := cAt c natZeroT
      let hIH : (φ ∘ Mor.fst) ⊢ₜ (Pz' =ₜ (((z -ℂ r) *ℂ q') +ℂ Pr')) := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let hLHS := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (polyEvalSuc (natSucT d) c z)))
        (eqBinCong complexAdd (eqReflEntails _ c0Term) (eqBinCong complexMul (eqReflEntails _ z) hIH))
      let eq1 := complexPoly4 z r q' Pr' (.mul (.atom 0) (.add (.mul (.sub (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)))
        (.add (.mul (.sub (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 0) (.atom 3))) rfl
      let eq2 := complexPoly3 z r Pr' (.mul (.atom 0) (.atom 2)) (.add (.mul (.sub (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl
      let eq3 := complexPoly4 c0Term ((z -ℂ r) *ℂ (z *ℂ q')) ((z -ℂ r) *ℂ Pr') (r *ℂ Pr')
        (.add (.atom 0) (.add (.atom 1) (.add (.atom 2) (.atom 3)))) (.add (.add (.atom 2) (.atom 1)) (.add (.atom 0) (.atom 3))) rfl
      let eq4L := Protop.Proof.sym (complexPoly4 z r q' Pr' (.mul (.sub (.atom 0) (.atom 1)) (.add (.atom 3) (.mul (.atom 0) (.atom 2))))
        (.add (.mul (.sub (.atom 0) (.atom 1)) (.atom 3)) (.mul (.sub (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2)))) rfl)
      let eq4 := binCong complexAdd (eq4L ⟫ binCong complexMul (Protop.Proof.refl (z -ℂ r)) (Protop.Proof.sym (polyEvalCong (Protop.Proof.refl (natSucT d)) (polyDivLinearSuc d c r) (Protop.Proof.refl z) ⟫ polyEvalCons d Pr' (polyDivLinear d c' r) z)))
        (Protop.Proof.sym (polyEvalSuc (natSucT d) c r))
      let eqAlg := binCong complexAdd (Protop.Proof.refl c0Term) (eq1 ⟫ binCong complexAdd (Protop.Proof.refl _) eq2) ⟫ eq3 ⟫ eq4
      let hRes := eqTrans hLHS (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqAlg))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hrM : (r0 ∘ m) ≅ r := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hzM)
        (binComp complexAdd m _ _ ⟫ binCong complexAdd
          (binComp complexMul m _ _ ⟫ binCong complexMul (complexSubSubst m z0 r0 ⟫ complexSubCong hzM hrM)
            (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM (polyDivLinearSubst m d0 c0 r0 ⟫ polyDivLinearCong hdM hcM hrM) hzM))
          (polyEvalSubst m _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hcM hrM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyDivLinearSpecUniv_isPure : polyDivLinearSpecUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyDivLinearCurried_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := polyEvalMor_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hDLS, hDLC, hDLZ, hDLSu⟩ := polyDivLinearLaws_isPure; have _ := @hDLS; have _ := @hDLC; have _ := @hDLZ; have _ := @hDLSu
  have _ := @polyEvalCons_isPure; have _ := @cAtShift_isPure
  have _ := @complexSubSubst_isPure; have _ := @complexSubCong_isPure
  have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyDivLinearSpecUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyDivLinearSpec {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r z : Γ ⟶ ℂ) :
    polyEval (natSucT d) c z ≅ (((z -ℂ r) *ℂ polyEval d (polyDivLinear d c r) z) +ℂ polyEval (natSucT d) c r) :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyDivLinearSpecUniv))) (Mor.pair (Mor.pair c r) z)
    let m := d ×ₘ Mor.id (X := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair (Mor.pair c r) z)
    let hc : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c r) z) ⟫ Protop.Proof.pair1 c r
    let hr : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ r :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c r) z) ⟫ Protop.Proof.pair2 c r
    let hzS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ z :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair c r) z
    let hdS := Protop.Proof.pair1 d (Mor.pair (Mor.pair c r) z)
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc hdS) hc hzS)
        (binComp complexAdd σ _ _ ⟫ binCong complexAdd
          (binComp complexMul σ _ _ ⟫ binCong complexMul (complexSubSubst σ _ _ ⟫ complexSubCong hzS hr)
            (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS (polyDivLinearSubst σ _ _ _ ⟫ polyDivLinearCong hdS hc hr) hzS))
          (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc hdS) hc hr))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyDivLinearSpec_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hr : r.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyDivLinearSpec d c r z).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hr; have _ := hz; have _ := polyDivLinearSpecUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure; have _ := polyDivLinearCurried_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure
  have _ := @hPS; have _ := @hPC; have ⟨hDLS, hDLC, _, _⟩ := polyDivLinearLaws_isPure; have _ := @hDLS; have _ := @hDLC
  have _ := @complexSubSubst_isPure; have _ := @complexSubCong_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [polyDivLinearSpec]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyRootFactor {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r z : Γ ⟶ ℂ)
    (hRoot : θ ⊢ₜ (polyEval (natSucT d) c r =ₜ complexZeroT)) :
    θ ⊢ₜ (polyEval (natSucT d) c z =ₜ ((z -ℂ r) *ℂ polyEval d (polyDivLinear d c r) z)) :=
  let h0 := entailsOfValid θ (eqOfProof (polyDivLinearSpec d c r z))
  let h1 := eqTrans h0 (eqBinCong complexAdd (eqReflEntails θ ((z -ℂ r) *ℂ polyEval d (polyDivLinear d c r) z)) hRoot)
  eqTrans h1 (entailsOfValid θ (eqOfProof (rAddZeroR_cong complexRingOps ((z -ℂ r) *ℂ polyEval d (polyDivLinear d c r) z))))

theorem polyRootFactor_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r z : Γ ⟶ ℂ}
    {hRoot : θ ⊢ₜ (polyEval (natSucT d) c r =ₜ complexZeroT)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hr : r.isPure = Bool.true) (hz : z.isPure = Bool.true)
    (hh : hRoot.isPure = Bool.true) :
    (polyRootFactor d c r z hRoot).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hr; have _ := hz; have _ := hh
  have _ := polyDivLinearSpec_isPure hd hc hr hz; have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := polyDivLinearCurried_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure; have _ := @rAddZeroR_cong_isPure; have _ := entails_ant_isPure hh
  prove_pure

def complexQuadFactorOfApart {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT)) :
    θ ⊢ₜ (existsₜ (X := ℂ ×ₜ ℂ) (forallₜ (X := ℂ)
      (polyEval (natNumT 2)
        (cCons (c ∘ (Mor.fst ∘ Mor.fst)) (cCons (b ∘ (Mor.fst ∘ Mor.fst)) (cCons complexOneT cZeroT)))
        Mor.snd =ₜ
       ((Mor.snd -ℂ (Mor.fst ∘ Mor.snd ∘ Mor.fst)) *ℂ (Mor.snd -ℂ (Mor.snd ∘ Mor.snd ∘ Mor.fst)))))) :=
  let φ : Pred (Γ ×ₜ (ℂ ×ₜ ℂ)) := forallₜ (X := ℂ)
    (polyEval (natNumT 2)
      (cCons (c ∘ (Mor.fst ∘ Mor.fst)) (cCons (b ∘ (Mor.fst ∘ Mor.fst)) (cCons complexOneT cZeroT)))
      Mor.snd =ₜ
     ((Mor.snd -ℂ (Mor.fst ∘ Mor.snd ∘ Mor.fst)) *ℂ (Mor.snd -ℂ (Mor.snd ∘ Mor.snd ∘ Mor.fst))))
  let θ1 : Pred (Γ ×ₜ ℂ) := (θ ∘ Mor.fst) ∧ₜ ((((Mor.snd *ℂ Mor.snd) +ℂ ((b ∘ Mor.fst) *ℂ Mor.snd)) +ℂ (c ∘ Mor.fst)) =ₜ complexZeroT)
  let r1 := Mor.snd (X := Γ) (Y := ℂ)
  let b1 := b ∘ Mor.fst (X := Γ) (Y := ℂ); let c1 := c ∘ Mor.fst (X := Γ) (Y := ℂ)
  let r2 := complexNegT (r1 +ℂ b1)
  let b0 : ((Γ ×ₜ (ℂ ×ₜ ℂ)) ×ₜ ℂ) ⟶ ℂ := b ∘ (Mor.fst ∘ Mor.fst)
  let c0 : ((Γ ×ₜ (ℂ ×ₜ ℂ)) ×ₜ ℂ) ⟶ ℂ := c ∘ (Mor.fst ∘ Mor.fst)
  let z0 : ((Γ ×ₜ (ℂ ×ₜ ℂ)) ×ₜ ℂ) ⟶ ℂ := Mor.snd
  let r10 : ((Γ ×ₜ (ℂ ×ₜ ℂ)) ×ₜ ℂ) ⟶ ℂ := Mor.fst ∘ Mor.snd ∘ Mor.fst
  let r20 : ((Γ ×ₜ (ℂ ×ₜ ℂ)) ×ₜ ℂ) ⟶ ℂ := Mor.snd ∘ Mor.snd ∘ Mor.fst
  let body1 := (polyEval (natNumT 2) (cCons c0 (cCons b0 (cCons complexOneT cZeroT))) z0) =ₜ ((z0 -ℂ r10) *ℂ (z0 -ℂ r20))
  let bodySubst : (body1 ∘ (Mor.pair (Mor.fst (Y := ℂ)) (Mor.pair r1 r2) ×ₘ Mor.id)) ≅ _ :=
    let σ := Mor.pair (Mor.fst (Y := ℂ)) (Mor.pair r1 r2) ×ₘ Mor.id (X := ℂ)
    let bz := b ∘ Mor.fst (Y := ℂ) ∘ Mor.fst (Y := ℂ); let cz := c ∘ Mor.fst (Y := ℂ) ∘ Mor.fst (Y := ℂ)
    let r1z := Mor.snd (X := Γ) ∘ Mor.fst (Y := ℂ); let r2z := r2 ∘ Mor.fst (Y := ℂ)
    let zz := Mor.snd (X := Γ ×ₜ ℂ) (Y := ℂ)
    let eqFst := Proof.fstProdMap (Mor.pair Mor.fst (Mor.pair r1 r2)) Mor.id
    let eqFF : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ (Mor.fst (Y := ℂ) ∘ Mor.fst (Y := ℂ)) :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst eqFst ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair (Mor.fst (Y := ℂ)) (Mor.pair r1 r2)) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair1 (Mor.fst (Y := ℂ)) (Mor.pair r1 r2)) Mor.fst
    let eqB : (b0 ∘ σ) ≅ bz := Protop.Proof.ass b (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR b eqFF
    let eqC : (c0 ∘ σ) ≅ cz := Protop.Proof.ass c (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR c eqFF
    let eqSnd : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ (Mor.pair r1 r2 ∘ Mor.fst) :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd eqFst ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair (Mor.fst (Y := ℂ)) (Mor.pair r1 r2)) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair2 (Mor.fst (Y := ℂ)) (Mor.pair r1 r2)) Mor.fst
    let eqR1 : (r10 ∘ σ) ≅ r1z :=
      Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.fst eqSnd ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair r1 r2) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 r1 r2) Mor.fst
    let eqR2 : (r20 ∘ σ) ≅ r2z :=
      Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.snd eqSnd ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair r1 r2) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 r1 r2) Mor.fst
    let eqZ : (z0 ∘ σ) ≅ zz := Proof.sndProdMap (Mor.pair Mor.fst (Mor.pair r1 r2)) Mor.id ⟫ Protop.Proof.leftId zz
    let eqSeq : (cCons c0 (cCons b0 (cCons complexOneT cZeroT)) ∘ σ) ≅ cCons cz (cCons bz (cCons complexOneT cZeroT)) :=
      cConsSubst σ _ _ ⟫ cConsCong eqC (cConsSubst σ _ _ ⟫ cConsCong eqB (cConsSubst σ _ _ ⟫ cConsCong (complexOneSubst σ) (cZeroSubst σ)))
    eqSubstMap σ _ _ ⟫ eqCongTerm
      (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (natNumSubst 2 σ) eqSeq eqZ)
      (binComp complexMul σ _ _ ⟫ binCong complexMul (complexSubSubst σ z0 r10 ⟫ complexSubCong eqZ eqR1) (complexSubSubst σ z0 r20 ⟫ complexSubCong eqZ eqR2))
  let bz := b ∘ Mor.fst (Y := ℂ) ∘ Mor.fst (Y := ℂ); let cz := c ∘ Mor.fst (Y := ℂ) ∘ Mor.fst (Y := ℂ)
  let r1z := Mor.snd (X := Γ) ∘ Mor.fst (Y := ℂ); let zz := Mor.snd (X := Γ ×ₜ ℂ) (Y := ℂ)
  let eqEval : polyEval (natNumT 2) (cCons cz (cCons bz (cCons complexOneT cZeroT))) zz ≅ (cz +ℂ (zz *ℂ (bz +ℂ (zz *ℂ complexOneT)))) :=
    polyEvalCong (natNumSucc_cong 1) (Protop.Proof.refl _) (Protop.Proof.refl _) ⟫
    polyEvalCons (natNumT 1) cz (cCons bz (cCons complexOneT cZeroT)) zz ⟫
    binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _)
      (polyEvalCong (natNumSucc_cong 0) (Protop.Proof.refl _) (Protop.Proof.refl _) ⟫
       polyEvalCons natZeroT bz (cCons complexOneT cZeroT) zz ⟫
       binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _)
         (polyEvalZero (cCons complexOneT cZeroT) zz ⟫ cAtConsZero complexOneT cZeroT))))
  let eqPoly : (cz +ℂ (zz *ℂ (bz +ℂ (zz *ℂ complexOneT)))) ≅
      (((zz -ℂ r1z) *ℂ (zz -ℂ (r2 ∘ Mor.fst))) +ℂ (((r1z *ℂ r1z) +ℂ (bz *ℂ r1z)) +ℂ cz)) :=
    let eqR2Sub : (r2 ∘ Mor.fst (Y := ℂ)) ≅ complexNegT (r1z +ℂ bz) :=
      Protop.Proof.ass complexNeg _ Mor.fst ⟫ Proof.compCongR complexNeg (binComp complexAdd Mor.fst r1 b1 ⟫ binCong complexAdd (Protop.Proof.refl r1z) (Protop.Proof.ass b Mor.fst Mor.fst))
    complexPoly4 zz r1z bz cz
      (.add (.atom 3) (.mul (.atom 0) (.add (.atom 2) (.mul (.atom 0) .one))))
      (.add (.mul (.sub (.atom 0) (.atom 1)) (.sub (.atom 0) (.neg (.add (.atom 1) (.atom 2)))))
        (.add (.add (.mul (.atom 1) (.atom 1)) (.mul (.atom 2) (.atom 1))) (.atom 3))) rfl ⟫
    binCong complexAdd (binCong complexMul (Protop.Proof.refl _) (complexSubCong (Protop.Proof.refl _) (Protop.Proof.sym eqR2Sub))) (Protop.Proof.refl _)
  let hRootZ : (θ1 ∘ Mor.fst (Y := ℂ)) ⊢ₜ ((((r1z *ℂ r1z) +ℂ (bz *ℂ r1z)) +ℂ cz) =ₜ complexZeroT) :=
    let hSub := eqSubstMap (Mor.fst (Y := ℂ)) (((r1 *ℂ r1) +ℂ (b1 *ℂ r1)) +ℂ c1) complexZeroT ⟫ eqCongTerm
      (binComp complexAdd Mor.fst _ _ ⟫ binCong complexAdd
        (binComp complexAdd Mor.fst _ _ ⟫ binCong complexAdd (binComp complexMul Mor.fst r1 r1)
          (binComp complexMul Mor.fst b1 r1 ⟫ binCong complexMul (Protop.Proof.ass b Mor.fst Mor.fst) (Protop.Proof.refl _)))
        (Protop.Proof.ass c Mor.fst Mor.fst))
      (complexZeroSubst Mor.fst)
    entailsCong (Protop.Proof.refl _) hSub (entailsSubst Mor.fst (andElim2 _ _))
  let hFactorZ : (θ1 ∘ Mor.fst (Y := ℂ)) ⊢ₜ
      (polyEval (natNumT 2) (cCons cz (cCons bz (cCons complexOneT cZeroT))) zz =ₜ ((zz -ℂ r1z) *ℂ (zz -ℂ (r2 ∘ Mor.fst)))) :=
    let h1 := eqTrans (entailsOfValid _ (eqOfProof (eqEval ⟫ eqPoly)))
      (eqBinCong complexAdd (eqReflEntails _ ((zz -ℂ r1z) *ℂ (zz -ℂ (r2 ∘ Mor.fst)))) hRootZ)
    eqTrans h1 (entailsOfValid _ (eqOfProof (rAddZeroR_cong complexRingOps ((zz -ℂ r1z) *ℂ (zz -ℂ (r2 ∘ Mor.fst))))))
  let hWit : θ1 ⊢ₜ (φ ∘ Mor.pair Mor.fst (Mor.pair r1 r2)) :=
    entailsCong (Protop.Proof.refl θ1) (Protop.Proof.sym (forallSubst (Mor.pair Mor.fst (Mor.pair r1 r2)) body1))
      (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym bodySubst) hFactorZ))
  existsElimCtx (complexQuadExistsOfApart h) (existsIntroCtxAt Mor.fst (Mor.pair r1 r2) hWit)

theorem complexQuadFactorOfApart_isPure {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT)}
    (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexQuadFactorOfApart h).isPure = Bool.true := by
  have _ := hb; have _ := hc; have _ := hh
  have _ := complexQuadExistsOfApart_isPure hb hc hh
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  have _ := complexRingOps_isPure
  have ⟨hPS, hPC, hPZ, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ
  have _ := @polyEvalCons_isPure; have ⟨hCZ, _⟩ := cAtConsBeta_isPure; have _ := @hCZ
  have _ := @cConsSubst_isPure; have _ := @cConsCong_isPure
  have _ := @complexOneSubst_isPure; have _ := @cZeroSubst_isPure; have _ := @complexZeroSubst_isPure
  have _ := @natNumSubst_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @complexSubSubst_isPure; have _ := @complexSubCong_isPure
  have _ := @complexPoly4_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @existsIntroCtxAt_isPure
  have _ := entails_ant_isPure hh
  prove_pure

private def cAddConstCong {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (ha : a₁ ≅ a₂) (hc : c₁ ≅ c₂) :
    cAddConst a₁ c₁ ≅ cAddConst a₂ c₂ :=
  cConsCong (binCong complexAdd ha (cAtCong hc (Protop.Proof.refl natZeroT))) (cShiftCong hc)

private def cMulLinearCong {Γ : Ob} {w₁ w₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    (hw : w₁ ≅ w₂) (hc : c₁ ≅ c₂) :
    cMulLinear w₁ c₁ ≅ cMulLinear w₂ c₂ :=
  cAddCong (cScaleCong hw hc) (cConsCong (Protop.Proof.refl complexZeroT) hc)

private theorem cSeqExtCong_isPure :
    (∀ {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {ha : a₁ ≅ a₂} {hc : c₁ ≅ c₂},
      ha.isPure = Bool.true → hc.isPure = Bool.true → (cAddConstCong ha hc).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {w₁ w₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq} {hw : w₁ ≅ w₂} {hc : c₁ ≅ c₂},
      hw.isPure = Bool.true → hc.isPure = Bool.true → (cMulLinearCong hw hc).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := cScaleMor_isPure; have _ := cAddMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure
  refine ⟨fun {Γ} {a₁} {_} {_} {_} {ha} {_} h1 h2 => ?_, fun {Γ} {w₁} {_} {_} {_} {hw} {_} h1 h2 => ?_⟩
  · have _ := Proof.dom_isPure h1; prove_pure
  · have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor (Proof.lhs_isPure h1)); prove_pure

private theorem cAddConstCong_isPure {Γ : Ob} {a₁ a₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    {ha : a₁ ≅ a₂} {hc : c₁ ≅ c₂} (h1 : ha.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (cAddConstCong ha hc).isPure = Bool.true := cSeqExtCong_isPure.1 h1 h2

private theorem cMulLinearCong_isPure {Γ : Ob} {w₁ w₂ : Γ ⟶ ℂ} {c₁ c₂ : Γ ⟶ ComplexSeq}
    {hw : w₁ ≅ w₂} {hc : c₁ ≅ c₂} (h1 : hw.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (cMulLinearCong hw hc).isPure = Bool.true := cSeqExtCong_isPure.2 h1 h2

private def cMulLinearSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {w : Γ ⟶ ℂ} {c : Γ ⟶ ComplexSeq}
    (hσ : σ.isPure = Bool.true) (hw : w.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (cMulLinearSubst σ w c).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cAddMor_isPure; have _ := cScaleMor_isPure; have _ := cConsMor_isPure
  have _ := @complexZeroSubst_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hσ)
  have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hw)
  prove_pure

private def polyShiftCurried : Ob.nat ⟶ (ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cCons (cAt (Mor.fst ∘ Mor.snd) natZeroT) cZeroT
  let sBody : ((ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    let p := Mor.fst (X := ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) (Y := ComplexSeq ×ₜ ℂ)
    let c := Mor.fst (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    let z := Mor.snd (X := ComplexSeq) (Y := ℂ) ∘ Mor.snd
    cAddConst (cAt c natZeroT) (cMulLinear z (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c) z)))
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem polyShiftCurried_isPure : polyShiftCurried.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cConsMor_isPure; have _ := cZeroMor_isPure; have _ := cShiftMor_isPure
  have _ := cScaleMor_isPure; have _ := cAddMor_isPure; have ⟨_, hA, _, _⟩ := complexOps_isPure
  prove_pure

def polyShiftMor : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := Mor.delay fun () =>
  Mor.eval ∘ Mor.pair (polyShiftCurried ∘ Mor.fst) Mor.snd

theorem polyShiftMor_isPure : polyShiftMor.isPure = Bool.true := by
  have _ := polyShiftCurried_isPure; exact Mor.delay_isPure (by prove_pure)

def polyShift {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) : Γ ⟶ ComplexSeq :=
  polyShiftMor ∘ Mor.pair d (Mor.pair c z)

theorem polyShift_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyShift d c z).isPure = Bool.true := by
  have _ := polyShiftMor_isPure; prove_pure

private def polyShiftEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyShift d c z ≅ (Mor.eval ∘ Mor.pair (polyShiftCurried ∘ d) (Mor.pair c z)) :=
  Protop.Proof.ass Mor.eval (Mor.pair (polyShiftCurried ∘ Mor.fst) Mor.snd) (Mor.pair d (Mor.pair c z)) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (polyShiftCurried ∘ Mor.fst) Mor.snd (Mor.pair d (Mor.pair c z)) ⟫
     Protop.Proof.pairCong (Protop.Proof.ass polyShiftCurried Mor.fst _ ⟫ Proof.compCongR polyShiftCurried (Protop.Proof.pair1 d (Mor.pair c z)))
       (Protop.Proof.pair2 d (Mor.pair c z)))

def polyShiftSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    (polyShift d c z ∘ σ) ≅ polyShift (d ∘ σ) (c ∘ σ) (z ∘ σ) :=
  Protop.Proof.ass polyShiftMor _ σ ⟫
  Proof.compCongR polyShiftMor (Protop.Proof.pairComp d (Mor.pair c z) σ ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.pairComp c z σ))

def polyShiftCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {z₁ z₂ : Γ ⟶ ℂ}
    (hd : d₁ ≅ d₂) (hc : c₁ ≅ c₂) (hz : z₁ ≅ z₂) :
    polyShift d₁ c₁ z₁ ≅ polyShift d₂ c₂ z₂ :=
  Proof.compCongR polyShiftMor (Protop.Proof.pairCong hd (Protop.Proof.pairCong hc hz))

def polyShiftZero {Γ : Ob} (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyShift natZeroT c z ≅ cCons (cAt c natZeroT) cZeroT :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cCons (cAt (Mor.fst ∘ Mor.snd) natZeroT) cZeroT
  let sBody : ((ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cAddConst (cAt (Mor.fst ∘ Mor.snd) natZeroT)
      (cMulLinear (Mor.snd ∘ Mor.snd) (Mor.eval ∘ Mor.pair Mor.fst (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))))
  let σ := Mor.pair (Mor.bang Γ) (Mor.pair c z)
  let eqC : ((Mor.fst (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c z)) ⟫ Protop.Proof.pair1 c z
  polyShiftEval natZeroT c z ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairCong
    (Protop.Proof.sym (Protop.Proof.ass polyShiftCurried Mor.zero (Mor.bang Γ)) ⟫
     Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry sBody)) (Mor.bang Γ))
    (Protop.Proof.refl (Mor.pair c z))) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) (Mor.pair c z) ⟫
  cConsSubst σ _ _ ⟫ cConsCong (cAtSubst σ _ natZeroT ⟫ cAtCong eqC (natZeroSubst σ)) (cZeroSubst σ)

def polyShiftSuc {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    polyShift (natSucT d) c z ≅ cAddConst (cAt c natZeroT) (cMulLinear z (polyShift d (cShift c) z)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq := cCons (cAt (Mor.fst ∘ Mor.snd) natZeroT) cZeroT
  let sBody : ((ComplexSeq ^ₜ (ComplexSeq ×ₜ ℂ)) ×ₜ (ComplexSeq ×ₜ ℂ)) ⟶ ComplexSeq :=
    cAddConst (cAt (Mor.fst ∘ Mor.snd) natZeroT)
      (cMulLinear (Mor.snd ∘ Mor.snd) (Mor.eval ∘ Mor.pair Mor.fst (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))))
  let σ := Mor.pair (polyShiftCurried ∘ d) (Mor.pair c z)
  let eqC : ((Mor.fst (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c z)) ⟫ Protop.Proof.pair1 c z
  let eqZ : ((Mor.snd (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ z :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ (Mor.pair c z)) ⟫ Protop.Proof.pair2 c z
  polyShiftEval (natSucT d) c z ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairCong
    (Protop.Proof.sym (Protop.Proof.ass polyShiftCurried Mor.suc d) ⟫
     Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry sBody)) d ⟫
     Protop.Proof.ass (Mor.curry sBody) polyShiftCurried d)
    (Protop.Proof.refl (Mor.pair c z))) ⟫
  Protop.Proof.betaExp sBody (polyShiftCurried ∘ d) (Mor.pair c z) ⟫
  cAddConstSubst σ _ _ ⟫ cAddConstCong (cAtSubst σ _ natZeroT ⟫ cAtCong eqC (natZeroSubst σ))
    (cMulLinearSubst σ _ _ ⟫ cMulLinearCong eqZ
      (Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
        (Protop.Proof.pairComp Mor.fst _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 (polyShiftCurried ∘ d) (Mor.pair c z))
          (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (cShiftSubst σ _ ⟫ cShiftCong eqC) eqZ)) ⟫
       Protop.Proof.sym (polyShiftEval d (cShift c) z)))

theorem polyShiftLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      σ.isPure = Bool.true → d.isPure = Bool.true → c.isPure = Bool.true → z.isPure = Bool.true →
      (polyShiftSubst σ d c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {z₁ z₂ : Γ ⟶ ℂ}
      {hd : d₁ ≅ d₂} {hc : c₁ ≅ c₂} {hz : z₁ ≅ z₂},
      hd.isPure = Bool.true → hc.isPure = Bool.true → hz.isPure = Bool.true →
      (polyShiftCong hd hc hz).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      c.isPure = Bool.true → z.isPure = Bool.true → (polyShiftZero c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ},
      d.isPure = Bool.true → c.isPure = Bool.true → z.isPure = Bool.true → (polyShiftSuc d c z).isPure = Bool.true) := by
  have _ := polyShiftMor_isPure; have _ := polyShiftCurried_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cConsMor_isPure; have _ := cZeroMor_isPure; have _ := cShiftMor_isPure
  have _ := cScaleMor_isPure; have _ := cAddMor_isPure; have ⟨_, hA, _, _⟩ := complexOps_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @cConsSubst_isPure; have _ := @cZeroSubst_isPure
  have _ := @cAddConstSubst_isPure; have _ := @cAddConstCong_isPure
  have _ := @cMulLinearSubst_isPure; have _ := @cMulLinearCong_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ d c z hσ hd hc hz; prove_pure
  · intro Γ d₁ d₂ c₁ c₂ z₁ z₂ hd hc hz h1 h2 h3; prove_pure
  · intro Γ c z hc hz
    have _ := Ob.dom_isPure_of_mor hc
    dsimp only [polyShiftZero, polyShiftEval, polyShiftMor]; prove_pure
  · intro Γ d c z hd hc hz
    have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hd)
    dsimp only [polyShiftSuc, polyShiftEval, polyShiftMor]; prove_pure

private def polyShiftTailZeroUniv :
    Valid (forallₜ (X := (ComplexSeq ×ₜ ℂ) ×ₜ Ob.nat)
      (cAt (polyShift Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd))
        (natSucT Mor.fst +ₙ (Mor.snd ∘ Mor.snd)) =ₜ complexZeroT)) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (ComplexSeq ×ₜ ℂ) ×ₜ Ob.nat
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let k0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := cAt (polyShift d0 c0 z0) (natSucT d0 +ₙ k0) =ₜ complexZeroT
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let c' := Mor.fst (X := ComplexSeq) ∘ Mor.fst ∘ p; let z' := Mor.snd (X := ComplexSeq) ∘ Mor.fst ∘ p; let k' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hkM : (k0 ∘ m) ≅ k' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let pL := cAtSubst m _ _ ⟫
        cAtCong (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM ⟫ polyShiftZero c' z')
          (binComp add m (natSucT d0) k0 ⟫ binCong add (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hkM ⟫
           addSucL_cong natZeroT k' ⟫ Proof.compCongR Mor.suc (addZeroL_cong k')) ⟫
        cAtConsSuc (cAt c' natZeroT) cZeroT k' ⟫ cAtZero k'
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL (complexZeroSubst m))) (eqRefl complexZeroT)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let z := z0; let k := k0
      let mkIH (kk : (Ob.nat ×ₜ Param) ⟶ Ob.nat) :
          (φ ∘ Mor.fst) ⊢ₜ (cAt (polyShift d (cShift c) z) (natSucT d +ₙ kk) =ₜ complexZeroT) :=
        let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (Mor.pair (cShift c) z) kk)
        let σIH := Mor.pair d (Mor.pair (Mor.pair (cShift c) z) kk)
        let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c) z) kk) ⟫ Protop.Proof.pair1 (cShift c) z
        let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c) z) kk) ⟫ Protop.Proof.pair2 (cShift c) z
        let hkS : (k0 ∘ σIH) ≅ kk := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair (cShift c) z) kk
        let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
          eqSubstMap σIH _ _ ⟫ eqCongTerm
            (cAtSubst σIH _ _ ⟫ cAtCong (polyShiftSubst σIH d0 c0 z0 ⟫ polyShiftCong (Protop.Proof.pair1 d _) hcS hzS)
              (binComp add σIH (natSucT d0) k0 ⟫ binCong add (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _)) hkS))
            (complexZeroSubst σIH)
        entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let hIHk := mkIH k
      let hIHsk := entailsCong (Protop.Proof.refl _) (eqCongTerm (cAtCong (Protop.Proof.refl _) (addSucR_cong (natSucT d) k)) (Protop.Proof.refl _)) (mkIH (natSucT k))
      let q' := polyShift d (cShift c) z
      let eqExp := cAtCong (polyShiftSuc d c z) (addSucL_cong (natSucT d) k) ⟫
        cAtAddConstSuc (cAt c natZeroT) (cMulLinear z q') (natSucT d +ₙ k) ⟫
        cAtMulLinearSuc z q' (natSucT d +ₙ k)
      let hStep := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eqExp))
        (eqBinCong complexAdd (eqBinCong complexMul (eqReflEntails _ z) hIHsk) hIHk)
      let hZ := eqTrans hStep (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (complexPoly1 z (.add (.mul (.atom 0) .zero) .zero) .zero rfl)))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hkM : (k0 ∘ m) ≅ k := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (cAtSubst m _ _ ⟫ cAtCong (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM)
          (binComp add m (natSucT d0) k0 ⟫ binCong add (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM) hkM))
        (complexZeroSubst m)
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hZ))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyShiftTailZeroUniv_isPure : polyShiftTailZeroUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  have _ := cScaleMor_isPure; have _ := cAddMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure; have _ := @complexZeroSubst_isPure
  have ⟨hShS, hShC, hShZ, hShSu⟩ := polyShiftLaws_isPure
  have _ := @hShS; have _ := @hShC; have _ := @hShZ; have _ := @hShSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨_, hCS⟩ := cAtConsBeta_isPure; have _ := @hCS; have _ := @cAtZero_isPure
  have ⟨_, hAAS, _, _, hMLS⟩ := cAddConstMulLinearBeta_isPure; have _ := @hAAS; have _ := @hMLS
  have _ := @addZeroL_cong_isPure; have _ := @addSucL_cong_isPure; have _ := @addSucR_cong_isPure
  have _ := @complexPoly1_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyShiftTailZeroUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyShiftTailZero {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) (k : Γ ⟶ Ob.nat) :
    cAt (polyShift d c z) (natSucT d +ₙ k) ≅ complexZeroT :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyShiftTailZeroUniv))) (Mor.pair (Mor.pair c z) k)
    let m := d ×ₘ Mor.id (X := (ComplexSeq ×ₜ ℂ) ×ₜ Ob.nat)
    let σ := Mor.pair d (Mor.pair (Mor.pair c z) k)
    let hc : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c z) k) ⟫ Protop.Proof.pair1 c z
    let hzS : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ z :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c z) k) ⟫ Protop.Proof.pair2 c z
    let hk : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ k :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair c z) k
    let hdS := Protop.Proof.pair1 d (Mor.pair (Mor.pair c z) k)
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (cAtSubst σ _ _ ⟫ cAtCong (polyShiftSubst σ _ _ _ ⟫ polyShiftCong hdS hc hzS)
          (binComp add σ _ _ ⟫ binCong add (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc hdS) hk))
        (complexZeroSubst σ)
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyShiftTailZero_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ} {k : Γ ⟶ Ob.nat}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (polyShiftTailZero d c z k).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := hk; have _ := polyShiftTailZeroUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure
  have ⟨hShS, hShC, _, _⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @complexZeroSubst_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [polyShiftTailZero]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def polyShiftLeadUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ ℂ)
      (cAt (polyShift Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)) Mor.fst =ₜ
       cAt (Mor.fst ∘ Mor.snd) Mor.fst)) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := cAt (polyShift d0 c0 z0) d0 =ₜ cAt c0 d0
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let c' := Mor.fst (X := ComplexSeq) ∘ Mor.snd; let z' := Mor.snd (X := ComplexSeq) ∘ Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let pL := cAtSubst m _ _ ⟫ cAtCong (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM ⟫ polyShiftZero c' z') hdM ⟫ cAtConsZero (cAt c' natZeroT) cZeroT
      let pR := cAtSubst m _ _ ⟫ cAtCong hcM hdM
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (cAt c' natZeroT))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let z := z0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (cShift c) z)
      let σIH := Mor.pair d (Mor.pair (cShift c) z)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (cShift c) z
      let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (cShift c) z
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (cAtSubst σIH _ _ ⟫ cAtCong (polyShiftSubst σIH d0 c0 z0 ⟫ polyShiftCong (Protop.Proof.pair1 d _) hcS hzS) (Protop.Proof.pair1 d _))
          (cAtSubst σIH _ _ ⟫ cAtCong hcS (Protop.Proof.pair1 d _))
      let hIH := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let q' := polyShift d (cShift c) z
      let eqZeroTail : cAt q' (natSucT d) ≅ complexZeroT :=
        cAtCong (Protop.Proof.refl q') (Protop.Proof.sym (addZeroR_cong (natSucT d))) ⟫ polyShiftTailZero d (cShift c) z natZeroT
      let eq1 := cAtCong (polyShiftSuc d c z) (Protop.Proof.refl (natSucT d)) ⟫
        cAtAddConstSuc (cAt c natZeroT) (cMulLinear z q') d ⟫
        cAtMulLinearSuc z q' d ⟫
        binCong complexAdd (binCong complexMul (Protop.Proof.refl z) eqZeroTail) (Protop.Proof.refl _)
      let hStep := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eq1))
        (eqBinCong complexAdd (eqReflEntails _ (z *ℂ complexZeroT)) hIH)
      let hDone := eqTrans hStep (entailsOfValid (φ ∘ Mor.fst)
        (eqOfProof (complexPoly2 z (cAt (cShift c) d) (.add (.mul (.atom 0) .zero) (.atom 1)) (.atom 1) rfl ⟫ cAtShift c d)))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (cAtSubst m _ _ ⟫ cAtCong (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM) hdM)
        (cAtSubst m _ _ ⟫ cAtCong hcM hdM)
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hDone))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyShiftLeadUniv_isPure : polyShiftLeadUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  have _ := cScaleMor_isPure; have _ := cAddMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure
  have ⟨hShS, hShC, hShZ, hShSu⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC; have _ := @hShZ; have _ := @hShSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hCZ, _⟩ := cAtConsBeta_isPure; have _ := @hCZ; have _ := @cAtShift_isPure
  have ⟨_, hAAS, _, _, hMLS⟩ := cAddConstMulLinearBeta_isPure; have _ := @hAAS; have _ := @hMLS
  have _ := @addZeroR_cong_isPure; have _ := @polyShiftTailZero_isPure
  have _ := @complexPoly2_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyShiftLeadUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyShiftLead {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    cAt (polyShift d c z) d ≅ cAt c d :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyShiftLeadUniv))) (Mor.pair c z)
    let m := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair c z)
    let hc : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ c := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 c z
    let hzS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ z := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 c z
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (cAtSubst σ _ _ ⟫ cAtCong (polyShiftSubst σ _ _ _ ⟫ polyShiftCong (Protop.Proof.pair1 d _) hc hzS) (Protop.Proof.pair1 d _))
        (cAtSubst σ _ _ ⟫ cAtCong hc (Protop.Proof.pair1 d _))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyShiftLead_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyShiftLead d c z).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := polyShiftLeadUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure
  have ⟨hShS, hShC, _, _⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @proofOfTtEq_isPure
  dsimp only [polyShiftLead]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def polyShiftSpecUniv :
    Valid (forallₜ (X := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ)
      (polyEval Mor.fst (polyShift Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd) =ₜ
       polyEval Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) ((Mor.snd ∘ Mor.fst ∘ Mor.snd) +ℂ (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let z0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let w0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := polyEval d0 (polyShift d0 c0 z0) w0 =ₜ polyEval d0 c0 (z0 +ℂ w0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let c' := Mor.fst (X := ComplexSeq) ∘ Mor.fst ∘ p; let z' := Mor.snd (X := ComplexSeq) ∘ Mor.fst ∘ p; let w' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hzM : (z0 ∘ m) ≅ z' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hwM : (w0 ∘ m) ≅ w' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let pL := polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM ⟫ polyShiftZero c' z') hwM ⟫
        polyEvalZero (cCons (cAt c' natZeroT) cZeroT) w' ⟫ cAtConsZero (cAt c' natZeroT) cZeroT
      let pR := polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM hcM (binComp complexAdd m z0 w0 ⟫ binCong complexAdd hzM hwM) ⟫ polyEvalZero c' (z' +ℂ w')
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL pR)) (eqRefl (cAt c' natZeroT))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let z := z0; let w := w0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (Mor.pair (cShift c) z) w)
      let σIH := Mor.pair d (Mor.pair (Mor.pair (cShift c) z) w)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c) z) w) ⟫ Protop.Proof.pair1 (cShift c) z
      let hzS : (z0 ∘ σIH) ≅ z := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair (cShift c) z) w) ⟫ Protop.Proof.pair2 (cShift c) z
      let hwS : (w0 ∘ σIH) ≅ w := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair (cShift c) z) w
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm
          (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) (polyShiftSubst σIH d0 c0 z0 ⟫ polyShiftCong (Protop.Proof.pair1 d _) hcS hzS) hwS)
          (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) hcS (binComp complexAdd σIH z0 w0 ⟫ binCong complexAdd hzS hwS))
      let hIH := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let q' := polyShift d (cShift c) z
      let hTailZero : (φ ∘ Mor.fst) ⊢ₜ (cAt q' (natSucT d) =ₜ complexZeroT) :=
        entailsOfValid (φ ∘ Mor.fst) (eqOfProof (cAtCong (Protop.Proof.refl q') (Protop.Proof.sym (addZeroR_cong (natSucT d))) ⟫ polyShiftTailZero d (cShift c) z natZeroT))
      let hMulLin := polyEvalMulLinearOfZero d z q' w hTailZero
      let eq1 := polyEvalCong (Protop.Proof.refl (natSucT d)) (polyShiftSuc d c z) (Protop.Proof.refl w) ⟫
        polyEvalAddConst (natSucT d) (cAt c natZeroT) (cMulLinear z q') w
      let hStep1 := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof eq1))
        (eqBinCong complexAdd (eqReflEntails _ (cAt c natZeroT))
          (eqTrans hMulLin (eqBinCong complexMul (entailsOfValid _ (eqOfProof (complexPoly2 w z (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) rfl))) hIH)))
      let hRes := eqTrans hStep1 (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (Protop.Proof.sym (polyEvalSuc d c (z +ℂ w)))))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hzM : (z0 ∘ m) ≅ z := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hwM : (w0 ∘ m) ≅ w := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM (polyShiftSubst m d0 c0 z0 ⟫ polyShiftCong hdM hcM hzM) hwM)
        (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM hcM (binComp complexAdd m z0 w0 ⟫ binCong complexAdd hzM hwM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyShiftSpecUniv_isPure : polyShiftSpecUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure; have _ := polyEvalMor_isPure
  have _ := cShiftMor_isPure; have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  have _ := cScaleMor_isPure; have _ := cAddMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have ⟨hShS, hShC, hShZ, hShSu⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC; have _ := @hShZ; have _ := @hShSu
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hCZ, _⟩ := cAtConsBeta_isPure; have _ := @hCZ; have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @addZeroR_cong_isPure; have _ := @polyShiftTailZero_isPure
  have _ := @polyEvalAddConst_isPure; have _ := @polyEvalMulLinearOfZero_isPure
  have _ := @complexPoly2_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyShiftSpecUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyShiftSpec {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z w : Γ ⟶ ℂ) :
    polyEval d (polyShift d c z) w ≅ polyEval d c (z +ℂ w) :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid (tt (Γ := Γ)) (validSubst d polyShiftSpecUniv))) (Mor.pair (Mor.pair c z) w)
    let m := d ×ₘ Mor.id (X := (ComplexSeq ×ₜ ℂ) ×ₜ ℂ)
    let σ := Mor.pair d (Mor.pair (Mor.pair c z) w)
    let hc : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ c :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c z) w) ⟫ Protop.Proof.pair1 c z
    let hzS : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ z :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (Mor.pair c z) w) ⟫ Protop.Proof.pair2 c z
    let hw : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ w :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (Mor.pair c z) w
    let hdS := Protop.Proof.pair1 d (Mor.pair (Mor.pair c z) w)
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm
        (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS (polyShiftSubst σ _ _ _ ⟫ polyShiftCong hdS hc hzS) hw)
        (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS hc (binComp complexAdd σ _ _ ⟫ binCong complexAdd hzS hw))
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem polyShiftSpec_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z w : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (polyShiftSpec d c z w).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := hw; have _ := polyShiftSpecUniv_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure; have _ := polyEvalMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure
  have ⟨hShS, hShC, _, _⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @proofOfTtEq_isPure
  dsimp only [polyShiftSpec]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyShiftZeroAt {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ) :
    cAt (polyShift d c z) natZeroT ≅ polyEval d c z :=
  Protop.Proof.sym (polyEvalAtZero d (polyShift d c z)) ⟫
  polyShiftSpec d c z complexZeroT ⟫
  polyEvalCong (Protop.Proof.refl d) (Protop.Proof.refl c) (rAddZeroR_cong complexRingOps z)

theorem polyShiftZeroAt_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (polyShiftZeroAt d c z).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyShiftMor_isPure; have _ := polyEvalMor_isPure
  have ⟨_, hA, _, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hd)
  have ⟨_, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPC
  have _ := @polyEvalAtZero_isPure; have _ := @polyShiftSpec_isPure; have _ := @rAddZeroR_cong_isPure
  prove_pure

private def natSucLeSuc {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ b)) : θ ⊢ₜ (natSucT a ≤ₙ natSucT b) :=
  natLeOfAdd (natSucT a) (natSucT b) (b -ₙ a)
    (eqTrans (entailsOfValid θ (eqOfProof (addSucL_cong a (b -ₙ a)))) (eqCong Mor.suc (natLeAddWitness h)))

private theorem natSucLeSuc_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natSucLeSuc h).isPure = Bool.true := by
  have _ := hh; have _ := entails_ant_isPure hh
  have _ := @natLeOfAdd_isPure; have _ := @addSucL_cong_isPure; have _ := @natLeAddWitness_isPure
  prove_pure

private def realCOfNatCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (hn : n₁ ≅ n₂) :
    realCOfNat n₁ ≅ realCOfNat n₂ :=
  Protop.Proof.ass realCOfRatMor ratOfNatMor n₁ ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfNatMor hn) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor n₂)

private theorem realCOfNatCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {hn : n₁ ≅ n₂}
    (hhn : hn.isPure = Bool.true) : (realCOfNatCong hn).isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := ratOfNatMor_isPure; prove_pure

private def cZeroAtCurried : Ob.nat ⟶ (ComplexSeq ^ₜ ComplexSeq) :=
  let zBody : (Ob.top ×ₜ ComplexSeq) ⟶ ComplexSeq := cCons complexZeroT (cShift Mor.snd)
  let sBody : ((ComplexSeq ^ₜ ComplexSeq) ×ₜ ComplexSeq) ⟶ ComplexSeq :=
    cCons (cAt Mor.snd natZeroT) (Mor.eval ∘ Mor.pair Mor.fst (cShift Mor.snd))
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem cZeroAtCurried_isPure : cZeroAtCurried.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := cConsMor_isPure; have _ := cShiftMor_isPure; have ⟨_, _, _⟩ := complexConsts_isPure (by prove_pure : (Ob.top ×ₜ ComplexSeq).isPure = Bool.true)
  prove_pure

def cZeroAtMor : (Ob.nat ×ₜ ComplexSeq) ⟶ ComplexSeq := Mor.delay fun () =>
  Mor.uncurry cZeroAtCurried

theorem cZeroAtMor_isPure : cZeroAtMor.isPure = Bool.true := by
  have _ := cZeroAtCurried_isPure; exact Mor.delay_isPure (by prove_pure)

def cZeroAt {Γ : Ob} (k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) : Γ ⟶ ComplexSeq :=
  cZeroAtMor ∘ Mor.pair k q

theorem cZeroAt_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
    (hk : k.isPure = Bool.true) (hq : q.isPure = Bool.true) : (cZeroAt k q).isPure = Bool.true := by
  have _ := hk; have _ := hq; have _ := cZeroAtMor_isPure; prove_pure

private def cZeroAtEval {Γ : Ob} (k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) :
    cZeroAt k q ≅ (Mor.eval ∘ Mor.pair (cZeroAtCurried ∘ k) q) :=
  Protop.Proof.ass Mor.eval (Mor.pair (cZeroAtCurried ∘ Mor.fst) Mor.snd) (Mor.pair k q) ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp (cZeroAtCurried ∘ Mor.fst) Mor.snd (Mor.pair k q) ⟫
    Protop.Proof.pairCong (Protop.Proof.ass cZeroAtCurried Mor.fst _ ⟫ Proof.compCongR cZeroAtCurried (Protop.Proof.pair1 k q))
      (Protop.Proof.pair2 k q))

def cZeroAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) :
    (cZeroAt k q ∘ σ) ≅ cZeroAt (k ∘ σ) (q ∘ σ) :=
  Protop.Proof.ass cZeroAtMor (Mor.pair k q) σ ⟫ Proof.compCongR cZeroAtMor (Protop.Proof.pairComp k q σ)

def cZeroAtCong {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} (hk : k₁ ≅ k₂) (hq : q₁ ≅ q₂) :
    cZeroAt k₁ q₁ ≅ cZeroAt k₂ q₂ :=
  Proof.compCongR cZeroAtMor (Protop.Proof.pairCong hk hq)

def cZeroAtZero {Γ : Ob} (q : Γ ⟶ ComplexSeq) :
    cZeroAt natZeroT q ≅ cCons complexZeroT (cShift q) :=
  let zBody : (Ob.top ×ₜ ComplexSeq) ⟶ ComplexSeq := cCons complexZeroT (cShift Mor.snd)
  let sBody : ((ComplexSeq ^ₜ ComplexSeq) ×ₜ ComplexSeq) ⟶ ComplexSeq :=
    cCons (cAt Mor.snd natZeroT) (Mor.eval ∘ Mor.pair Mor.fst (cShift Mor.snd))
  let σ := Mor.pair (Mor.bang Γ) q
  cZeroAtEval natZeroT q ⟫ Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass cZeroAtCurried Mor.zero (Mor.bang Γ)) ⟫
      Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry sBody)) (Mor.bang Γ)) (Protop.Proof.refl q)) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) q ⟫
  cConsSubst σ complexZeroT (cShift Mor.snd) ⟫ cConsCong (complexZeroSubst σ) (cShiftSubst σ Mor.snd ⟫ cShiftCong (Protop.Proof.pair2 _ q))

def cZeroAtSuc {Γ : Ob} (k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) :
    cZeroAt (natSucT k) q ≅ cCons (cAt q natZeroT) (cZeroAt k (cShift q)) :=
  let zBody : (Ob.top ×ₜ ComplexSeq) ⟶ ComplexSeq := cCons complexZeroT (cShift Mor.snd)
  let sBody : ((ComplexSeq ^ₜ ComplexSeq) ×ₜ ComplexSeq) ⟶ ComplexSeq :=
    cCons (cAt Mor.snd natZeroT) (Mor.eval ∘ Mor.pair Mor.fst (cShift Mor.snd))
  let σ := Mor.pair (cZeroAtCurried ∘ k) q
  cZeroAtEval (natSucT k) q ⟫ Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass cZeroAtCurried Mor.suc k) ⟫
      Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry sBody)) k ⟫
      Protop.Proof.ass (Mor.curry sBody) cZeroAtCurried k) (Protop.Proof.refl q)) ⟫
  Protop.Proof.betaExp sBody (cZeroAtCurried ∘ k) q ⟫
  cConsSubst σ _ _ ⟫ cConsCong (cAtSubst σ Mor.snd natZeroT ⟫ cAtCong (Protop.Proof.pair2 _ q) (natZeroSubst σ))
    (Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
      (Protop.Proof.pairComp Mor.fst (cShift Mor.snd) σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 _ q)
        (cShiftSubst σ Mor.snd ⟫ cShiftCong (Protop.Proof.pair2 _ q))) ⟫
     Protop.Proof.sym (cZeroAtEval k (cShift q)))

theorem cZeroAtLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {k : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → k.isPure = Bool.true → q.isPure = Bool.true → (cZeroAtSubst σ k q).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {hk : k₁ ≅ k₂} {hq : q₁ ≅ q₂},
      hk.isPure = Bool.true → hq.isPure = Bool.true → (cZeroAtCong hk hq).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {q : Γ ⟶ ComplexSeq}, q.isPure = Bool.true → (cZeroAtZero q).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {k : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq},
      k.isPure = Bool.true → q.isPure = Bool.true → (cZeroAtSuc k q).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cZeroAtMor_isPure; have _ := cZeroAtCurried_isPure
  have _ := cConsMor_isPure; have _ := cShiftMor_isPure; have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @cConsSubst_isPure; have _ := @cConsCong_isPure; have _ := @complexZeroSubst_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure (by prove_pure : (Ob.top ×ₜ ComplexSeq).isPure = Bool.true)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ k q hσ hk hq; prove_pure
  · intro Γ k₁ k₂ q₁ q₂ hk hq h1 h2; prove_pure
  · intro Γ q hq; have _ := Ob.dom_isPure_of_mor hq; dsimp only [cZeroAtZero, cZeroAtEval, cZeroAtMor]; prove_pure
  · intro Γ k q hk hq; dsimp only [cZeroAtSuc, cZeroAtEval, cZeroAtMor]; prove_pure

private def cAtZeroAtEqUniv :
    Valid (forallₜ (X := ComplexSeq) (cAt (cZeroAt Mor.fst Mor.snd) Mor.fst =ₜ complexZeroT)) :=
  Protop.Proof.delayFalse (fun () =>
    let k0 : (Ob.nat ×ₜ ComplexSeq) ⟶ Ob.nat := Mor.fst; let q0 : (Ob.nat ×ₜ ComplexSeq) ⟶ ComplexSeq := Mor.snd
    let body : Pred (Ob.nat ×ₜ ComplexSeq) := cAt (cZeroAt k0 q0) k0 =ₜ complexZeroT
    let φ : Pred Ob.nat := forallₜ (X := ComplexSeq) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := ComplexSeq); let q' : (Ob.top ×ₜ ComplexSeq) ⟶ ComplexSeq := Mor.snd
      let hkM : (k0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hqM : (q0 ∘ m) ≅ q' := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId q'
      let pL := cAtSubst m _ _ ⟫ cAtCong (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hkM hqM ⟫ cZeroAtZero q') hkM ⟫ cAtConsZero complexZeroT (cShift q')
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (eqSubstMap m _ _ ⟫ eqCongTerm pL (complexZeroSubst m))) (eqRefl complexZeroT)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := ComplexSeq); let k := k0; let q := q0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst k _) (entailsSubst Mor.fst (entailsRefl φ))) (cShift q)
      let σIH := Mor.pair k (cShift q)
      let eqIH := Protop.Proof.ass _ (k ×ₘ Mor.id) (Mor.pair Mor.id (cShift q)) ⟫ Proof.compCongR _ (Proof.prodMapPair k Mor.id Mor.id (cShift q) ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.leftId (cShift q))) ⟫
        eqSubstMap σIH _ _ ⟫ eqCongTerm (cAtSubst σIH _ _ ⟫ cAtCong (cZeroAtSubst σIH k0 q0 ⟫ cZeroAtCong (Protop.Proof.pair1 k _) (Protop.Proof.pair2 k _)) (Protop.Proof.pair1 k _)) (complexZeroSubst σIH)
      let hIH := entailsCong (Protop.Proof.refl _) eqIH hElim
      let hStep := eqTrans (entailsOfValid (φ ∘ Mor.fst) (eqOfProof (cAtCong (cZeroAtSuc k q) (Protop.Proof.refl (natSucT k)) ⟫ cAtConsSuc (cAt q natZeroT) (cZeroAt k (cShift q)) k))) hIH
      let hdM : (k0 ∘ m) ≅ natSucT k := Proof.fstProdMap Mor.suc Mor.id
      let hqM : (q0 ∘ m) ≅ q := Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId q
      let eqBodyM := eqSubstMap m _ _ ⟫ eqCongTerm (cAtSubst m _ _ ⟫ cAtCong (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hdM hqM) hdM) (complexZeroSubst m)
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body)) (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hStep))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem cAtZeroAtEqUniv_isPure : cAtZeroAtEqUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cZeroAtMor_isPure; have _ := cConsMor_isPure; have _ := cShiftMor_isPure
  have _ := @complexZeroSubst_isPure; have ⟨hZS, hZC, hZZ, hZSu⟩ := cZeroAtLaws_isPure
  have _ := @hZS; have _ := @hZC; have _ := @hZZ; have _ := @hZSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hCZ, hCS⟩ := cAtConsBeta_isPure; have _ := @hCZ; have _ := @hCS; have _ := @natIndClosed_isPure
  dsimp only [cAtZeroAtEqUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def cAtZeroAtEq {Γ : Ob} (k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) : cAt (cZeroAt k q) k ≅ complexZeroT :=
  Protop.Proof.delayFalse (fun () =>
    let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst k _) (entailsOfValid (tt (Γ := Γ)) (validSubst k cAtZeroAtEqUniv))) q
    let m := k ×ₘ Mor.id (X := ComplexSeq); let σ := Mor.pair k q
    let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id q) ⟫ Proof.compCongR _ (Proof.prodMapPair k Mor.id Mor.id q ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.leftId q)) ⟫
      eqSubstMap σ _ _ ⟫ eqCongTerm (cAtSubst σ _ _ ⟫ cAtCong (cZeroAtSubst σ _ _ ⟫ cZeroAtCong (Protop.Proof.pair1 k q) (Protop.Proof.pair2 k q)) (Protop.Proof.pair1 k q)) (complexZeroSubst σ)
    proofOfTtEq (entailsCong (Protop.Proof.refl _) eqSub hElim))
  (by exact proofOfEq_extEq _ rfl)

theorem cAtZeroAtEq_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
    (hk : k.isPure = Bool.true) (hq : q.isPure = Bool.true) : (cAtZeroAtEq k q).isPure = Bool.true := by
  have _ := hk; have _ := hq; have _ := cAtZeroAtEqUniv_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cZeroAtMor_isPure
  have ⟨hZS, hZC, _, _⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @complexZeroSubst_isPure; have _ := @proofOfTtEq_isPure
  dsimp only [cAtZeroAtEq]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def cAtZeroAtNeUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ Ob.nat)
      (¬ₜ ((Mor.snd ∘ Mor.snd) =ₜ Mor.fst) ⇒ₜ
        (cAt (cZeroAt Mor.fst (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd) =ₜ cAt (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ Ob.nat
    let k0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst; let q0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd; let j0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := ¬ₜ (j0 =ₜ k0) ⇒ₜ (cAt (cZeroAt k0 q0) j0 =ₜ cAt q0 j0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := Param); let q' := Mor.fst (X := ComplexSeq) ∘ Mor.snd; let j' := Mor.snd (X := ComplexSeq) ∘ Mor.snd
      let hkM : (k0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hqM : (q0 ∘ m) ≅ q' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hjM : (j0 ∘ m) ≅ j' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let θh : Pred (Ob.top ×ₜ Param) := ¬ₜ (j' =ₜ natZeroT)
      let hCase : θh ⊢ₜ (cAt (cZeroAt natZeroT q') j' =ₜ cAt q' j') :=
        natCaseAt j'
          (notElim (andElim1 _ _) (andElim2 _ _) (cAt (cZeroAt natZeroT q') j' =ₜ cAt q' j'))
          (let j'' := Mor.snd (X := Ob.top ×ₜ Param) (Y := Ob.nat); let q'' := q' ∘ Mor.fst (Y := Ob.nat); let jS := j' ∘ Mor.fst (Y := Ob.nat)
           let hJeq := andElim2 (θh ∘ Mor.fst) (jS =ₜ natSucT j'')
           let eqL := cAtCong (cZeroAtZero q'') (Protop.Proof.refl (natSucT j'')) ⟫ cAtConsSuc complexZeroT (cShift q'') j'' ⟫ cAtShift q'' j''
           let hInner := eqTrans (eqBinCong Mor.eval (eqReflEntails _ (cZeroAt natZeroT q'')) hJeq)
             (eqTrans (entailsOfValid _ (eqOfProof eqL)) (eqSymm (eqBinCong Mor.eval (eqReflEntails _ q'') hJeq)))
           let hSub := eqSubstMap Mor.fst (cAt (cZeroAt natZeroT q') j') (cAt q' j') ⟫ eqCongTerm
             (cAtSubst Mor.fst _ _ ⟫ cAtCong (cZeroAtSubst Mor.fst natZeroT q' ⟫ cZeroAtCong (natZeroSubst Mor.fst) (Protop.Proof.refl _)) (Protop.Proof.refl _))
             (cAtSubst Mor.fst q' j' ⟫ cAtCong (Protop.Proof.refl _) (Protop.Proof.refl _))
           entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hSub) hInner)
      let eqBody0 := impSubst m _ _ ⟫ impCong (notSubst m _ ⟫ notCong (eqSubstMap m _ _ ⟫ eqCongTerm hjM hkM))
        (eqSubstMap m _ _ ⟫ eqCongTerm (cAtSubst m _ _ ⟫ cAtCong (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hkM hqM) hjM) (cAtSubst m _ _ ⟫ cAtCong hqM hjM))
      validCong (Protop.Proof.sym (forallSubst σ0 body)) (forallIntroValid (validCong (Protop.Proof.sym eqBody0) (impIntroValid hCase)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param); let k := k0; let q := q0; let j := j0
      let ctx := (φ ∘ Mor.fst) ∧ₜ ¬ₜ (j =ₜ natSucT k)
      let hCase := natCaseAt j (θ := ctx)
        (let ctx0 := ctx ∧ₜ (j =ₜ natZeroT)
         let hEq0 := eqTrans (eqBinCong Mor.eval (eqReflEntails ctx0 (cZeroAt (natSucT k) q)) (andElim2 _ _))
           (eqTrans (entailsOfValid ctx0 (eqOfProof (cAtCong (cZeroAtSuc k q) (Protop.Proof.refl natZeroT) ⟫ cAtConsZero (cAt q natZeroT) (cZeroAt k (cShift q)))))
             (eqSymm (eqBinCong Mor.eval (eqReflEntails ctx0 q) (andElim2 _ _))))
         hEq0)
        (let j'' := Mor.snd (X := Ob.nat ×ₜ Param) (Y := Ob.nat)
         let ctxS := (ctx ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ((j ∘ Mor.fst (Y := Ob.nat)) =ₜ natSucT j'')
         let kS := k ∘ Mor.fst (Y := Ob.nat); let qS := q ∘ Mor.fst (Y := Ob.nat); let jS := j ∘ Mor.fst (Y := Ob.nat)
         let hJeq := andElim2 (ctx ∘ Mor.fst (Y := Ob.nat)) (jS =ₜ natSucT j'')
         let hNotS : ctxS ⊢ₜ ¬ₜ (j'' =ₜ kS) := notIntro
           (let hJeqK : (ctxS ∧ₜ (j'' =ₜ kS)) ⊢ₜ (jS =ₜ natSucT kS) :=
              eqTrans (entailsTrans (andElim1 _ _) hJeq) (eqCong Mor.suc (andElim2 _ _))
            let hNegSub : (ctxS ∧ₜ (j'' =ₜ kS)) ⊢ₜ ¬ₜ (jS =ₜ natSucT kS) :=
              let eqN := notSubst (Mor.fst (Y := Ob.nat)) (j =ₜ natSucT k) ⟫ notCong (eqSubstMap Mor.fst j (natSucT k) ⟫ eqCongTerm (Protop.Proof.refl jS) (Protop.Proof.ass Mor.suc k Mor.fst))
              entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqN (entailsSubst Mor.fst (andElim2 _ _))))
            notElim hNegSub hJeqK ff)
         let hElim := forallElim (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass φ Mor.fst Mor.fst ⟫ forallSubst kS _)
           (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))) (Mor.pair (cShift qS) j'')
         let σIH := Mor.pair kS (Mor.pair (cShift qS) j'')
         let hqS : (q0 ∘ σIH) ≅ cShift qS := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 kS _) ⟫ Protop.Proof.pair1 (cShift qS) j''
         let hjS : (j0 ∘ σIH) ≅ j'' := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 kS _) ⟫ Protop.Proof.pair2 (cShift qS) j''
         let eqIHSub := Protop.Proof.ass _ (kS ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair kS Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId kS) (Protop.Proof.leftId _)) ⟫
           impSubst σIH _ _ ⟫ impCong (notSubst σIH _ ⟫ notCong (eqSubstMap σIH _ _ ⟫ eqCongTerm hjS (Protop.Proof.pair1 kS _)))
             (eqSubstMap σIH _ _ ⟫ eqCongTerm (cAtSubst σIH _ _ ⟫ cAtCong (cZeroAtSubst σIH k0 q0 ⟫ cZeroAtCong (Protop.Proof.pair1 kS _) hqS) hjS) (cAtSubst σIH _ _ ⟫ cAtCong hqS hjS))
         let hIH := impElim (entailsCong (Protop.Proof.refl _) eqIHSub hElim) hNotS
         let hResS := eqTrans (eqBinCong Mor.eval (eqReflEntails ctxS (cZeroAt (natSucT kS) qS)) hJeq)
           (eqTrans (entailsOfValid ctxS (eqOfProof (cAtCong (cZeroAtSuc kS qS) (Protop.Proof.refl (natSucT j'')) ⟫ cAtConsSuc (cAt qS natZeroT) (cZeroAt kS (cShift qS)) j'')))
             (eqTrans hIH (eqTrans (entailsOfValid ctxS (eqOfProof (cAtShift qS j''))) (eqSymm (eqBinCong Mor.eval (eqReflEntails ctxS qS) hJeq)))))
         let hSubS := eqSubstMap Mor.fst (cAt (cZeroAt (natSucT k) q) j) (cAt q j) ⟫ eqCongTerm
           (cAtSubst Mor.fst _ _ ⟫ cAtCong (cZeroAtSubst Mor.fst (natSucT k) q ⟫ cZeroAtCong (Protop.Proof.ass Mor.suc k Mor.fst) (Protop.Proof.refl qS)) (Protop.Proof.refl jS))
           (cAtSubst Mor.fst q j)
         entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hSubS) hResS)
      let hdM : (k0 ∘ m) ≅ natSucT k := Proof.fstProdMap Mor.suc Mor.id
      let hqM : (q0 ∘ m) ≅ q := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hjM : (j0 ∘ m) ≅ j := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := impSubst m _ _ ⟫ impCong (notSubst m _ ⟫ notCong (eqSubstMap m _ _ ⟫ eqCongTerm hjM hdM))
        (eqSubstMap m _ _ ⟫ eqCongTerm (cAtSubst m _ _ ⟫ cAtCong (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hdM hqM) hjM) (cAtSubst m _ _ ⟫ cAtCong hqM hjM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body)) (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) (impIntro hCase)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem cAtZeroAtNeUniv_isPure : cAtZeroAtNeUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cZeroAtMor_isPure; have _ := cConsMor_isPure; have _ := cShiftMor_isPure
  have ⟨hZS, hZC, hZZ, hZSu⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC; have _ := @hZZ; have _ := @hZSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hCZ, hCS⟩ := cAtConsBeta_isPure; have _ := @hCZ; have _ := @hCS; have _ := @cAtShift_isPure
  have _ := @natCaseAt_isPure; have _ := @impIntroValid_isPure; have _ := @natIndClosed_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure (by prove_pure : ((Ob.top ×ₜ (ComplexSeq ×ₜ Ob.nat)) ×ₜ Ob.nat).isPure = Bool.true)
  dsimp only [cAtZeroAtNeUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def cAtZeroAtNe {Γ : Ob} {θ : Pred Γ} (k j : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (hne : θ ⊢ₜ ¬ₜ (j =ₜ k)) :
    θ ⊢ₜ (cAt (cZeroAt k q) j =ₜ cAt q j) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst k _) (entailsOfValid θ (validSubst k cAtZeroAtNeUniv))) (Mor.pair q j)
  let m := k ×ₘ Mor.id (X := ComplexSeq ×ₜ Ob.nat); let σ := Mor.pair k (Mor.pair q j)
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id (Mor.pair q j)) ⟫
    Proof.compCongR _ (Proof.prodMapPair k Mor.id Mor.id (Mor.pair q j) ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.leftId (Mor.pair q j))) ⟫
    impSubst σ _ _ ⟫ impCong (notSubst σ _ ⟫ notCong (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.pair2 q j ⟫ Protop.Proof.refl _ |> fun _ => Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair2 q j) (Protop.Proof.pair1 k _)))
      (eqSubstMap σ _ _ ⟫ eqCongTerm
        (cAtSubst σ _ _ ⟫ cAtCong (cZeroAtSubst σ _ _ ⟫ cZeroAtCong (Protop.Proof.pair1 k _) (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair1 q j))
          (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair2 q j))
        (cAtSubst σ _ _ ⟫ cAtCong (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair1 q j)
          (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair2 q j)))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) hne

theorem cAtZeroAtNe_isPure {Γ : Ob} {θ : Pred Γ} {k j : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
    {hne : θ ⊢ₜ ¬ₜ (j =ₜ k)}
    (hk : k.isPure = Bool.true) (hj : j.isPure = Bool.true) (hq : q.isPure = Bool.true) (hh : hne.isPure = Bool.true) :
    (cAtZeroAtNe k j q hne).isPure = Bool.true := by
  have _ := hk; have _ := hj; have _ := hq; have _ := hh; have _ := entails_ant_isPure hh
  have _ := cAtZeroAtNeUniv_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := cZeroAtMor_isPure
  have ⟨hZS, hZC, _, _⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  prove_pure

private def polyEvalZeroAtUniv :
    Valid (forallₜ (X := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℂ)
      ((Mor.fst ≤ₙ (Mor.fst ∘ Mor.fst ∘ Mor.snd)) ⇒ₜ
        (polyEval (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) =ₜ
         (polyEval (Mor.fst ∘ Mor.fst ∘ Mor.snd) (cZeroAt Mor.fst (Mor.snd ∘ Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd) +ℂ
          (cAt (Mor.snd ∘ Mor.fst ∘ Mor.snd) Mor.fst *ℂ complexPow (Mor.snd ∘ Mor.snd) Mor.fst))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℂ
    let k0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let q0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let w0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := (k0 ≤ₙ d0) ⇒ₜ (polyEval d0 q0 w0 =ₜ (polyEval d0 (cZeroAt k0 q0) w0 +ℂ (cAt q0 k0 *ℂ complexPow w0 k0)))
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := Param); let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let d' := Mor.fst (X := Ob.nat) ∘ Mor.fst ∘ p; let q' := Mor.snd (X := Ob.nat) ∘ Mor.fst ∘ p; let w' := Mor.snd ∘ p
      let hkM : (k0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hdM : (d0 ∘ m) ≅ d' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hqM : (q0 ∘ m) ≅ q' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p))
      let hwM : (w0 ∘ m) ≅ w' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let hCase : (natZeroT ≤ₙ d') ⊢ₜ (polyEval d' q' w' =ₜ (polyEval d' (cZeroAt natZeroT q') w' +ℂ (cAt q' natZeroT *ℂ complexPow w' natZeroT))) :=
        natCaseAt d'
          (let ctx0 := (natZeroT ≤ₙ d') ∧ₜ (d' =ₜ natZeroT); let hD := andElim2 (natZeroT ≤ₙ d') (d' =ₜ natZeroT)
           let eqL := polyEvalZero q' w'
           let eqR := binCong complexAdd (polyEvalZero (cZeroAt natZeroT q') w' ⟫ cAtCong (cZeroAtZero q') (Protop.Proof.refl natZeroT) ⟫ cAtConsZero complexZeroT (cShift q'))
             (binCong complexMul (Protop.Proof.refl _) (complexPowZero w')) ⟫ complexPoly1 (cAt q' natZeroT) (.add .zero (.mul (.atom 0) .one)) (.atom 0) rfl
           eqTrans (eqCong polyEvalMor (eqPairIntro hD (eqReflEntails ctx0 (Mor.pair q' w'))))
             (eqTrans (entailsOfValid ctx0 (eqOfProof (eqL ⟫ Protop.Proof.sym eqR)))
               (eqSymm (eqBinCong complexAdd (eqCong polyEvalMor (eqPairIntro hD (eqReflEntails ctx0 (Mor.pair (cZeroAt natZeroT q') w')))) (eqReflEntails ctx0 _)))))
          (let d'' := Mor.snd (X := Ob.top ×ₜ Param) (Y := Ob.nat); let q'' := q' ∘ Mor.fst (Y := Ob.nat); let w'' := w' ∘ Mor.fst (Y := Ob.nat); let dS := d' ∘ Mor.fst (Y := Ob.nat)
           let ctxS := ((natZeroT ≤ₙ d') ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (dS =ₜ natSucT d'')
           let hD := andElim2 ((natZeroT ≤ₙ d') ∘ Mor.fst (Y := Ob.nat)) (dS =ₜ natSucT d'')
           let pRest := polyEval d'' (cShift q'') w''
           let eqL := polyEvalSuc d'' q'' w''
           let eqR := binCong complexAdd
             (polyEvalCong (Protop.Proof.refl (natSucT d'')) (cZeroAtZero q'') (Protop.Proof.refl w'') ⟫ polyEvalCons d'' complexZeroT (cShift q'') w'')
             (binCong complexMul (Protop.Proof.refl _) (complexPowZero w'')) ⟫
             complexPoly3 (cAt q'' natZeroT) w'' pRest (.add (.add .zero (.mul (.atom 1) (.atom 2))) (.mul (.atom 0) .one)) (.add (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
           let hInner := eqTrans (eqCong polyEvalMor (eqPairIntro hD (eqReflEntails ctxS (Mor.pair q'' w''))))
             (eqTrans (entailsOfValid ctxS (eqOfProof (eqL ⟫ Protop.Proof.sym eqR)))
               (eqSymm (eqBinCong complexAdd (eqCong polyEvalMor (eqPairIntro hD (eqReflEntails ctxS (Mor.pair (cZeroAt natZeroT q'') w'')))) (eqReflEntails ctxS _))))
           let hSub := eqSubstMap Mor.fst (polyEval d' q' w') (polyEval d' (cZeroAt natZeroT q') w' +ℂ (cAt q' natZeroT *ℂ complexPow w' natZeroT)) ⟫ eqCongTerm
             (polyEvalSubst Mor.fst d' q' w')
             (binComp complexAdd Mor.fst _ _ ⟫ binCong complexAdd (polyEvalSubst Mor.fst d' (cZeroAt natZeroT q') w' ⟫ polyEvalCong (Protop.Proof.refl _) (cZeroAtSubst Mor.fst natZeroT q' ⟫ cZeroAtCong (natZeroSubst Mor.fst) (Protop.Proof.refl _)) (Protop.Proof.refl _))
               (binComp complexMul Mor.fst _ _ ⟫ binCong complexMul (cAtSubst Mor.fst q' natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst Mor.fst)) (complexPowSubst Mor.fst w' natZeroT ⟫ complexPowCong (Protop.Proof.refl _) (natZeroSubst Mor.fst))))
           entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hSub) hInner)
      let eqBody0 := impSubst m _ _ ⟫ impCong (natLeSubst m k0 d0 ⟫ natLeCong hkM hdM)
        (eqSubstMap m _ _ ⟫ eqCongTerm (polyEvalSubst m d0 q0 w0 ⟫ polyEvalCong hdM hqM hwM)
          (binComp complexAdd m _ _ ⟫ binCong complexAdd (polyEvalSubst m d0 (cZeroAt k0 q0) w0 ⟫ polyEvalCong hdM (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hkM hqM) hwM)
            (binComp complexMul m _ _ ⟫ binCong complexMul (cAtSubst m q0 k0 ⟫ cAtCong hqM hkM) (complexPowSubst m w0 k0 ⟫ complexPowCong hwM hkM))))
      validCong (Protop.Proof.sym (forallSubst σ0 body)) (forallIntroValid (validCong (Protop.Proof.sym eqBody0) (impIntroValid hCase)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param); let k := k0; let d := d0; let q := q0; let w := w0
      let ctx := (φ ∘ Mor.fst) ∧ₜ (natSucT k ≤ₙ d)
      let hCase := natCaseAt d (θ := ctx)
        (let ctx0 := ctx ∧ₜ (d =ₜ natZeroT)
         let hLeZero : ctx0 ⊢ₜ (natSucT k =ₜ natZeroT) :=
           eqTrans (entailsOfValid ctx0 (eqOfProof (Protop.Proof.sym (monusZeroR_cong (natSucT k)))))
             (eqTrans (eqBinCong monus (eqReflEntails ctx0 (natSucT k)) (eqSymm (andElim2 _ _))) (entailsTrans (andElim1 _ _) (andElim2 _ _)))
         ffElimCtx (sucNeZero hLeZero) _)
        (let d'' := Mor.snd (X := Ob.nat ×ₜ Param) (Y := Ob.nat); let ctxS := (ctx ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ((d ∘ Mor.fst (Y := Ob.nat)) =ₜ natSucT d'')
         let kS := k ∘ Mor.fst (Y := Ob.nat); let dS := d ∘ Mor.fst (Y := Ob.nat); let qS := q ∘ Mor.fst (Y := Ob.nat); let wS := w ∘ Mor.fst (Y := Ob.nat)
         let hDeq := andElim2 (ctx ∘ Mor.fst (Y := Ob.nat)) (dS =ₜ natSucT d'')
         let hLeS : ctxS ⊢ₜ (kS ≤ₙ d'') :=
           natLeOfSucLeSuc (natLeEqR hDeq (entailsTrans (andElim1 _ _)
             (entailsCong (Protop.Proof.refl _) (natLeSubst Mor.fst (natSucT k) d ⟫ natLeCong (Protop.Proof.ass Mor.suc k Mor.fst) (Protop.Proof.refl dS)) (entailsSubst Mor.fst (andElim2 _ _)))))
         let hElim := forallElim (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass φ Mor.fst Mor.fst ⟫ forallSubst kS _)
           (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))) (Mor.pair (Mor.pair d'' (cShift qS)) wS)
         let σIH := Mor.pair kS (Mor.pair (Mor.pair d'' (cShift qS)) wS)
         let hdIH : (d0 ∘ σIH) ≅ d'' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 kS _) ⟫ Protop.Proof.pair1 (Mor.pair d'' (cShift qS)) wS) ⟫ Protop.Proof.pair1 d'' (cShift qS)
         let hqIH : (q0 ∘ σIH) ≅ cShift qS := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 kS _) ⟫ Protop.Proof.pair1 (Mor.pair d'' (cShift qS)) wS) ⟫ Protop.Proof.pair2 d'' (cShift qS)
         let hwIH : (w0 ∘ σIH) ≅ wS := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 kS _) ⟫ Protop.Proof.pair2 (Mor.pair d'' (cShift qS)) wS
         let eqIHSub := Protop.Proof.ass _ (kS ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair kS Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId kS) (Protop.Proof.leftId _)) ⟫
           impSubst σIH _ _ ⟫ impCong (natLeSubst σIH k0 d0 ⟫ natLeCong (Protop.Proof.pair1 kS _) hdIH)
             (eqSubstMap σIH _ _ ⟫ eqCongTerm (polyEvalSubst σIH d0 q0 w0 ⟫ polyEvalCong hdIH hqIH hwIH)
               (binComp complexAdd σIH _ _ ⟫ binCong complexAdd (polyEvalSubst σIH d0 (cZeroAt k0 q0) w0 ⟫ polyEvalCong hdIH (cZeroAtSubst σIH k0 q0 ⟫ cZeroAtCong (Protop.Proof.pair1 kS _) hqIH) hwIH)
                 (binComp complexMul σIH _ _ ⟫ binCong complexMul (cAtSubst σIH q0 k0 ⟫ cAtCong hqIH (Protop.Proof.pair1 kS _)) (complexPowSubst σIH w0 k0 ⟫ complexPowCong hwIH (Protop.Proof.pair1 kS _)))))
         let hIH := impElim (entailsCong (Protop.Proof.refl _) eqIHSub hElim) hLeS
         let c0t := cAt qS natZeroT; let pZ := polyEval d'' (cZeroAt kS (cShift qS)) wS; let ck := cAt qS (natSucT kS); let wk := complexPow wS kS
         let eqBack := binCong complexAdd (Protop.Proof.sym (polyEvalCong (Protop.Proof.refl (natSucT d'')) (cZeroAtSuc kS qS) (Protop.Proof.refl wS) ⟫ polyEvalCons d'' c0t (cZeroAt kS (cShift qS)) wS))
           (binCong complexMul (Protop.Proof.refl ck) (Protop.Proof.sym (complexPowSuc wS kS)))
         let eqAlg := complexPoly4 c0t wS pZ (ck *ℂ wk) (.add (.atom 0) (.mul (.atom 1) (.add (.atom 2) (.atom 3)))) (.add (.add (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.atom 3))) rfl ⟫
           binCong complexAdd (Protop.Proof.refl (c0t +ℂ (wS *ℂ pZ))) (complexPoly3 wS ck wk (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl) ⟫ eqBack
         let hExpanded := eqTrans (eqCong polyEvalMor (eqPairIntro hDeq (eqReflEntails ctxS (Mor.pair qS wS))))
           (eqTrans (entailsOfValid ctxS (eqOfProof (polyEvalSuc d'' qS wS)))
             (eqBinCong complexAdd (eqReflEntails ctxS c0t) (eqBinCong complexMul (eqReflEntails ctxS wS)
               (eqTrans hIH (eqBinCong complexAdd (eqReflEntails ctxS pZ) (eqBinCong complexMul (entailsOfValid ctxS (eqOfProof (cAtShift qS kS))) (eqReflEntails ctxS wk)))))))
         let hFinal := eqTrans hExpanded (eqTrans (entailsOfValid ctxS (eqOfProof eqAlg))
           (eqSymm (eqBinCong complexAdd (eqCong polyEvalMor (eqPairIntro hDeq (eqReflEntails ctxS (Mor.pair (cZeroAt (natSucT kS) qS) wS)))) (eqReflEntails ctxS _))))
         let hSubS := eqSubstMap Mor.fst (polyEval d q w) (polyEval d (cZeroAt (natSucT k) q) w +ℂ (cAt q (natSucT k) *ℂ complexPow w (natSucT k))) ⟫ eqCongTerm
           (polyEvalSubst Mor.fst d q w)
           (binComp complexAdd Mor.fst _ _ ⟫ binCong complexAdd (polyEvalSubst Mor.fst d (cZeroAt (natSucT k) q) w ⟫ polyEvalCong (Protop.Proof.refl dS) (cZeroAtSubst Mor.fst (natSucT k) q ⟫ cZeroAtCong (Protop.Proof.ass Mor.suc k Mor.fst) (Protop.Proof.refl qS)) (Protop.Proof.refl wS))
             (binComp complexMul Mor.fst _ _ ⟫ binCong complexMul (cAtSubst Mor.fst q (natSucT k) ⟫ cAtCong (Protop.Proof.refl qS) (Protop.Proof.ass Mor.suc k Mor.fst)) (complexPowSubst Mor.fst w (natSucT k) ⟫ complexPowCong (Protop.Proof.refl wS) (Protop.Proof.ass Mor.suc k Mor.fst))))
         entailsCong (Protop.Proof.refl _) (Protop.Proof.sym hSubS) hFinal)
      let hdM : (d0 ∘ m) ≅ d := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hqM : (q0 ∘ m) ≅ q := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let hwM : (w0 ∘ m) ≅ w := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let hkM : (k0 ∘ m) ≅ natSucT k := Proof.fstProdMap Mor.suc Mor.id
      let eqBodyM := impSubst m _ _ ⟫ impCong (natLeSubst m k0 d0 ⟫ natLeCong hkM hdM)
        (eqSubstMap m _ _ ⟫ eqCongTerm (polyEvalSubst m d0 q0 w0 ⟫ polyEvalCong hdM hqM hwM)
          (binComp complexAdd m _ _ ⟫ binCong complexAdd (polyEvalSubst m d0 (cZeroAt k0 q0) w0 ⟫ polyEvalCong hdM (cZeroAtSubst m k0 q0 ⟫ cZeroAtCong hkM hqM) hwM)
            (binComp complexMul m _ _ ⟫ binCong complexMul (cAtSubst m q0 k0 ⟫ cAtCong hqM hkM) (complexPowSubst m w0 k0 ⟫ complexPowCong hwM hkM))))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body)) (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) (impIntro hCase)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyEvalZeroAtUniv_isPure : polyEvalZeroAtUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := polyEvalMor_isPure
  have _ := cZeroAtMor_isPure; have _ := cConsMor_isPure; have _ := cShiftMor_isPure; have _ := complexPowMor_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have ⟨_, _, _⟩ := complexConsts_isPure (by prove_pure : ((Ob.top ×ₜ ((Ob.nat ×ₜ ComplexSeq) ×ₜ ℂ)) ×ₜ Ob.nat).isPure = Bool.true)
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hZS, hZC, hZZ, hZSu⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC; have _ := @hZZ; have _ := @hZSu
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have ⟨hCZ, _⟩ := cAtConsBeta_isPure; have _ := @hCZ
  have _ := @cAtShift_isPure; have _ := @polyEvalCons_isPure; have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  have _ := @complexPowZero_isPure; have _ := @complexPowSuc_isPure; have _ := @monusZeroR_cong_isPure
  have _ := @sucNeZero_isPure; have _ := @natLeOfSucLeSuc_isPure; have _ := @natCaseAt_isPure; have _ := @ffElimCtx_isPure
  have _ := @impIntroValid_isPure; have _ := @natIndClosed_isPure; have _ := @complexPoly1_isPure; have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure
  dsimp only [polyEvalZeroAtUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyEvalZeroAt {Γ : Ob} {θ : Pred Γ} (d k : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (w : Γ ⟶ ℂ)
    (hk : θ ⊢ₜ (k ≤ₙ d)) :
    θ ⊢ₜ (polyEval d q w =ₜ (polyEval d (cZeroAt k q) w +ℂ (cAt q k *ℂ complexPow w k))) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst k _) (entailsOfValid θ (validSubst k polyEvalZeroAtUniv))) (Mor.pair (Mor.pair d q) w)
  let m := k ×ₘ Mor.id (X := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℂ); let σ := Mor.pair k (Mor.pair (Mor.pair d q) w)
  let hdS : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ d := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair1 (Mor.pair d q) w) ⟫ Protop.Proof.pair1 d q
  let hqS : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ q := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair1 (Mor.pair d q) w) ⟫ Protop.Proof.pair2 d q
  let hwS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ w := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 k _) ⟫ Protop.Proof.pair2 (Mor.pair d q) w
  let hkS := Protop.Proof.pair1 k (Mor.pair (Mor.pair d q) w)
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair k Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.leftId _)) ⟫
    impSubst σ _ _ ⟫ impCong (natLeSubst σ _ _ ⟫ natLeCong hkS hdS)
      (eqSubstMap σ _ _ ⟫ eqCongTerm (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS hqS hwS)
        (binComp complexAdd σ _ _ ⟫ binCong complexAdd (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hdS (cZeroAtSubst σ _ _ ⟫ cZeroAtCong hkS hqS) hwS)
          (binComp complexMul σ _ _ ⟫ binCong complexMul (cAtSubst σ _ _ ⟫ cAtCong hqS hkS) (complexPowSubst σ _ _ ⟫ complexPowCong hwS hkS))))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) hk

theorem polyEvalZeroAt_isPure {Γ : Ob} {θ : Pred Γ} {d k : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {w : Γ ⟶ ℂ}
    {hk : θ ⊢ₜ (k ≤ₙ d)}
    (hd : d.isPure = Bool.true) (hkP : k.isPure = Bool.true) (hq : q.isPure = Bool.true) (hw : w.isPure = Bool.true) (hh : hk.isPure = Bool.true) :
    (polyEvalZeroAt d k q w hk).isPure = Bool.true := by
  have _ := hd; have _ := hkP; have _ := hq; have _ := hw; have _ := hh; have _ := entails_ant_isPure hh
  have _ := polyEvalZeroAtUniv_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cZeroAtMor_isPure; have _ := complexPowMor_isPure; have ⟨_, hA, hM, _⟩ := complexOps_isPure
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have ⟨hZS, hZC, _, _⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure
  prove_pure

private def polyAbsSumCurried : Ob.nat ⟶ (ℝ_C ^ₜ (ComplexSeq ×ₜ ℝ_C)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C := complexAbs (cAt (Mor.fst ∘ Mor.snd) natZeroT)
  let sBody : ((ℝ_C ^ₜ (ComplexSeq ×ₜ ℝ_C)) ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C :=
    let p := Mor.fst (X := ℝ_C ^ₜ (ComplexSeq ×ₜ ℝ_C)) (Y := ComplexSeq ×ₜ ℝ_C)
    let c := Mor.fst (X := ComplexSeq) (Y := ℝ_C) ∘ Mor.snd; let r := Mor.snd (X := ComplexSeq) (Y := ℝ_C) ∘ Mor.snd
    complexAbs (cAt c natZeroT) +c (r *c (Mor.eval ∘ Mor.pair p (Mor.pair (cShift c) r)))
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem polyAbsSumCurried_isPure : polyAbsSumCurried.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure; prove_pure

def polyAbsSumMor : (Ob.nat ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C := Mor.delay fun () =>
  Mor.uncurry polyAbsSumCurried

theorem polyAbsSumMor_isPure : polyAbsSumMor.isPure = Bool.true := by
  have _ := polyAbsSumCurried_isPure; exact Mor.delay_isPure (by prove_pure)

def polyAbsSum {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C :=
  polyAbsSumMor ∘ Mor.pair d (Mor.pair c r)

theorem polyAbsSum_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (polyAbsSum d c r).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hr; have _ := polyAbsSumMor_isPure; prove_pure

private def polyAbsSumEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) :
    polyAbsSum d c r ≅ (Mor.eval ∘ Mor.pair (polyAbsSumCurried ∘ d) (Mor.pair c r)) :=
  Protop.Proof.ass Mor.eval (Mor.pair (polyAbsSumCurried ∘ Mor.fst) Mor.snd) (Mor.pair d (Mor.pair c r)) ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp (polyAbsSumCurried ∘ Mor.fst) Mor.snd (Mor.pair d (Mor.pair c r)) ⟫
    Protop.Proof.pairCong (Protop.Proof.ass polyAbsSumCurried Mor.fst _ ⟫ Proof.compCongR polyAbsSumCurried (Protop.Proof.pair1 d (Mor.pair c r)))
      (Protop.Proof.pair2 d (Mor.pair c r)))

def polyAbsSumSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) :
    (polyAbsSum d c r ∘ σ) ≅ polyAbsSum (d ∘ σ) (c ∘ σ) (r ∘ σ) :=
  Protop.Proof.ass polyAbsSumMor _ σ ⟫ Proof.compCongR polyAbsSumMor (Protop.Proof.pairComp d (Mor.pair c r) σ ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.pairComp c r σ))

def polyAbsSumCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℝ_C}
    (hd : d₁ ≅ d₂) (hc : c₁ ≅ c₂) (hr : r₁ ≅ r₂) :
    polyAbsSum d₁ c₁ r₁ ≅ polyAbsSum d₂ c₂ r₂ :=
  Proof.compCongR polyAbsSumMor (Protop.Proof.pairCong hd (Protop.Proof.pairCong hc hr))

def polyAbsSumZero {Γ : Ob} (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) :
    polyAbsSum natZeroT c r ≅ complexAbs (cAt c natZeroT) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C := complexAbs (cAt (Mor.fst ∘ Mor.snd) natZeroT)
  let sBody : ((ℝ_C ^ₜ (ComplexSeq ×ₜ ℝ_C)) ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C :=
    complexAbs (cAt (Mor.fst ∘ Mor.snd) natZeroT) +c ((Mor.snd ∘ Mor.snd) *c (Mor.eval ∘ Mor.pair Mor.fst (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))))
  let σ := Mor.pair (Mor.bang Γ) (Mor.pair c r)
  let eqC : ((Mor.fst (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair1 c r
  polyAbsSumEval natZeroT c r ⟫ Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass polyAbsSumCurried Mor.zero (Mor.bang Γ)) ⟫
      Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry sBody)) (Mor.bang Γ)) (Protop.Proof.refl (Mor.pair c r))) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) (Mor.pair c r) ⟫
  complexAbsSubst σ _ ⟫ complexAbsCong (cAtSubst σ _ natZeroT ⟫ cAtCong eqC (natZeroSubst σ))

def polyAbsSumSuc {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) :
    polyAbsSum (natSucT d) c r ≅ (complexAbs (cAt c natZeroT) +c (r *c polyAbsSum d (cShift c) r)) :=
  let zBody : (Ob.top ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C := complexAbs (cAt (Mor.fst ∘ Mor.snd) natZeroT)
  let sBody : ((ℝ_C ^ₜ (ComplexSeq ×ₜ ℝ_C)) ×ₜ (ComplexSeq ×ₜ ℝ_C)) ⟶ ℝ_C :=
    complexAbs (cAt (Mor.fst ∘ Mor.snd) natZeroT) +c ((Mor.snd ∘ Mor.snd) *c (Mor.eval ∘ Mor.pair Mor.fst (Mor.pair (cShift (Mor.fst ∘ Mor.snd)) (Mor.snd ∘ Mor.snd))))
  let σ := Mor.pair (polyAbsSumCurried ∘ d) (Mor.pair c r)
  let eqC : ((Mor.fst (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair1 c r
  let eqR : ((Mor.snd (X := ComplexSeq) ∘ Mor.snd) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ (Mor.pair c r)) ⟫ Protop.Proof.pair2 c r
  polyAbsSumEval (natSucT d) c r ⟫ Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass polyAbsSumCurried Mor.suc d) ⟫
      Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry sBody)) d ⟫
      Protop.Proof.ass (Mor.curry sBody) polyAbsSumCurried d) (Protop.Proof.refl (Mor.pair c r))) ⟫
  Protop.Proof.betaExp sBody (polyAbsSumCurried ∘ d) (Mor.pair c r) ⟫
  binComp realCAdd σ _ _ ⟫ binCong realCAdd (complexAbsSubst σ _ ⟫ complexAbsCong (cAtSubst σ _ natZeroT ⟫ cAtCong eqC (natZeroSubst σ)))
    (binComp realCMul σ _ _ ⟫ binCong realCMul eqR
      (Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
        (Protop.Proof.pairComp Mor.fst _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 _ (Mor.pair c r))
          (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (cShiftSubst σ _ ⟫ cShiftCong eqC) eqR)) ⟫
       Protop.Proof.sym (polyAbsSumEval d (cShift c) r)))

theorem polyAbsSumLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C},
      σ.isPure = Bool.true → d.isPure = Bool.true → c.isPure = Bool.true → r.isPure = Bool.true → (polyAbsSumSubst σ d c r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℝ_C}
      {hd : d₁ ≅ d₂} {hc : c₁ ≅ c₂} {hr : r₁ ≅ r₂},
      hd.isPure = Bool.true → hc.isPure = Bool.true → hr.isPure = Bool.true → (polyAbsSumCong hd hc hr).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C},
      c.isPure = Bool.true → r.isPure = Bool.true → (polyAbsSumZero c r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C},
      d.isPure = Bool.true → c.isPure = Bool.true → r.isPure = Bool.true → (polyAbsSumSuc d c r).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := polyAbsSumCurried_isPure; have _ := complexAbsMor_isPure
  have _ := cShiftMor_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ d c r hσ hd hc hr; prove_pure
  · intro Γ d₁ d₂ c₁ c₂ r₁ r₂ hd hc hr h1 h2 h3; prove_pure
  · intro Γ c r hc hr; have _ := Ob.dom_isPure_of_mor hc; dsimp only [polyAbsSumZero, polyAbsSumEval, polyAbsSumMor]; prove_pure
  · intro Γ d c r hd hc hr; dsimp only [polyAbsSumSuc, polyAbsSumEval, polyAbsSumMor]; prove_pure

private def polyAbsSumNonnegUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ ℝ_C) ((realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⇒ₜ (realCZeroT ≤c polyAbsSum Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ ℝ_C
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst; let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd; let r0 : (Ob.nat ×ₜ Param) ⟶ ℝ_C := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := (realCZeroT ≤c r0) ⇒ₜ (realCZeroT ≤c polyAbsSum d0 c0 r0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := Param); let c' := Mor.fst (X := ComplexSeq) ∘ Mor.snd; let r' := Mor.snd (X := ComplexSeq) ∘ Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hrM : (r0 ∘ m) ≅ r' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let eqBody0 := impSubst m _ _ ⟫ impCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hrM)
        (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) (polyAbsSumSubst m d0 c0 r0 ⟫ polyAbsSumCong hdM hcM hrM ⟫ polyAbsSumZero c' r'))
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym eqBody0) (impIntroValid (complexAbsNonneg (realCZeroT ≤c r') (cAt c' natZeroT)))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param); let d := d0; let c := c0; let r := r0; let ctx := (φ ∘ Mor.fst) ∧ₜ (realCZeroT ≤c r)
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (entailsRefl φ)))) (Mor.pair (cShift c) r)
      let σIH := Mor.pair d (Mor.pair (cShift c) r)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (cShift c) r
      let hrS : (r0 ∘ σIH) ≅ r := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (cShift c) r
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        impSubst σIH _ _ ⟫ impCong (realCLeSubst σIH _ _ ⟫ realCLeCong (realCZeroSubst σIH) hrS)
          (realCLeSubst σIH _ _ ⟫ realCLeCong (realCZeroSubst σIH) (polyAbsSumSubst σIH d0 c0 r0 ⟫ polyAbsSumCong (Protop.Proof.pair1 d _) hcS hrS))
      let hIH := impElim (entailsCong (Protop.Proof.refl _) eqIHSub hElim) (andElim2 _ _)
      let hSumNN := predCong (realCLeCong (realCPoly1 r (.add .zero .zero) .zero rfl) (Protop.Proof.sym (polyAbsSumSuc d c r)))
        (realCAddLeMono (complexAbsNonneg ctx (cAt c natZeroT)) (realCMulNonneg (andElim2 _ _) hIH))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hrM : (r0 ∘ m) ≅ r := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := impSubst m _ _ ⟫ impCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hrM)
        (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) (polyAbsSumSubst m d0 c0 r0 ⟫ polyAbsSumCong hdM hcM hrM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) (impIntro hSumNN)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyAbsSumNonnegUniv_isPure : polyAbsSumNonnegUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure; have _ := polyAbsSumMor_isPure
  have _ := cShiftMor_isPure; have _ := complexAbsMor_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCRingOps_isPure
  have ⟨hAS, hAC, hAZ, hASuc⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @hAZ; have _ := @hASuc
  have ⟨_, _⟩ := realCAddLeMonoLR_isPure; have _ := @realCAddLeMono_isPure; have _ := @realCMulNonneg_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCPoly1_isPure; have _ := @impIntroValid_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyAbsSumNonnegUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyAbsSumNonneg {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C)
    (hr : θ ⊢ₜ (realCZeroT ≤c r)) : θ ⊢ₜ (realCZeroT ≤c polyAbsSum d c r) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid θ (validSubst d polyAbsSumNonnegUniv))) (Mor.pair c r)
  let m := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℝ_C); let σ := Mor.pair d (Mor.pair c r)
  let hc := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 c r
  let hrS := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 c r
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
    impSubst σ _ _ ⟫ impCong (realCLeSubst σ _ _ ⟫ realCLeCong (realCZeroSubst σ) hrS)
      (realCLeSubst σ _ _ ⟫ realCLeCong (realCZeroSubst σ) (polyAbsSumSubst σ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d _) hc hrS))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) hr

theorem polyAbsSumNonneg_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C}
    {hr : θ ⊢ₜ (realCZeroT ≤c r)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hrP : r.isPure = Bool.true) (hh : hr.isPure = Bool.true) :
    (polyAbsSumNonneg d c r hr).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hrP; have _ := hh; have _ := entails_ant_isPure hh
  have _ := polyAbsSumNonnegUniv_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure; have _ := polyAbsSumMor_isPure
  have ⟨hAS, hAC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; prove_pure

private def polyAbsBoundUniv :
    Valid (forallₜ (X := ComplexSeq ×ₜ ℂ)
      (complexAbs (polyEval Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)) ≤c
       polyAbsSum Mor.fst (Mor.fst ∘ Mor.snd) (complexAbs (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ ℂ
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst; let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd; let w0 : (Ob.nat ×ₜ Param) ⟶ ℂ := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) := complexAbs (polyEval d0 c0 w0) ≤c polyAbsSum d0 c0 (complexAbs w0)
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := Param); let c' := Mor.fst (X := ComplexSeq) ∘ Mor.snd; let w' := Mor.snd (X := ComplexSeq) ∘ Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hwM : (w0 ∘ m) ≅ w' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let eqBody0 := realCLeSubst m _ _ ⟫ realCLeCong
        (complexAbsSubst m _ ⟫ complexAbsCong (polyEvalSubst m d0 c0 w0 ⟫ polyEvalCong hdM hcM hwM ⟫ polyEvalZero c' w'))
        (polyAbsSumSubst m d0 c0 (complexAbs w0) ⟫ polyAbsSumCong hdM hcM (complexAbsSubst m w0 ⟫ complexAbsCong hwM) ⟫ polyAbsSumZero c' (complexAbs w'))
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym eqBody0)
          (validOfTtEntails (realCLeRefl (tt (Γ := Ob.top ×ₜ Param)) (complexAbs (cAt c' natZeroT))))))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param); let d := d0; let c := c0; let w := w0
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsSubst Mor.fst (entailsRefl φ))) (Mor.pair (cShift c) w)
      let σIH := Mor.pair d (Mor.pair (cShift c) w)
      let hcS : (c0 ∘ σIH) ≅ cShift c := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (cShift c) w
      let hwS : (w0 ∘ σIH) ≅ w := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (cShift c) w
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        realCLeSubst σIH _ _ ⟫ realCLeCong
          (complexAbsSubst σIH _ ⟫ complexAbsCong (polyEvalSubst σIH d0 c0 w0 ⟫ polyEvalCong (Protop.Proof.pair1 d _) hcS hwS))
          (polyAbsSumSubst σIH d0 c0 (complexAbs w0) ⟫ polyAbsSumCong (Protop.Proof.pair1 d _) hcS (complexAbsSubst σIH w0 ⟫ complexAbsCong hwS))
      let hIH := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let ctx := φ ∘ Mor.fst (Y := Param)
      let hMul := realCMulLeMonoL (complexAbsNonneg ctx w) hIH
      let hMulClean := realCLeEqL (eqSymm (complexAbsMul ctx w (polyEval d (cShift c) w))) hMul
      let hSum := realCAddLeMono (realCLeRefl ctx (complexAbs (cAt c natZeroT))) hMulClean
      let hTri := realCLeTrans (complexAbsAddLe ctx (cAt c natZeroT) (w *ℂ polyEval d (cShift c) w)) hSum
      let hRes := predCong (realCLeCong (complexAbsCong (Protop.Proof.sym (polyEvalSuc d c w))) (Protop.Proof.sym (polyAbsSumSuc d c (complexAbs w)))) hTri
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let hwM : (w0 ∘ m) ≅ w := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)
      let eqBodyM := realCLeSubst m _ _ ⟫ realCLeCong
        (complexAbsSubst m _ ⟫ complexAbsCong (polyEvalSubst m d0 c0 w0 ⟫ polyEvalCong hdM hcM hwM))
        (polyAbsSumSubst m d0 c0 (complexAbs w0) ⟫ polyAbsSumCong hdM hcM (complexAbsSubst m w0 ⟫ complexAbsCong hwM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body)) (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hRes))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyAbsBoundUniv_isPure : polyAbsBoundUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := polyAbsSumMor_isPure; have _ := cShiftMor_isPure; have _ := complexAbsMor_isPure
  have ⟨_, hA, hM, _⟩ := complexOps_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure
  have ⟨hPS, hPC, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @hPZ; have _ := @hPSuc
  have ⟨hAS, hAC, hAZ, hASuc⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @hAZ; have _ := @hASuc
  have _ := @complexAbsNonneg_isPure; have _ := @complexAbsMul_isPure; have _ := @complexAbsAddLe_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCAddLeMono_isPure; have _ := @realCEqTransports_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyAbsBoundUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyAbsBound {Γ : Ob} (θ : Pred Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (w : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexAbs (polyEval d c w) ≤c polyAbsSum d c (complexAbs w)) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid θ (validSubst d polyAbsBoundUniv))) (Mor.pair c w)
  let m := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℂ); let σ := Mor.pair d (Mor.pair c w)
  let hc := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 c w
  let hw := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 c w
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
    realCLeSubst σ _ _ ⟫ realCLeCong (complexAbsSubst σ _ ⟫ complexAbsCong (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _) hc hw))
      (polyAbsSumSubst σ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d _) hc (complexAbsSubst σ _ ⟫ complexAbsCong hw))
  entailsCong (Protop.Proof.refl θ) eqSub hElim

theorem polyAbsBound_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (polyAbsBound θ d c w).isPure = Bool.true := by
  have _ := hθ; have _ := hd; have _ := hc; have _ := hw; have _ := polyAbsBoundUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := polyAbsSumMor_isPure; have _ := complexAbsMor_isPure
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have ⟨hAS, hAC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; prove_pure

def polyAbsTailBound {Γ : Ob} (θ : Pred Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (w : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexAbs (polyEval (natSucT d) c w -ℂ cAt c natZeroT) ≤c (complexAbs w *c polyAbsSum d (cShift c) (complexAbs w))) :=
  let eqTail : (polyEval (natSucT d) c w -ℂ cAt c natZeroT) ≅ (w *ℂ polyEval d (cShift c) w) :=
    complexSubCong (polyEvalSuc d c w) (Protop.Proof.refl (cAt c natZeroT)) ⟫
    complexPoly2 (cAt c natZeroT) (w *ℂ polyEval d (cShift c) w) (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) (.atom 1) rfl
  let hMul := complexAbsMul θ w (polyEval d (cShift c) w)
  let hLe := realCMulLeMonoL (complexAbsNonneg θ w) (polyAbsBound θ d (cShift c) w)
  realCLeEqL (eqTrans (eqSymm hMul) (entailsOfValid θ (eqOfProof (complexAbsCong (Protop.Proof.sym eqTail))))) hLe

theorem polyAbsTailBound_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (polyAbsTailBound θ d c w).isPure = Bool.true := by
  have _ := hθ; have _ := hd; have _ := hc; have _ := hw; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := polyAbsSumMor_isPure; have _ := cShiftMor_isPure; have _ := complexAbsMor_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have _ := complexRingOps_isPure
  have ⟨_, _, _, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPSuc
  have _ := @complexSubCong_isPure; have _ := @complexPoly2_isPure
  have _ := @complexAbsMul_isPure; have _ := @complexAbsNonneg_isPure; have _ := @polyAbsBound_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCEqTransports_isPure; prove_pure

private def polyTermCond {Γ : Ob} (d : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) (t : Γ ⟶ Ob.nat) (B : Γ ⟶ ℝ_C) : Pred Γ :=
  forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d ∘ Mor.fst)) ⇒ₜ
    ((complexAbs (cAt (s ∘ Mor.fst) Mor.snd) *c realCPow (r ∘ Mor.fst) ((t ∘ Mor.fst) +ₙ Mor.snd)) ≤c (B ∘ Mor.fst)))

private theorem polyTermCond_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
    (hd : d.isPure = Bool.true) (hs : s.isPure = Bool.true) (hr : r.isPure = Bool.true) (ht : t.isPure = Bool.true) (hB : B.isPure = Bool.true) :
    (polyTermCond d s r t B).isPure = Bool.true := by
  have _ := hd; have _ := hs; have _ := hr; have _ := ht; have _ := hB
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure
  prove_pure

private def polyTermCondSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) (t : Γ ⟶ Ob.nat) (B : Γ ⟶ ℝ_C) :
    (polyTermCond d s r t B ∘ σ) ≅ polyTermCond (d ∘ σ) (s ∘ σ) (r ∘ σ) (t ∘ σ) (B ∘ σ) :=
  let m := σ ×ₘ Mor.id (X := Ob.nat)
  let eqFst {X : Ob} (f : Γ ⟶ X) : ((f ∘ Mor.fst) ∘ m) ≅ ((f ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass f Mor.fst m ⟫ Proof.compCongR f (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass f σ Mor.fst)
  let eqJ : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  forallSubst σ _ ⟫ forallCong
    (impSubst m _ _ ⟫ impCong
      (natLeSubst m Mor.snd (d ∘ Mor.fst) ⟫ natLeCong eqJ (eqFst d))
      (realCLeSubst m _ _ ⟫ realCLeCong
        (binComp realCMul m _ _ ⟫ binCong realCMul
          (complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m (s ∘ Mor.fst) Mor.snd ⟫ cAtCong (eqFst s) eqJ))
          (realCPowSubst m _ _ ⟫ realCPowCong (eqFst r) (binComp add m (t ∘ Mor.fst) Mor.snd ⟫ binCong add (eqFst t) eqJ)))
        (eqFst B)))

private def polyTermCondCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {s₁ s₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℝ_C} {t₁ t₂ : Γ ⟶ Ob.nat} {B₁ B₂ : Γ ⟶ ℝ_C}
    (hd : d₁ ≅ d₂) (hs : s₁ ≅ s₂) (hr : r₁ ≅ r₂) (ht : t₁ ≅ t₂) (hB : B₁ ≅ B₂) :
    polyTermCond d₁ s₁ r₁ t₁ B₁ ≅ polyTermCond d₂ s₂ r₂ t₂ B₂ :=
  forallCong (impCong (natLeCong (Protop.Proof.refl Mor.snd) (Proof.compCongL hd Mor.fst))
    (realCLeCong
      (binCong realCMul (complexAbsCong (cAtCong (Proof.compCongL hs Mor.fst) (Protop.Proof.refl Mor.snd)))
        (realCPowCong (Proof.compCongL hr Mor.fst) (binCong add (Proof.compCongL ht Mor.fst) (Protop.Proof.refl Mor.snd))))
      (Proof.compCongL hB Mor.fst)))

private def polyTermCondElim {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ polyTermCond d s r t B) (j : Γ ⟶ Ob.nat) (hj : θ ⊢ₜ (j ≤ₙ d)) :
    θ ⊢ₜ ((complexAbs (cAt s j) *c realCPow r (t +ₙ j)) ≤c B) :=
  let m := Mor.pair (Mor.id (X := Γ)) j
  let eqFst {X : Ob} (f : Γ ⟶ X) : ((f ∘ Mor.fst (Y := Ob.nat)) ∘ m) ≅ f :=
    Protop.Proof.ass f Mor.fst m ⟫ Proof.compCongR f (Protop.Proof.pair1 Mor.id j) ⟫ Protop.Proof.rightId f
  let eqJ : (Mor.snd (X := Γ) (Y := Ob.nat) ∘ m) ≅ j := Protop.Proof.pair2 Mor.id j
  let eqSub := impSubst m _ _ ⟫ impCong (natLeSubst m Mor.snd (d ∘ Mor.fst) ⟫ natLeCong eqJ (eqFst d))
    (realCLeSubst m _ _ ⟫ realCLeCong
      (binComp realCMul m _ _ ⟫ binCong realCMul
        (complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ _ ⟫ cAtCong (eqFst s) eqJ))
        (realCPowSubst m _ _ ⟫ realCPowCong (eqFst r) (binComp add m _ _ ⟫ binCong add (eqFst t) eqJ)))
      (eqFst B))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub (forallElim h j)) hj

private def polyTermCondShift {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) (t : Γ ⟶ Ob.nat) (B : Γ ⟶ ℝ_C)
    (h : θ ⊢ₜ polyTermCond (natSucT d) s r t B) :
    θ ⊢ₜ polyTermCond d (cShift s) r (natSucT t) B :=
  let θ1 := (θ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (Mor.snd ≤ₙ (d ∘ Mor.fst))
  let j := Mor.snd (X := Γ) (Y := Ob.nat)
  let hShifted := entailsTrans (andElim1 _ _)
    (entailsCong (Protop.Proof.refl _)
      (polyTermCondSubst Mor.fst (natSucT d) s r t B ⟫
       polyTermCondCong (Protop.Proof.ass Mor.suc d Mor.fst) (Protop.Proof.refl _) (Protop.Proof.refl _) (Protop.Proof.refl _) (Protop.Proof.refl _))
      (entailsSubst Mor.fst h))
  let hStep := polyTermCondElim hShifted (natSucT j) (natSucLeSuc (andElim2 _ _))
  let eqBody : ((complexAbs (cAt (s ∘ Mor.fst) (natSucT j)) *c realCPow (r ∘ Mor.fst) ((t ∘ Mor.fst) +ₙ natSucT j)) ≤c (B ∘ Mor.fst)) ≅
      ((complexAbs (cAt (cShift s ∘ Mor.fst) j) *c realCPow (r ∘ Mor.fst) ((natSucT t ∘ Mor.fst) +ₙ j)) ≤c (B ∘ Mor.fst)) :=
    realCLeCong
      (binCong realCMul
        (complexAbsCong (Protop.Proof.sym (cAtShift (s ∘ Mor.fst) j) ⟫ cAtCong (Protop.Proof.sym (cShiftSubst Mor.fst s)) (Protop.Proof.refl j)))
        (realCPowCong (Protop.Proof.refl _) (addSucR_cong (t ∘ Mor.fst) j ⟫ Protop.Proof.sym (addSucL_cong (t ∘ Mor.fst) j) ⟫
          binCong add (Protop.Proof.sym (Protop.Proof.ass Mor.suc t Mor.fst)) (Protop.Proof.refl j))))
      (Protop.Proof.refl _)
  forallIntro (impIntro (entailsCong (Protop.Proof.refl θ1) eqBody hStep))

private theorem polyTermCondHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C},
      σ.isPure = Bool.true → d.isPure = Bool.true → s.isPure = Bool.true → r.isPure = Bool.true → t.isPure = Bool.true → B.isPure = Bool.true →
      (polyTermCondSubst σ d s r t B).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {s₁ s₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℝ_C} {t₁ t₂ : Γ ⟶ Ob.nat} {B₁ B₂ : Γ ⟶ ℝ_C}
      {hd : d₁ ≅ d₂} {hs : s₁ ≅ s₂} {hr : r₁ ≅ r₂} {ht : t₁ ≅ t₂} {hB : B₁ ≅ B₂},
      hd.isPure = Bool.true → hs.isPure = Bool.true → hr.isPure = Bool.true → ht.isPure = Bool.true → hB.isPure = Bool.true →
      (polyTermCondCong hd hs hr ht hB).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
      {h : θ ⊢ₜ polyTermCond d s r t B} {j : Γ ⟶ Ob.nat} {hj : θ ⊢ₜ (j ≤ₙ d)},
      d.isPure = Bool.true → s.isPure = Bool.true → r.isPure = Bool.true → t.isPure = Bool.true → B.isPure = Bool.true →
      h.isPure = Bool.true → j.isPure = Bool.true → hj.isPure = Bool.true → (polyTermCondElim h j hj).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
      {h : θ ⊢ₜ polyTermCond (natSucT d) s r t B},
      d.isPure = Bool.true → s.isPure = Bool.true → r.isPure = Bool.true → t.isPure = Bool.true → B.isPure = Bool.true →
      h.isPure = Bool.true → (polyTermCondShift d s r t B h).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure; have _ := cShiftMor_isPure
  have _ := realCMul_isPure; have _ := realCLeOp_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  have _ := @natSucLeSuc_isPure; have _ := @addSucR_cong_isPure; have _ := @addSucL_cong_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ d s r t B hσ hd hs hr ht hB; prove_pure
  · intro Γ d₁ d₂ s₁ s₂ r₁ r₂ t₁ t₂ B₁ B₂ hd hs hr ht hB h1 h2 h3 h4 h5; prove_pure
  · intro Γ θ d s r t B h j hj hd hs hr ht hB hh hjP hhj
    have _ := entails_ant_isPure hh; have _ := polyTermCond_isPure hd hs hr ht hB
    dsimp only [polyTermCondElim]; prove_pure
  · intro Γ θ d s r t B h hd hs hr ht hB hh
    have hΓ := entails_ant_isPure hh; have _ : (Γ ×ₜ Ob.nat).isPure = Bool.true := by prove_pure
    have hd1 : (d ∘ Mor.fst (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have hs1 : (s ∘ Mor.fst (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have hr1 : (r ∘ Mor.fst (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have ht1 : (t ∘ Mor.fst (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have hB1 : (B ∘ Mor.fst (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have _ := polyTermCond_isPure (by prove_pure : (natSucT d).isPure = Bool.true) hs hr ht hB
    have _ := polyTermCond_isPure hd1 hs1 hr1 ht1 hB1
    dsimp only [polyTermCondShift, polyTermCondSubst, polyTermCondElim]; prove_pure

private theorem polyTermCondSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
    (h1 : σ.isPure = Bool.true) (h2 : d.isPure = Bool.true) (h3 : s.isPure = Bool.true) (h4 : r.isPure = Bool.true) (h5 : t.isPure = Bool.true) (h6 : B.isPure = Bool.true) :
    (polyTermCondSubst σ d s r t B).isPure = Bool.true := polyTermCondHelpers_isPure.1 h1 h2 h3 h4 h5 h6
private theorem polyTermCondCong_isPure {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {s₁ s₂ : Γ ⟶ ComplexSeq} {r₁ r₂ : Γ ⟶ ℝ_C} {t₁ t₂ : Γ ⟶ Ob.nat} {B₁ B₂ : Γ ⟶ ℝ_C}
    {hd : d₁ ≅ d₂} {hs : s₁ ≅ s₂} {hr : r₁ ≅ r₂} {ht : t₁ ≅ t₂} {hB : B₁ ≅ B₂}
    (h1 : hd.isPure = Bool.true) (h2 : hs.isPure = Bool.true) (h3 : hr.isPure = Bool.true) (h4 : ht.isPure = Bool.true) (h5 : hB.isPure = Bool.true) :
    (polyTermCondCong hd hs hr ht hB).isPure = Bool.true := polyTermCondHelpers_isPure.2.1 h1 h2 h3 h4 h5
private theorem polyTermCondElim_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ polyTermCond d s r t B} {j : Γ ⟶ Ob.nat} {hj : θ ⊢ₜ (j ≤ₙ d)}
    (hd : d.isPure = Bool.true) (hs : s.isPure = Bool.true) (hr : r.isPure = Bool.true) (ht : t.isPure = Bool.true) (hB : B.isPure = Bool.true)
    (hh : h.isPure = Bool.true) (hjP : j.isPure = Bool.true) (hhj : hj.isPure = Bool.true) :
    (polyTermCondElim h j hj).isPure = Bool.true := polyTermCondHelpers_isPure.2.2.1 hd hs hr ht hB hh hjP hhj
private theorem polyTermCondShift_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {t : Γ ⟶ Ob.nat} {B : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ polyTermCond (natSucT d) s r t B}
    (hd : d.isPure = Bool.true) (hs : s.isPure = Bool.true) (hr : r.isPure = Bool.true) (ht : t.isPure = Bool.true) (hB : B.isPure = Bool.true)
    (hh : h.isPure = Bool.true) :
    (polyTermCondShift d s r t B h).isPure = Bool.true := polyTermCondHelpers_isPure.2.2.2 hd hs hr ht hB hh

private def polyAbsSumWeightedBoundUniv :
    Valid (forallₜ (X := ((ComplexSeq ×ₜ ℝ_C) ×ₜ Ob.nat) ×ₜ ℝ_C)
      (((realCZeroT ≤c (Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd)) ∧ₜ
        ((realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ∧ₜ
         polyTermCond Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd)
           (Mor.snd ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd))) ⇒ₜ
       ((realCPow (Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) *c
         polyAbsSum Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd)) ≤c
        (realCOfNat (natSucT Mor.fst) *c (Mor.snd ∘ Mor.snd))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ((ComplexSeq ×ₜ ℝ_C) ×ₜ Ob.nat) ×ₜ ℝ_C
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let s0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd
    let r0 : (Ob.nat ×ₜ Param) ⟶ ℝ_C := Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd
    let t0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let B0 : (Ob.nat ×ₜ Param) ⟶ ℝ_C := Mor.snd ∘ Mor.snd
    let body : Pred (Ob.nat ×ₜ Param) :=
      ((realCZeroT ≤c r0) ∧ₜ ((realCZeroT ≤c B0) ∧ₜ polyTermCond d0 s0 r0 t0 B0)) ⇒ₜ
      ((realCPow r0 t0 *c polyAbsSum d0 s0 r0) ≤c (realCOfNat (natSucT d0) *c B0))
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero; let m := σ0 ×ₘ Mor.id (X := Param); let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let s' := Mor.fst ∘ Mor.fst ∘ Mor.fst ∘ p; let r' := Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ p
      let t' := Mor.snd ∘ Mor.fst ∘ p; let B' := Mor.snd ∘ p
      let hdM : (d0 ∘ m) ≅ natZeroT := Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫ Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let pSnd := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p
      let hsM : (s0 ∘ m) ≅ s' := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSnd))
      let hrM : (r0 ∘ m) ≅ r' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSnd))
      let htM : (t0 ∘ m) ≅ t' := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSnd)
      let hBM : (B0 ∘ m) ≅ B' := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd pSnd
      let hyp0 : Pred (Ob.top ×ₜ Param) := (realCZeroT ≤c r') ∧ₜ ((realCZeroT ≤c B') ∧ₜ polyTermCond natZeroT s' r' t' B')
      let hTerm0 := polyTermCondElim (entailsTrans (andElim2 _ _) (andElim2 _ _)) natZeroT (natLeRefl hyp0 natZeroT)
      let eqL : (complexAbs (cAt s' natZeroT) *c realCPow r' (t' +ₙ natZeroT)) ≅ (realCPow r' t' *c polyAbsSum natZeroT s' r') :=
        binCong realCMul (Protop.Proof.sym (polyAbsSumZero s' r')) (realCPowCong (Protop.Proof.refl r') (addZeroR_cong t')) ⟫
        rMulComm_cong realCRingOps (polyAbsSum natZeroT s' r') (realCPow r' t')
      let eqR : B' ≅ (realCOfNat (natSucT natZeroT) *c B') :=
        Protop.Proof.sym (rMulOneL_cong realCRingOps B') ⟫
        binCong realCMul (Protop.Proof.sym (realCOfNatCong (Protop.Proof.sym (natNumSucc_cong 0)) ⟫ realCOfNatOne_cong)) (Protop.Proof.refl B')
      let hGoal0 := predCong (realCLeCong eqL eqR) hTerm0
      let eqBody0 := impSubst m _ _ ⟫ impCong
        (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hrM)
          (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hBM)
            (polyTermCondSubst m d0 s0 r0 t0 B0 ⟫ polyTermCondCong hdM hsM hrM htM hBM)))
        (realCLeSubst m _ _ ⟫ realCLeCong
          (binComp realCMul m _ _ ⟫ binCong realCMul (realCPowSubst m r0 t0 ⟫ realCPowCong hrM htM)
            (polyAbsSumSubst m d0 s0 r0 ⟫ polyAbsSumCong hdM hsM hrM))
          (binComp realCMul m _ _ ⟫ binCong realCMul (realCOfNatSubst m (natSucT d0) ⟫ realCOfNatCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM)) hBM))
      validCong (Protop.Proof.sym (forallSubst σ0 body)) (forallIntroValid (validCong (Protop.Proof.sym eqBody0) (impIntroValid hGoal0)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param); let d := d0; let s := s0; let r := r0; let t := t0; let B := B0
      let hypS := (realCZeroT ≤c r) ∧ₜ ((realCZeroT ≤c B) ∧ₜ polyTermCond (natSucT d) s r t B)
      let ctx := (φ ∘ Mor.fst) ∧ₜ hypS
      let hrCtx : ctx ⊢ₜ (realCZeroT ≤c r) := entailsTrans (andElim2 _ _) (andElim1 _ _)
      let hBCtx : ctx ⊢ₜ (realCZeroT ≤c B) := entailsTrans (andElim2 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _))
      let hTermsCtx : ctx ⊢ₜ polyTermCond (natSucT d) s r t B := entailsTrans (andElim2 _ _) (entailsTrans (andElim2 _ _) (andElim2 _ _))
      let hFirst := predCong
        (realCLeCong
          (binCong realCMul (Protop.Proof.refl _) (realCPowCong (Protop.Proof.refl r) (addZeroR_cong t)) ⟫
           rMulComm_cong realCRingOps (complexAbs (cAt s natZeroT)) (realCPow r t))
          (Protop.Proof.refl B))
        (polyTermCondElim hTermsCtx natZeroT (natLeOfLt (natZeroLtSuc ctx d)))
      let hShifted := polyTermCondShift d s r t B hTermsCtx
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (entailsRefl φ))))
        (Mor.pair (Mor.pair (Mor.pair (cShift s) r) (natSucT t)) B)
      let σIH := Mor.pair d (Mor.pair (Mor.pair (Mor.pair (cShift s) r) (natSucT t)) B)
      let p2 := Protop.Proof.pair2 d (Mor.pair (Mor.pair (Mor.pair (cShift s) r) (natSucT t)) B)
      let p1a := Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst p2 ⟫ Protop.Proof.pair1 _ B
      let p1b := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst p1a ⟫ Protop.Proof.pair1 _ (natSucT t)
      let hsS : (s0 ∘ σIH) ≅ cShift s := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst p1b ⟫ Protop.Proof.pair1 (cShift s) r
      let hrS : (r0 ∘ σIH) ≅ r := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd p1b ⟫ Protop.Proof.pair2 (cShift s) r
      let htS : (t0 ∘ σIH) ≅ natSucT t := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd p1a ⟫ Protop.Proof.pair2 _ (natSucT t)
      let hBS : (B0 ∘ σIH) ≅ B := Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd p2 ⟫ Protop.Proof.pair2 _ B
      let eqIHSub := Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        impSubst σIH _ _ ⟫ impCong
          (andSubst σIH _ _ ⟫ andCong (realCLeSubst σIH _ _ ⟫ realCLeCong (realCZeroSubst σIH) hrS)
            (andSubst σIH _ _ ⟫ andCong (realCLeSubst σIH _ _ ⟫ realCLeCong (realCZeroSubst σIH) hBS)
              (polyTermCondSubst σIH d0 s0 r0 t0 B0 ⟫ polyTermCondCong (Protop.Proof.pair1 d _) hsS hrS htS hBS)))
          (realCLeSubst σIH _ _ ⟫ realCLeCong
            (binComp realCMul σIH _ _ ⟫ binCong realCMul (realCPowSubst σIH r0 t0 ⟫ realCPowCong hrS htS)
              (polyAbsSumSubst σIH d0 s0 r0 ⟫ polyAbsSumCong (Protop.Proof.pair1 d _) hsS hrS))
            (binComp realCMul σIH _ _ ⟫ binCong realCMul (realCOfNatSubst σIH (natSucT d0) ⟫ realCOfNatCong (Protop.Proof.ass Mor.suc d0 σIH ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair1 d _))) hBS))
      let hIH := impElim (entailsCong (Protop.Proof.refl _) eqIHSub hElim) (andIntro hrCtx (andIntro hBCtx hShifted))
      let hAdd := realCAddLeMono hFirst hIH
      let pt := realCPow r t; let a0 := complexAbs (cAt s natZeroT); let sumD := polyAbsSum d (cShift s) r
      let eqLHS : (pt *c polyAbsSum (natSucT d) s r) ≅ ((pt *c a0) +c (realCPow r (natSucT t) *c sumD)) :=
        binCong realCMul (Protop.Proof.refl pt) (polyAbsSumSuc d s r) ⟫
        realCPoly4 pt a0 r sumD (.mul (.atom 0) (.add (.atom 1) (.mul (.atom 2) (.atom 3))))
          (.add (.mul (.atom 0) (.atom 1)) (.mul (.mul (.atom 2) (.atom 0)) (.atom 3))) rfl ⟫
        binCong realCAdd (Protop.Proof.refl _) (binCong realCMul (Protop.Proof.sym (realCPowSuc r t)) (Protop.Proof.refl sumD))
      let eqRHS : (B +c (realCOfNat (natSucT d) *c B)) ≅ (realCOfNat (natSucT (natSucT d)) *c B) :=
        realCPoly2 B (realCOfNat (natSucT d)) (.add (.atom 0) (.mul (.atom 1) (.atom 0))) (.mul (.add .one (.atom 1)) (.atom 0)) rfl ⟫
        binCong realCMul
          (binCong realCAdd (Protop.Proof.sym realCOfNatOne_cong) (Protop.Proof.refl _) ⟫
           realCOfNatAdd_cong (natNumT 1) (natSucT d) ⟫
           realCOfNatCong (binCong add (natNumSucc_cong 0) (Protop.Proof.refl (natSucT d)) ⟫ Protop.Proof.sym (natSucAsAddOneL_cong (natSucT d))))
          (Protop.Proof.refl B)
      let hRes := predCong (realCLeCong (Protop.Proof.sym eqLHS) eqRHS) hAdd
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let pSndM := Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd
      let hsM : (s0 ∘ m) ≅ s := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSndM))
      let hrM : (r0 ∘ m) ≅ r := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSndM))
      let htM : (t0 ∘ m) ≅ t := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst pSndM)
      let hBM : (B0 ∘ m) ≅ B := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd pSndM
      let eqBodyM := impSubst m _ _ ⟫ impCong
        (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hrM)
          (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hBM)
            (polyTermCondSubst m d0 s0 r0 t0 B0 ⟫ polyTermCondCong hdM hsM hrM htM hBM)))
        (realCLeSubst m _ _ ⟫ realCLeCong
          (binComp realCMul m _ _ ⟫ binCong realCMul (realCPowSubst m r0 t0 ⟫ realCPowCong hrM htM)
            (polyAbsSumSubst m d0 s0 r0 ⟫ polyAbsSumCong hdM hsM hrM))
          (binComp realCMul m _ _ ⟫ binCong realCMul (realCOfNatSubst m (natSucT d0) ⟫ realCOfNatCong (Protop.Proof.ass Mor.suc d0 m ⟫ Proof.compCongR Mor.suc hdM)) hBM))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) (impIntro hRes)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyAbsSumWeightedBoundUniv_isPure : polyAbsSumWeightedBoundUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure
  have _ := cShiftMor_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure; have _ := realCRingOps_isPure
  have ⟨_, _⟩ := @realCOfNatZeroOne_cong_isPure (Ob.top ×ₜ (((ComplexSeq ×ₜ ℝ_C) ×ₜ Ob.nat) ×ₜ ℝ_C)) (by prove_pure)
  have ⟨_, _⟩ := @realCOfNatZeroOne_cong_isPure (Ob.nat ×ₜ (((ComplexSeq ×ₜ ℝ_C) ×ₜ Ob.nat) ×ₜ ℝ_C)) (by prove_pure)
  have ⟨hAS, hAC, hAZ, hASuc⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @hAZ; have _ := @hASuc
  have ⟨hCA, hCC⟩ := cAtLaws_isPure; have _ := @hCA; have _ := @hCC
  have _ := @polyTermCondSubst_isPure; have _ := @polyTermCondCong_isPure; have _ := @polyTermCondElim_isPure; have _ := @polyTermCondShift_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCPowSuc_isPure
  have _ := @realCOfNatSubst_isPure; have _ := @realCOfNatCong_isPure; have _ := @realCOfNatAdd_cong_isPure
  have _ := @natLeRefl_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natLeOfLt_isPure
  have _ := @addZeroR_cong_isPure; have _ := @natNumSucc_cong_isPure; have _ := @natSucAsAddOneL_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @realCAddLeMono_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly4_isPure
  have _ := @impIntroValid_isPure; have _ := @natIndClosed_isPure
  dsimp only [polyAbsSumWeightedBoundUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyAbsSumWeightedBound {Γ : Ob} {θ : Pred Γ} (d t : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq) (r B : Γ ⟶ ℝ_C)
    (hr : θ ⊢ₜ (realCZeroT ≤c r)) (hB : θ ⊢ₜ (realCZeroT ≤c B))
    (hTerms : θ ⊢ₜ polyTermCond d s r t B) :
    θ ⊢ₜ ((realCPow r t *c polyAbsSum d s r) ≤c (realCOfNat (natSucT d) *c B)) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d _) (entailsOfValid θ (validSubst d polyAbsSumWeightedBoundUniv)))
    (Mor.pair (Mor.pair (Mor.pair s r) t) B)
  let m := d ×ₘ Mor.id (X := ((ComplexSeq ×ₜ ℝ_C) ×ₜ Ob.nat) ×ₜ ℝ_C)
  let σ := Mor.pair d (Mor.pair (Mor.pair (Mor.pair s r) t) B)
  let p2 := Protop.Proof.pair2 d (Mor.pair (Mor.pair (Mor.pair s r) t) B)
  let p1a := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst p2 ⟫ Protop.Proof.pair1 _ B
  let p1b := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst p1a ⟫ Protop.Proof.pair1 _ t
  let hsS : ((Mor.fst ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ s := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst p1b ⟫ Protop.Proof.pair1 s r
  let hrS : ((Mor.snd ∘ Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ r := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd p1b ⟫ Protop.Proof.pair2 s r
  let htS : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σ) ≅ t := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd p1a ⟫ Protop.Proof.pair2 _ t
  let hBS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ B := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd p2 ⟫ Protop.Proof.pair2 _ B
  let hdS := Protop.Proof.pair1 d (Mor.pair (Mor.pair (Mor.pair s r) t) B)
  let eqSub := Protop.Proof.ass _ m (Mor.pair Mor.id _) ⟫ Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (realCLeSubst σ _ _ ⟫ realCLeCong (realCZeroSubst σ) hrS)
        (andSubst σ _ _ ⟫ andCong (realCLeSubst σ _ _ ⟫ realCLeCong (realCZeroSubst σ) hBS)
          (polyTermCondSubst σ _ _ _ _ _ ⟫ polyTermCondCong hdS hsS hrS htS hBS)))
      (realCLeSubst σ _ _ ⟫ realCLeCong
        (binComp realCMul σ _ _ ⟫ binCong realCMul (realCPowSubst σ _ _ ⟫ realCPowCong hrS htS) (polyAbsSumSubst σ _ _ _ ⟫ polyAbsSumCong hdS hsS hrS))
        (binComp realCMul σ _ _ ⟫ binCong realCMul (realCOfNatSubst σ _ ⟫ realCOfNatCong (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc hdS)) hBS))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) (andIntro hr (andIntro hB hTerms))

theorem polyAbsSumWeightedBound_isPure {Γ : Ob} {θ : Pred Γ} {d t : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r B : Γ ⟶ ℝ_C}
    {hr : θ ⊢ₜ (realCZeroT ≤c r)} {hB : θ ⊢ₜ (realCZeroT ≤c B)} {hTerms : θ ⊢ₜ polyTermCond d s r t B}
    (hd : d.isPure = Bool.true) (ht : t.isPure = Bool.true) (hs : s.isPure = Bool.true) (hrP : r.isPure = Bool.true) (hBP : B.isPure = Bool.true)
    (h1 : hr.isPure = Bool.true) (h2 : hB.isPure = Bool.true) (h3 : hTerms.isPure = Bool.true) :
    (polyAbsSumWeightedBound d t s r B hr hB hTerms).isPure = Bool.true := by
  have _ := hd; have _ := ht; have _ := hs; have _ := hrP; have _ := hBP; have _ := h1; have _ := h2; have _ := h3
  have _ := entails_ant_isPure h1; have _ := polyAbsSumWeightedBoundUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := realCPowMor_isPure
  have ⟨hAS, hAC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  have _ := @realCOfNatSubst_isPure; have _ := @realCOfNatCong_isPure
  have _ := @polyTermCondSubst_isPure; have _ := @polyTermCondCong_isPure; prove_pure

private def polyAbsSkipQremEq {Γ : Ob} {θ : Pred Γ} (d' k' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (δ : Γ ⟶ ℂ)
    (hk : θ ⊢ₜ (k' ≤ₙ d')) :
    θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q δ -ℂ cAt q natZeroT) -ℂ (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) =ₜ
      (complexAbs δ *c complexAbs (polyEval d' (cZeroAt k' (cShift q)) δ))) :=
  let s := cZeroAt k' (cShift q)
  let q0 := cAt q natZeroT; let p := polyEval d' s δ; let ck := cAt (cShift q) k'; let wk := complexPow δ k'
  let term := cAt q (natSucT k') *ℂ complexPow δ (natSucT k')
  let hZeroAt := polyEvalZeroAt d' k' (cShift q) δ hk
  let hEvalSuc : θ ⊢ₜ (polyEval (natSucT d') q δ =ₜ (q0 +ℂ (δ *ℂ (p +ℂ (ck *ℂ wk))))) :=
    eqTrans (entailsOfValid θ (eqOfProof (polyEvalSuc d' q δ)))
      (eqBinCong complexAdd (eqReflEntails θ q0) (eqBinCong complexMul (eqReflEntails θ δ) hZeroAt))
  let eqInner : (δ *ℂ (p +ℂ (ck *ℂ wk))) ≅ ((δ *ℂ p) +ℂ term) :=
    complexPoly4 δ p ck wk (.mul (.atom 0) (.add (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.mul (.atom 0) (.atom 3)))) rfl ⟫
      binCong complexAdd (Protop.Proof.refl (δ *ℂ p))
        (binCong complexMul (cAtShift q k') (Protop.Proof.sym (complexPowSuc δ k')))
  let eqOuter : (((q0 +ℂ ((δ *ℂ p) +ℂ term)) -ℂ q0) -ℂ term) ≅ (δ *ℂ p) :=
    complexPoly3 q0 (δ *ℂ p) term (.sub (.sub (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 0)) (.atom 2)) (.atom 1) rfl
  let hQrem : θ ⊢ₜ (((polyEval (natSucT d') q δ -ℂ q0) -ℂ term) =ₜ (δ *ℂ p)) :=
    eqTrans
      (eqBinCong complexAdd
        (eqBinCong complexAdd hEvalSuc (eqReflEntails θ (complexNegT q0)))
        (eqReflEntails θ (complexNegT term)))
      (entailsOfValid θ (eqOfProof
        (binCong complexAdd
          (binCong complexAdd
            (binCong complexAdd (Protop.Proof.refl q0) eqInner)
            (Protop.Proof.refl (complexNegT q0)))
          (Protop.Proof.refl (complexNegT term)) ⟫ eqOuter)))
  eqTrans (eqCong complexAbsMor hQrem) (complexAbsMul θ δ p)

private theorem polyAbsSkipQremEq_isPure {Γ : Ob} {θ : Pred Γ} {d' k' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {δ : Γ ⟶ ℂ}
    {hk : θ ⊢ₜ (k' ≤ₙ d')}
    (hd' : d'.isPure = Bool.true) (hk' : k'.isPure = Bool.true) (hq : q.isPure = Bool.true) (hδ : δ.isPure = Bool.true) (h1 : hk.isPure = Bool.true) :
    (polyAbsSkipQremEq d' k' q δ hk).isPure = Bool.true := by
  have _ := hd'; have _ := hk'; have _ := hq; have _ := hδ; have _ := h1
  have _ := entails_ant_isPure h1
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cZeroAtMor_isPure; have _ := cShiftMor_isPure
  have _ := complexAbsMor_isPure; have _ := complexPowMor_isPure; have ⟨hN, hA, hM, _⟩ := complexOps_isPure
  have _ := @polyEvalZeroAt_isPure; have ⟨_, _, _, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPSuc
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure
  have _ := @complexPowSuc_isPure; have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure
  have _ := @complexAbsMul_isPure; prove_pure

def polyAbsSkipBound {Γ : Ob} {θ : Pred Γ} (d' k' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (δ : Γ ⟶ ℂ) (B : Γ ⟶ ℝ_C)
    (hk : θ ⊢ₜ (k' ≤ₙ d')) (hB : θ ⊢ₜ (realCZeroT ≤c B))
    (hTerms : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      ((complexAbs (cAt (cShift (q ∘ Mor.fst)) Mor.snd) *c realCPow (complexAbs (δ ∘ Mor.fst)) (natSucT Mor.snd)) ≤c (B ∘ Mor.fst)))) :
    θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q δ -ℂ cAt q natZeroT) -ℂ (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c
      (realCOfNat (natSucT d') *c B)) :=
  let s := cZeroAt k' (cShift q); let r := complexAbs δ
  let hAbsQrem := polyAbsSkipQremEq d' k' q δ hk
  let hModLe : θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q δ -ℂ cAt q natZeroT) -ℂ (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c (r *c polyAbsSum d' s r)) :=
    realCLeEqL (eqSymm hAbsQrem) (realCMulLeMonoL (complexAbsNonneg θ δ) (polyAbsBound θ d' s δ))
  let θ1 := (θ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (Mor.snd ≤ₙ (d' ∘ Mor.fst))
  let j := Mor.snd (X := Γ) (Y := Ob.nat); let s1 := s ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
  let δ1 := δ ∘ Mor.fst (Y := Ob.nat); let r1 := r ∘ Mor.fst (Y := Ob.nat); let B1 := B ∘ Mor.fst (Y := Ob.nat)
  let k1 := k' ∘ Mor.fst (Y := Ob.nat); let t1 := natNumT 1 (Γ := Γ) ∘ Mor.fst (Y := Ob.nat)
  let eqS1 : s1 ≅ cZeroAt k1 (cShift q1) := cZeroAtSubst Mor.fst k' (cShift q) ⟫ cZeroAtCong (Protop.Proof.refl k1) (cShiftSubst Mor.fst q)
  let eqT1 : (t1 +ₙ j) ≅ natSucT j :=
    binCong add (natNumSubst 1 Mor.fst ⟫ natNumSucc_cong 0) (Protop.Proof.refl j) ⟫ addSucL_cong natZeroT j ⟫ Proof.compCongR Mor.suc (addZeroL_cong j)
  let eqR1 : r1 ≅ complexAbs δ1 := complexAbsSubst Mor.fst δ
  let hCaseEq : (θ1 ∧ₜ (j =ₜ k1)) ⊢ₜ ((complexAbs (cAt s1 j) *c realCPow r1 (t1 +ₙ j)) ≤c B1) :=
    let hCAtZ := eqTrans (eqBinCong Mor.eval (entailsOfValid _ (eqOfProof eqS1)) (andElim2 _ _))
      (entailsOfValid _ (eqOfProof (cAtZeroAtEq k1 (cShift q1))))
    let hMulZ := eqTrans (eqBinCong realCMul (eqCong complexAbsMor hCAtZ) (eqReflEntails _ (realCPow r1 (t1 +ₙ j))))
      (eqTrans (eqBinCong realCMul (complexAbsZero _) (eqReflEntails _ _))
        (entailsOfValid _ (eqOfProof (realCPoly1 (realCPow r1 (t1 +ₙ j)) (.mul .zero (.atom 0)) .zero rfl))))
    realCLeEqL (eqSymm hMulZ) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLeSubst Mor.fst _ _ ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl B1)) (entailsSubst Mor.fst hB))))
  let hCaseNe : (θ1 ∧ₜ ¬ₜ (j =ₜ k1)) ⊢ₜ ((complexAbs (cAt s1 j) *c realCPow r1 (t1 +ₙ j)) ≤c B1) :=
    let hTermsSub := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _)
      (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hTerms)))
    let hElimT := forallElim hTermsSub j
    let m := Mor.pair (Mor.id (X := Γ ×ₜ Ob.nat)) j
    let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ m) ≅ Mor.id (X := Γ ×ₜ Ob.nat) :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    let eqSubT := Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) m ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _
    let hBoundRaw := impElim (entailsCong (Protop.Proof.refl _) eqSubT hElimT)
      (andIntro (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _))
    let hCAtNe := cAtZeroAtNe k1 j (cShift q1) (andElim2 _ _)
    let eqMul := eqBinCong realCMul (eqCong complexAbsMor (eqTrans (entailsOfValid _ (eqOfProof (cAtCong eqS1 (Protop.Proof.refl j)))) hCAtNe))
      (entailsOfValid _ (eqOfProof (realCPowCong eqR1 eqT1)))
    realCLeEqL (eqSymm eqMul) hBoundRaw
  let hTermCond : θ ⊢ₜ polyTermCond d' s r (natNumT 1) B :=
    forallIntro (impIntro (orElimCtx (entailsOfValid θ1 (natEqDecidable j k1)) hCaseEq hCaseNe))
  let hWeighted : θ ⊢ₜ ((r *c polyAbsSum d' s r) ≤c (realCOfNat (natSucT d') *c B)) :=
    realCLeEqL (entailsOfValid θ (eqOfProof (binCong realCMul (realCPowOne r) (Protop.Proof.refl (polyAbsSum d' s r)))))
      (polyAbsSumWeightedBound d' (natNumT 1) s r B (complexAbsNonneg θ δ) hB hTermCond)
  realCLeTrans hModLe hWeighted

theorem polyAbsSkipBound_isPure {Γ : Ob} {θ : Pred Γ} {d' k' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {δ : Γ ⟶ ℂ} {B : Γ ⟶ ℝ_C}
    {hk : θ ⊢ₜ (k' ≤ₙ d')} {hB : θ ⊢ₜ (realCZeroT ≤c B)}
    {hTerms : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      ((complexAbs (cAt (cShift (q ∘ Mor.fst)) Mor.snd) *c realCPow (complexAbs (δ ∘ Mor.fst)) (natSucT Mor.snd)) ≤c (B ∘ Mor.fst)))}
    (hd' : d'.isPure = Bool.true) (hk' : k'.isPure = Bool.true) (hq : q.isPure = Bool.true) (hδ : δ.isPure = Bool.true) (hBP : B.isPure = Bool.true)
    (h1 : hk.isPure = Bool.true) (h2 : hB.isPure = Bool.true) (h3 : hTerms.isPure = Bool.true) :
    (polyAbsSkipBound d' k' q δ B hk hB hTerms).isPure = Bool.true := by
  have _ := hd'; have _ := hk'; have _ := hq; have _ := hδ; have _ := hBP; have _ := h1; have _ := h2; have _ := h3
  have hΓ := Ob.dom_isPure_of_mor hd'; have _ := entails_ant_isPure h1
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyEvalMor_isPure; have _ := cZeroAtMor_isPure; have _ := polyAbsSumMor_isPure
  have _ := cShiftMor_isPure; have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure; have _ := complexPowMor_isPure
  have _ := realCZeroUniv_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure; have _ := realCRingOps_isPure
  have _ := @polyAbsSkipQremEq_isPure
  have ⟨hZS, hZC, _, _⟩ := cZeroAtLaws_isPure; have _ := @hZS; have _ := @hZC
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @cAtZeroAtEq_isPure; have _ := @cAtZeroAtNe_isPure
  have _ := @complexAbsNonneg_isPure; have _ := @complexAbsZero_isPure
  have _ := @polyAbsBound_isPure; have _ := @polyAbsSumWeightedBound_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCPowOne_isPure; have _ := @realCPowCong_isPure; have _ := @realCPoly1_isPure
  have _ := @natEqDecidable_isPure; have _ := @natNumSubst_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @addSucL_cong_isPure; have _ := @addZeroL_cong_isPure; have _ := @realCEqTransports_isPure
  have _ := @realCLeTrans_isPure; have _ := @realCLeRefl_isPure
  dsimp only [polyAbsSkipBound]; prove_pure

-- ============================================================
-- 3. Dyadic Scales, Kneser Exponents & Finite Scans (Batch 3A)
-- ============================================================

def natLePow2 {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natPow2T n) :=
  natLeTrans (natLeSelfSuc θ n) (pow2GeSucc θ n)

theorem natLePow2_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (natLePow2 θ n).isPure = Bool.true := by
  have _ := hθ; have _ := hn; have _ := @natLeSelfSuc_isPure; have _ := @pow2GeSucc_isPure
  have _ := @natLeTrans_isPure; prove_pure

private def natNumAdd1_cong {Γ : Ob} : (natNumT (Γ := Γ) 1 +ₙ natNumT 1) ≅ natNumT 2 :=
  binCong add (natNumSucc_cong 0) (Protop.Proof.refl _) ⟫
  addSucL_cong natZeroT (natNumT 1) ⟫
  Proof.compCongR Mor.suc (addZeroL_cong (natNumT 1)) ⟫
  Protop.Proof.sym (natNumSucc_cong 1)

private theorem natNumAdd1_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natNumAdd1_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ; have _ := @natNumSucc_cong_isPure; have _ := @addSucL_cong_isPure
  have _ := @addZeroL_cong_isPure; prove_pure

private def natNumAdd12_cong {Γ : Ob} : (natNumT (Γ := Γ) 1 +ₙ natNumT 2) ≅ natNumT 3 :=
  binCong add (natNumSucc_cong 0) (Protop.Proof.refl _) ⟫
  addSucL_cong natZeroT (natNumT 2) ⟫
  Proof.compCongR Mor.suc (addZeroL_cong (natNumT 2)) ⟫
  Protop.Proof.sym (natNumSucc_cong 2)

private theorem natNumAdd12_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (natNumAdd12_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ; have _ := @natNumSucc_cong_isPure; have _ := @addSucL_cong_isPure
  have _ := @addZeroL_cong_isPure; prove_pure

private def natLePredOfNotLe {Γ : Ob} {θ : Pred Γ} {j n : Γ ⟶ Ob.nat}
    (hLe : θ ⊢ₜ (j ≤ₙ natSucT n)) (hNot : θ ⊢ₜ ¬ₜ (j ≤ₙ n)) :
    θ ⊢ₜ (j =ₜ natSucT n) :=
  natLeAntisym hLe (natNotLeToLt hNot)

private theorem natLePredOfNotLe_isPure {Γ : Ob} {θ : Pred Γ} {j n : Γ ⟶ Ob.nat}
    {hLe : θ ⊢ₜ (j ≤ₙ natSucT n)} {hNot : θ ⊢ₜ ¬ₜ (j ≤ₙ n)}
    (h1 : hLe.isPure = Bool.true) (h2 : hNot.isPure = Bool.true) :
    (natLePredOfNotLe hLe hNot).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := @natLeAntisym_isPure; have _ := @natNotLeToLt_isPure; prove_pure

private def realCAddPosL {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (realCZeroT <c a)) (hb : θ ⊢ₜ (realCZeroT ≤c b)) :
    θ ⊢ₜ (realCZeroT <c (a +c b)) :=
  realCLtOfLeOfLt hb (realCLtEqL (entailsOfValid θ (eqOfProof (rAddZeroL_cong realCRingOps b))) (realCAddLtMonoR ha b))

private theorem realCAddPosL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {ha : θ ⊢ₜ (realCZeroT <c a)} {hb : θ ⊢ₜ (realCZeroT ≤c b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realCAddPosL ha hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := realCOrderTransfers_isPure
  have _ := @realCLtOfLeOfLt_isPure; have _ := @realCEqTransports_isPure
  have _ := realCRingOps_isPure; have _ := @rAddZeroL_cong_isPure; prove_pure

private def realCAddPosR {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (realCZeroT ≤c a)) (hb : θ ⊢ₜ (realCZeroT <c b)) :
    θ ⊢ₜ (realCZeroT <c (a +c b)) :=
  realCLtEqR (entailsOfValid θ (eqOfProof (realCPoly2 a b (.add (.atom 1) (.atom 0)) (.add (.atom 0) (.atom 1)) rfl)))
    (realCAddPosL hb ha)

private theorem realCAddPosR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {ha : θ ⊢ₜ (realCZeroT ≤c a)} {hb : θ ⊢ₜ (realCZeroT <c b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realCAddPosR ha hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := @realCAddPosL_isPure
  have _ := @realCEqTransports_isPure; have _ := realCRingOps_isPure; have _ := @realCPoly2_isPure; prove_pure

private def prodMapCong {X₁ X₂ Y₁ Y₂ : Ob} {f₁ f₂ : X₁ ⟶ Y₁} {g₁ g₂ : X₂ ⟶ Y₂}
    (hf : f₁ ≅ f₂) (hg : g₁ ≅ g₂) : (f₁ ×ₘ g₁) ≅ (f₂ ×ₘ g₂) :=
  Protop.Proof.pairCong (Proof.compCongL hf Mor.fst) (Proof.compCongL hg Mor.snd)

private theorem prodMapCong_isPure {X₁ X₂ Y₁ Y₂ : Ob} {f₁ f₂ : X₁ ⟶ Y₁} {g₁ g₂ : X₂ ⟶ Y₂}
    {hf : f₁ ≅ f₂} {hg : g₁ ≅ g₂} (h1 : hf.isPure = Bool.true) (h2 : hg.isPure = Bool.true) :
    (prodMapCong hf hg).isPure = Bool.true := by
  have _ := h1; have _ := h2; prove_pure

private def eqSubstPredMap {Δ X : Ob} {θ : Pred Δ} (P : Pred X) {t u : Δ ⟶ X}
    (heq : θ ⊢ₜ (t =ₜ u)) (hp : θ ⊢ₜ (P ∘ t)) : θ ⊢ₜ (P ∘ u) :=
  let eqP (v : Δ ⟶ X) : ((P ∘ Mor.snd (X := Δ) (Y := X)) ∘ Mor.pair Mor.id v) ≅ (P ∘ v) :=
    Protop.Proof.ass P Mor.snd (Mor.pair Mor.id v) ⟫ Proof.compCongR P (Protop.Proof.pair2 Mor.id v)
  predCong (eqP u) (eqSubstPred (P ∘ Mor.snd) heq (predCong (Protop.Proof.sym (eqP t)) hp))

private theorem eqSubstPredMap_isPure {Δ X : Ob} {θ : Pred Δ} {P : Pred X} {t u : Δ ⟶ X}
    {heq : θ ⊢ₜ (t =ₜ u)} {hp : θ ⊢ₜ (P ∘ t)}
    (h1 : heq.isPure = Bool.true) (h2 : hp.isPure = Bool.true) :
    (eqSubstPredMap P heq hp).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := h2; prove_pure

private def polyAbsSumTermLeZeroCase :
    Valid (Γ := Ob.top) (forallₜ (X := ComplexSeq ×ₜ ℝ_C)
      ((realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⇒ₜ
        forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ natZeroT) ⇒ₜ
          ((complexAbs (cAt ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) Mor.snd) *c realCPow ((Mor.snd ∘ Mor.snd) ∘ Mor.fst) Mor.snd) ≤c
            polyAbsSum natZeroT ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) ((Mor.snd ∘ Mor.snd) ∘ Mor.fst))))) :=
  let Param := ComplexSeq ×ₜ ℝ_C
  let ctx1 := Ob.top ×ₜ Param
  let ctx2 := ctx1 ×ₜ Ob.nat
  let c2 : ctx2 ⟶ ComplexSeq := (Mor.fst ∘ Mor.snd) ∘ Mor.fst
  let r2 : ctx2 ⟶ ℝ_C := (Mor.snd ∘ Mor.snd) ∘ Mor.fst
  let k2 : ctx2 ⟶ Ob.nat := Mor.snd
  let θ2 : Pred ctx2 := ((tt (Γ := ctx1) ∘ Mor.fst) ∧ₜ (realCZeroT ≤c r2)) ∧ₜ (k2 ≤ₙ natZeroT)
  let hk0 : θ2 ⊢ₜ (k2 =ₜ natZeroT) := natLeAntisym (andElim2 _ _) (natZeroLe θ2 k2)
  let hTermEq : θ2 ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) =ₜ polyAbsSum natZeroT c2 r2) :=
    eqTrans
      (eqBinCong realCMul
        (eqCong complexAbsMor (eqCong Mor.eval (eqPairIntro (eqReflEntails θ2 c2) hk0)))
        (eqCong realCPowMor (eqPairIntro (eqReflEntails θ2 r2) hk0)))
      (entailsOfValid θ2 (eqOfProof
        (binCong realCMul (Protop.Proof.refl _) (realCPowZero r2) ⟫
         realCPoly1 (complexAbs (cAt c2 natZeroT)) (.mul (.atom 0) .one) (.atom 0) rfl ⟫
         Protop.Proof.sym (polyAbsSumZero c2 r2))))
  let hLe2 : θ2 ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum natZeroT c2 r2) :=
    realCLeEqL (eqSymm hTermEq) (realCLeRefl θ2 (polyAbsSum natZeroT c2 r2))
  let θin : Pred ctx2 := ((tt (Γ := ctx1) ∧ₜ (realCZeroT ≤c (Mor.snd ∘ Mor.snd))) ∘ Mor.fst) ∧ₜ (k2 ≤ₙ natZeroT)
  let hPre : θin ⊢ₜ θ2 :=
    entailsRefl θin |> fun hId =>
      entailsCong (Protop.Proof.refl θin)
        (andCong (andSubst Mor.fst (tt (Γ := ctx1)) (realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⟫
          andCong (Protop.Proof.refl _) (realCLeSubst Mor.fst realCZeroT (Mor.snd ∘ Mor.snd) ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl r2)))
          (Protop.Proof.refl (k2 ≤ₙ natZeroT)))
        hId
  let hStep1 : tt (Γ := ctx1) ⊢ₜ ((realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⇒ₜ
      forallₜ (X := Ob.nat) ((k2 ≤ₙ natZeroT) ⇒ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum natZeroT c2 r2))) :=
    impIntro (forallIntro (impIntro (entailsTrans hPre hLe2)))
  forallIntroValid (validOfTt hStep1)

private def polyAbsSumTermLeUnivBody : Pred (Ob.nat ×ₜ (ComplexSeq ×ₜ ℝ_C)) :=
  (realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⇒ₜ
    forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (Mor.fst ∘ Mor.fst)) ⇒ₜ
      ((complexAbs (cAt ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) Mor.snd) *c realCPow ((Mor.snd ∘ Mor.snd) ∘ Mor.fst) Mor.snd) ≤c
        polyAbsSum (Mor.fst ∘ Mor.fst) ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) ((Mor.snd ∘ Mor.snd) ∘ Mor.fst)))

private def polyAbsSumTermLeUniv : Valid (forallₜ (X := ComplexSeq ×ₜ ℝ_C) polyAbsSumTermLeUnivBody) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := ComplexSeq ×ₜ ℝ_C
    let φ : Pred Ob.nat := forallₜ (X := Param) polyAbsSumTermLeUnivBody
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param); let m2 := m ×ₘ Mor.id (X := Ob.nat)
      let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
      let c0 : (Ob.nat ×ₜ Param) ⟶ ComplexSeq := Mor.fst ∘ Mor.snd
      let r0 : (Ob.nat ×ₜ Param) ⟶ ℝ_C := Mor.snd ∘ Mor.snd
      let hdM : (d0 ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫
        Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ (Mor.fst ∘ Mor.snd) := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hrM : (r0 ∘ m) ≅ (Mor.snd ∘ Mor.snd) := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId _)
      let hdM2 : ((d0 ∘ Mor.fst) ∘ m2) ≅ natZeroT :=
        Protop.Proof.ass d0 Mor.fst m2 ⟫ Proof.compCongR d0 (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d0 m Mor.fst) ⟫ Proof.compCongL hdM Mor.fst ⟫ natZeroSubst Mor.fst
      let hcM2 : ((c0 ∘ Mor.fst) ∘ m2) ≅ ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) :=
        Protop.Proof.ass c0 Mor.fst m2 ⟫ Proof.compCongR c0 (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass c0 m Mor.fst) ⟫ Proof.compCongL hcM Mor.fst
      let hrM2 : ((r0 ∘ Mor.fst) ∘ m2) ≅ ((Mor.snd ∘ Mor.snd) ∘ Mor.fst) :=
        Protop.Proof.ass r0 Mor.fst m2 ⟫ Proof.compCongR r0 (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r0 m Mor.fst) ⟫ Proof.compCongL hrM Mor.fst
      let hkM2 : (Mor.snd ∘ m2) ≅ Mor.snd := Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd
      let eqSub0 : (φ ∘ σ0) ≅ forallₜ (X := Param)
          ((realCZeroT ≤c (Mor.snd ∘ Mor.snd)) ⇒ₜ
            forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ natZeroT) ⇒ₜ
              ((complexAbs (cAt ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) Mor.snd) *c realCPow ((Mor.snd ∘ Mor.snd) ∘ Mor.fst) Mor.snd) ≤c
                polyAbsSum natZeroT ((Mor.fst ∘ Mor.snd) ∘ Mor.fst) ((Mor.snd ∘ Mor.snd) ∘ Mor.fst)))) :=
        forallSubst σ0 polyAbsSumTermLeUnivBody ⟫ forallCong
          (impSubst m _ _ ⟫ impCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hrM)
            (forallSubst m _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong
              (natLeSubst m2 _ _ ⟫ natLeCong hkM2 hdM2)
              (realCLeSubst m2 _ _ ⟫ realCLeCong
                (binComp realCMul m2 _ _ ⟫ binCong realCMul
                  (complexAbsSubst m2 _ ⟫ complexAbsCong (cAtSubst m2 _ _ ⟫ cAtCong hcM2 hkM2))
                  (realCPowSubst m2 _ _ ⟫ realCPowCong hrM2 hkM2))
                (polyAbsSumSubst m2 _ _ _ ⟫ polyAbsSumCong hdM2 hcM2 hrM2)))))
      validCong (Protop.Proof.sym eqSub0) polyAbsSumTermLeZeroCase
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let Γ1 := Ob.nat ×ₜ Param
      let d1 : Γ1 ⟶ Ob.nat := Mor.fst; let c1 : Γ1 ⟶ ComplexSeq := Mor.fst ∘ Mor.snd; let r1 : Γ1 ⟶ ℝ_C := Mor.snd ∘ Mor.snd
      let θ1 : Pred Γ1 := (φ ∘ Mor.fst) ∧ₜ (realCZeroT ≤c r1)
      let Γ2 := Γ1 ×ₜ Ob.nat
      let d2 := d1 ∘ Mor.fst (Y := Ob.nat); let c2 := c1 ∘ Mor.fst (Y := Ob.nat); let r2 := r1 ∘ Mor.fst (Y := Ob.nat)
      let k2 : Γ2 ⟶ Ob.nat := Mor.snd
      let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ (k2 ≤ₙ natSucT d2)
      let hr2 : θ2 ⊢ₜ (realCZeroT ≤c r2) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLeSubst Mor.fst realCZeroT r1 ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl r2)) (entailsSubst Mor.fst (andElim2 _ _)))
      let hOS : θ2 ⊢ₜ ((k2 =ₜ natZeroT) ∨ₜ existsₜ (X := Ob.nat) ((k2 ∘ Mor.fst) =ₜ natSucT Mor.snd)) :=
        let eqOS := orSubst k2 _ _ ⟫ orCong
          (eqSubstMap k2 Mor.id natZeroT ⟫ eqCongTerm (Protop.Proof.leftId k2) (natZeroSubst k2))
          (existsSubst k2 _ ⟫ existsCong (eqSubstMap (k2 ×ₘ Mor.id) Mor.fst (natSucT Mor.snd) ⟫
            eqCongTerm (Proof.fstProdMap k2 Mor.id) (Protop.Proof.ass Mor.suc Mor.snd (k2 ×ₘ Mor.id) ⟫ Proof.compCongR Mor.suc (Proof.sndProdMap k2 Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
        entailsOfValid θ2 (validCong eqOS (validSubst k2 natZeroOrSuc))
      let hCaseZero : (θ2 ∧ₜ (k2 =ₜ natZeroT)) ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2) :=
        let θz := θ2 ∧ₜ (k2 =ₜ natZeroT)
        let hrz := entailsTrans (andElim1 _ _) hr2
        let eqK0 : θz ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) =ₜ complexAbs (cAt c2 natZeroT)) :=
          eqTrans
            (eqBinCong realCMul (eqCong complexAbsMor (eqCong Mor.eval (eqPairIntro (eqReflEntails θz c2) (andElim2 _ _))))
              (eqCong realCPowMor (eqPairIntro (eqReflEntails θz r2) (andElim2 _ _))))
            (entailsOfValid θz (eqOfProof (binCong realCMul (Protop.Proof.refl _) (realCPowZero r2) ⟫ realCPoly1 (complexAbs (cAt c2 natZeroT)) (.mul (.atom 0) .one) (.atom 0) rfl)))
        let hTailNN : θz ⊢ₜ (realCZeroT ≤c (r2 *c polyAbsSum d2 (cShift c2) r2)) :=
          realCMulNonneg hrz (polyAbsSumNonneg d2 (cShift c2) r2 hrz)
        let hBound : θz ⊢ₜ (complexAbs (cAt c2 natZeroT) ≤c polyAbsSum (natSucT d2) c2 r2) :=
          realCLeEqR (entailsOfValid θz (eqOfProof (Protop.Proof.sym (polyAbsSumSuc d2 c2 r2))))
            (predCong (realCLeCong (rAddZeroR_cong realCRingOps _) (Protop.Proof.refl _))
              (realCAddLeMono (realCLeRefl θz (complexAbs (cAt c2 natZeroT))) hTailNN))
        realCLeEqL (eqSymm eqK0) hBound
      let θex := θ2 ∧ₜ existsₜ (X := Ob.nat) ((k2 ∘ Mor.fst) =ₜ natSucT Mor.snd)
      let θs : Pred (Γ2 ×ₜ Ob.nat) := (θ2 ∘ Mor.fst) ∧ₜ ((k2 ∘ Mor.fst) =ₜ natSucT Mor.snd)
      let k' : (Γ2 ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let d3 := d2 ∘ Mor.fst (Y := Ob.nat); let c3 := c2 ∘ Mor.fst (Y := Ob.nat); let r3 := r2 ∘ Mor.fst (Y := Ob.nat); let k23 := k2 ∘ Mor.fst (Y := Ob.nat)
      let hr3 : θs ⊢ₜ (realCZeroT ≤c r3) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLeSubst Mor.fst realCZeroT r2 ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl r3)) (entailsSubst Mor.fst hr2))
      let hK23Le : θs ⊢ₜ (k23 ≤ₙ natSucT d3) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (natLeSubst Mor.fst k2 (natSucT d2) ⟫ natLeCong (Protop.Proof.refl k23) (Protop.Proof.ass Mor.suc d2 Mor.fst))
          (entailsSubst Mor.fst (andElim2 _ _)))
      let hK'LeD3 : θs ⊢ₜ (k' ≤ₙ d3) := natLeOfSucLeSuc (natLeEqL (andElim2 _ _) hK23Le)
      let d1M := Mor.fst (X := Ob.nat) (Y := Param)
      let hTheta1 : θs ⊢ₜ ((θ1 ∘ Mor.fst) ∘ Mor.fst) :=
        entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _))
      let hPhi3 : θs ⊢ₜ (((φ ∘ d1M) ∘ Mor.fst) ∘ Mor.fst) :=
        entailsTrans hTheta1 (entailsSubst Mor.fst (entailsSubst Mor.fst (andElim1 _ _)))
      let hPhi : θs ⊢ₜ (φ ∘ d3) :=
        entailsCong (Protop.Proof.refl θs)
          (Proof.compCongL (Protop.Proof.ass φ d1M Mor.fst) Mor.fst ⟫ Protop.Proof.ass φ (d1M ∘ Mor.fst) Mor.fst)
          hPhi3
      let σIH := Mor.pair d3 (Mor.pair (cShift c3) r3); let mIH := d3 ×ₘ Mor.id (X := Param)
      let hInst1 := forallElim (entailsCong (Protop.Proof.refl θs) (forallSubst d3 polyAbsSumTermLeUnivBody) hPhi) (Mor.pair (cShift c3) r3)
      let eqSub1 : (polyAbsSumTermLeUnivBody ∘ σIH) ≅ ((realCZeroT ≤c r3) ⇒ₜ
          forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d3 ∘ Mor.fst)) ⇒ₜ
            ((complexAbs (cAt (cShift c3 ∘ Mor.fst) Mor.snd) *c realCPow (r3 ∘ Mor.fst) Mor.snd) ≤c
              polyAbsSum (d3 ∘ Mor.fst) (cShift c3 ∘ Mor.fst) (r3 ∘ Mor.fst)))) :=
        let mm := σIH ×ₘ Mor.id (X := Ob.nat)
        let eqDmm : ((d1 ∘ Mor.fst) ∘ mm) ≅ (d3 ∘ Mor.fst) :=
          Protop.Proof.ass d1 Mor.fst mm ⟫ Proof.compCongR d1 (Proof.fstProdMap σIH Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d1 σIH Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 d3 _) Mor.fst
        let eqCmm : ((c1 ∘ Mor.fst) ∘ mm) ≅ (cShift c3 ∘ Mor.fst) :=
          Protop.Proof.ass c1 Mor.fst mm ⟫ Proof.compCongR c1 (Proof.fstProdMap σIH Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass c1 σIH Mor.fst) ⟫
          Proof.compCongL (Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d3 _) ⟫ Protop.Proof.pair1 (cShift c3) r3) Mor.fst
        let eqRmm : ((r1 ∘ Mor.fst) ∘ mm) ≅ (r3 ∘ Mor.fst) :=
          Protop.Proof.ass r1 Mor.fst mm ⟫ Proof.compCongR r1 (Proof.fstProdMap σIH Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r1 σIH Mor.fst) ⟫
          Proof.compCongL (Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d3 _) ⟫ Protop.Proof.pair2 (cShift c3) r3) Mor.fst
        let eqKmm : (Mor.snd ∘ mm) ≅ Mor.snd := Proof.sndProdMap σIH Mor.id ⟫ Protop.Proof.leftId Mor.snd
        impSubst σIH _ _ ⟫ impCong
          (realCLeSubst σIH _ _ ⟫ realCLeCong (realCZeroSubst σIH) (Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d3 _) ⟫ Protop.Proof.pair2 (cShift c3) r3))
          (forallSubst σIH _ ⟫ forallCong (impSubst mm _ _ ⟫ impCong
            (natLeSubst mm _ _ ⟫ natLeCong eqKmm eqDmm)
            (realCLeSubst mm _ _ ⟫ realCLeCong
              (binComp realCMul mm _ _ ⟫ binCong realCMul
                (complexAbsSubst mm _ ⟫ complexAbsCong (cAtSubst mm _ _ ⟫ cAtCong eqCmm eqKmm))
                (realCPowSubst mm _ _ ⟫ realCPowCong eqRmm eqKmm))
              (polyAbsSumSubst mm _ _ _ ⟫ polyAbsSumCong eqDmm eqCmm eqRmm))))
      let eqSub1Wrap := Protop.Proof.ass polyAbsSumTermLeUnivBody mIH (Mor.pair Mor.id _) ⟫
        Proof.compCongR polyAbsSumTermLeUnivBody (Proof.prodMapPair d3 Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d3) (Protop.Proof.leftId _)) ⟫ eqSub1
      let hInst2 := forallElim (impElim (entailsCong (Protop.Proof.refl θs) eqSub1Wrap hInst1) hr3) k'
      let mk' := Mor.pair (Mor.id (X := Γ2 ×ₜ Ob.nat)) k'
      let eqSub2 := impSubst mk' _ _ ⟫ impCong
        (natLeSubst mk' _ _ ⟫ natLeCong (Protop.Proof.pair2 _ k') (Protop.Proof.ass d3 Mor.fst mk' ⟫ Proof.compCongR d3 (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId d3))
        (realCLeSubst mk' _ _ ⟫ realCLeCong
          (binComp realCMul mk' _ _ ⟫ binCong realCMul
            (complexAbsSubst mk' _ ⟫ complexAbsCong (cAtSubst mk' _ _ ⟫ cAtCong (Protop.Proof.ass (cShift c3) Mor.fst mk' ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId _) (Protop.Proof.pair2 _ k')))
            (realCPowSubst mk' _ _ ⟫ realCPowCong (Protop.Proof.ass r3 Mor.fst mk' ⟫ Proof.compCongR r3 (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId r3) (Protop.Proof.pair2 _ k')))
          (polyAbsSumSubst mk' _ _ _ ⟫ polyAbsSumCong
            (Protop.Proof.ass d3 Mor.fst mk' ⟫ Proof.compCongR d3 (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId d3)
            (Protop.Proof.ass (cShift c3) Mor.fst mk' ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId _)
            (Protop.Proof.ass r3 Mor.fst mk' ⟫ Proof.compCongR r3 (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId r3)))
      let hIH : θs ⊢ₜ ((complexAbs (cAt (cShift c3) k') *c realCPow r3 k') ≤c polyAbsSum d3 (cShift c3) r3) :=
        impElim (entailsCong (Protop.Proof.refl θs) eqSub2 hInst2) hK'LeD3
      let hMulR : θs ⊢ₜ ((r3 *c (complexAbs (cAt (cShift c3) k') *c realCPow r3 k')) ≤c (r3 *c polyAbsSum d3 (cShift c3) r3)) :=
        realCMulLeMonoL hr3 hIH
      let hTermSuc : θs ⊢ₜ ((complexAbs (cAt c3 k23) *c realCPow r3 k23) =ₜ (r3 *c (complexAbs (cAt (cShift c3) k') *c realCPow r3 k'))) :=
        eqTrans
          (eqBinCong realCMul (eqCong complexAbsMor (eqCong Mor.eval (eqPairIntro (eqReflEntails θs c3) (andElim2 _ _))))
            (eqCong realCPowMor (eqPairIntro (eqReflEntails θs r3) (andElim2 _ _))))
          (entailsOfValid θs (eqOfProof
            (binCong realCMul (complexAbsCong (Protop.Proof.sym (cAtShift c3 k'))) (realCPowSuc r3 k') ⟫
             realCPoly3 (complexAbs (cAt (cShift c3) k')) r3 (realCPow r3 k')
               (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl)))
      let hSucBound : θs ⊢ₜ ((complexAbs (cAt c3 k23) *c realCPow r3 k23) ≤c polyAbsSum (natSucT d3) c3 r3) :=
        realCLeEqL (eqSymm hTermSuc)
          (realCLeEqR (entailsOfValid θs (eqOfProof (Protop.Proof.sym (polyAbsSumSuc d3 c3 r3))))
            (predCong (realCLeCong (rAddZeroL_cong realCRingOps _) (Protop.Proof.refl _))
              (realCAddLeMono (complexAbsNonneg θs (cAt c3 natZeroT)) hMulR)))
      let eqSubOut : (((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2) ∘ Mor.fst) ≅
          ((complexAbs (cAt c3 k23) *c realCPow r3 k23) ≤c polyAbsSum (natSucT d3) c3 r3) :=
        realCLeSubst Mor.fst _ _ ⟫ realCLeCong
          (binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
            (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst c2 k2))
            (realCPowSubst Mor.fst r2 k2))
          (polyAbsSumSubst Mor.fst (natSucT d2) c2 r2 ⟫ polyAbsSumCong (Protop.Proof.ass Mor.suc d2 Mor.fst) (Protop.Proof.refl c3) (Protop.Proof.refl r3))
      let hCaseSucClean : θs ⊢ₜ (((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2) ∘ Mor.fst) :=
        predCong (Protop.Proof.sym eqSubOut) hSucBound
      let hMap : ((θex ∘ Mor.fst) ∧ₜ ((k2 ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ θs :=
        let exB := existsₜ (X := Ob.nat) ((k2 ∘ Mor.fst) =ₜ natSucT Mor.snd)
        andIntro (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.sym (andSubst Mor.fst θ2 exB)) (Protop.Proof.refl (θ2 ∘ Mor.fst)) (andElim1 (θ2 ∘ Mor.fst) (exB ∘ Mor.fst)))) (andElim2 _ _)
      let hCaseSuc : θex ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2) :=
        existsElimCtx (andElim2 θ2 _) (entailsTrans hMap hCaseSucClean)
      let hAll2 : θ2 ⊢ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2) :=
        orElimCtx hOS hCaseZero hCaseSuc
      let mSuc := Mor.suc ×ₘ Mor.id (X := Param); let mSuc2 := mSuc ×ₘ Mor.id (X := Ob.nat)
      let hdSuc : ((d1 ∘ Mor.fst) ∘ mSuc2) ≅ natSucT d2 :=
        Protop.Proof.ass d1 Mor.fst mSuc2 ⟫ Proof.compCongR d1 (Proof.fstProdMap mSuc Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d1 mSuc Mor.fst) ⟫
        Proof.compCongL (Proof.fstProdMap Mor.suc Mor.id) Mor.fst ⟫ Protop.Proof.ass Mor.suc d1 Mor.fst
      let hcSuc : ((c1 ∘ Mor.fst) ∘ mSuc2) ≅ c2 :=
        Protop.Proof.ass c1 Mor.fst mSuc2 ⟫ Proof.compCongR c1 (Proof.fstProdMap mSuc Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass c1 mSuc Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.ass Mor.fst Mor.snd mSuc ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)) Mor.fst
      let hrSuc : ((r1 ∘ Mor.fst) ∘ mSuc2) ≅ r2 :=
        Protop.Proof.ass r1 Mor.fst mSuc2 ⟫ Proof.compCongR r1 (Proof.fstProdMap mSuc Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r1 mSuc Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.ass Mor.snd Mor.snd mSuc ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)) Mor.fst
      let hkSuc : (Mor.snd ∘ mSuc2) ≅ k2 := Proof.sndProdMap mSuc Mor.id ⟫ Protop.Proof.leftId k2
      let eqBodySuc : (polyAbsSumTermLeUnivBody ∘ mSuc) ≅ ((realCZeroT ≤c r1) ⇒ₜ
          forallₜ (X := Ob.nat) ((k2 ≤ₙ natSucT d2) ⇒ₜ ((complexAbs (cAt c2 k2) *c realCPow r2 k2) ≤c polyAbsSum (natSucT d2) c2 r2))) :=
        impSubst mSuc _ _ ⟫ impCong
          (realCLeSubst mSuc _ _ ⟫ realCLeCong (realCZeroSubst mSuc) (Protop.Proof.ass Mor.snd Mor.snd mSuc ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId _)))
          (forallSubst mSuc _ ⟫ forallCong (impSubst mSuc2 _ _ ⟫ impCong
            (natLeSubst mSuc2 _ _ ⟫ natLeCong hkSuc hdSuc)
            (realCLeSubst mSuc2 _ _ ⟫ realCLeCong
              (binComp realCMul mSuc2 _ _ ⟫ binCong realCMul
                (complexAbsSubst mSuc2 _ ⟫ complexAbsCong (cAtSubst mSuc2 _ _ ⟫ cAtCong hcSuc hkSuc))
                (realCPowSubst mSuc2 _ _ ⟫ realCPowCong hrSuc hkSuc))
              (polyAbsSumSubst mSuc2 _ _ _ ⟫ polyAbsSumCong hdSuc hcSuc hrSuc))))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc polyAbsSumTermLeUnivBody))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodySuc) (impIntro (forallIntro (impIntro hAll2)))))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyAbsSumTermLeZeroCase_isPure :
    polyAbsSumTermLeZeroCase.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := realCPowLaws_isPure; have ⟨_, _, hAZ, _⟩ := polyAbsSumLaws_isPure; have _ := @hAZ
  have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure
  have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure
  have _ := @realCLeRefl_isPure; have _ := @realCEqTransports_isPure; have _ := @realCZeroSubst_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; prove_pure

private theorem polyAbsSumTermLeUniv_isPure : polyAbsSumTermLeUniv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure
  have _ := realCPowLaws_isPure; have ⟨hS1, hS2, _, hASuc⟩ := polyAbsSumLaws_isPure
  have _ := @hS1; have _ := @hS2; have _ := @hASuc; have _ := @polyAbsSumNonneg_isPure
  have _ := realCOrderTransfers_isPure; have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @complexAbsNonneg_isPure; have _ := @realCLeRefl_isPure; have _ := @realCEqTransports_isPure
  have _ := @realCZeroSubst_isPure; have _ := @natZeroSubst_isPure
  have _ := natZeroOrSuc_isPure; have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure; have _ := @natLeOfSucLeSuc_isPure
  have _ := @natIndClosed_isPure; have _ := polyAbsSumTermLeZeroCase_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure
  dsimp only [polyAbsSumTermLeUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyAbsSumTermLe {Γ : Ob} {θ : Pred Γ} (d k : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C)
    (hr : θ ⊢ₜ (realCZeroT ≤c r)) (hk : θ ⊢ₜ (k ≤ₙ d)) :
    θ ⊢ₜ ((complexAbs (cAt s k) *c realCPow r k) ≤c polyAbsSum d s r) :=
  let hAll := entailsCong (Protop.Proof.refl θ) (forallSubst d polyAbsSumTermLeUnivBody)
    (entailsOfValid θ (validSubst d polyAbsSumTermLeUniv))
  let hInst1 := forallElim hAll (Mor.pair s r)
  let σ1 := Mor.pair d (Mor.pair s r); let m1 := d ×ₘ Mor.id (X := ComplexSeq ×ₜ ℝ_C)
  let m12 := σ1 ×ₘ Mor.id (X := Ob.nat)
  let hc1 : ((Mor.fst (X := ComplexSeq) ∘ Mor.snd) ∘ σ1) ≅ s :=
    Protop.Proof.ass Mor.fst Mor.snd σ1 ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 s r
  let hr1 : ((Mor.snd (X := ComplexSeq) ∘ Mor.snd) ∘ σ1) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd σ1 ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 s r
  let eqD2 : ((Mor.fst (X := Ob.nat) (Y := ComplexSeq ×ₜ ℝ_C) ∘ Mor.fst) ∘ m12) ≅ (d ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst m12 ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ1 Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.fst σ1 Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 d _) Mor.fst
  let eqC2 : (((Mor.fst ∘ Mor.snd) ∘ Mor.fst) ∘ m12) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.snd) Mor.fst m12 ⟫ Proof.compCongR _ (Proof.fstProdMap σ1 Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ σ1 Mor.fst) ⟫ Proof.compCongL hc1 Mor.fst
  let eqR2 : (((Mor.snd ∘ Mor.snd) ∘ Mor.fst) ∘ m12) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.snd) Mor.fst m12 ⟫ Proof.compCongR _ (Proof.fstProdMap σ1 Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ σ1 Mor.fst) ⟫ Proof.compCongL hr1 Mor.fst
  let eqK2 : (Mor.snd (X := Ob.nat ×ₜ (ComplexSeq ×ₜ ℝ_C)) (Y := Ob.nat) ∘ m12) ≅ Mor.snd :=
    Proof.sndProdMap σ1 Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqSub1 : ((polyAbsSumTermLeUnivBody ∘ m1) ∘ Mor.pair (Mor.id (X := Γ)) (Mor.pair s r)) ≅
      ((realCZeroT ≤c r) ⇒ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d ∘ Mor.fst)) ⇒ₜ
        ((complexAbs (cAt (s ∘ Mor.fst) Mor.snd) *c realCPow (r ∘ Mor.fst) Mor.snd) ≤c polyAbsSum (d ∘ Mor.fst) (s ∘ Mor.fst) (r ∘ Mor.fst)))) :=
    Protop.Proof.ass polyAbsSumTermLeUnivBody m1 (Mor.pair Mor.id _) ⟫
    Proof.compCongR polyAbsSumTermLeUnivBody (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
    impSubst σ1 _ _ ⟫ impCong
      (realCLeSubst σ1 _ _ ⟫ realCLeCong (realCZeroSubst σ1) hr1)
      (forallSubst σ1 _ ⟫ forallCong (impSubst m12 _ _ ⟫ impCong
        (natLeSubst m12 _ _ ⟫ natLeCong eqK2 eqD2)
        (realCLeSubst m12 _ _ ⟫ realCLeCong
          (binComp realCMul m12 _ _ ⟫ binCong realCMul
            (complexAbsSubst m12 _ ⟫ complexAbsCong (cAtSubst m12 _ _ ⟫ cAtCong eqC2 eqK2))
            (realCPowSubst m12 _ _ ⟫ realCPowCong eqR2 eqK2))
          (polyAbsSumSubst m12 _ _ _ ⟫ polyAbsSumCong eqD2 eqC2 eqR2))))
  let hInst2 := forallElim (impElim (entailsCong (Protop.Proof.refl θ) eqSub1 hInst1) hr) k
  let σ2 := Mor.pair (Mor.id (X := Γ)) k
  let eqSub2 := impSubst σ2 _ _ ⟫ impCong
    (natLeSubst σ2 _ _ ⟫ natLeCong (Protop.Proof.pair2 _ k) (Protop.Proof.ass d Mor.fst σ2 ⟫ Proof.compCongR d (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId d))
    (realCLeSubst σ2 _ _ ⟫ realCLeCong
      (binComp realCMul σ2 _ _ ⟫ binCong realCMul
        (complexAbsSubst σ2 _ ⟫ complexAbsCong (cAtSubst σ2 _ _ ⟫ cAtCong (Protop.Proof.ass s Mor.fst σ2 ⟫ Proof.compCongR s (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId s) (Protop.Proof.pair2 _ k)))
        (realCPowSubst σ2 _ _ ⟫ realCPowCong (Protop.Proof.ass r Mor.fst σ2 ⟫ Proof.compCongR r (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId r) (Protop.Proof.pair2 _ k)))
      (polyAbsSumSubst σ2 _ _ _ ⟫ polyAbsSumCong
        (Protop.Proof.ass d Mor.fst σ2 ⟫ Proof.compCongR d (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId d)
        (Protop.Proof.ass s Mor.fst σ2 ⟫ Proof.compCongR s (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId s)
        (Protop.Proof.ass r Mor.fst σ2 ⟫ Proof.compCongR r (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId r)))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub2 hInst2) hk

theorem polyAbsSumTermLe_isPure {Γ : Ob} {θ : Pred Γ} {d k : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C}
    {hr : θ ⊢ₜ (realCZeroT ≤c r)} {hk : θ ⊢ₜ (k ≤ₙ d)}
    (hd : d.isPure = Bool.true) (hkP : k.isPure = Bool.true) (hs : s.isPure = Bool.true) (hrP : r.isPure = Bool.true)
    (h1 : hr.isPure = Bool.true) (h2 : hk.isPure = Bool.true) :
    (polyAbsSumTermLe d k s r hr hk).isPure = Bool.true := by
  have _ := hd; have _ := hkP; have _ := hs; have _ := hrP; have _ := h1; have _ := h2
  have _ := entails_ant_isPure h1; have _ := polyAbsSumTermLeUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hPS, hPC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hPS; have _ := @hPC
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; prove_pure

-- Dyadic scales `realCPow2Scale e b := 2^e * 2^{-b}`

def realCPow2Scale {Γ : Ob} (e b : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_C :=
  realCOfNat (natPow2T e) *c realCOfRat (ratPow2InvT b)

theorem realCPow2Scale_isPure {Γ : Ob} {e b : Γ ⟶ Ob.nat}
    (he : e.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCPow2Scale e b).isPure = Bool.true := by
  have _ := he; have _ := hb; have _ := realCMul_isPure; have _ := realCOfNatMor_isPure
  have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure; prove_pure

def realCPow2ScaleSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (e b : Γ ⟶ Ob.nat) :
    (realCPow2Scale e b ∘ σ) ≅ realCPow2Scale (e ∘ σ) (b ∘ σ) :=
  binComp realCMul σ _ _ ⟫ binCong realCMul
    (realCOfNatSubst σ (natPow2T e) ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 e σ))
    (realCOfRatSubst σ (ratPow2InvT b) ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σ b))

theorem realCPow2ScaleSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {e b : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (he : e.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCPow2ScaleSubst σ e b).isPure = Bool.true := by
  have _ := hσ; have _ := he; have _ := hb; have _ := realCMul_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := @realCOfNatSubst_isPure; have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; prove_pure

def realCPow2ScaleCong {Γ : Ob} {e₁ e₂ b₁ b₂ : Γ ⟶ Ob.nat} (he : e₁ ≅ e₂) (hb : b₁ ≅ b₂) :
    realCPow2Scale e₁ b₁ ≅ realCPow2Scale e₂ b₂ :=
  binCong realCMul (realCOfNatCong (Proof.compCongR pow2 he)) (Proof.compCongR realCOfRatMor (ratPow2InvCong hb))

theorem realCPow2ScaleCong_isPure {Γ : Ob} {e₁ e₂ b₁ b₂ : Γ ⟶ Ob.nat} {he : e₁ ≅ e₂} {hb : b₁ ≅ b₂}
    (h1 : he.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realCPow2ScaleCong he hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := realCMul_isPure; have _ := realCOfNatMor_isPure
  have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := @realCOfNatCong_isPure; have _ := @ratPow2InvCong_isPure; prove_pure

def realCPow2ScalePos {Γ : Ob} (θ : Pred Γ) (e b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCZeroT <c realCPow2Scale e b) :=
  let hPowPos : θ ⊢ₜ (realCZeroT <c realCOfNat (natPow2T e)) :=
    predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _))
      (iffValidBwd (realCOfNatLtIff natZeroT (natPow2T e)) (pow2Pos θ e))
  let hInvPos : θ ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT b)) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT b)) (ratPow2InvPos θ b))
  realCMulPos hPowPos hInvPos

theorem realCPow2ScalePos_isPure {Γ : Ob} {θ : Pred Γ} {e b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (he : e.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCPow2ScalePos θ e b).isPure = Bool.true := by
  have _ := hθ; have _ := he; have _ := hb; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure
  have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure (Ob.dom_isPure_of_mor he)
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfNatLtIff_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @pow2Pos_isPure; have _ := @ratPow2InvPos_isPure; have _ := realCOrderTransfers_isPure; prove_pure

def realCPow2ScaleNonneg {Γ : Ob} (θ : Pred Γ) (e b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCZeroT ≤c realCPow2Scale e b) :=
  realCLeOfLt (realCPow2ScalePos θ e b)

theorem realCPow2ScaleNonneg_isPure {Γ : Ob} {θ : Pred Γ} {e b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (he : e.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCPow2ScaleNonneg θ e b).isPure = Bool.true := by
  have _ := @realCLeOfLt_isPure; have _ := realCPow2ScalePos_isPure hθ he hb; prove_pure

def realCPow2ScaleZeroL {Γ : Ob} (b : Γ ⟶ Ob.nat) :
    realCPow2Scale natZeroT b ≅ realCOfRat (ratPow2InvT b) :=
  binCong realCMul (realCOfNatCong pow2Zero_cong ⟫ realCOfNatOne_cong) (Protop.Proof.refl _) ⟫
  realCPoly1 (realCOfRat (ratPow2InvT b)) (.mul .one (.atom 0)) (.atom 0) rfl

def realCPow2ScaleZeroR {Γ : Ob} (e : Γ ⟶ Ob.nat) :
    realCPow2Scale e natZeroT ≅ realCOfNat (natPow2T e) :=
  binCong realCMul (Protop.Proof.refl _) (Proof.compCongR realCOfRatMor ratPow2InvZero_cong ⟫ Protop.Proof.sym realCOne_eq_ofRat) ⟫
  realCPoly1 (realCOfNat (natPow2T e)) (.mul (.atom 0) .one) (.atom 0) rfl

def realCPow2ScaleAddL {Γ : Ob} (e₁ e₂ b : Γ ⟶ Ob.nat) :
    realCPow2Scale (e₁ +ₙ e₂) b ≅ (realCOfNat (natPow2T e₁) *c realCPow2Scale e₂ b) :=
  binCong realCMul (realCOfNatCong (pow2Add_cong e₁ e₂) ⟫ Protop.Proof.sym (realCOfNatMul_cong _ _)) (Protop.Proof.refl _) ⟫
  realCPoly3 (realCOfNat (natPow2T e₁)) (realCOfNat (natPow2T e₂)) (realCOfRat (ratPow2InvT b))
    (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl

def realCPow2ScaleAddR {Γ : Ob} (e b₁ b₂ : Γ ⟶ Ob.nat) :
    realCPow2Scale e (b₁ +ₙ b₂) ≅ (realCOfRat (ratPow2InvT b₁) *c realCPow2Scale e b₂) :=
  binCong realCMul (Protop.Proof.refl _) (Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratPow2InvAdd_cong b₁ b₂)) ⟫
    Protop.Proof.sym (realCOfRatMul_cong _ _)) ⟫
  realCPoly3 (realCOfNat (natPow2T e)) (realCOfRat (ratPow2InvT b₁)) (realCOfRat (ratPow2InvT b₂))
    (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl

def realCPow2ScaleEqSub {Γ : Ob} (e b τ : Γ ⟶ Ob.nat) :
    realCPow2Scale (e +ₙ τ) (b +ₙ τ) ≅ realCPow2Scale e b :=
  binCong realCMul
    (realCOfNatCong (pow2Add_cong e τ) ⟫ Protop.Proof.sym (realCOfNatMul_cong _ _))
    (Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratPow2InvAdd_cong b τ)) ⟫ Protop.Proof.sym (realCOfRatMul_cong _ _)) ⟫
  realCPoly4 (realCOfNat (natPow2T e)) (realCOfNat (natPow2T τ)) (realCOfRat (ratPow2InvT b)) (realCOfRat (ratPow2InvT τ))
    (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
    (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl ⟫
  binCong realCMul (Protop.Proof.refl _) (realCPow2MulInv τ) ⟫
  realCPoly1 (realCPow2Scale e b) (.mul (.atom 0) .one) (.atom 0) rfl

def realCPow2ScaleCancelAddL {Γ : Ob} (e b : Γ ⟶ Ob.nat) :
    realCPow2Scale (e +ₙ b) b ≅ realCOfNat (natPow2T e) :=
  realCPow2ScaleCong (Protop.Proof.refl _) (Protop.Proof.sym (addZeroL_cong b)) ⟫
  realCPow2ScaleEqSub e natZeroT b ⟫
  realCPow2ScaleZeroR e

def realCPow2ScaleCancelAddR {Γ : Ob} (m d : Γ ⟶ Ob.nat) :
    realCPow2Scale m (m +ₙ d) ≅ realCOfRat (ratPow2InvT d) :=
  realCPow2ScaleCong (Protop.Proof.sym (addZeroL_cong m)) (addComm_cong m d) ⟫
  realCPow2ScaleEqSub natZeroT d m ⟫
  realCPow2ScaleZeroL d

def realCPow2ScalePow {Γ : Ob} (e b n : Γ ⟶ Ob.nat) :
    realCPow (realCPow2Scale e b) n ≅ realCPow2Scale (e *ₙ n) (b *ₙ n) :=
  realCPowMulBase (realCOfNat (natPow2T e)) (realCOfRat (ratPow2InvT b)) n ⟫
  binCong realCMul (realCOfNatPow2Pow e n) (realCOfRatPow2InvPow b n)

def realCPow2ScaleDouble {Γ : Ob} (e b k : Γ ⟶ Ob.nat) :
    realCPow (realCPow2Scale (natSucT e) b) k ≅ (realCOfNat (natPow2T k) *c realCPow (realCPow2Scale e b) k) :=
  let eqScale : realCPow2Scale (natSucT e) b ≅ (realCOfNat (natPow2T (natNumT 1)) *c realCPow2Scale e b) :=
    realCPow2ScaleCong (natSucAsAddOneL_cong e ⟫ binCong add (Protop.Proof.sym (natNumSucc_cong 0)) (Protop.Proof.refl e)) (Protop.Proof.refl b) ⟫
    realCPow2ScaleAddL (natNumT 1) e b
  realCPowCong eqScale (Protop.Proof.refl k) ⟫
  realCPowMulBase (realCOfNat (natPow2T (natNumT 1))) (realCPow2Scale e b) k ⟫
  binCong realCMul (realCOfNatPow2Pow (natNumT 1) k ⟫ realCOfNatCong (Proof.compCongR pow2 (mulOneL_cong k))) (Protop.Proof.refl _)

def realCPow2ScaleShrink {Γ : Ob} (e b τ k : Γ ⟶ Ob.nat) :
    realCPow (realCPow2Scale e (b +ₙ τ)) k ≅ (realCOfRat (ratPow2InvT (τ *ₙ k)) *c realCPow (realCPow2Scale e b) k) :=
  realCPowCong (realCPow2ScaleCong (Protop.Proof.refl e) (addComm_cong b τ) ⟫ realCPow2ScaleAddR e τ b) (Protop.Proof.refl k) ⟫
  realCPowMulBase (realCOfRat (ratPow2InvT τ)) (realCPow2Scale e b) k ⟫
  binCong realCMul (realCOfRatPow2InvPow τ k) (Protop.Proof.refl _)

theorem realCPow2ScaleAlg_isPure :
    (∀ {Γ : Ob} {b : Γ ⟶ Ob.nat}, b.isPure = Bool.true → (realCPow2ScaleZeroL b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e : Γ ⟶ Ob.nat}, e.isPure = Bool.true → (realCPow2ScaleZeroR e).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e₁ e₂ b : Γ ⟶ Ob.nat}, e₁.isPure = Bool.true → e₂.isPure = Bool.true → b.isPure = Bool.true → (realCPow2ScaleAddL e₁ e₂ b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b₁ b₂ : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b₁.isPure = Bool.true → b₂.isPure = Bool.true → (realCPow2ScaleAddR e b₁ b₂).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b τ : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b.isPure = Bool.true → τ.isPure = Bool.true → (realCPow2ScaleEqSub e b τ).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b.isPure = Bool.true → (realCPow2ScaleCancelAddL e b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {m d : Γ ⟶ Ob.nat}, m.isPure = Bool.true → d.isPure = Bool.true → (realCPow2ScaleCancelAddR m d).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b n : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b.isPure = Bool.true → n.isPure = Bool.true → (realCPow2ScalePow e b n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b k : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b.isPure = Bool.true → k.isPure = Bool.true → (realCPow2ScaleDouble e b k).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {e b τ k : Γ ⟶ Ob.nat}, e.isPure = Bool.true → b.isPure = Bool.true → τ.isPure = Bool.true → k.isPure = Bool.true → (realCPow2ScaleShrink e b τ k).isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := realCMul_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := realCPowMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := @realCPoly4_isPure
  have _ := @realCOfNatCong_isPure; have _ := @realCOfNatMul_cong_isPure; have _ := @realCOfRatMul_cong_isPure
  have _ := @realCOne_eq_ofRat_isPure; have _ := @pow2Zero_cong_isPure; have _ := @pow2Add_cong_isPure
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @realCPow2MulInv_isPure; have _ := @realCPowMulBase_isPure; have _ := @realCOfNatPow2Pow_isPure
  have _ := @realCOfRatPow2InvPow_isPure; have _ := realCPowLaws_isPure
  have _ := @natSucAsAddOneL_cong_isPure; have _ := @natNumSucc_cong_isPure; have _ := @addZeroL_cong_isPure; have _ := @addZeroR_cong_isPure
  have _ := @addComm_cong_isPure; have _ := @mulOneL_cong_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ b hb; have hΓ := Ob.dom_isPure_of_mor hb; have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure hΓ; prove_pure
  · intro Γ e he; have hΓ := Ob.dom_isPure_of_mor he; prove_pure
  · intro Γ e₁ e₂ b h1 h2 h3; prove_pure
  · intro Γ e b₁ b₂ h1 h2 h3; prove_pure
  · intro Γ e b τ h1 h2 h3; prove_pure
  · intro Γ e b h1 h2; prove_pure
  · intro Γ m d h1 h2; prove_pure
  · intro Γ e b n h1 h2 h3; prove_pure
  · intro Γ e b k h1 h2 h3; prove_pure
  · intro Γ e b τ k h1 h2 h3 h4; prove_pure

def polyTerm {Γ : Ob} (q : Γ ⟶ ComplexSeq) (j : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C :=
  complexAbs (cAt (cShift q) j) *c realCPow r (natSucT j)

theorem polyTerm_isPure {Γ : Ob} {q : Γ ⟶ ComplexSeq} {j : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C}
    (hq : q.isPure = Bool.true) (hj : j.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (polyTerm q j r).isPure = Bool.true := by
  have _ := hq; have _ := hj; have _ := hr; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure; have _ := realCPowMor_isPure; have _ := realCMul_isPure; prove_pure

def polyTermSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (q : Γ ⟶ ComplexSeq) (j : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C) :
    (polyTerm q j r ∘ σ) ≅ polyTerm (q ∘ σ) (j ∘ σ) (r ∘ σ) :=
  binComp realCMul σ _ _ ⟫ binCong realCMul
    (complexAbsSubst σ _ ⟫ complexAbsCong (cAtSubst σ (cShift q) j ⟫ cAtCong (cShiftSubst σ q) (Protop.Proof.refl _)))
    (realCPowSubst σ r (natSucT j) ⟫ realCPowCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc j σ))

def polyTermCong {Γ : Ob} {q₁ q₂ : Γ ⟶ ComplexSeq} {j₁ j₂ : Γ ⟶ Ob.nat} {r₁ r₂ : Γ ⟶ ℝ_C}
    (hq : q₁ ≅ q₂) (hj : j₁ ≅ j₂) (hr : r₁ ≅ r₂) :
    polyTerm q₁ j₁ r₁ ≅ polyTerm q₂ j₂ r₂ :=
  binCong realCMul
    (complexAbsCong (cAtCong (cShiftCong hq) hj))
    (realCPowCong hr (Proof.compCongR Mor.suc hj))

def polyTermNonneg {Γ : Ob} (θ : Pred Γ) (q : Γ ⟶ ComplexSeq) (j : Γ ⟶ Ob.nat) {r : Γ ⟶ ℝ_C}
    (hr : θ ⊢ₜ (realCZeroT ≤c r)) : θ ⊢ₜ (realCZeroT ≤c polyTerm q j r) :=
  realCMulNonneg (complexAbsNonneg θ (cAt (cShift q) j)) (realCPowNonneg hr (natSucT j))

def polyTermDouble {Γ : Ob} (q : Γ ⟶ ComplexSeq) (j e b : Γ ⟶ Ob.nat) :
    polyTerm q j (realCPow2Scale (natSucT e) b) ≅
      (realCOfNat (natPow2T (natSucT j)) *c polyTerm q j (realCPow2Scale e b)) :=
  binCong realCMul (Protop.Proof.refl _) (realCPow2ScaleDouble e b (natSucT j)) ⟫
  realCPoly3 (complexAbs (cAt (cShift q) j)) (realCOfNat (natPow2T (natSucT j))) (realCPow (realCPow2Scale e b) (natSucT j))
    (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl

def polyTermShrink {Γ : Ob} (q : Γ ⟶ ComplexSeq) (j e b τ : Γ ⟶ Ob.nat) :
    polyTerm q j (realCPow2Scale e (b +ₙ τ)) ≅
      (realCOfRat (ratPow2InvT (τ *ₙ natSucT j)) *c polyTerm q j (realCPow2Scale e b)) :=
  binCong realCMul (Protop.Proof.refl _) (realCPow2ScaleShrink e b τ (natSucT j)) ⟫
  realCPoly3 (complexAbs (cAt (cShift q) j)) (realCOfRat (ratPow2InvT (τ *ₙ natSucT j))) (realCPow (realCPow2Scale e b) (natSucT j))
    (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl

theorem polyTermLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {q : Γ ⟶ ComplexSeq} {j : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C},
      σ.isPure = Bool.true → q.isPure = Bool.true → j.isPure = Bool.true → r.isPure = Bool.true → (polyTermSubst σ q j r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {q₁ q₂ : Γ ⟶ ComplexSeq} {j₁ j₂ : Γ ⟶ Ob.nat} {r₁ r₂ : Γ ⟶ ℝ_C} {hq : q₁ ≅ q₂} {hj : j₁ ≅ j₂} {hr : r₁ ≅ r₂},
      hq.isPure = Bool.true → hj.isPure = Bool.true → hr.isPure = Bool.true → (polyTermCong hq hj hr).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ComplexSeq} {j : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {hr : θ ⊢ₜ (realCZeroT ≤c r)},
      q.isPure = Bool.true → j.isPure = Bool.true → hr.isPure = Bool.true → (polyTermNonneg θ q j hr).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {q : Γ ⟶ ComplexSeq} {j e b : Γ ⟶ Ob.nat},
      q.isPure = Bool.true → j.isPure = Bool.true → e.isPure = Bool.true → b.isPure = Bool.true → (polyTermDouble q j e b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {q : Γ ⟶ ComplexSeq} {j e b τ : Γ ⟶ Ob.nat},
      q.isPure = Bool.true → j.isPure = Bool.true → e.isPure = Bool.true → b.isPure = Bool.true → τ.isPure = Bool.true → (polyTermShrink q j e b τ).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure; have _ := realCPowMor_isPure; have _ := realCMul_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := realCPowLaws_isPure; have _ := realCOrderTransfers_isPure; have _ := @complexAbsNonneg_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly3_isPure; have _ := realCPow2ScaleAlg_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ q j r h1 h2 h3 h4; prove_pure
  · intro Γ q₁ q₂ j₁ j₂ r₁ r₂ hq hj hr h1 h2 h3; prove_pure
  · intro Γ θ q j r hr h1 h2 h3; have _ := entails_ant_isPure h3; have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h3)); prove_pure
  · intro Γ q j e b h1 h2 h3 h4; prove_pure
  · intro Γ q j e b τ h1 h2 h3 h4 h5; prove_pure

-- Closed-form Kneser exponents

def ftaG {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := d' +ₙ natNumT 3
def ftaR {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := d' +ₙ natNumT 5
def ftaTau {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := (natNumT 2 *ₙ d') +ₙ natNumT 8
def ftaStepExp {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := (natSucT d' *ₙ ftaTau d') +ₙ ftaR d'
def ftaTotalExp {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := (natSucT d' *ₙ ftaStepExp d') +ₙ ftaG d'
def ftaShrinkExp {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat := ftaTotalExp d' +ₙ natNumT 3

theorem ftaExps_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaG d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaR d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaTau d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaStepExp d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaTotalExp d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaShrinkExp d').isPure = Bool.true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro Γ d' hd <;> dsimp only [ftaG, ftaR, ftaTau, ftaStepExp, ftaTotalExp, ftaShrinkExp] <;> prove_pure

def ftaGSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaG d' ∘ σ) ≅ ftaG (d' ∘ σ) :=
  binComp add σ d' (natNumT 3) ⟫ binCong add (Protop.Proof.refl _) (natNumSubst 3 σ)
def ftaRSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaR d' ∘ σ) ≅ ftaR (d' ∘ σ) :=
  binComp add σ d' (natNumT 5) ⟫ binCong add (Protop.Proof.refl _) (natNumSubst 5 σ)
def ftaTauSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaTau d' ∘ σ) ≅ ftaTau (d' ∘ σ) :=
  binComp add σ (natNumT 2 *ₙ d') (natNumT 8) ⟫ binCong add (binComp mul σ (natNumT 2) d' ⟫ binCong mul (natNumSubst 2 σ) (Protop.Proof.refl _)) (natNumSubst 8 σ)
def ftaStepExpSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaStepExp d' ∘ σ) ≅ ftaStepExp (d' ∘ σ) :=
  binComp add σ (natSucT d' *ₙ ftaTau d') (ftaR d') ⟫ binCong add
    (binComp mul σ (natSucT d') (ftaTau d') ⟫ binCong mul (Protop.Proof.ass Mor.suc d' σ) (ftaTauSubst σ d')) (ftaRSubst σ d')
def ftaTotalExpSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaTotalExp d' ∘ σ) ≅ ftaTotalExp (d' ∘ σ) :=
  binComp add σ (natSucT d' *ₙ ftaStepExp d') (ftaG d') ⟫ binCong add
    (binComp mul σ (natSucT d') (ftaStepExp d') ⟫ binCong mul (Protop.Proof.ass Mor.suc d' σ) (ftaStepExpSubst σ d')) (ftaGSubst σ d')
def ftaShrinkExpSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) : (ftaShrinkExp d' ∘ σ) ≅ ftaShrinkExp (d' ∘ σ) :=
  binComp add σ (ftaTotalExp d') (natNumT 3) ⟫ binCong add (ftaTotalExpSubst σ d') (natNumSubst 3 σ)

def ftaGCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaG d₁ ≅ ftaG d₂ := binCong add h (Protop.Proof.refl _)
def ftaRCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaR d₁ ≅ ftaR d₂ := binCong add h (Protop.Proof.refl _)
def ftaTauCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaTau d₁ ≅ ftaTau d₂ :=
  binCong add (binCong mul (Protop.Proof.refl _) h) (Protop.Proof.refl _)
def ftaStepExpCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaStepExp d₁ ≅ ftaStepExp d₂ :=
  binCong add (binCong mul (Proof.compCongR Mor.suc h) (ftaTauCong h)) (ftaRCong h)
def ftaTotalExpCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaTotalExp d₁ ≅ ftaTotalExp d₂ :=
  binCong add (binCong mul (Proof.compCongR Mor.suc h) (ftaStepExpCong h)) (ftaGCong h)
def ftaShrinkExpCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} (h : d₁ ≅ d₂) : ftaShrinkExp d₁ ≅ ftaShrinkExp d₂ :=
  binCong add (ftaTotalExpCong h) (Protop.Proof.refl _)

theorem ftaExpsSubstCong_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat}, σ.isPure = Bool.true → d'.isPure = Bool.true →
      (ftaGSubst σ d').isPure = Bool.true ∧ (ftaRSubst σ d').isPure = Bool.true ∧ (ftaTauSubst σ d').isPure = Bool.true ∧
      (ftaStepExpSubst σ d').isPure = Bool.true ∧ (ftaTotalExpSubst σ d').isPure = Bool.true ∧ (ftaShrinkExpSubst σ d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {h : d₁ ≅ d₂}, h.isPure = Bool.true →
      (ftaGCong h).isPure = Bool.true ∧ (ftaRCong h).isPure = Bool.true ∧ (ftaTauCong h).isPure = Bool.true ∧
      (ftaStepExpCong h).isPure = Bool.true ∧ (ftaTotalExpCong h).isPure = Bool.true ∧ (ftaShrinkExpCong h).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Δ Γ σ d' hσ hd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> prove_pure
  · intro Γ d₁ d₂ h hh; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> prove_pure

def ftaR_eq_G_add_2 {Γ : Ob} (d' : Γ ⟶ Ob.nat) : ftaR d' ≅ (ftaG d' +ₙ natNumT 2) :=
  natPoly1 d' (.add (.atom 0) (.num 5)) (.add (.add (.atom 0) (.num 3)) (.num 2)) rfl

def ftaTau_eq_R_add_G {Γ : Ob} (d' : Γ ⟶ Ob.nat) : ftaTau d' ≅ (ftaR d' +ₙ ftaG d') :=
  natPoly1 d' (.add (.mul (.num 2) (.atom 0)) (.num 8)) (.add (.add (.atom 0) (.num 5)) (.add (.atom 0) (.num 3))) rfl

def ftaGBound {Γ : Ob} (θ : Pred Γ) (d' : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((realCOfNat (natSucT d') *c realCOfRat (ratPow2InvT (ftaG d'))) ≤c realCOfRat (ratPow2InvT (natNumT 3))) :=
  let hLePow : θ ⊢ₜ (realCOfNat (natSucT d') ≤c realCOfNat (natPow2T d')) :=
    iffValidBwd (realCOfNatLeIff (natSucT d') (natPow2T d')) (pow2GeSucc θ d')
  let hInvNN : θ ⊢ₜ (realCZeroT ≤c realCOfRat (ratPow2InvT (ftaG d'))) :=
    realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT (ftaG d'))) (ratPow2InvPos θ (ftaG d'))))
  let hMul : θ ⊢ₜ ((realCOfNat (natSucT d') *c realCOfRat (ratPow2InvT (ftaG d'))) ≤c
      (realCOfNat (natPow2T d') *c realCOfRat (ratPow2InvT (ftaG d')))) :=
    realCMulLeMonoR hLePow hInvNN
  let eqRHS : (realCOfNat (natPow2T d') *c realCOfRat (ratPow2InvT (ftaG d'))) ≅ realCOfRat (ratPow2InvT (natNumT 3)) :=
    binCong realCMul (Protop.Proof.refl _)
      (Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratPow2InvAdd_cong d' (natNumT 3))) ⟫
       Protop.Proof.sym (realCOfRatMul_cong (ratPow2InvT d') (ratPow2InvT (natNumT 3)))) ⟫
    realCPoly3 (realCOfNat (natPow2T d')) (realCOfRat (ratPow2InvT d')) (realCOfRat (ratPow2InvT (natNumT 3)))
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
    binCong realCMul (realCPow2MulInv d') (Protop.Proof.refl _) ⟫
    realCPoly1 (realCOfRat (ratPow2InvT (natNumT 3))) (.mul .one (.atom 0)) (.atom 0) rfl
  realCLeEqR (entailsOfValid θ (eqOfProof eqRHS)) hMul

def ftaQuarterSubEighth {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    (realCHalfT (realCHalfT x) -c (realCOfRat (ratPow2InvT (natNumT 3)) *c x)) ≅
      (realCOfRat (ratPow2InvT (natNumT 3)) *c x) :=
  let r1 := realCOfRat (ratPow2InvT (natNumT (Γ := Γ) 1))
  let r2 := realCOfRat (ratPow2InvT (natNumT (Γ := Γ) 2))
  let r3 := realCOfRat (ratPow2InvT (natNumT (Γ := Γ) 3))
  let eqHH : realCHalfT (realCHalfT x) ≅ (r2 *c x) :=
    realCHalfEqMulHalf (realCHalfT x) ⟫ binCong realCMul (Protop.Proof.refl r1) (realCHalfEqMulHalf x) ⟫
    realCPoly2 r1 x (.mul (.atom 0) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
    binCong realCMul (realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _ ⟫ ratPow2InvCong natNumAdd1_cong)) (Protop.Proof.refl x)
  let eqR2Split : r2 ≅ (r3 +c r3) :=
    Proof.compCongR realCOfRatMor
      (Protop.Proof.sym (ratPow2InvHalf_cong (natNumT 2)) ⟫
       binCong ratAdd (ratPow2InvCong (Protop.Proof.sym (natNumSucc_cong 2))) (ratPow2InvCong (Protop.Proof.sym (natNumSucc_cong 2)))) ⟫
    Protop.Proof.sym (realCOfRatAdd_cong _ _)
  let eqHalfDouble : realCHalfT (realCHalfT x) ≅ ((r3 *c x) +c (r3 *c x)) :=
    eqHH ⟫ binCong realCMul eqR2Split (Protop.Proof.refl x) ⟫
    realCPoly2 r3 x (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl
  binCong realCAdd eqHalfDouble (Protop.Proof.refl _) ⟫
  realCPoly1 (r3 *c x) (.sub (.add (.atom 0) (.atom 0)) (.atom 0)) (.atom 0) rfl

def ftaGeomSplitBound {Γ : Ob} (θ : Pred Γ) (d' : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) +c realCOfRat (ratPow2InvT (ftaR d'))) ≤c
      realCOfRat (ratPow2InvT (ftaG d'))) :=
  let hLe : θ ⊢ₜ (ratPow2InvT (ftaG d' +ₙ natNumT 1) +ᵣ ratPow2InvT (ftaR d') ≤ᵣ
      ratPow2InvT (ftaG d' +ₙ natNumT 1) +ᵣ ratPow2InvT (ftaG d' +ₙ natNumT 1)) :=
    ratAddLeMono (ratLeRefl θ _)
      (predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratPow2Inv (ftaR_eq_G_add_2 d'))) (Protop.Proof.refl _))
        (ratPow2InvAnti (natAddLeMono (natLeRefl θ (ftaG d'))
          (predCong (natLeCong (Protop.Proof.refl (natNumT 1)) (Protop.Proof.sym (natNumSucc_cong 1))) (natLeSelfSuc θ (natNumT 1))))))
  let eqRhs : (ratPow2InvT (ftaG d' +ₙ natNumT 1) +ᵣ ratPow2InvT (ftaG d' +ₙ natNumT 1)) ≅ ratPow2InvT (ftaG d') :=
    let eqSuc : (ftaG d' +ₙ natNumT 1) ≅ natSucT (ftaG d') :=
      binCong add (Protop.Proof.refl _) (natNumSucc_cong 0) ⟫ addSucR_cong _ natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong _)
    binCong ratAdd (ratPow2InvCong eqSuc) (ratPow2InvCong eqSuc) ⟫ ratPow2InvHalf_cong (ftaG d')
  let hRat := predCong (ratLeCong (Protop.Proof.refl _) eqRhs) hLe
  predCong (realCLeCong (Protop.Proof.sym (realCOfRatAdd_cong _ _)) (Protop.Proof.refl _))
    (iffValidBwd (realCOfRatLeIff _ _) hRat)

theorem ftaBounds_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaR_eq_G_add_2 d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat}, d'.isPure = Bool.true → (ftaTau_eq_R_add_G d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat}, θ.isPure = Bool.true → d'.isPure = Bool.true → (ftaGBound θ d').isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C}, x.isPure = Bool.true → (ftaQuarterSubEighth x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat}, θ.isPure = Bool.true → d'.isPure = Bool.true → (ftaGeomSplitBound θ d').isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCNeg_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCHalfMor_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfNatLeIff_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatLeIff_isPure
  have _ := @pow2GeSucc_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatMul_cong_isPure; have _ := @realCPow2MulInv_isPure
  have _ := @realCHalfEqMulHalf_isPure; have _ := realCOrderTransfers_isPure; have _ := @realCEqTransports_isPure
  have _ := @realCLeOfLt_isPure; have _ := @natPoly1_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @natNumAdd1_cong_isPure; have _ := @addSucR_cong_isPure; have _ := @addZeroR_cong_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratLeRefl_isPure
  have _ := @natAddLeMono_isPure; have _ := @natLeRefl_isPure; have _ := @natLeSelfSuc_isPure; have _ := ftaExps_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ d' hd; prove_pure
  · intro Γ d' hd; prove_pure
  · intro Γ θ d' h1 h2; prove_pure
  · intro Γ x hx; prove_pure
  · intro Γ θ d' h1 h2; prove_pure

-- Generic Finite Scans: `finiteCotransScan`, `finiteApproxMax`, `finiteTransition`

private def covScanPred {Γ : Ob} (m : Γ ⟶ Ob.nat) (P Q : Pred (Γ ×ₜ Ob.nat)) : Pred Γ :=
  forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ P) ∨ₜ
  existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ Q)

private def covScanPredSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (m : Γ ⟶ Ob.nat) (P Q : Pred (Γ ×ₜ Ob.nat)) :
    (covScanPred m P Q ∘ σ) ≅ covScanPred (m ∘ σ) (P ∘ (σ ×ₘ Mor.id)) (Q ∘ (σ ×ₘ Mor.id)) :=
  let m1 := σ ×ₘ Mor.id (X := Ob.nat)
  let eqB := natLeSubst m1 Mor.snd (m ∘ Mor.fst) ⟫
    natLeCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      (Protop.Proof.ass m Mor.fst m1 ⟫ Proof.compCongR m (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass m σ Mor.fst))
  orSubst σ _ _ ⟫ orCong
    (forallSubst σ _ ⟫ forallCong (impSubst m1 _ _ ⟫ impCong eqB (Protop.Proof.refl _)))
    (existsSubst σ _ ⟫ existsCong (andSubst m1 _ _ ⟫ andCong eqB (Protop.Proof.refl _)))

private def finiteCotransScanBase {Γ : Ob} {θ : Pred Γ} (P Q : Pred (Γ ×ₜ Ob.nat))
    (h0 : θ ⊢ₜ ((P ∨ₜ Q) ∘ Mor.pair Mor.id (natZeroT (Γ := Γ)))) :
    θ ⊢ₜ covScanPred natZeroT P Q :=
  let hSplit : θ ⊢ₜ ((P ∘ Mor.pair Mor.id natZeroT) ∨ₜ (Q ∘ Mor.pair Mor.id natZeroT)) :=
    entailsCong (Protop.Proof.refl θ) (orSubst (Mor.pair Mor.id natZeroT) P Q) h0
  let hL : (θ ∧ₜ (P ∘ Mor.pair Mor.id natZeroT)) ⊢ₜ covScanPred natZeroT P Q :=
    let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let θ1 := (θ ∧ₜ (P ∘ Mor.pair Mor.id natZeroT)) ∘ Mor.fst (Y := Ob.nat)
    let hJ0 : (θ1 ∧ₜ (j ≤ₙ natZeroT)) ⊢ₜ (j =ₜ natZeroT) := natLeAntisym (andElim2 _ _) (natZeroLe _ j)
    let eqP : ((P ∘ Mor.pair Mor.id natZeroT) ∘ Mor.fst) ≅ (P ∘ Mor.pair Mor.fst natZeroT) :=
      Protop.Proof.ass P (Mor.pair Mor.id natZeroT) Mor.fst ⟫
      Proof.compCongR P (Protop.Proof.pairComp Mor.id natZeroT Mor.fst ⟫ Protop.Proof.pairCong (Protop.Proof.leftId _) (natZeroSubst Mor.fst))
    let hP0 : (θ1 ∧ₜ (j ≤ₙ natZeroT)) ⊢ₜ (P ∘ Mor.pair Mor.fst natZeroT) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqP (entailsSubst Mor.fst (andElim2 _ _)))
    let hPJ : (θ1 ∧ₜ (j ≤ₙ natZeroT)) ⊢ₜ P :=
      predCong (Proof.compCongR P (Proof.pairEta (X := Γ) (Y := Ob.nat)) ⟫ Protop.Proof.rightId P)
        (eqSubstPredMap P (eqPairIntro (eqReflEntails _ Mor.fst) (eqSymm hJ0)) hP0)
    orIntro1Ctx (forallIntro (impIntro (entailsCong (andCong (Protop.Proof.refl θ1) (natLeCong (Protop.Proof.refl j) (Protop.Proof.sym (natZeroSubst Mor.fst)))) (Protop.Proof.refl P) hPJ)))
  let hR : (θ ∧ₜ (Q ∘ Mor.pair Mor.id natZeroT)) ⊢ₜ covScanPred natZeroT P Q :=
    let σ := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
    let eqBody : (((Mor.snd ≤ₙ (natZeroT ∘ Mor.fst)) ∧ₜ Q) ∘ σ) ≅ ((natZeroT ≤ₙ natZeroT) ∧ₜ (Q ∘ σ)) :=
      andSubst σ _ Q ⟫ andCong
        (natLeSubst σ Mor.snd (natZeroT ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass natZeroT Mor.fst σ ⟫ natZeroSubst _))
        (Protop.Proof.refl _)
    orIntro2Ctx (existsIntroCtx natZeroT (predCong (Protop.Proof.sym eqBody) (andIntro (natLeRefl _ natZeroT) (andElim2 _ _))))
  orElimCtx hSplit hL hR

private def finiteCotransScanStep {Γ : Ob} {θ : Pred Γ} (n : Γ ⟶ Ob.nat) (P Q : Pred (Γ ×ₜ Ob.nat))
    (hIH : θ ⊢ₜ covScanPred n P Q)
    (hSuc : θ ⊢ₜ ((P ∨ₜ Q) ∘ Mor.pair Mor.id (natSucT n))) :
    θ ⊢ₜ covScanPred (natSucT n) P Q :=
  let hExCase : (θ ∧ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ∧ₜ Q)) ⊢ₜ covScanPred (natSucT n) P Q :=
    orIntro2Ctx (existsElimCtx (andElim2 _ _)
      (let θs := ((θ ∧ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ∧ₜ Q)) ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ∧ₜ Q)
       let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
       let hjSuc : θs ⊢ₜ (j ≤ₙ (natSucT n ∘ Mor.fst)) :=
         natLeEqR (entailsOfValid θs (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc n Mor.fst))))
           (natLeTrans (entailsTrans (andElim2 _ _) (andElim1 _ _)) (natLeSelfSuc θs (n ∘ Mor.fst)))
       let eqPairSelf : (((Mor.snd ≤ₙ (natSucT n ∘ Mor.fst)) ∧ₜ Q) ∘ Mor.pair Mor.fst j) ≅
           ((j ≤ₙ (natSucT n ∘ Mor.fst)) ∧ₜ Q) :=
         Proof.compCongR ((Mor.snd ≤ₙ (natSucT n ∘ Mor.fst)) ∧ₜ Q) Proof.pairEta ⟫ Protop.Proof.rightId _
       existsIntroCtxAt Mor.fst j (predCong (Protop.Proof.sym eqPairSelf) (andIntro hjSuc (entailsTrans (andElim2 _ _) (andElim2 _ _))))))
  let hAllBase := θ ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P)
  let hSucSplit : hAllBase ⊢ₜ ((P ∘ Mor.pair Mor.id (natSucT n)) ∨ₜ (Q ∘ Mor.pair Mor.id (natSucT n))) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl θ) (orSubst (Mor.pair Mor.id (natSucT n)) P Q) hSuc)
  let hAllQ : (hAllBase ∧ₜ (Q ∘ Mor.pair Mor.id (natSucT n))) ⊢ₜ covScanPred (natSucT n) P Q :=
    let σ := Mor.pair (Mor.id (X := Γ)) (natSucT n)
    let eqB : (((Mor.snd ≤ₙ (natSucT n ∘ Mor.fst)) ∧ₜ Q) ∘ σ) ≅ ((natSucT n ≤ₙ natSucT n) ∧ₜ (Q ∘ σ)) :=
      andSubst σ _ Q ⟫ andCong
        (natLeSubst σ Mor.snd (natSucT n ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass (natSucT n) Mor.fst σ ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId _))
        (Protop.Proof.refl _)
    orIntro2Ctx (existsIntroCtx (natSucT n) (predCong (Protop.Proof.sym eqB) (andIntro (natLeRefl _ (natSucT n)) (andElim2 _ _))))
  let hAllP : (hAllBase ∧ₜ (P ∘ Mor.pair Mor.id (natSucT n))) ⊢ₜ covScanPred (natSucT n) P Q :=
    let θp := hAllBase ∧ₜ (P ∘ Mor.pair Mor.id (natSucT n))
    let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let θp1 := (θp ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (j ≤ₙ (natSucT n ∘ Mor.fst))
    let n1 := n ∘ Mor.fst (X := Γ) (Y := Ob.nat)
    let hDec := entailsOfValid θp1 (natLeDecidable j n1)
    let hCaseLe : (θp1 ∧ₜ (j ≤ₙ n1)) ⊢ₜ P :=
      let hAllInst := forallElim (entailsTrans (andElim1 θp1 (j ≤ₙ n1))
        (entailsTrans (andElim1 (θp ∘ Mor.fst) (j ≤ₙ (natSucT n ∘ Mor.fst)))
          (entailsCong (Protop.Proof.refl (θp ∘ Mor.fst)) (forallSubst Mor.fst ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P))
            (entailsSubst Mor.fst (entailsTrans (andElim1 hAllBase (P ∘ Mor.pair Mor.id (natSucT n)))
              (andElim2 θ (forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P)))))))) j
      let σj := Mor.pair (Mor.id (X := Γ ×ₜ Ob.nat)) j
      let eqInst : ((((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P) ∘ (Mor.fst ×ₘ Mor.id)) ∘ σj) ≅ ((j ≤ₙ n1) ⇒ₜ P) :=
        Protop.Proof.ass ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P) (Mor.fst ×ₘ Mor.id) σj ⟫
        Proof.compCongR ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ⇒ₜ P)
          (Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta) ⟫
        Protop.Proof.rightId _
      impElim (entailsCong (Protop.Proof.refl _) eqInst hAllInst) (andElim2 _ _)
    let hCaseSuc : (θp1 ∧ₜ ¬ₜ (j ≤ₙ n1)) ⊢ₜ P :=
      let hEqSuc : (θp1 ∧ₜ ¬ₜ (j ≤ₙ n1)) ⊢ₜ (j =ₜ natSucT n1) :=
        natLePredOfNotLe (natLeEqR (entailsOfValid _ (eqOfProof (Protop.Proof.ass Mor.suc n Mor.fst))) (entailsTrans (andElim1 _ _) (andElim2 _ _))) (andElim2 _ _)
      let eqPFst : ((P ∘ Mor.pair Mor.id (natSucT n)) ∘ Mor.fst) ≅ (P ∘ Mor.pair Mor.fst (natSucT n1)) :=
        Protop.Proof.ass P (Mor.pair Mor.id (natSucT n)) Mor.fst ⟫
        Proof.compCongR P (Protop.Proof.pairComp Mor.id (natSucT n) Mor.fst ⟫ Protop.Proof.pairCong (Protop.Proof.leftId _) (Protop.Proof.ass Mor.suc n Mor.fst))
      let hPSuc : (θp1 ∧ₜ ¬ₜ (j ≤ₙ n1)) ⊢ₜ (P ∘ Mor.pair Mor.fst (natSucT n1)) :=
        entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqPFst (entailsSubst Mor.fst (andElim2 _ _))))
      predCong (Proof.compCongR P (Proof.pairEta (X := Γ) (Y := Ob.nat)) ⟫ Protop.Proof.rightId P)
        (eqSubstPredMap P (eqPairIntro (eqReflEntails _ Mor.fst) (eqSymm hEqSuc)) hPSuc)
    orIntro1Ctx (forallIntro (impIntro (orElimCtx hDec hCaseLe hCaseSuc)))
  orElimCtx hIH (orElimCtx hSucSplit hAllP hAllQ) hExCase

def finiteCotransScan {Γ : Ob} {θ : Pred Γ} (P Q : Pred (Γ ×ₜ Ob.nat)) (m : Γ ⟶ Ob.nat)
    (hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q))) :
    θ ⊢ₜ covScanPred m P Q :=
  let Γ1 := Γ ×ₜ Ob.nat; let n : Γ1 ⟶ Ob.nat := Mor.snd
  let π := Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
  let P1 := P ∘ π; let Q1 := Q ∘ π
  let φ : Pred Γ1 := (n ≤ₙ (m ∘ Mor.fst)) ⇒ₜ covScanPred n P1 Q1
  let hCovAt (k : Γ1 ⟶ Ob.nat) {ψ : Pred Γ1} (hSub : ψ ⊢ₜ (θ ∘ Mor.fst)) (hk : ψ ⊢ₜ (k ≤ₙ (m ∘ Mor.fst))) :
      ψ ⊢ₜ ((P1 ∨ₜ Q1) ∘ Mor.pair Mor.id k) :=
    let hInst := forallElim (entailsTrans hSub (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hCover))) k
    let m1 := Mor.pair (Mor.fst (X := Γ) (Y := Ob.nat)) k
    let eqCovSub : ((((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)) ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair Mor.id k) ≅
        ((k ≤ₙ (m ∘ Mor.fst)) ⇒ₜ ((P ∨ₜ Q) ∘ m1)) :=
      Protop.Proof.ass ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)) (Mor.fst ×ₘ Mor.id) (Mor.pair Mor.id k) ⟫
      Proof.compCongR ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q))
        (Proof.prodMapPair Mor.fst Mor.id Mor.id k ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId k)) ⟫
      impSubst m1 _ _ ⟫ impCong
        (natLeSubst m1 Mor.snd (m ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ k) (Protop.Proof.ass m Mor.fst m1 ⟫ Proof.compCongR m (Protop.Proof.pair1 _ k)))
        (Protop.Proof.refl _)
    let eqP1Q1 : ((P ∨ₜ Q) ∘ m1) ≅ ((P1 ∨ₜ Q1) ∘ Mor.pair Mor.id k) :=
      Proof.compCongR (P ∨ₜ Q) (Protop.Proof.sym (Proof.prodMapPair Mor.fst Mor.id Mor.id k ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId k))) ⟫
      Protop.Proof.sym (Protop.Proof.ass (P ∨ₜ Q) π (Mor.pair Mor.id k)) ⟫
      Proof.compCongL (orSubst π P Q) (Mor.pair Mor.id k)
    impElim (entailsCong (Protop.Proof.refl ψ) (eqCovSub ⟫ impCong (Protop.Proof.refl _) eqP1Q1) hInst) hk
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
    let σ0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
    let eqPi0 : (π ∘ (σ0 ×ₘ Mor.id (X := Ob.nat))) ≅ Mor.id :=
      Protop.Proof.sym (Proof.prodMapComp Mor.fst σ0 Mor.id Mor.id) ⟫
      prodMapCong (Protop.Proof.pair1 _ _) (Protop.Proof.leftId _) ⟫ Proof.prodMapId _ _
    let eqPhi0 : (φ ∘ σ0) ≅ ((natZeroT ≤ₙ m) ⇒ₜ covScanPred natZeroT P Q) :=
      impSubst σ0 _ _ ⟫ impCong
        (natLeSubst σ0 n (m ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass m Mor.fst σ0 ⟫ Proof.compCongR m (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId m))
        (covScanPredSubst σ0 n P1 Q1 ⟫
          orCong
            (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ _) Mor.fst))
              (Protop.Proof.ass P π _ ⟫ Proof.compCongR P eqPi0 ⟫ Protop.Proof.rightId P)))
            (existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ _) Mor.fst))
              (Protop.Proof.ass Q π _ ⟫ Proof.compCongR Q eqPi0 ⟫ Protop.Proof.rightId Q))))
    let hCov0 : (θ ∧ₜ (natZeroT ≤ₙ m)) ⊢ₜ ((P ∨ₜ Q) ∘ Mor.pair Mor.id natZeroT) :=
      let hInst0 := forallElim (entailsTrans (andElim1 _ _) hCover) (natZeroT (Γ := Γ))
      let σ0' := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
      let eqSub0' := impSubst σ0' _ _ ⟫ impCong
        (natLeSubst σ0' _ _ ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass m Mor.fst σ0' ⟫ Proof.compCongR m (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId m))
        (Protop.Proof.refl _)
      impElim (entailsCong (Protop.Proof.refl _) eqSub0' hInst0) (andElim2 _ _)
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqPhi0) (impIntro (finiteCotransScanBase P Q hCov0))
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σs := Mor.id (X := Γ) ×ₘ Mor.suc
    let eqPiS : (π ∘ (σs ×ₘ Mor.id (X := Ob.nat))) ≅ π :=
      Protop.Proof.sym (Proof.prodMapComp Mor.fst σs Mor.id Mor.id) ⟫
      prodMapCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Protop.Proof.leftId Mor.id)
    let eqPhiS : (φ ∘ σs) ≅ ((natSucT n ≤ₙ (m ∘ Mor.fst)) ⇒ₜ covScanPred (natSucT n) P1 Q1) :=
      impSubst σs _ _ ⟫ impCong
        (natLeSubst σs n (m ∘ Mor.fst) ⟫ natLeCong (Proof.sndProdMap Mor.id Mor.suc) (Protop.Proof.ass m Mor.fst σs ⟫ Proof.compCongR m (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)))
        (covScanPredSubst σs n P1 Q1 ⟫
          orCong
            (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst))
              (Protop.Proof.ass P π _ ⟫ Proof.compCongR P eqPiS)))
            (existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst))
              (Protop.Proof.ass Q π _ ⟫ Proof.compCongR Q eqPiS))))
    let θs := ((θ ∘ Mor.fst) ∧ₜ φ) ∧ₜ (natSucT n ≤ₙ (m ∘ Mor.fst))
    let hNLe : θs ⊢ₜ (n ≤ₙ (m ∘ Mor.fst)) := natLeTrans (natLeSelfSuc θs n) (andElim2 _ _)
    let hCovN : θs ⊢ₜ covScanPred n P1 Q1 := impElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) hNLe
    let hCovSuc : θs ⊢ₜ ((P1 ∨ₜ Q1) ∘ Mor.pair Mor.id (natSucT n)) :=
      hCovAt (natSucT n) (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqPhiS) (impIntro (finiteCotransScanStep n P1 Q1 hCovN hCovSuc))
  let σm := Mor.pair (Mor.id (X := Γ)) m
  let eqPiM : (π ∘ (σm ×ₘ Mor.id (X := Ob.nat))) ≅ Mor.id :=
    Protop.Proof.sym (Proof.prodMapComp Mor.fst σm Mor.id Mor.id) ⟫
    prodMapCong (Protop.Proof.pair1 _ _) (Protop.Proof.leftId _) ⟫ Proof.prodMapId _ _
  let eqPhiM : (φ ∘ σm) ≅ ((m ≤ₙ m) ⇒ₜ covScanPred m P Q) :=
    impSubst σm _ _ ⟫ impCong
      (natLeSubst σm n (m ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ m) (Protop.Proof.ass m Mor.fst σm ⟫ Proof.compCongR m (Protop.Proof.pair1 _ m) ⟫ Protop.Proof.rightId m))
      (covScanPredSubst σm n P1 Q1 ⟫
        orCong
          (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ m) Mor.fst))
            (Protop.Proof.ass P π _ ⟫ Proof.compCongR P eqPiM ⟫ Protop.Proof.rightId P)))
          (existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ m) Mor.fst))
            (Protop.Proof.ass Q π _ ⟫ Proof.compCongR Q eqPiM ⟫ Protop.Proof.rightId Q))))
  let hRes := entailsCong (Protop.Proof.ass θ Mor.fst σm ⟫ Proof.compCongR θ (Protop.Proof.pair1 _ m) ⟫ Protop.Proof.rightId θ)
    eqPhiM (entailsSubst σm (natInd φ hz hs))
  impElim hRes (natLeRefl θ m)

private def approxMaxPred {Γ : Ob} (m : Γ ⟶ Ob.nat) (f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C) (ε : Γ ⟶ ℝ_C) : Pred Γ :=
  existsₜ (X := Ob.nat)
    ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
     forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((m ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
       ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst))))))

private def approxMaxPredSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (m : Γ ⟶ Ob.nat) (f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C) (ε : Γ ⟶ ℝ_C) :
    (approxMaxPred m f ε ∘ σ) ≅ approxMaxPred (m ∘ σ) (f ∘ (σ ×ₘ Mor.id)) (ε ∘ σ) :=
  let m1 := σ ×ₘ Mor.id (X := Ob.nat); let m2 := m1 ×ₘ Mor.id (X := Ob.nat)
  let eqGamma2 : ((Mor.fst (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ ×ₜ Ob.nat) (Y := Ob.nat)) ∘ m2) ≅ (σ ∘ (Mor.fst ∘ Mor.fst)) :=
    Protop.Proof.ass Mor.fst Mor.fst m2 ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst m1 Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap σ Mor.id) Mor.fst ⟫
    Protop.Proof.ass σ Mor.fst Mor.fst
  let eqJ1 : ((Mor.snd (X := Γ) (Y := Ob.nat) ∘ Mor.fst) ∘ m2) ≅ (Mor.snd (X := Δ) (Y := Ob.nat) ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m2 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd m1 Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
  let eqJ : (Mor.snd (X := Γ ×ₜ Ob.nat) (Y := Ob.nat) ∘ m2) ≅ Mor.snd :=
    Proof.sndProdMap m1 Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqM2 : (((m ∘ Mor.fst) ∘ Mor.fst) ∘ m2) ≅ (((m ∘ σ) ∘ Mor.fst) ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass m Mor.fst Mor.fst) m2 ⟫ Protop.Proof.ass m (Mor.fst ∘ Mor.fst) m2 ⟫
    Proof.compCongR m eqGamma2 ⟫ Protop.Proof.sym (Protop.Proof.ass m σ (Mor.fst ∘ Mor.fst)) ⟫
    Protop.Proof.sym (Protop.Proof.ass (m ∘ σ) Mor.fst Mor.fst)
  let eqFJ : ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ m2) ≅ ((f ∘ m1) ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.ass f (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) m2 ⟫
    Proof.compCongR f (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd m2 ⟫
      Protop.Proof.pairCong eqGamma2 (eqJ ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.snd))) ⟫
    Proof.compCongR f (Protop.Proof.sym (Proof.prodMapPair σ Mor.id (Mor.fst ∘ Mor.fst) Mor.snd)) ⟫
    Protop.Proof.sym (Protop.Proof.ass f m1 (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd))
  let eqFJ1 : ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ m2) ≅ ((f ∘ m1) ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) :=
    Protop.Proof.ass f (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) m2 ⟫
    Proof.compCongR f (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) m2 ⟫
      Protop.Proof.pairCong eqGamma2 (eqJ1 ⟫ Protop.Proof.sym (Protop.Proof.leftId (Mor.snd ∘ Mor.fst)))) ⟫
    Proof.compCongR f (Protop.Proof.sym (Proof.prodMapPair σ Mor.id (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))) ⟫
    Protop.Proof.sym (Protop.Proof.ass f m1 (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)))
  let eqEps2 : ((ε ∘ (Mor.fst ∘ Mor.fst)) ∘ m2) ≅ ((ε ∘ σ) ∘ (Mor.fst ∘ Mor.fst)) :=
    Protop.Proof.ass ε (Mor.fst ∘ Mor.fst) m2 ⟫ Proof.compCongR ε eqGamma2 ⟫ Protop.Proof.sym (Protop.Proof.ass ε σ (Mor.fst ∘ Mor.fst))
  existsSubst σ _ ⟫ existsCong (andSubst m1 _ _ ⟫ andCong
    (natLeSubst m1 Mor.snd (m ∘ Mor.fst) ⟫ natLeCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId _)
      (Protop.Proof.ass m Mor.fst m1 ⟫ Proof.compCongR m (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass m σ Mor.fst)))
    (forallSubst m1 _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong (natLeSubst m2 _ _ ⟫ natLeCong eqJ eqM2)
      (realCLeSubst m2 _ _ ⟫ realCLeCong eqFJ (binComp realCAdd m2 _ _ ⟫ binCong realCAdd eqFJ1 eqEps2)))))

private def finiteApproxMaxBase {Γ : Ob} {θ : Pred Γ} (f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C) (ε : Γ ⟶ ℝ_C)
    (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ approxMaxPred natZeroT f ε :=
  let θ1 := (θ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (Mor.snd ≤ₙ (natZeroT (Γ := Γ) ∘ Mor.fst))
  let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hJ0 : θ1 ⊢ₜ (j =ₜ natZeroT) :=
    natLeAntisym (natLeEqR (entailsOfValid θ1 (eqOfProof (natZeroSubst Mor.fst))) (andElim2 _ _)) (natZeroLe θ1 j)
  let h0LeEps : θ1 ⊢ₜ (realCZeroT ≤c (ε ∘ Mor.fst)) :=
    realCLeOfLt (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst realCZeroT ε ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hε)))
  let hFLe : θ1 ⊢ₜ ((f ∘ Mor.pair Mor.fst j) ≤c ((f ∘ Mor.pair Mor.fst natZeroT) +c (ε ∘ Mor.fst))) :=
    let eqF := eqCong f (eqPairIntro (eqReflEntails θ1 Mor.fst) hJ0)
    realCLeEqL (eqSymm eqF)
      (predCong (realCLeCong (rAddZeroR_cong realCRingOps _) (Protop.Proof.refl _))
        (realCAddLeMono (realCLeRefl θ1 (f ∘ Mor.pair Mor.fst natZeroT)) h0LeEps))
  let hAll0 := forallIntro (impIntro hFLe)
  let σ0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ)); let m0 := σ0 ×ₘ Mor.id (X := Ob.nat)
  let eqBody0 : (((Mor.snd ≤ₙ (natZeroT ∘ Mor.fst)) ∧ₜ
      forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((natZeroT ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
        ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst)))))) ∘ σ0) ≅
      ((natZeroT ≤ₙ natZeroT) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (natZeroT ∘ Mor.fst)) ⇒ₜ
        ((f ∘ Mor.pair Mor.fst Mor.snd) ≤c ((f ∘ Mor.pair Mor.fst natZeroT) +c (ε ∘ Mor.fst))))) :=
    let eqG2 : ((Mor.fst ∘ Mor.fst) ∘ m0) ≅ Mor.fst :=
      Protop.Proof.ass Mor.fst Mor.fst m0 ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ0 Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.fst σ0 Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair1 Mor.id natZeroT) Mor.fst ⟫ Protop.Proof.leftId Mor.fst
    let eqJ12 : ((Mor.snd ∘ Mor.fst) ∘ m0) ≅ natZeroT :=
      Protop.Proof.ass Mor.snd Mor.fst m0 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ0 Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.snd σ0 Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair2 Mor.id natZeroT) Mor.fst ⟫ natZeroSubst Mor.fst
    let eqJ2 : (Mor.snd ∘ m0) ≅ Mor.snd := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let eqZ2 : (((natZeroT (Γ := Γ) ∘ Mor.fst) ∘ Mor.fst) ∘ m0) ≅ (natZeroT (Γ := Γ) ∘ Mor.fst) :=
      Proof.compCongL (Proof.compCongL (natZeroSubst (Mor.fst (X := Γ) (Y := Ob.nat))) (Mor.fst (X := Γ ×ₜ Ob.nat) (Y := Ob.nat)) ⟫ natZeroSubst _) m0 ⟫
      natZeroSubst m0 ⟫ Protop.Proof.sym (natZeroSubst (Mor.fst (X := Γ) (Y := Ob.nat)))
    andSubst σ0 _ _ ⟫ andCong
      (natLeSubst σ0 _ _ ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass natZeroT Mor.fst σ0 ⟫ natZeroSubst _))
      (forallSubst σ0 _ ⟫ forallCong (impSubst m0 _ _ ⟫ impCong
        (natLeSubst m0 _ _ ⟫ natLeCong eqJ2 eqZ2)
        (realCLeSubst m0 _ _ ⟫ realCLeCong
          (Protop.Proof.ass f (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) m0 ⟫ Proof.compCongR f (Protop.Proof.pairComp _ Mor.snd m0 ⟫ Protop.Proof.pairCong eqG2 eqJ2))
          (binComp realCAdd m0 _ _ ⟫ binCong realCAdd
            (Protop.Proof.ass f (Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) m0 ⟫ Proof.compCongR f (Protop.Proof.pairComp _ _ m0 ⟫ Protop.Proof.pairCong eqG2 eqJ12))
            (Protop.Proof.ass ε (Mor.fst ∘ Mor.fst) m0 ⟫ Proof.compCongR ε eqG2)))))
  existsIntroCtx natZeroT (predCong (Protop.Proof.sym eqBody0) (andIntro (natLeRefl θ natZeroT) hAll0))

private def finiteApproxMaxWitness {Γ : Ob} {n : Γ ⟶ Ob.nat} {f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C} {ε : Γ ⟶ ℝ_C}
    {ψ : Pred (Γ ×ₜ Ob.nat)} (w : (Γ ×ₜ Ob.nat) ⟶ Ob.nat) (hwLe : ψ ⊢ₜ (w ≤ₙ (natSucT n ∘ Mor.fst)))
    (hAllW : ψ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((natSucT n ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) +c ((ε ∘ Mor.fst) ∘ Mor.fst))))) :
    ψ ⊢ₜ ((approxMaxPred (natSucT n) f ε) ∘ Mor.fst) :=
  let Γ1 := Γ ×ₜ Ob.nat
  let σw := Mor.pair (Mor.id (X := Γ1)) w; let mw := σw ×ₘ Mor.id (X := Ob.nat)
  let eqFst1 : ((Mor.fst (X := Γ1) (Y := Ob.nat) ∘ Mor.fst (X := Γ1 ×ₜ Ob.nat) (Y := Ob.nat)) ∘ mw) ≅
      Mor.fst (X := Γ1) (Y := Ob.nat) :=
    Protop.Proof.ass Mor.fst Mor.fst mw ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σw Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst σw Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 _ w) Mor.fst ⟫
    Protop.Proof.leftId (Mor.fst (X := Γ1) (Y := Ob.nat))
  let eqW1 : ((Mor.snd (X := Γ1) (Y := Ob.nat) ∘ Mor.fst) ∘ mw) ≅ (w ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst mw ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σw Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σw Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ w) Mor.fst
  let eqJ : (Mor.snd (X := Γ1 ×ₜ Ob.nat) (Y := Ob.nat) ∘ mw) ≅ Mor.snd :=
    Proof.sndProdMap σw Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqN1W : (((natSucT n ∘ Mor.fst) ∘ Mor.fst) ∘ σw) ≅ (natSucT n ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass (natSucT n) Mor.fst Mor.fst) σw ⟫
    Protop.Proof.ass (natSucT n) (Mor.fst ∘ Mor.fst) σw ⟫
    Proof.compCongR (natSucT n) (Protop.Proof.ass Mor.fst Mor.fst σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ w) ⟫ Protop.Proof.rightId Mor.fst)
  let eqN2 : ((((natSucT n ∘ Mor.fst) ∘ Mor.fst) ∘ Mor.fst) ∘ mw) ≅ ((natSucT n ∘ Mor.fst) ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass (natSucT n ∘ Mor.fst) Mor.fst Mor.fst) mw ⟫
    Protop.Proof.ass (natSucT n ∘ Mor.fst) (Mor.fst ∘ Mor.fst) mw ⟫
    Proof.compCongR (natSucT n ∘ Mor.fst) eqFst1
  let eqGmw : (((Mor.fst (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ1) (Y := Ob.nat)) ∘ Mor.fst (X := Γ1 ×ₜ Ob.nat) (Y := Ob.nat)) ∘ mw) ≅
      (Mor.fst (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ1) (Y := Ob.nat)) :=
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) mw ⟫
    Protop.Proof.ass (Mor.fst (X := Γ) (Y := Ob.nat)) (Mor.fst ∘ Mor.fst) mw ⟫
    Proof.compCongR (Mor.fst (X := Γ) (Y := Ob.nat)) eqFst1
  let eqFH1 : (((f ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ mw) ≅
      (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
    Protop.Proof.ass (f ∘ (Mor.fst ×ₘ Mor.id)) _ mw ⟫
    Proof.compCongR (f ∘ (Mor.fst ×ₘ Mor.id)) (Protop.Proof.pairComp _ Mor.snd mw ⟫ Protop.Proof.pairCong eqFst1 eqJ) ⟫
    Protop.Proof.ass f (Mor.fst ×ₘ Mor.id) (Mor.pair (Mor.fst (X := Γ1) (Y := Ob.nat)) Mor.snd) ⟫
    Proof.compCongR f (Proof.prodMapPair (Mor.fst (X := Γ) (Y := Ob.nat)) Mor.id (Mor.fst (X := Γ1) (Y := Ob.nat)) Mor.snd ⟫
      Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.leftId Mor.snd))
  let eqFH2 : (((f ∘ (Mor.fst ×ₘ Mor.id)) ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ mw) ≅
      (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) :=
    Protop.Proof.ass (f ∘ (Mor.fst ×ₘ Mor.id)) _ mw ⟫
    Proof.compCongR (f ∘ (Mor.fst ×ₘ Mor.id)) (Protop.Proof.pairComp _ _ mw ⟫ Protop.Proof.pairCong eqFst1 eqW1) ⟫
    Protop.Proof.ass f (Mor.fst ×ₘ Mor.id) (Mor.pair (Mor.fst (X := Γ1) (Y := Ob.nat)) (w ∘ Mor.fst)) ⟫
    Proof.compCongR f (Proof.prodMapPair (Mor.fst (X := Γ) (Y := Ob.nat)) Mor.id (Mor.fst (X := Γ1) (Y := Ob.nat)) (w ∘ Mor.fst) ⟫
      Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.leftId (w ∘ Mor.fst)))
  let eqEpsW : (((ε ∘ Mor.fst) ∘ (Mor.fst ∘ Mor.fst)) ∘ mw) ≅ ((ε ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass (ε ∘ Mor.fst) (Mor.fst ∘ Mor.fst) mw ⟫
    Proof.compCongR (ε ∘ Mor.fst) eqFst1
  let _ := eqGmw
  let eqBody := andSubst σw _ _ ⟫ andCong
    (natLeSubst σw Mor.snd ((natSucT n ∘ Mor.fst) ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ w) eqN1W)
    (forallSubst σw _ ⟫ forallCong (impSubst mw _ _ ⟫ impCong (natLeSubst mw _ _ ⟫ natLeCong eqJ eqN2)
      (realCLeSubst mw _ _ ⟫ realCLeCong eqFH1 (binComp realCAdd mw _ _ ⟫ binCong realCAdd eqFH2 eqEpsW))))
  entailsCong (Protop.Proof.refl ψ) (Protop.Proof.sym (approxMaxPredSubst Mor.fst (natSucT n) f ε))
    (existsIntroCtx w (predCong (Protop.Proof.sym eqBody) (andIntro hwLe hAllW)))

private def finiteApproxMaxElimIH {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat} {f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C} {ε : Γ ⟶ ℝ_C}
    {ψ : Pred ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat)}
    (hSub : ψ ⊢ₜ (((θ ∘ Mor.fst) ∧ₜ ((Mor.snd ≤ₙ (n ∘ Mor.fst)) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((n ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst))))))) ∘ Mor.fst) ∧ₜ
      (Mor.snd ≤ₙ ((n ∘ Mor.fst) ∘ Mor.fst))) :
    ψ ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c ((ε ∘ Mor.fst) ∘ Mor.fst))) :=
  let Γ1 := Γ ×ₜ Ob.nat; let j₁ : Γ1 ⟶ Ob.nat := Mor.snd; let j : (Γ1 ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hFAll := entailsTrans hSub (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst (entailsTrans (andElim2 _ _) (andElim2 _ _)))))
  let σj := Mor.pair (Mor.id (X := Γ1 ×ₜ Ob.nat)) j
  let eqSubJ : ((((Mor.snd ≤ₙ ((n ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
      ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst))))) ∘ (Mor.fst ×ₘ Mor.id)) ∘ σj) ≅
      ((j ≤ₙ ((n ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
        ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) j) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (j₁ ∘ Mor.fst)) +c ((ε ∘ Mor.fst) ∘ Mor.fst)))) :=
    let eqMap : ((Mor.fst (X := Γ1) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ σj) ≅ Mor.id :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) σj ⟫ Proof.compCongR _ eqMap ⟫ Protop.Proof.rightId _ ⟫
    impCong (natLeCong (Protop.Proof.refl j) (Protop.Proof.refl _))
      (realCLeCong (Protop.Proof.refl _) (binCong realCAdd (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass ε Mor.fst Mor.fst))))
  impElim (entailsCong (Protop.Proof.refl ψ) eqSubJ (forallElim hFAll j)) (entailsTrans hSub (andElim2 _ _))

private def finiteApproxMaxStep {Γ : Ob} {θ : Pred Γ} (n : Γ ⟶ Ob.nat) (f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C) (ε : Γ ⟶ ℝ_C)
    (hε : θ ⊢ₜ (realCZeroT <c ε)) (hPrev : θ ⊢ₜ approxMaxPred n f ε) :
    θ ⊢ₜ approxMaxPred (natSucT n) f ε :=
  let Γ1 := Γ ×ₜ Ob.nat; let j₁ : Γ1 ⟶ Ob.nat := Mor.snd; let n1 := n ∘ Mor.fst (Y := Ob.nat); let ε1 := ε ∘ Mor.fst (Y := Ob.nat)
  let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j₁ ≤ₙ n1) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (n1 ∘ Mor.fst)) ⇒ₜ
    ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst))))))
  let valJ1 : Γ1 ⟶ ℝ_C := f ∘ Mor.pair Mor.fst j₁
  let valSuc : Γ1 ⟶ ℝ_C := f ∘ Mor.pair Mor.fst (natSucT n1)
  let hε1 : θ1 ⊢ₜ (realCZeroT <c ε1) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst realCZeroT ε ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hε))
  let hLtEps : θ1 ⊢ₜ (valJ1 <c (valJ1 +c ε1)) :=
    predCong (realCLtCong (rAddZeroR_cong realCRingOps valJ1) (Protop.Proof.refl _)) (realCAddLtMonoL valJ1 hε1)
  let hLoc := realCLtLocated valSuc hLtEps
  let mkAll (w : Γ1 ⟶ Ob.nat) {ψ : Pred Γ1}
      (hLeJ1 : (ψ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (Mor.snd ≤ₙ (n1 ∘ Mor.fst)) ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) +c (ε1 ∘ Mor.fst))))
      (hAtSuc : (ψ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (Mor.snd =ₜ natSucT (n1 ∘ Mor.fst)) ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) +c (ε1 ∘ Mor.fst)))) :
      ψ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((natSucT n ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
        ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) +c (ε1 ∘ Mor.fst)))) :=
    let j : (Γ1 ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let ψ1 := (ψ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (j ≤ₙ ((natSucT n ∘ Mor.fst) ∘ Mor.fst))
    let hDec := entailsOfValid ψ1 (natLeDecidable j (n1 ∘ Mor.fst))
    let hB1 := entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) hLeJ1
    let hB2 :=
      let hJLeSuc : (ψ1 ∧ₜ ¬ₜ (j ≤ₙ (n1 ∘ Mor.fst))) ⊢ₜ (j ≤ₙ natSucT (n1 ∘ Mor.fst)) :=
        natLeEqR (entailsOfValid _ (eqOfProof (Proof.compCongL (Protop.Proof.ass Mor.suc n Mor.fst) Mor.fst ⟫ Protop.Proof.ass Mor.suc n1 Mor.fst)))
          (entailsTrans (andElim1 _ _) (andElim2 _ _))
      entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (natLePredOfNotLe hJLeSuc (andElim2 _ _))) hAtSuc
    forallIntro (impIntro (orElimCtx hDec hB1 hB2))
  let hBranch1 : (θ1 ∧ₜ (valJ1 <c valSuc)) ⊢ₜ ((approxMaxPred (natSucT n) f ε) ∘ Mor.fst) :=
    let ψ1 := θ1 ∧ₜ (valJ1 <c valSuc)
    let w := natSucT n1
    let hJ1LtSuc : (ψ1 ∘ Mor.fst (Y := Ob.nat)) ⊢ₜ ((valJ1 ∘ Mor.fst) <c (valSuc ∘ Mor.fst)) :=
      entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst valJ1 valSuc) (entailsSubst Mor.fst (andElim2 _ _))
    let hLe1 : (ψ1 ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (n1 ∘ Mor.fst)) ⊢ₜ _ :=
      let η := (ψ1 ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (n1 ∘ Mor.fst))
      let hIHBound := finiteApproxMaxElimIH (andIntro (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _))) (andElim2 _ _))
      let hValSucLe : η ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (j₁ ∘ Mor.fst)) +c (ε1 ∘ Mor.fst) ≤c
          ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) +c (ε1 ∘ Mor.fst))) :=
        let eqVJ1 : (valJ1 ∘ Mor.fst) ≅ (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (j₁ ∘ Mor.fst)) :=
          Protop.Proof.ass f _ Mor.fst ⟫ Proof.compCongR f (Protop.Proof.pairComp Mor.fst j₁ Mor.fst)
        let eqVSuc : (valSuc ∘ Mor.fst) ≅ (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst)) :=
          Protop.Proof.ass f _ Mor.fst ⟫ Proof.compCongR f (Protop.Proof.pairComp Mor.fst w Mor.fst)
        realCAddLeMonoR (realCLeOfLt (predCong (realCLtCong eqVJ1 eqVSuc) (entailsTrans (andElim1 _ _) hJ1LtSuc))) (ε1 ∘ Mor.fst)
      realCLeTrans hIHBound hValSucLe
    let hAtSuc1 : (ψ1 ∘ Mor.fst) ∧ₜ (Mor.snd =ₜ natSucT (n1 ∘ Mor.fst)) ⊢ₜ _ :=
      let η := (ψ1 ∘ Mor.fst) ∧ₜ (Mor.snd =ₜ natSucT (n1 ∘ Mor.fst))
      let hEpsNN : η ⊢ₜ (realCZeroT ≤c (ε1 ∘ Mor.fst)) :=
        realCLeOfLt (entailsTrans (andElim1 _ _) (entailsTrans (entailsSubst Mor.fst (andElim1 _ _))
          (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst realCZeroT ε1 ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hε1))))
      let eqJ : η ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (w ∘ Mor.fst))) :=
        eqCong f (eqPairIntro (eqReflEntails η _) (eqTrans (andElim2 _ _) (entailsOfValid η (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc n1 Mor.fst))))))
      realCLeEqL (eqSymm eqJ) (predCong (realCLeCong (rAddZeroR_cong realCRingOps _) (Protop.Proof.refl _))
        (realCAddLeMono (realCLeRefl η _) hEpsNN))
    finiteApproxMaxWitness w (predCong (natLeCong (Protop.Proof.refl w) (Protop.Proof.sym (Protop.Proof.ass Mor.suc n Mor.fst))) (natLeRefl ψ1 w)) (mkAll w hLe1 hAtSuc1)
  let hBranch2 : (θ1 ∧ₜ (valSuc <c (valJ1 +c ε1))) ⊢ₜ ((approxMaxPred (natSucT n) f ε) ∘ Mor.fst) :=
    let ψ2 := θ1 ∧ₜ (valSuc <c (valJ1 +c ε1))
    let w := j₁
    let hLe2 : (ψ2 ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (n1 ∘ Mor.fst)) ⊢ₜ _ :=
      finiteApproxMaxElimIH (andIntro (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _))) (andElim2 _ _))
    let hAtSuc2 : (ψ2 ∘ Mor.fst) ∧ₜ (Mor.snd =ₜ natSucT (n1 ∘ Mor.fst)) ⊢ₜ _ :=
      let η := (ψ2 ∘ Mor.fst) ∧ₜ (Mor.snd =ₜ natSucT (n1 ∘ Mor.fst))
      let hSubLt := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst valSuc (valJ1 +c ε1) ⟫ realCLtCong
          (Protop.Proof.ass f _ Mor.fst ⟫ Proof.compCongR f (Protop.Proof.pairComp Mor.fst (natSucT n1) Mor.fst ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc n1 Mor.fst)))
          (binComp realCAdd Mor.fst valJ1 ε1 ⟫ binCong realCAdd (Protop.Proof.ass f _ Mor.fst ⟫ Proof.compCongR f (Protop.Proof.pairComp Mor.fst j₁ Mor.fst)) (Protop.Proof.refl _)))
        (entailsSubst Mor.fst (andElim2 _ _)))
      let eqJ : η ⊢ₜ ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (natSucT (n1 ∘ Mor.fst)))) :=
        eqCong f (eqPairIntro (eqReflEntails η _) (andElim2 _ _))
      realCLeEqL (eqSymm eqJ) (realCLeOfLt hSubLt)
    let hwLe2 : ψ2 ⊢ₜ (w ≤ₙ (natSucT n ∘ Mor.fst)) :=
      natLeEqR (entailsOfValid ψ2 (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc n Mor.fst))))
        (natLeTrans (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _))) (natLeSelfSuc ψ2 n1))
    finiteApproxMaxWitness w hwLe2 (mkAll w hLe2 hAtSuc2)
  existsElimCtx hPrev (orElimCtx hLoc hBranch1 hBranch2)

def finiteApproxMax {Γ : Ob} {θ : Pred Γ} (m : Γ ⟶ Ob.nat)
    (f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C) (ε : Γ ⟶ ℝ_C) (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ approxMaxPred m f ε :=
  let Γ1 := Γ ×ₜ Ob.nat; let n : Γ1 ⟶ Ob.nat := Mor.snd
  let φ : Pred Γ1 := approxMaxPred n (f ∘ (Mor.fst ×ₘ Mor.id)) (ε ∘ Mor.fst)
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
    let σ0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
    let eqPi0 : ((Mor.fst ×ₘ Mor.id) ∘ (σ0 ×ₘ Mor.id (X := Ob.nat))) ≅ Mor.id :=
      Protop.Proof.sym (Proof.prodMapComp Mor.fst σ0 Mor.id Mor.id) ⟫
      prodMapCong (Protop.Proof.pair1 _ _) (Protop.Proof.leftId _) ⟫ Proof.prodMapId _ _
    let eqF : ((f ∘ (Mor.fst ×ₘ Mor.id)) ∘ (σ0 ×ₘ Mor.id)) ≅ f := Protop.Proof.ass f _ _ ⟫ Proof.compCongR f eqPi0 ⟫ Protop.Proof.rightId f
    let eqE : ((ε ∘ Mor.fst) ∘ σ0) ≅ ε := Protop.Proof.ass ε Mor.fst σ0 ⟫ Proof.compCongR ε (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId ε
    let eqPhi0 : (φ ∘ σ0) ≅ approxMaxPred natZeroT f ε :=
      approxMaxPredSubst σ0 n _ _ ⟫
      existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ _) Mor.fst))
        (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.compCongL (Protop.Proof.pair2 _ _) Mor.fst) Mor.fst))
          (realCLeCong (Proof.compCongL eqF _) (binCong realCAdd (Proof.compCongL eqF _) (Proof.compCongL eqE (Mor.fst ∘ Mor.fst)))))))
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqPhi0) (finiteApproxMaxBase f ε hε)
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σs := Mor.id (X := Γ) ×ₘ Mor.suc
    let θs := (θ ∘ Mor.fst) ∧ₜ φ
    let eqPiS : ((Mor.fst ×ₘ Mor.id) ∘ (σs ×ₘ Mor.id (X := Ob.nat))) ≅ (Mor.fst ×ₘ Mor.id) :=
      Protop.Proof.sym (Proof.prodMapComp Mor.fst σs Mor.id Mor.id) ⟫
      prodMapCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Protop.Proof.leftId Mor.id)
    let eqF : ((f ∘ (Mor.fst ×ₘ Mor.id)) ∘ (σs ×ₘ Mor.id)) ≅ (f ∘ (Mor.fst ×ₘ Mor.id)) := Protop.Proof.ass f _ _ ⟫ Proof.compCongR f eqPiS
    let eqE : ((ε ∘ Mor.fst) ∘ σs) ≅ (ε ∘ Mor.fst) := Protop.Proof.ass ε Mor.fst σs ⟫ Proof.compCongR ε (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let eqPhiS : (φ ∘ σs) ≅ approxMaxPred (natSucT n) (f ∘ (Mor.fst ×ₘ Mor.id)) (ε ∘ Mor.fst) :=
      approxMaxPredSubst σs n _ _ ⟫
      existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst))
        (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst) Mor.fst))
          (realCLeCong (Proof.compCongL eqF _) (binCong realCAdd (Proof.compCongL eqF _) (Proof.compCongL eqE (Mor.fst ∘ Mor.fst)))))))
    let hεS : θs ⊢ₜ (realCZeroT <c (ε ∘ Mor.fst)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst realCZeroT ε ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hε))
    entailsCong (Protop.Proof.refl θs) (Protop.Proof.sym eqPhiS) (finiteApproxMaxStep n (f ∘ (Mor.fst ×ₘ Mor.id)) (ε ∘ Mor.fst) hεS (andElim2 _ _))
  let σm := Mor.pair (Mor.id (X := Γ)) m
  let eqPiM : ((Mor.fst ×ₘ Mor.id) ∘ (σm ×ₘ Mor.id (X := Ob.nat))) ≅ Mor.id :=
    Protop.Proof.sym (Proof.prodMapComp Mor.fst σm Mor.id Mor.id) ⟫
    prodMapCong (Protop.Proof.pair1 _ _) (Protop.Proof.leftId _) ⟫ Proof.prodMapId _ _
  let eqF : ((f ∘ (Mor.fst ×ₘ Mor.id)) ∘ (σm ×ₘ Mor.id)) ≅ f := Protop.Proof.ass f _ _ ⟫ Proof.compCongR f eqPiM ⟫ Protop.Proof.rightId f
  let eqE : ((ε ∘ Mor.fst) ∘ σm) ≅ ε := Protop.Proof.ass ε Mor.fst σm ⟫ Proof.compCongR ε (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId ε
  let eqPhiM : (φ ∘ σm) ≅ approxMaxPred m f ε :=
    approxMaxPredSubst σm n _ _ ⟫
    existsCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 _ m) Mor.fst))
      (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Proof.compCongL (Protop.Proof.pair2 _ m) Mor.fst) Mor.fst))
        (realCLeCong (Proof.compCongL eqF _) (binCong realCAdd (Proof.compCongL eqF _) (Proof.compCongL eqE (Mor.fst ∘ Mor.fst)))))))
  entailsCong (Protop.Proof.ass θ Mor.fst σm ⟫ Proof.compCongR θ (Protop.Proof.pair1 _ m) ⟫ Protop.Proof.rightId θ) eqPhiM (entailsSubst σm (natInd φ hz hs))

def finiteTransition {Γ : Ob} {θ : Pred Γ} (P Q : Pred (Γ ×ₜ Ob.nat)) (M : Γ ⟶ Ob.nat)
    (hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (M ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)))
    (h0 : θ ⊢ₜ ¬ₜ (Q ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))))
    (hM : θ ⊢ₜ (Q ∘ Mor.pair Mor.id M)) :
    θ ⊢ₜ existsₜ (X := Ob.nat) (((Mor.snd <ₙ (M ∘ Mor.fst)) ∧ₜ P) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT Mor.snd))) :=
  let Γ1 := Γ ×ₜ Ob.nat; let k : Γ1 ⟶ Ob.nat := Mor.snd
  let π := Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
  let P1 := P ∘ π; let Q1 := Q ∘ π
  let resPred (k0 : Γ1 ⟶ Ob.nat) : Pred Γ1 :=
    existsₜ (X := Ob.nat) (((Mor.snd <ₙ (k0 ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd)))
  let φ : Pred Γ1 := ((k ≤ₙ (M ∘ Mor.fst)) ∧ₜ (Q ∘ Mor.pair Mor.fst k)) ⇒ₜ resPred k
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
    let σ0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
    let eqQ0 : ((Q ∘ Mor.pair Mor.fst k) ∘ σ0) ≅ (Q ∘ σ0) :=
      Protop.Proof.ass Q (Mor.pair Mor.fst k) σ0 ⟫ Proof.compCongR Q (Protop.Proof.pairComp Mor.fst k σ0 ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _))
    let eqPhi0 : (φ ∘ σ0) ≅ (((natZeroT ≤ₙ M) ∧ₜ (Q ∘ σ0)) ⇒ₜ (resPred k ∘ σ0)) :=
      impSubst σ0 _ _ ⟫ impCong
        (andSubst σ0 _ _ ⟫ andCong
          (natLeSubst σ0 k (M ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass M Mor.fst σ0 ⟫ Proof.compCongR M (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId M))
          eqQ0)
        (Protop.Proof.refl _)
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqPhi0)
      (impIntro (notElim (entailsTrans (andElim1 _ _) h0) (entailsTrans (andElim2 _ _) (andElim2 _ _)) (resPred k ∘ σ0)))
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σs := Mor.id (X := Γ) ×ₘ Mor.suc
    let eqQSuc : ((Q ∘ Mor.pair Mor.fst k) ∘ σs) ≅ (Q ∘ Mor.pair Mor.fst (natSucT k)) :=
      Protop.Proof.ass Q _ σs ⟫ Proof.compCongR Q (Protop.Proof.pairComp Mor.fst k σs ⟫ Protop.Proof.pairCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Proof.sndProdMap Mor.id Mor.suc))
    let eqPiS : (π ∘ (σs ×ₘ Mor.id (X := Ob.nat))) ≅ π :=
      Protop.Proof.sym (Proof.prodMapComp Mor.fst σs Mor.id Mor.id) ⟫
      prodMapCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Protop.Proof.leftId Mor.id)
    let eqResSuc : (resPred k ∘ σs) ≅ resPred (natSucT k) :=
      let ms := σs ×ₘ Mor.id (X := Ob.nat)
      existsSubst σs _ ⟫ existsCong (andSubst ms _ _ ⟫ andCong
        (andSubst ms _ _ ⟫ andCong
          (natLtSubst ms Mor.snd (k ∘ Mor.fst) ⟫ natLtCong (Proof.sndProdMap σs Mor.id ⟫ Protop.Proof.leftId _)
            (Protop.Proof.ass k Mor.fst ms ⟫ Proof.compCongR k (Proof.fstProdMap σs Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass k σs Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst))
          (Protop.Proof.ass P π ms ⟫ Proof.compCongR P eqPiS))
        (Protop.Proof.ass Q1 _ ms ⟫ Proof.compCongR Q1 (Protop.Proof.pairComp Mor.fst (natSucT Mor.snd) ms ⟫
          Protop.Proof.pairCong (Proof.fstProdMap σs Mor.id) (Protop.Proof.ass Mor.suc Mor.snd ms ⟫ Proof.compCongR Mor.suc (Proof.sndProdMap σs Mor.id ⟫ Protop.Proof.leftId _)) ⟫
          Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.leftId (natSucT Mor.snd))) ⟫
          Protop.Proof.sym (Proof.prodMapPair σs Mor.id Mor.fst (natSucT Mor.snd))) ⟫
          Protop.Proof.sym (Protop.Proof.ass Q1 ms _) ⟫
          Proof.compCongL (Protop.Proof.ass Q π ms ⟫ Proof.compCongR Q eqPiS) _))
    let eqPhiS : (φ ∘ σs) ≅ (((natSucT k ≤ₙ (M ∘ Mor.fst)) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT k))) ⇒ₜ resPred (natSucT k)) :=
      impSubst σs _ _ ⟫ impCong
        (andSubst σs _ _ ⟫ andCong
          (natLeSubst σs k (M ∘ Mor.fst) ⟫ natLeCong (Proof.sndProdMap Mor.id Mor.suc)
            (Protop.Proof.ass M Mor.fst σs ⟫ Proof.compCongR M (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)))
          eqQSuc)
        eqResSuc
    let θs := ((θ ∘ Mor.fst) ∧ₜ φ) ∧ₜ ((natSucT k ≤ₙ (M ∘ Mor.fst)) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT k)))
    let hKLeM : θs ⊢ₜ (k ≤ₙ (M ∘ Mor.fst)) := natLeTrans (natLeSelfSuc θs k) (entailsTrans (andElim2 _ _) (andElim1 _ _))
    let hCovInst := forallElim (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _)
      (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hCover)))) k
    let σk := Mor.pair (Mor.id (X := Γ1)) k
    let eqCovK : ((((Mor.snd ≤ₙ (M ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)) ∘ (Mor.fst ×ₘ Mor.id)) ∘ σk) ≅ ((k ≤ₙ (M ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)) :=
      Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) σk ⟫
      Proof.compCongR _ (Proof.prodMapPair Mor.fst Mor.id Mor.id k ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId k) ⟫ Proof.pairEta) ⟫
      Protop.Proof.rightId _
    let hPQ : θs ⊢ₜ (P ∨ₜ Q) := impElim (entailsCong (Protop.Proof.refl θs) eqCovK hCovInst) hKLeM
    let hLeft : (θs ∧ₜ P) ⊢ₜ resPred (natSucT k) :=
      let eqP : (P1 ∘ Mor.pair Mor.id k) ≅ P :=
        Protop.Proof.ass P π σk ⟫ Proof.compCongR P (Proof.prodMapPair Mor.fst Mor.id Mor.id k ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId k) ⟫ Proof.pairEta) ⟫ Protop.Proof.rightId P
      let eqQ : ((Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd)) ∘ σk) ≅ (Q ∘ Mor.pair Mor.fst (natSucT k)) :=
        Protop.Proof.ass Q1 _ σk ⟫ Proof.compCongR Q1 (Protop.Proof.pairComp Mor.fst (natSucT Mor.snd) σk ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 _ k) (Protop.Proof.ass Mor.suc Mor.snd σk ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ k))) ⟫
        Protop.Proof.ass Q π _ ⟫ Proof.compCongR Q (Proof.prodMapPair Mor.fst Mor.id (Mor.id (X := Γ1)) (natSucT k) ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId (natSucT k)))
      let eqResK : ((((Mor.snd <ₙ (natSucT k ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd))) ∘ σk) ≅
          (((k <ₙ natSucT k) ∧ₜ P) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT k))) :=
        andSubst σk _ _ ⟫ andCong
          (andSubst σk _ P1 ⟫ andCong
            (natLtSubst σk Mor.snd (natSucT k ∘ Mor.fst) ⟫ natLtCong (Protop.Proof.pair2 _ k) (Protop.Proof.ass (natSucT k) Mor.fst σk ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ k) ⟫ Protop.Proof.rightId _))
            eqP)
          eqQ
      existsIntroCtx k (predCong (Protop.Proof.sym eqResK)
        (andIntro (andIntro (natLtSelfSuc _ k) (andElim2 _ _)) (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim2 _ _)))))
    let hRight : (θs ∧ₜ Q) ⊢ₜ resPred (natSucT k) :=
      let hQPair : (θs ∧ₜ Q) ⊢ₜ (Q ∘ Mor.pair Mor.fst k) :=
        entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (Proof.compCongR Q Proof.pairEta ⟫ Protop.Proof.rightId Q)) (andElim2 _ _)
      let hExPrev : (θs ∧ₜ Q) ⊢ₜ resPred k :=
        impElim (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _)))
          (andIntro (entailsTrans (andElim1 _ _) hKLeM) hQPair)
      existsElimCtx hExPrev
        (let η := ((θs ∧ₜ Q) ∘ Mor.fst (Y := Ob.nat)) ∧ₜ (((Mor.snd <ₙ (k ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd)))
         let n := Mor.snd (X := Γ1) (Y := Ob.nat)
         let hNLeSuc : η ⊢ₜ (n <ₙ (natSucT k ∘ Mor.fst)) :=
           natLtOfLtOfLe (entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim1 _ _)))
             (natLeEqR (entailsOfValid η (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc k Mor.fst)))) (natLeSelfSuc η (k ∘ Mor.fst)))
         let eqPairSelf : ((((Mor.snd <ₙ (natSucT k ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd))) ∘ Mor.pair Mor.fst n) ≅
             (((n <ₙ (natSucT k ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd))) :=
           Proof.compCongR (((Mor.snd <ₙ (natSucT k ∘ Mor.fst)) ∧ₜ P1) ∧ₜ (Q1 ∘ Mor.pair Mor.fst (natSucT Mor.snd))) Proof.pairEta ⟫ Protop.Proof.rightId _
         existsIntroCtxAt Mor.fst n (predCong (Protop.Proof.sym eqPairSelf)
           (andIntro (andIntro hNLeSuc (entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _))))
             (entailsTrans (andElim2 _ _) (andElim2 _ _)))))
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqPhiS) (impIntro (orElimCtx hPQ hLeft hRight))
  let σm := Mor.pair (Mor.id (X := Γ)) M
  let eqPiM : (π ∘ (σm ×ₘ Mor.id (X := Ob.nat))) ≅ Mor.id :=
    Protop.Proof.sym (Proof.prodMapComp Mor.fst σm Mor.id Mor.id) ⟫
    prodMapCong (Protop.Proof.pair1 _ _) (Protop.Proof.leftId _) ⟫ Proof.prodMapId _ _
  let eqQPairM : ((Q ∘ Mor.pair Mor.fst k) ∘ σm) ≅ (Q ∘ σm) :=
    Protop.Proof.ass Q _ σm ⟫ Proof.compCongR Q (Protop.Proof.pairComp Mor.fst k σm ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _))
  let eqResM : (resPred k ∘ σm) ≅ existsₜ (X := Ob.nat) (((Mor.snd <ₙ (M ∘ Mor.fst)) ∧ₜ P) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT Mor.snd))) :=
    let mm := σm ×ₘ Mor.id (X := Ob.nat)
    existsSubst σm _ ⟫ existsCong (andSubst mm _ _ ⟫ andCong
      (andSubst mm _ _ ⟫ andCong
        (natLtSubst mm Mor.snd (k ∘ Mor.fst) ⟫ natLtCong (Proof.sndProdMap σm Mor.id ⟫ Protop.Proof.leftId _)
          (Protop.Proof.ass k Mor.fst mm ⟫ Proof.compCongR k (Proof.fstProdMap σm Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass k σm Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ M) Mor.fst))
        (Protop.Proof.ass P π mm ⟫ Proof.compCongR P eqPiM ⟫ Protop.Proof.rightId P))
      (Protop.Proof.ass Q1 _ mm ⟫ Proof.compCongR Q1 (Protop.Proof.pairComp Mor.fst (natSucT Mor.snd) mm ⟫
        Protop.Proof.pairCong (Proof.fstProdMap σm Mor.id) (Protop.Proof.ass Mor.suc Mor.snd mm ⟫ Proof.compCongR Mor.suc (Proof.sndProdMap σm Mor.id ⟫ Protop.Proof.leftId _)) ⟫
        Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.leftId (natSucT Mor.snd))) ⟫
        Protop.Proof.sym (Proof.prodMapPair σm Mor.id Mor.fst (natSucT Mor.snd))) ⟫
        Protop.Proof.sym (Protop.Proof.ass Q1 mm _) ⟫
        Proof.compCongL (Protop.Proof.ass Q π mm ⟫ Proof.compCongR Q eqPiM ⟫ Protop.Proof.rightId Q) _))
  let eqPhiM : (φ ∘ σm) ≅ (((M ≤ₙ M) ∧ₜ (Q ∘ σm)) ⇒ₜ existsₜ (X := Ob.nat) (((Mor.snd <ₙ (M ∘ Mor.fst)) ∧ₜ P) ∧ₜ (Q ∘ Mor.pair Mor.fst (natSucT Mor.snd)))) :=
    impSubst σm _ _ ⟫ impCong
      (andSubst σm _ _ ⟫ andCong
        (natLeSubst σm k (M ∘ Mor.fst) ⟫ natLeCong (Protop.Proof.pair2 _ M) (Protop.Proof.ass M Mor.fst σm ⟫ Proof.compCongR M (Protop.Proof.pair1 _ M) ⟫ Protop.Proof.rightId M))
        eqQPairM)
      eqResM
  let hIndM := entailsCong (Protop.Proof.ass θ Mor.fst σm ⟫ Proof.compCongR θ (Protop.Proof.pair1 _ M) ⟫ Protop.Proof.rightId θ) eqPhiM (entailsSubst σm (natInd φ hz hs))
  impElim hIndM (andIntro (natLeRefl θ M) hM)

theorem finiteScans_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {P Q : Pred (Γ ×ₜ Ob.nat)} {m : Γ ⟶ Ob.nat}
      {hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q))},
      P.isPure = Bool.true → Q.isPure = Bool.true → m.isPure = Bool.true → hCover.isPure = Bool.true →
      (finiteCotransScan P Q m hCover).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {m : Γ ⟶ Ob.nat} {f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C} {ε : Γ ⟶ ℝ_C}
      {hε : θ ⊢ₜ (realCZeroT <c ε)},
      m.isPure = Bool.true → f.isPure = Bool.true → hε.isPure = Bool.true →
      (finiteApproxMax m f ε hε).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {P Q : Pred (Γ ×ₜ Ob.nat)} {M : Γ ⟶ Ob.nat}
      {hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (M ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q))}
      {h0 : θ ⊢ₜ ¬ₜ (Q ∘ Mor.pair Mor.id (natZeroT (Γ := Γ)))} {hM : θ ⊢ₜ (Q ∘ Mor.pair Mor.id M)},
      P.isPure = Bool.true → Q.isPure = Bool.true → M.isPure = Bool.true →
      hCover.isPure = Bool.true → h0.isPure = Bool.true → hM.isPure = Bool.true →
      (finiteTransition P Q M hCover h0 hM).isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCRingOps_isPure; have _ := realCOrderTransfers_isPure
  have _ := @realCLtLocated_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLeRefl_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCAddLeMono_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @realCEqTransports_isPure
  have _ := @natLeDecidable_isPure; have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure; have _ := @natNotLeToLt_isPure
  have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLtSelfSuc_isPure
  have _ := @natLtOfLtOfLe_isPure; have _ := @natInd_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := @prodMapCong_isPure; have _ := @eqSubstPredMap_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ θ P Q m hCover hP hQ hm hC
    have _ := entails_ant_isPure hC; have _ := hP; have _ := hQ; have _ := hm
    dsimp only [finiteCotransScan, finiteCotransScanStep, finiteCotransScanBase, natLePredOfNotLe, covScanPred, covScanPredSubst]
    prove_pure
  · intro Γ θ m f ε hε hm hf hhε
    have _ := entails_ant_isPure hhε; have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhε))
    have _ := hm; have _ := hf
    dsimp only [finiteApproxMax, finiteApproxMaxStep, finiteApproxMaxBase, finiteApproxMaxWitness, finiteApproxMaxElimIH, natLePredOfNotLe, approxMaxPred, approxMaxPredSubst]
    prove_pure
  · intro Γ θ P Q M hCover h0 hM hP hQ hMP hC hh0 hhM
    have _ := entails_ant_isPure hC; have _ := hP; have _ := hQ; have _ := hMP; have _ := hh0; have _ := hhM
    dsimp only [finiteTransition]
    prove_pure

-- ============================================================
-- 3B. Kneser local scan and initial radius selection
-- ============================================================

private def ratPow2InvSucLt {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratPow2InvT (natSucT n) <ᵣ ratPow2InvT n) :=
  let x := ratPow2InvT (natSucT n)
  predCong (ratLtCong (ratAddZeroR_cong x) (ratPow2InvHalf_cong n))
    (ratAddLtMonoR x (ratPow2InvPos θ (natSucT n)))

private def polyTermShrinkLe {Γ : Ob} {θ : Pred Γ} (q : Γ ⟶ ComplexSeq) (j e b τ : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (polyTerm q j (realCPow2Scale e (b +ₙ τ)) ≤c polyTerm q j (realCPow2Scale e b)) :=
  let hCoeffLe : θ ⊢ₜ (realCOfRat (ratPow2InvT (τ *ₙ natSucT j)) ≤c realCOneT) :=
    predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym realCOne_eq_ofRat))
      (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvLeOne θ (τ *ₙ natSucT j)))
  let hMul := realCMulLeMonoR hCoeffLe (polyTermNonneg θ q j (realCPow2ScaleNonneg θ e b))
  let eqRHS := realCPoly1 (polyTerm q j (realCPow2Scale e b)) (.mul .one (.atom 0)) (.atom 0) rfl
  predCong (realCLeCong (Protop.Proof.sym (polyTermShrink q j e b τ)) eqRHS) hMul

private def polyTermShrinkDom {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (k₁ j e b : Γ ⟶ Ob.nat)
    (hk₁ : θ ⊢ₜ (k₁ <ₙ j))
    (hDom : θ ⊢ₜ (polyTerm q j (realCPow2Scale e b) ≤c (realCOfNat (natPow2T (ftaR d')) *c polyTerm q k₁ (realCPow2Scale e b)))) :
    θ ⊢ₜ (polyTerm q j (realCPow2Scale e (b +ₙ ftaTau d')) ≤c
      (realCOfRat (ratPow2InvT (ftaG d')) *c polyTerm q k₁ (realCPow2Scale e (b +ₙ ftaTau d')))) :=
  let τ := ftaTau d'; let b' := b +ₙ τ
  let eq1L := binCong add (natNumSucc_cong 0) (Protop.Proof.refl (natSucT k₁)) ⟫
    addSucL_cong natZeroT (natSucT k₁) ⟫ Proof.compCongR Mor.suc (addZeroL_cong (natSucT k₁))
  let eq1R := binCong add (natNumSucc_cong 0) (Protop.Proof.refl j) ⟫
    addSucL_cong natZeroT j ⟫ Proof.compCongR Mor.suc (addZeroL_cong j)
  let hSucSuc : θ ⊢ₜ (natSucT (natSucT k₁) ≤ₙ natSucT j) :=
    predCong (natLeCong eq1L eq1R) (natAddLeMono (natLeRefl θ (natNumT 1)) hk₁)
  let hMulExp : θ ⊢ₜ (((τ *ₙ natSucT k₁) +ₙ τ) ≤ₙ (τ *ₙ natSucT j)) :=
    predCong (natLeCong (mulSucR_cong τ (natSucT k₁)) (Protop.Proof.refl _)) (natMulLeMono (natLeRefl θ τ) hSucSuc)
  let eqTauAdd : (((τ *ₙ natSucT k₁) +ₙ ftaG d') +ₙ ftaR d') ≅ ((τ *ₙ natSucT k₁) +ₙ τ) :=
    binCong add (Protop.Proof.refl _) (Protop.Proof.refl _) ⟫
    natPoly3 (τ *ₙ natSucT k₁) (ftaG d') (ftaR d')
      (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 2) (.atom 1))) rfl ⟫
    binCong add (Protop.Proof.refl _) (Protop.Proof.sym (ftaTau_eq_R_add_G d'))
  let A := ratPow2InvT (τ *ₙ natSucT k₁); let B := ratPow2InvT (ftaG d'); let C := ratPow2InvT (ftaR d')
  let eqInvRHS : ratPow2InvT (((τ *ₙ natSucT k₁) +ₙ ftaG d') +ₙ ftaR d') ≅ (A *ᵣ (B *ᵣ C)) :=
    Protop.Proof.sym (ratPow2InvAdd_cong _ _) ⟫
    binCong ratMul (Protop.Proof.sym (ratPow2InvAdd_cong _ _)) (Protop.Proof.refl C) ⟫
    rMulAssoc_cong ratRingOps A B C
  let hRatLe := ratPow2InvAnti (predCong (natLeCong (Protop.Proof.sym eqTauAdd) (Protop.Proof.refl _)) hMulExp)
  let cA := realCOfRat A; let cB := realCOfRat B; let cC := realCOfRat C
  let hRatLe2 : θ ⊢ₜ (ratPow2InvT (τ *ₙ natSucT j) ≤ᵣ (A *ᵣ (B *ᵣ C))) :=
    predCong (ratLeCong (Protop.Proof.refl _) eqInvRHS) hRatLe
  let hRealInv : θ ⊢ₜ (realCOfRat (ratPow2InvT (τ *ₙ natSucT j)) ≤c (cA *c (cB *c cC))) :=
    predCong (realCLeCong (Protop.Proof.refl _)
      (Protop.Proof.sym (realCOfRatMul_cong _ _) ⟫ binCong realCMul (Protop.Proof.refl cA) (Protop.Proof.sym (realCOfRatMul_cong B C))))
      (iffValidBwd (realCOfRatLeIff _ _) hRatLe2)
  let hInvJNN : θ ⊢ₜ (realCZeroT ≤c realCOfRat (ratPow2InvT (τ *ₙ natSucT j))) :=
    realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ (τ *ₙ natSucT j))))
  let T_k := polyTerm q k₁ (realCPow2Scale e b); let T_k' := polyTerm q k₁ (realCPow2Scale e b')
  let cD := realCOfNat (natPow2T (ftaR d'))
  let hMul := realCMulLeMono hInvJNN (polyTermNonneg θ q j (realCPow2ScaleNonneg θ e b)) hRealInv hDom
  let eqStep1 : ((cA *c (cB *c cC)) *c (cD *c T_k)) ≅ (cB *c (cC *c (cA *c (cD *c T_k)))) :=
    realCPoly4 cA cB cC (cD *c T_k)
      (.mul (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.atom 3))
      (.mul (.atom 1) (.mul (.atom 2) (.mul (.atom 0) (.atom 3)))) rfl
  let eqStep2 : (cA *c (cD *c T_k)) ≅ (cD *c T_k') :=
    realCPoly3 cA cD T_k (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl ⟫
    binCong realCMul (Protop.Proof.refl cD) (Protop.Proof.sym (polyTermShrink q k₁ e b τ))
  let eqStep3 : (cC *c (cD *c T_k')) ≅ T_k' :=
    realCPoly3 cC cD T_k' (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
    binCong realCMul (realCPow2MulInv (ftaR d')) (Protop.Proof.refl T_k') ⟫
    realCPoly1 T_k' (.mul .one (.atom 0)) (.atom 0) rfl
  let eqRHS : ((cA *c (cB *c cC)) *c (cD *c T_k)) ≅ (cB *c T_k') :=
    eqStep1 ⟫ binCong realCMul (Protop.Proof.refl cB) (binCong realCMul (Protop.Proof.refl cC) eqStep2 ⟫ eqStep3)
  predCong (realCLeCong (Protop.Proof.sym (polyTermShrink q j e b τ)) eqRHS) hMul

private theorem polyTermShrinkHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}, θ.isPure = Bool.true → n.isPure = Bool.true →
      (ratPow2InvSucLt θ n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ComplexSeq} {j e b τ : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → q.isPure = Bool.true → j.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → τ.isPure = Bool.true → (polyTermShrinkLe (θ := θ) q j e b τ).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {k₁ j e b : Γ ⟶ Ob.nat}
      {hk₁ : θ ⊢ₜ (k₁ <ₙ j)}
      {hDom : θ ⊢ₜ (polyTerm q j (realCPow2Scale e b) ≤c (realCOfNat (natPow2T (ftaR d')) *c polyTerm q k₁ (realCPow2Scale e b)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → k₁.isPure = Bool.true → j.isPure = Bool.true →
      e.isPure = Bool.true → b.isPure = Bool.true → hk₁.isPure = Bool.true → hDom.isPure = Bool.true →
      (polyTermShrinkDom d' q k₁ j e b hk₁ hDom).isPure = Bool.true) := by
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  have _ := ratRingOps_isPure; have _ := ratMul_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @ratPow2InvLeOne_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @rMulAssoc_cong_isPure; have _ := realCOb_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := realCMul_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := realCRingOps_isPure
  have _ := @realCOne_eq_ofRat_isPure; have _ := @realCZero_eq_ofRat_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatMul_cong_isPure
  have _ := realCOrderTransfers_isPure; have _ := @realCLeOfLt_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := @realCPoly4_isPure
  have _ := @realCPow2MulInv_isPure; have _ := @realCPow2Scale_isPure; have _ := @realCPow2ScaleNonneg_isPure
  have _ := @polyTerm_isPure; have _ := polyTermLaws_isPure
  have _ := ftaExps_isPure; have _ := ftaBounds_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @addSucL_cong_isPure; have _ := @addZeroL_cong_isPure
  have _ := @natAddLeMono_isPure; have _ := @natLeRefl_isPure; have _ := @natMulLeMono_isPure
  have _ := @mulSucR_cong_isPure; have _ := @natPoly3_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ θ n hθ hn; prove_pure
  · intro Γ θ q j e b τ hθ hq hj he hb hτ; prove_pure
  · intro Γ θ d' q k₁ j e b hk₁ hDom hd hq hk hj he hb h1 h2
    have _ := entails_ant_isPure h1; prove_pure

private def polyScanSmallB0 {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))) :
    θ ⊢ₜ existsₜ (X := Ob.nat) (forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
      (polyTerm ((q ∘ Mor.fst) ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (Mor.snd ∘ Mor.fst)) <c
        realCHalfT (realCHalfT (complexAbs (cAt ((q ∘ Mor.fst) ∘ Mor.fst) natZeroT)))))) :=
  let a0 := complexAbs (cAt q natZeroT)
  let hExP := realCLowerPow2Inv (realCHalfPos (realCHalfPos h0))
  existsElimCtx hExP (
    let Γ1 := Γ ×ₜ Ob.nat; let p : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat); let a1 := complexAbs (cAt q1 natZeroT)
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ (realCOfRat (ratPow2InvT p) <c (realCHalfT (realCHalfT a0) ∘ Mor.fst))
    let eqQ1 : (realCHalfT (realCHalfT a0) ∘ Mor.fst) ≅ realCHalfT (realCHalfT a1) :=
      realCHalfSubst Mor.fst (realCHalfT a0) ⟫ realCHalfCong (realCHalfSubst Mor.fst a0 ⟫
        realCHalfCong (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
    let M1 := polyAbsSum d1 (cShift q1) realCOneT
    existsElimCtx (realCUpperNat θ1 M1) (
      let Γ2 := Γ1 ×ₜ Ob.nat; let L : Γ2 ⟶ Ob.nat := Mor.snd
      let p2 := p ∘ Mor.fst (Y := Ob.nat); let d2 := d1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat)
      let a2 := complexAbs (cAt q2 natZeroT); let M2 := polyAbsSum d2 (cShift q2) realCOneT
      let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ ((M1 ∘ Mor.fst) <c realCOfNat L)
      let b2 := p2 +ₙ L
      let hAll : θ2 ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d2 ∘ Mor.fst)) ⇒ₜ
          (polyTerm (q2 ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b2 ∘ Mor.fst)) <c (realCHalfT (realCHalfT a2) ∘ Mor.fst))) :=
        let Γ3 := Γ2 ×ₜ Ob.nat; let j : Γ3 ⟶ Ob.nat := Mor.snd
        let p3 := p2 ∘ Mor.fst (Y := Ob.nat); let L3 := L ∘ Mor.fst (Y := Ob.nat)
        let d3 := d2 ∘ Mor.fst (Y := Ob.nat); let q3 := q2 ∘ Mor.fst (Y := Ob.nat)
        let b3 := b2 ∘ Mor.fst (Y := Ob.nat); let a3 := complexAbs (cAt q3 natZeroT); let M3 := polyAbsSum d3 (cShift q3) realCOneT
        let θ3 : Pred Γ3 := (θ2 ∘ Mor.fst) ∧ₜ (j ≤ₙ (d2 ∘ Mor.fst))
        let r3 := realCPow2Scale natZeroT b3
        let eqM2 : (M1 ∘ Mor.fst) ≅ M2 :=
          polyAbsSumSubst Mor.fst d1 (cShift q1) realCOneT ⟫ polyAbsSumCong (Protop.Proof.refl d2) (cShiftSubst Mor.fst q1) (realCOneSubst Mor.fst)
        let eqM3 : (M2 ∘ Mor.fst) ≅ M3 :=
          polyAbsSumSubst Mor.fst d2 (cShift q2) realCOneT ⟫ polyAbsSumCong (Protop.Proof.refl d3) (cShiftSubst Mor.fst q2) (realCOneSubst Mor.fst)
        let hM3LtPow : θ3 ⊢ₜ (M3 <c realCOfNat (natPow2T L3)) :=
          let hM3LtL3 : θ3 ⊢ₜ (M3 <c realCOfNat L3) :=
            entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
              (realCLtSubst Mor.fst (M1 ∘ Mor.fst) (realCOfNat L) ⟫ realCLtCong (Proof.compCongL eqM2 Mor.fst ⟫ eqM3) (realCOfNatSubst Mor.fst L))
              (entailsSubst Mor.fst (andElim2 _ _)))
          let hL3LtPow := iffValidBwd (realCOfNatLtIff L3 (natPow2T L3)) (natLtOfLtOfLe (natLtSelfSuc θ3 L3) (pow2GeSucc θ3 L3))
          realCLtTrans hM3LtL3 hL3LtPow
        let eqQ3 : ((realCHalfT (realCHalfT a1) ∘ Mor.fst) ∘ Mor.fst) ≅ realCHalfT (realCHalfT a3) :=
          Proof.compCongL (realCHalfSubst Mor.fst (realCHalfT a1) ⟫ realCHalfCong (realCHalfSubst Mor.fst a1 ⟫
            realCHalfCong (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q1 natZeroT ⟫ cAtCong (Protop.Proof.refl q2) (natZeroSubst Mor.fst))))) Mor.fst ⟫
          realCHalfSubst Mor.fst (realCHalfT a2) ⟫ realCHalfCong (realCHalfSubst Mor.fst a2 ⟫
            realCHalfCong (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q2 natZeroT ⟫ cAtCong (Protop.Proof.refl q3) (natZeroSubst Mor.fst))))
        let hPLtQ1 : θ1 ⊢ₜ (realCOfRat (ratPow2InvT p) <c realCHalfT (realCHalfT a1)) :=
          predCong (realCLtCong (Protop.Proof.refl _) eqQ1) (andElim2 _ _)
        let hPLtQ2 : θ2 ⊢ₜ (realCOfRat (ratPow2InvT p2) <c (realCHalfT (realCHalfT a1) ∘ Mor.fst)) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst p)) (Protop.Proof.refl _))
            (entailsSubst Mor.fst hPLtQ1))
        let hPLtQ3 : θ3 ⊢ₜ (realCOfRat (ratPow2InvT p3) <c realCHalfT (realCHalfT a3)) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst p2)) eqQ3)
            (entailsSubst Mor.fst hPLtQ2))
        let eqOneScale : (realCOneT (Γ := Γ3)) ≅ realCPow2Scale natZeroT natZeroT :=
          Protop.Proof.sym (realCPow2ScaleZeroR natZeroT ⟫ realCOfNatCong pow2Zero_cong ⟫ realCOfNatOne_cong)
        let eqOnePow : (realCOneT (Γ := Γ3)) ≅ realCPow realCOneT j :=
          eqOneScale ⟫ realCPow2ScaleCong (Protop.Proof.sym (mulZeroL_cong j)) (Protop.Proof.sym (mulZeroL_cong j)) ⟫
          Protop.Proof.sym (realCPow2ScalePow natZeroT natZeroT j) ⟫ realCPowCong (Protop.Proof.sym eqOneScale) (Protop.Proof.refl j)
        let hTerm1 : θ3 ⊢ₜ (complexAbs (cAt (cShift q3) j) ≤c M3) :=
          predCong (realCLeCong (binCong realCMul (Protop.Proof.refl _) (Protop.Proof.sym eqOnePow) ⟫
            realCPoly1 (complexAbs (cAt (cShift q3) j)) (.mul (.atom 0) .one) (.atom 0) rfl) (Protop.Proof.refl M3))
            (polyAbsSumTermLe d3 j (cShift q3) realCOneT (realCLeOfLt (realCZeroLtOne θ3)) (andElim2 _ _))
        let eqPowR0 : realCPow r3 j ≅ realCOfRat (ratPow2InvT (b3 *ₙ j)) :=
          realCPow2ScalePow natZeroT b3 j ⟫ realCPow2ScaleCong (mulZeroL_cong j) (Protop.Proof.refl _) ⟫ realCPow2ScaleZeroL (b3 *ₙ j)
        let hPowRLe1 : θ3 ⊢ₜ (realCPow r3 j ≤c realCOneT) :=
          predCong (realCLeCong (Protop.Proof.sym eqPowR0) (Protop.Proof.sym realCOne_eq_ofRat))
            (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvLeOne θ3 (b3 *ₙ j)))
        let hTermR : θ3 ⊢ₜ ((complexAbs (cAt (cShift q3) j) *c realCPow r3 j) ≤c M3) :=
          realCLeTrans (predCong (realCLeCong (Protop.Proof.refl _) (realCPoly1 (complexAbs (cAt (cShift q3) j)) (.mul (.atom 0) .one) (.atom 0) rfl))
            (realCMulLeMonoL (complexAbsNonneg θ3 (cAt (cShift q3) j)) hPowRLe1)) hTerm1
        let hPolyLeRM : θ3 ⊢ₜ (polyTerm q3 j r3 ≤c (r3 *c M3)) :=
          let eqT : polyTerm q3 j r3 ≅ (r3 *c (complexAbs (cAt (cShift q3) j) *c realCPow r3 j)) :=
            binCong realCMul (Protop.Proof.refl _) (realCPowSuc r3 j) ⟫
            realCPoly3 (complexAbs (cAt (cShift q3) j)) r3 (realCPow r3 j)
              (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl
          predCong (realCLeCong (Protop.Proof.sym eqT) (Protop.Proof.refl _))
            (realCMulLeMonoL (realCLeOfLt (realCPow2ScalePos θ3 natZeroT b3)) hTermR)
        let eqR3Split : r3 ≅ (realCOfRat (ratPow2InvT p3) *c realCOfRat (ratPow2InvT L3)) :=
          realCPow2ScaleZeroL b3 ⟫
          Proof.compCongR realCOfRatMor (ratPow2InvCong (binComp add Mor.fst p2 L) ⟫ Protop.Proof.sym (ratPow2InvAdd_cong p3 L3)) ⟫
          Protop.Proof.sym (realCOfRatMul_cong (ratPow2InvT p3) (ratPow2InvT L3))
        let hPosP3 : θ3 ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT p3)) :=
          predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _)) (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ3 p3))
        let hPosL3 : θ3 ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT L3)) :=
          predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _)) (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ3 L3))
        let hRM3LtP3 : θ3 ⊢ₜ ((r3 *c M3) <c realCOfRat (ratPow2InvT p3)) :=
          let h1 := realCMulLtMonoL hPosP3 (realCMulLtMonoL hPosL3 hM3LtPow)
          let eqL : (r3 *c M3) ≅ (realCOfRat (ratPow2InvT p3) *c (realCOfRat (ratPow2InvT L3) *c M3)) :=
            binCong realCMul eqR3Split (Protop.Proof.refl M3) ⟫
            realCPoly3 (realCOfRat (ratPow2InvT p3)) (realCOfRat (ratPow2InvT L3)) M3
              (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
          let eqR : (realCOfRat (ratPow2InvT p3) *c (realCOfRat (ratPow2InvT L3) *c realCOfNat (natPow2T L3))) ≅ realCOfRat (ratPow2InvT p3) :=
            binCong realCMul (Protop.Proof.refl _) (rMulComm_cong realCRingOps _ _ ⟫ realCPow2MulInv L3) ⟫
            realCPoly1 (realCOfRat (ratPow2InvT p3)) (.mul (.atom 0) .one) (.atom 0) rfl
          predCong (realCLtCong (Protop.Proof.sym eqL) eqR) h1
        let hGoalJ : θ3 ⊢ₜ (polyTerm q3 j r3 <c realCHalfT (realCHalfT a3)) :=
          realCLtTrans (realCLtOfLeOfLt hPolyLeRM hRM3LtP3) hPLtQ3
        let eqOut : ((polyTerm (q2 ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b2 ∘ Mor.fst))) <c (realCHalfT (realCHalfT a2) ∘ Mor.fst)) ≅
            (polyTerm q3 j r3 <c realCHalfT (realCHalfT a3)) :=
          realCLtCong (Protop.Proof.refl _)
            (realCHalfSubst Mor.fst (realCHalfT a2) ⟫ realCHalfCong (realCHalfSubst Mor.fst a2 ⟫
              realCHalfCong (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q2 natZeroT ⟫ cAtCong (Protop.Proof.refl q3) (natZeroSubst Mor.fst)))))
        forallIntro (impIntro (predCong (Protop.Proof.sym eqOut) hGoalJ))
      let σ2 : Γ2 ⟶ Γ := Mor.fst ∘ Mor.fst
      let targetBody : Pred (Γ ×ₜ Ob.nat) :=
        forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
          (polyTerm ((q ∘ Mor.fst) ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (Mor.snd ∘ Mor.fst)) <c
            realCHalfT (realCHalfT (complexAbs (cAt ((q ∘ Mor.fst) ∘ Mor.fst) natZeroT)))))
      let σp := Mor.pair σ2 b2; let mp := σp ×ₘ Mor.id (X := Ob.nat)
      let eqFstP : ((Mor.fst (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ ×ₜ Ob.nat) (Y := Ob.nat)) ∘ mp) ≅
          (Mor.fst (X := Γ) (Y := Ob.nat) ∘ (Mor.fst (X := Γ1) (Y := Ob.nat) ∘ Mor.fst (X := Γ2) (Y := Ob.nat))) :=
        Protop.Proof.ass Mor.fst Mor.fst mp ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σp Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.fst σp Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 σ2 b2) Mor.fst ⟫
        Protop.Proof.ass Mor.fst Mor.fst Mor.fst
      let eqDOut : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ mp) ≅ (d2 ∘ Mor.fst) :=
        Proof.compCongL (Protop.Proof.ass d' Mor.fst Mor.fst) mp ⟫ Protop.Proof.ass d' _ mp ⟫ Proof.compCongR d' eqFstP ⟫
        Protop.Proof.sym (Protop.Proof.ass d' Mor.fst _) ⟫ Protop.Proof.sym (Protop.Proof.ass d1 Mor.fst Mor.fst)
      let eqQOut : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ mp) ≅ (q2 ∘ Mor.fst) :=
        Proof.compCongL (Protop.Proof.ass q Mor.fst Mor.fst) mp ⟫ Protop.Proof.ass q _ mp ⟫ Proof.compCongR q eqFstP ⟫
        Protop.Proof.sym (Protop.Proof.ass q Mor.fst _) ⟫ Protop.Proof.sym (Protop.Proof.ass q1 Mor.fst Mor.fst)
      let eqBOut : ((Mor.snd (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ ×ₜ Ob.nat) (Y := Ob.nat)) ∘ mp) ≅ (b2 ∘ Mor.fst) :=
        Protop.Proof.ass Mor.snd Mor.fst mp ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σp Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd σp Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 σ2 b2) Mor.fst
      let eqJOut : (Mor.snd ∘ mp) ≅ Mor.snd := Proof.sndProdMap σp Mor.id ⟫ Protop.Proof.leftId Mor.snd
      let eqA2Out : (complexAbs (cAt (q2 ∘ Mor.fst) natZeroT)) ≅ (complexAbs (cAt q2 natZeroT) ∘ Mor.fst) :=
        Protop.Proof.sym (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q2 natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst Mor.fst)))
      let eqTargetSub : (targetBody ∘ σp) ≅
          forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d2 ∘ Mor.fst)) ⇒ₜ
            (polyTerm (q2 ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b2 ∘ Mor.fst)) <c (realCHalfT (realCHalfT a2) ∘ Mor.fst))) :=
        forallSubst σp _ ⟫ forallCong (impSubst mp _ _ ⟫ impCong
          (natLeSubst mp _ _ ⟫ natLeCong eqJOut eqDOut)
          (realCLtSubst mp _ _ ⟫ realCLtCong
            (polyTermSubst mp _ _ _ ⟫ polyTermCong eqQOut eqJOut
              (realCPow2ScaleSubst mp natZeroT (Mor.snd ∘ Mor.fst) ⟫ realCPow2ScaleCong (natZeroSubst mp) eqBOut))
            (realCHalfSubst mp _ ⟫ realCHalfCong (realCHalfSubst mp _ ⟫ realCHalfCong (complexAbsSubst mp _ ⟫
              complexAbsCong (cAtSubst mp _ natZeroT ⟫ cAtCong eqQOut (natZeroSubst mp)))) ⟫
             realCHalfCong (realCHalfCong eqA2Out ⟫ Protop.Proof.sym (realCHalfSubst Mor.fst a2)) ⟫ Protop.Proof.sym (realCHalfSubst Mor.fst (realCHalfT a2)))))
      let eqExSub : ((existsₜ targetBody ∘ Mor.fst) ∘ Mor.fst) ≅ (existsₜ targetBody ∘ σ2) :=
        Protop.Proof.ass (existsₜ targetBody) Mor.fst Mor.fst
      predCong (Protop.Proof.sym eqExSub) (existsIntroCtxAt σ2 b2 (predCong (Protop.Proof.sym eqTargetSub) hAll))))

private theorem polyScanSmallB0_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
    {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
    (hd : d'.isPure = Bool.true) (hq : q.isPure = Bool.true) (hh0 : h0.isPure = Bool.true) :
    (polyScanSmallB0 d' q h0).isPure = Bool.true := by
  have _ := entails_ant_isPure hh0; have _ := hd; have _ := hq
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; have _ := realCHalfMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := polyAbsSumMor_isPure; have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := realCPowMor_isPure
  have _ := realCHalfLaws_isPure; have _ := @realCHalfPos_isPure; have _ := @realCLowerPow2Inv_isPure
  have _ := @realCUpperNat_isPure; have _ := @complexAbsSubst_isPure; have ⟨hAS, hAC⟩ := cAtLaws_isPure
  have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCOneSubst_isPure; have ⟨hPS, hPC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hPS; have _ := @hPC
  have _ := @polyAbsSumNonneg_isPure; have _ := @polyAbsSumTermLe_isPure
  have _ := @realCOfNatLtIff_isPure; have _ := @realCOfNatSubst_isPure; have _ := @realCOfNatCong_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatSubst_isPure; have _ := @realCOfRatMul_cong_isPure
  have _ := @realCOne_eq_ofRat_isPure; have _ := @realCZero_eq_ofRat_isPure
  have _ := @natLtSelfSuc_isPure; have _ := @natLtOfLtOfLe_isPure; have _ := @pow2GeSucc_isPure; have _ := @pow2Zero_cong_isPure
  have _ := @mulZeroL_cong_isPure; have _ := fun {Δ : Ob} (hΔ : Δ.isPure = Bool.true) => (realCOfNatZeroOne_cong_isPure hΔ).2
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure
  have _ := @rMulComm_cong_isPure; have _ := realCRingOps_isPure; have _ := realCOrderTransfers_isPure
  have _ := @realCLeOfLt_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtTrans_isPure
  have _ := @complexAbsNonneg_isPure; have _ := realCPowLaws_isPure; have _ := @realCPow2ScalePos_isPure
  have _ := realCPow2ScaleAlg_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure; have _ := @realCPow2MulInv_isPure
  have _ := polyTermLaws_isPure; have _ := @ratPow2InvLeOne_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @realCZeroLtOne_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  dsimp only [polyScanSmallB0, realCHalfSubst, realCHalfCong, cShiftSubst]; prove_pure

private def polyScanLargeE {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b₀ : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))) :
    θ ⊢ₜ existsₜ (X := Ob.nat)
      (realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))) <c
        polyTerm (q ∘ Mor.fst) (d' ∘ Mor.fst) (realCPow2Scale Mor.snd (b₀ ∘ Mor.fst))) :=
  let hExU := realCLowerPow2Inv hLead
  existsElimCtx hExU (
    let Γ1 := Γ ×ₜ Ob.nat; let u : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat); let b1 := b₀ ∘ Mor.fst (Y := Ob.nat)
    let a1 := complexAbs (cAt q1 natZeroT)
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ (realCOfRat (ratPow2InvT u) <c (complexAbs (cAt (cShift q) d') ∘ Mor.fst))
    let eqA1 : (complexAbs (cAt q natZeroT) ∘ Mor.fst) ≅ a1 :=
      complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))
    let h0_1 : θ1 ⊢ₜ (realCZeroT <c a1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) eqA1) (entailsSubst Mor.fst h0))
    existsElimCtx (realCUpperNat θ1 a1) (
      let Γ2 := Γ1 ×ₜ Ob.nat; let v : Γ2 ⟶ Ob.nat := Mor.snd
      let d2 := d1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat); let b2 := b1 ∘ Mor.fst (Y := Ob.nat)
      let u2 := u ∘ Mor.fst (Y := Ob.nat); let a2 := complexAbs (cAt q2 natZeroT)
      let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ ((a1 ∘ Mor.fst) <c realCOfNat v)
      let eqA2 : (a1 ∘ Mor.fst) ≅ a2 :=
        complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q1 natZeroT ⟫ cAtCong (Protop.Proof.refl q2) (natZeroSubst Mor.fst))
      let h0_2 : θ2 ⊢ₜ (realCZeroT <c a2) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) eqA2) (entailsSubst Mor.fst h0_1))
      let eqLead2 : ((complexAbs (cAt (cShift q) d') ∘ Mor.fst) ∘ Mor.fst) ≅ complexAbs (cAt (cShift q2) d2) :=
        Proof.compCongL (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst _ _ ⟫ cAtCong (cShiftSubst Mor.fst q) (Protop.Proof.refl _))) Mor.fst ⟫
        complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst _ _ ⟫ cAtCong (cShiftSubst Mor.fst q1) (Protop.Proof.refl _))
      let hULtLead : θ2 ⊢ₜ (realCOfRat (ratPow2InvT u2) <c complexAbs (cAt (cShift q2) d2)) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst u)) eqLead2)
          (entailsSubst Mor.fst (andElim2 _ _)))
      let hA2LtPow : θ2 ⊢ₜ (a2 <c realCOfNat (natPow2T v)) :=
        realCLtTrans (predCong (realCLtCong eqA2 (Protop.Proof.refl _)) (andElim2 _ _))
          (iffValidBwd (realCOfNatLtIff v (natPow2T v)) (natLtOfLtOfLe (natLtSelfSuc θ2 v) (pow2GeSucc θ2 v)))
      let w2 := u2 +ₙ v; let E2 := w2 +ₙ b2; let rE := realCPow2Scale E2 b2
      let eqRE1 : rE ≅ realCOfNat (natPow2T w2) := realCPow2ScaleCancelAddL w2 b2
      let eqRE2 : rE ≅ (realCOfNat (natPow2T u2) *c realCOfNat (natPow2T v)) :=
        eqRE1 ⟫ realCOfNatCong (pow2Add_cong u2 v) ⟫ Protop.Proof.sym (realCOfNatMul_cong _ _)
      let qA := realCHalfT (realCHalfT a2); let hA := realCHalfT a2
      let hQLtA : θ2 ⊢ₜ (qA <c a2) :=
        let hQLtH := predCong (realCLtCong (rAddZeroR_cong realCRingOps qA) (realCHalfAddHalf hA))
          (realCAddLtMonoL qA (realCHalfPos (realCHalfPos h0_2)))
        let hHLeA := predCong (realCLeCong (rAddZeroR_cong realCRingOps hA) (realCHalfAddHalf a2))
          (realCAddLeMonoL hA (realCLeOfLt (realCHalfPos h0_2)))
        realCLtOfLtOfLe hQLtH hHLeA
      let eqPowV : (realCOfRat (ratPow2InvT u2) *c rE) ≅ realCOfNat (natPow2T v) :=
        binCong realCMul (Protop.Proof.refl _) eqRE2 ⟫
        realCPoly3 (realCOfRat (ratPow2InvT u2)) (realCOfNat (natPow2T u2)) (realCOfNat (natPow2T v))
          (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
        binCong realCMul (realCPow2MulInv u2) (Protop.Proof.refl _) ⟫
        realCPoly1 (realCOfNat (natPow2T v)) (.mul .one (.atom 0)) (.atom 0) rfl
      let hQLtLeadRE : θ2 ⊢ₜ (qA <c (complexAbs (cAt (cShift q2) d2) *c rE)) :=
        realCLtTrans (realCLtTrans hQLtA (predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqPowV)) hA2LtPow))
          (realCMulLtMonoR hULtLead (realCPow2ScalePos θ2 E2 b2))
      let hPowGe1 : θ2 ⊢ₜ (realCOneT ≤c realCPow rE d2) :=
        let h1LeN : θ2 ⊢ₜ (natNumT 1 ≤ₙ natPow2T (w2 *ₙ d2)) :=
          predCong (natLeCong (Protop.Proof.sym (natNumSucc_cong 0)) (Protop.Proof.refl _)) (pow2Pos θ2 (w2 *ₙ d2))
        predCong (realCLeCong realCOfNatOne_cong (Protop.Proof.sym (realCPowCong eqRE1 (Protop.Proof.refl d2) ⟫ realCOfNatPow2Pow w2 d2)))
          (iffValidBwd (realCOfNatLeIff _ _) h1LeN)
      let hRLePowSuc : θ2 ⊢ₜ (rE ≤c realCPow rE (natSucT d2)) :=
        predCong (realCLeCong (realCPoly1 rE (.mul (.atom 0) .one) (.atom 0) rfl) (Protop.Proof.sym (realCPowSuc rE d2)))
          (realCMulLeMonoL (realCLeOfLt (realCPow2ScalePos θ2 E2 b2)) hPowGe1)
      let hGoal2 : θ2 ⊢ₜ (qA <c polyTerm q2 d2 rE) :=
        realCLtOfLtOfLe hQLtLeadRE (realCMulLeMonoL (complexAbsNonneg θ2 (cAt (cShift q2) d2)) hRLePowSuc)
      let σ2 : Γ2 ⟶ Γ := Mor.fst ∘ Mor.fst; let m2 := Mor.pair σ2 E2
      let eqQOut : ((q ∘ Mor.fst) ∘ m2) ≅ q2 :=
        Protop.Proof.ass q Mor.fst m2 ⟫ Proof.compCongR q (Protop.Proof.pair1 σ2 E2) ⟫
        Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
      let eqDOut : ((d' ∘ Mor.fst) ∘ m2) ≅ d2 :=
        Protop.Proof.ass d' Mor.fst m2 ⟫ Proof.compCongR d' (Protop.Proof.pair1 σ2 E2) ⟫
        Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)
      let eqBOut : ((b₀ ∘ Mor.fst) ∘ m2) ≅ b2 :=
        Protop.Proof.ass b₀ Mor.fst m2 ⟫ Proof.compCongR b₀ (Protop.Proof.pair1 σ2 E2) ⟫
        Protop.Proof.sym (Protop.Proof.ass b₀ Mor.fst Mor.fst)
      let target : Pred (Γ ×ₜ Ob.nat) :=
        realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))) <c
          polyTerm (q ∘ Mor.fst) (d' ∘ Mor.fst) (realCPow2Scale Mor.snd (b₀ ∘ Mor.fst))
      let eqTarget : (target ∘ m2) ≅ (qA <c polyTerm q2 d2 rE) :=
        realCLtSubst m2 _ _ ⟫ realCLtCong
          (realCHalfSubst m2 _ ⟫ realCHalfCong (realCHalfSubst m2 _ ⟫ realCHalfCong
            (complexAbsSubst m2 _ ⟫ complexAbsCong (cAtSubst m2 _ natZeroT ⟫ cAtCong eqQOut (natZeroSubst m2)))))
          (polyTermSubst m2 _ _ _ ⟫ polyTermCong eqQOut eqDOut
            (realCPow2ScaleSubst m2 Mor.snd (b₀ ∘ Mor.fst) ⟫ realCPow2ScaleCong (Protop.Proof.pair2 σ2 E2) eqBOut))
      let eqExSub : ((existsₜ target ∘ Mor.fst) ∘ Mor.fst) ≅ (existsₜ target ∘ σ2) :=
        Protop.Proof.ass (existsₜ target) Mor.fst Mor.fst
      predCong (Protop.Proof.sym eqExSub) (existsIntroCtxAt σ2 E2 (predCong (Protop.Proof.sym eqTarget) hGoal2))))

private theorem polyScanLargeE_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b₀ : Γ ⟶ Ob.nat}
    {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
    {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))}
    (hd : d'.isPure = Bool.true) (hq : q.isPure = Bool.true) (hb : b₀.isPure = Bool.true)
    (hh0 : h0.isPure = Bool.true) (hhL : hLead.isPure = Bool.true) :
    (polyScanLargeE d' q b₀ h0 hLead).isPure = Bool.true := by
  have _ := entails_ant_isPure hh0; have _ := hd; have _ := hq; have _ := hb
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; have _ := realCHalfMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := realCPowMor_isPure
  have _ := realCHalfLaws_isPure; have _ := @realCHalfPos_isPure; have _ := @realCHalfAddHalf_isPure
  have _ := @realCLowerPow2Inv_isPure; have _ := @realCUpperNat_isPure; have _ := @complexAbsSubst_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @natZeroSubst_isPure; have _ := @realCZeroSubst_isPure; have _ := @realCOfNatLtIff_isPure
  have _ := @realCOfNatLeIff_isPure; have _ := @realCOfNatMul_cong_isPure; have _ := @realCOfNatPow2Pow_isPure
  have _ := fun {Δ : Ob} (hΔ : Δ.isPure = Bool.true) => (realCOfNatZeroOne_cong_isPure hΔ).2
  have _ := @realCOfNatCong_isPure; have _ := @natLtSelfSuc_isPure
  have _ := @natLtOfLtOfLe_isPure; have _ := @pow2GeSucc_isPure; have _ := @pow2Pos_isPure
  have _ := @pow2Add_cong_isPure; have _ := @natNumSucc_cong_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure
  have _ := realCOrderTransfers_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := @realCLtTrans_isPure; have _ := @complexAbsNonneg_isPure; have _ := realCPowLaws_isPure
  have _ := @realCPow2ScalePos_isPure; have _ := realCPow2ScaleAlg_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure; have _ := @realCPow2MulInv_isPure
  have _ := polyTermLaws_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @realCOfRatSubst_isPure; have _ := @realCAddLeMonoLR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := realCRingOps_isPure
  have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  dsimp only [polyScanLargeE, realCHalfSubst, realCHalfCong, cShiftSubst]; prove_pure

private def scanInitPred {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) : Pred Γ :=
  let e₀ : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd
  let b₀ : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
  let k₀ : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
  let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst; let a1 := complexAbs (cAt q1 natZeroT)
  let r0 := realCPow2Scale e₀ b₀
  existsₜ (X := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
    (((k₀ ≤ₙ d1) ∧ₜ ((realCOfRat (ratPow2InvT (ftaG d1)) *c a1) <c polyTerm q1 k₀ r0)) ∧ₜ
     forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ
       (polyTerm (q1 ∘ Mor.fst) Mor.snd (r0 ∘ Mor.fst) ≤c realCHalfT (a1 ∘ Mor.fst))))

private def scanInitPredSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) :
    (scanInitPred d' q ∘ σ) ≅ scanInitPred (d' ∘ σ) (q ∘ σ) :=
  let m1 := σ ×ₘ Mor.id (X := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat); let m2 := m1 ×ₘ Mor.id (X := Ob.nat)
  let e₀ : (Δ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd
  let b₀ : (Δ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
  let k₀ : (Δ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
  let eqE : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ m1) ≅ e₀ :=
    Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m1 ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m1 ⟫
      Proof.compCongR Mor.fst (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  let eqB : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ m1) ≅ b₀ :=
    Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m1 ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m1 ⟫
      Proof.compCongR Mor.fst (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  let eqK : ((Mor.snd ∘ Mor.snd) ∘ m1) ≅ k₀ :=
    Protop.Proof.ass Mor.snd Mor.snd m1 ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
  let eqD1 : ((d' ∘ Mor.fst) ∘ m1) ≅ ((d' ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass d' Mor.fst m1 ⟫ Proof.compCongR d' (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' σ Mor.fst)
  let eqQ1 : ((q ∘ Mor.fst) ∘ m1) ≅ ((q ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass q Mor.fst m1 ⟫ Proof.compCongR q (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q σ Mor.fst)
  let eqA1 : (complexAbs (cAt (q ∘ Mor.fst) natZeroT) ∘ m1) ≅ complexAbs (cAt ((q ∘ σ) ∘ Mor.fst) natZeroT) :=
    complexAbsSubst m1 _ ⟫ complexAbsCong (cAtSubst m1 _ natZeroT ⟫ cAtCong eqQ1 (natZeroSubst m1))
  let eqR0 : (realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ m1) ≅ realCPow2Scale e₀ b₀ :=
    realCPow2ScaleSubst m1 _ _ ⟫ realCPow2ScaleCong eqE eqB
  let eqD2 : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ m2) ≅ (((d' ∘ σ) ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst m2 ⟫ Proof.compCongR (d' ∘ Mor.fst) (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (d' ∘ Mor.fst) m1 Mor.fst) ⟫ Proof.compCongL eqD1 Mor.fst
  let eqQ2 : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ m2) ≅ (((q ∘ σ) ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass (q ∘ Mor.fst) Mor.fst m2 ⟫ Proof.compCongR (q ∘ Mor.fst) (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (q ∘ Mor.fst) m1 Mor.fst) ⟫ Proof.compCongL eqQ1 Mor.fst
  let eqR2 : ((realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ Mor.fst) ∘ m2) ≅ (realCPow2Scale e₀ b₀ ∘ Mor.fst) :=
    Protop.Proof.ass _ Mor.fst m2 ⟫ Proof.compCongR _ (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass _ m1 Mor.fst) ⟫ Proof.compCongL eqR0 Mor.fst
  let eqA2 : ((complexAbs (cAt (q ∘ Mor.fst) natZeroT) ∘ Mor.fst) ∘ m2) ≅ (complexAbs (cAt ((q ∘ σ) ∘ Mor.fst) natZeroT) ∘ Mor.fst) :=
    Protop.Proof.ass _ Mor.fst m2 ⟫ Proof.compCongR _ (Proof.fstProdMap m1 Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass _ m1 Mor.fst) ⟫ Proof.compCongL eqA1 Mor.fst
  let eqJ2 : (Mor.snd ∘ m2) ≅ Mor.snd := Proof.sndProdMap m1 Mor.id ⟫ Protop.Proof.leftId Mor.snd
  existsSubst σ _ ⟫ existsCong (andSubst m1 _ _ ⟫ andCong
    (andSubst m1 _ _ ⟫ andCong
      (natLeSubst m1 _ _ ⟫ natLeCong eqK eqD1)
      (realCLtSubst m1 _ _ ⟫ realCLtCong
        (binComp realCMul m1 _ _ ⟫ binCong realCMul (realCOfRatSubst m1 _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m1 _ ⟫ ratPow2InvCong (ftaGSubst m1 _ ⟫ ftaGCong eqD1))) eqA1)
        (polyTermSubst m1 _ _ _ ⟫ polyTermCong eqQ1 eqK eqR0)))
    (forallSubst m1 _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong
      (natLeSubst m2 _ _ ⟫ natLeCong eqJ2 eqD2)
      (realCLeSubst m2 _ _ ⟫ realCLeCong
        (polyTermSubst m2 _ _ _ ⟫ polyTermCong eqQ2 eqJ2 eqR2)
        (realCHalfSubst m2 _ ⟫ realCHalfCong eqA2)))))

private def polyScanInitCover {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e b : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))) :
    θ ⊢ₜ
      (forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
         (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ Mor.fst) (b ∘ Mor.fst)) <c
           realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))) ∨ₜ
       existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ
         (realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))) <c
           polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ Mor.fst) (b ∘ Mor.fst))))) :=
  let q1 := q ∘ Mor.fst (Y := Ob.nat); let e1 := e ∘ Mor.fst (Y := Ob.nat); let b1 := b ∘ Mor.fst (Y := Ob.nat)
  let a1 := complexAbs (cAt q1 natZeroT)
  let Pj : Pred (Γ ×ₜ Ob.nat) :=
    polyTerm q1 Mor.snd (realCPow2Scale e1 b1) <c realCHalfT a1
  let Qj : Pred (Γ ×ₜ Ob.nat) :=
    realCHalfT (realCHalfT a1) <c polyTerm q1 Mor.snd (realCPow2Scale e1 b1)
  let θ1 : Pred (Γ ×ₜ Ob.nat) := (θ ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (d' ∘ Mor.fst))
  let h0_1 : θ1 ⊢ₜ (realCZeroT <c a1) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
        (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
      (entailsSubst Mor.fst h0))
  let hQLtH : θ1 ⊢ₜ (realCHalfT (realCHalfT a1) <c realCHalfT a1) :=
    predCong (realCLtCong (rAddZeroR_cong realCRingOps _) (realCHalfAddHalf (realCHalfT a1)))
      (realCAddLtMonoL (realCHalfT (realCHalfT a1)) (realCHalfPos (realCHalfPos h0_1)))
  let hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ (Pj ∨ₜ Qj)) :=
    forallIntro (impIntro (orElimCtx (realCLtLocated (polyTerm q1 Mor.snd (realCPow2Scale e1 b1)) hQLtH)
      (orIntro2Ctx (andElim2 _ _)) (orIntro1Ctx (andElim2 _ _))))
  finiteCotransScan Pj Qj d' hCover

private def polyScanInitFromWit {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b e₀ : Γ ⟶ Ob.nat)
    (hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (e₀ ∘ Mor.fst) (b ∘ Mor.fst)) <c
        realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))
    (hExK : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ
      (realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))) <c
        polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (natSucT e₀ ∘ Mor.fst) (b ∘ Mor.fst))))) :
    θ ⊢ₜ scanInitPred d' q :=
  existsElimCtx hExK (
    let Γ1 := Γ ×ₜ Ob.nat; let k₀ : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let b1 := b ∘ Mor.fst (Y := Ob.nat); let e1 := e₀ ∘ Mor.fst (Y := Ob.nat)
    let a1 := complexAbs (cAt q1 natZeroT); let r1 := realCPow2Scale e1 b1
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((k₀ ≤ₙ d1) ∧ₜ
      (realCHalfT (realCHalfT a1) <c polyTerm q1 k₀ (realCPow2Scale (natSucT e₀ ∘ Mor.fst) b1)))
    let hkLe : θ1 ⊢ₜ (k₀ ≤ₙ d1) := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let hQLtSuc : θ1 ⊢ₜ (realCHalfT (realCHalfT a1) <c (realCOfNat (natPow2T (natSucT k₀)) *c polyTerm q1 k₀ r1)) :=
      let eqSuc : (natSucT e₀ ∘ Mor.fst) ≅ natSucT e1 := Protop.Proof.ass Mor.suc e₀ Mor.fst
      let h1 := predCong (realCLtCong (Protop.Proof.refl _) (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _)
        (realCPow2ScaleCong eqSuc (Protop.Proof.refl b1)) ⟫ polyTermDouble q1 k₀ e1 b1))
        (entailsTrans (andElim2 _ _) (andElim2 _ _))
      h1
    let hKSucLeD : θ1 ⊢ₜ (natSucT k₀ ≤ₙ natSucT d1) :=
      predCong (natLeCong (natPoly1 k₀ (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
        (natPoly1 d1 (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl))
        (natAddLeMono hkLe (natLeRefl θ1 (natNumT 1)))
    let hPowLe : θ1 ⊢ₜ (realCOfNat (natPow2T (natSucT k₀)) ≤c realCOfNat (natPow2T (natSucT d1))) :=
      iffValidBwd (realCOfNatLeIff _ _) (pow2Mono hKSucLeD)
    let hQLtD : θ1 ⊢ₜ (realCHalfT (realCHalfT a1) <c (realCOfNat (natPow2T (natSucT d1)) *c polyTerm q1 k₀ r1)) :=
      realCLtOfLtOfLe hQLtSuc (realCMulLeMonoR hPowLe (polyTermNonneg θ1 q1 k₀ (realCPow2ScaleNonneg θ1 e1 b1)))
    let invD := realCOfRat (ratPow2InvT (natSucT d1))
    let hInvPos : θ1 ⊢ₜ (realCZeroT <c invD) :=
      predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ1 (natSucT d1)))
    let eqGExp : (natSucT d1 +ₙ natNumT 2) ≅ ftaG d1 :=
      natPoly1 d1 (.add (.suc (.atom 0)) (.num 2)) (.add (.atom 0) (.num 3)) rfl
    let eqHalfQ : realCHalfT (realCHalfT a1) ≅ (realCOfRat (ratPow2InvT (natNumT 2)) *c a1) :=
      let r1h := realCOfRat (ratPow2InvT (natNumT (Γ := Γ1) 1))
      realCHalfEqMulHalf (realCHalfT a1) ⟫ binCong realCMul (Protop.Proof.refl r1h) (realCHalfEqMulHalf a1) ⟫
      realCPoly2 r1h a1 (.mul (.atom 0) (.mul (.atom 0) (.atom 1))) (.mul (.mul (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
      binCong realCMul (realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _ ⟫ ratPow2InvCong natNumAdd1_cong)) (Protop.Proof.refl a1)
    let eqLHS : (invD *c realCHalfT (realCHalfT a1)) ≅ (realCOfRat (ratPow2InvT (ftaG d1)) *c a1) :=
      binCong realCMul (Protop.Proof.refl invD) eqHalfQ ⟫
      realCPoly3 invD (realCOfRat (ratPow2InvT (natNumT 2))) a1
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
      binCong realCMul (realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _ ⟫ ratPow2InvCong eqGExp)) (Protop.Proof.refl a1)
    let eqRHS : (invD *c (realCOfNat (natPow2T (natSucT d1)) *c polyTerm q1 k₀ r1)) ≅ polyTerm q1 k₀ r1 :=
      realCPoly3 invD (realCOfNat (natPow2T (natSucT d1))) (polyTerm q1 k₀ r1)
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
      binCong realCMul (realCPow2MulInv (natSucT d1)) (Protop.Proof.refl _) ⟫
      realCPoly1 (polyTerm q1 k₀ r1) (.mul .one (.atom 0)) (.atom 0) rfl
    let hLowBound : θ1 ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d1)) *c a1) <c polyTerm q1 k₀ r1) :=
      predCong (realCLtCong eqLHS eqRHS) (realCMulLtMonoL hInvPos hQLtD)
    let hAll1 : θ1 ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q1 ∘ Mor.fst) Mor.snd (r1 ∘ Mor.fst) ≤c realCHalfT (a1 ∘ Mor.fst))) :=
      let Γ2 := Γ1 ×ₜ Ob.nat; let m2 := Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
      let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (d1 ∘ Mor.fst))
      let eqD2 : ((d' ∘ Mor.fst) ∘ m2) ≅ (d1 ∘ Mor.fst) :=
        Protop.Proof.ass d' Mor.fst m2 ⟫ Proof.compCongR d' (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)
      let eqQ2 : ((q ∘ Mor.fst) ∘ m2) ≅ (q1 ∘ Mor.fst) :=
        Protop.Proof.ass q Mor.fst m2 ⟫ Proof.compCongR q (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
      let eqE2 : ((e₀ ∘ Mor.fst) ∘ m2) ≅ (e1 ∘ Mor.fst) :=
        Protop.Proof.ass e₀ Mor.fst m2 ⟫ Proof.compCongR e₀ (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass e₀ Mor.fst Mor.fst)
      let eqB2 : ((b ∘ Mor.fst) ∘ m2) ≅ (b1 ∘ Mor.fst) :=
        Protop.Proof.ass b Mor.fst m2 ⟫ Proof.compCongR b (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass b Mor.fst Mor.fst)
      let eqJ2 : (Mor.snd ∘ m2) ≅ Mor.snd := Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd
      let eqRhsAll1 : (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)) ∘ m2) ≅ realCHalfT (a1 ∘ Mor.fst) :=
        realCHalfSubst m2 _ ⟫
        realCHalfCong (complexAbsSubst m2 _ ⟫ complexAbsCong (cAtSubst m2 _ natZeroT ⟫ cAtCong eqQ2 (natZeroSubst m2))) ⟫
        realCHalfCong (Protop.Proof.sym (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q1 natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst Mor.fst))))
      let eqAllSub : ((forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
          (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (e₀ ∘ Mor.fst) (b ∘ Mor.fst)) <c
            realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))))) ∘ Mor.fst) ≅
          forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ
            (polyTerm (q1 ∘ Mor.fst) Mor.snd (r1 ∘ Mor.fst) <c realCHalfT (a1 ∘ Mor.fst))) :=
        forallSubst Mor.fst _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong
          (natLeSubst m2 _ _ ⟫ natLeCong eqJ2 eqD2)
          (realCLtSubst m2 _ _ ⟫ realCLtCong
            (polyTermSubst m2 _ _ _ ⟫ polyTermCong eqQ2 eqJ2
              (realCPow2ScaleSubst m2 _ _ ⟫ realCPow2ScaleCong eqE2 eqB2 ⟫ Protop.Proof.sym (realCPow2ScaleSubst Mor.fst e1 b1)))
            eqRhsAll1))
      let hAll_Γ1 : θ1 ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ
          (polyTerm (q1 ∘ Mor.fst) Mor.snd (r1 ∘ Mor.fst) <c realCHalfT (a1 ∘ Mor.fst))) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqAllSub (entailsSubst Mor.fst hAll))
      let hAll2 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hAll_Γ1))
      let mEta := Mor.pair (Mor.id (X := Γ2)) Mor.snd
      let eqEta : ((Mor.fst (X := Γ1) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
        Proof.prodMapPair Mor.fst Mor.id Mor.id Mor.snd ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId Mor.snd) ⟫ Proof.pairEta
      let eqSubJ := Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _
      forallIntro (impIntro (realCLeOfLt (impElim (entailsCong (Protop.Proof.refl θ2) eqSubJ (forallElim hAll2 Mor.snd)) (andElim2 _ _))))
    let wit := Mor.pair (Mor.pair e1 b1) k₀
    let σw := Mor.pair (Mor.fst (X := Γ) (Y := Ob.nat)) wit; let mw := σw ×ₘ Mor.id (X := Ob.nat)
    let eqE : ((Mor.fst ∘ Mor.fst ∘ Mor.snd) ∘ σw) ≅ e1 :=
      Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σw ⟫
        Proof.compCongR Mor.fst (Protop.Proof.pair2 _ wit)) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ k₀) ⟫ Protop.Proof.pair1 e1 b1
    let eqB : ((Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σw) ≅ b1 :=
      Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σw ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σw ⟫
        Proof.compCongR Mor.fst (Protop.Proof.pair2 _ wit)) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ k₀) ⟫ Protop.Proof.pair2 e1 b1
    let eqK : ((Mor.snd ∘ Mor.snd) ∘ σw) ≅ k₀ :=
      Protop.Proof.ass Mor.snd Mor.snd σw ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ wit) ⟫ Protop.Proof.pair2 _ k₀
    let eqD1w : ((d' ∘ Mor.fst) ∘ σw) ≅ d1 := Protop.Proof.ass d' Mor.fst σw ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ wit)
    let eqQ1w : ((q ∘ Mor.fst) ∘ σw) ≅ q1 := Protop.Proof.ass q Mor.fst σw ⟫ Proof.compCongR q (Protop.Proof.pair1 _ wit)
    let eqA1w : (complexAbs (cAt (q ∘ Mor.fst) natZeroT) ∘ σw) ≅ a1 :=
      complexAbsSubst σw _ ⟫ complexAbsCong (cAtSubst σw _ natZeroT ⟫ cAtCong eqQ1w (natZeroSubst σw))
    let eqR0w : (realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ σw) ≅ r1 :=
      realCPow2ScaleSubst σw _ _ ⟫ realCPow2ScaleCong eqE eqB
    let eqD2w : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ mw) ≅ (d1 ∘ Mor.fst) :=
      Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst mw ⟫ Proof.compCongR (d' ∘ Mor.fst) (Proof.fstProdMap σw Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (d' ∘ Mor.fst) σw Mor.fst) ⟫ Proof.compCongL eqD1w Mor.fst
    let eqQ2w : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ mw) ≅ (q1 ∘ Mor.fst) :=
      Protop.Proof.ass (q ∘ Mor.fst) Mor.fst mw ⟫ Proof.compCongR (q ∘ Mor.fst) (Proof.fstProdMap σw Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (q ∘ Mor.fst) σw Mor.fst) ⟫ Proof.compCongL eqQ1w Mor.fst
    let eqR2w : ((realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ Mor.fst) ∘ mw) ≅ (r1 ∘ Mor.fst) :=
      Protop.Proof.ass _ Mor.fst mw ⟫ Proof.compCongR _ (Proof.fstProdMap σw Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass _ σw Mor.fst) ⟫ Proof.compCongL eqR0w Mor.fst
    let eqA2w : ((complexAbs (cAt (q ∘ Mor.fst) natZeroT) ∘ Mor.fst) ∘ mw) ≅ (a1 ∘ Mor.fst) :=
      Protop.Proof.ass _ Mor.fst mw ⟫ Proof.compCongR _ (Proof.fstProdMap σw Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass _ σw Mor.fst) ⟫ Proof.compCongL eqA1w Mor.fst
    let eqJ2w : (Mor.snd ∘ mw) ≅ Mor.snd := Proof.sndProdMap σw Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let eqBody : (((((Mor.snd ∘ Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c complexAbs (cAt (q ∘ Mor.fst) natZeroT)) <c polyTerm (q ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd)))) ∧ₜ
        forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
          (polyTerm ((q ∘ Mor.fst) ∘ Mor.fst) Mor.snd (realCPow2Scale (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) ∘ Mor.fst) ≤c realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT) ∘ Mor.fst)))) ∘ Mor.pair (Mor.fst (X := Γ) (Y := Ob.nat)) wit) ≅
        (((k₀ ≤ₙ d1) ∧ₜ ((realCOfRat (ratPow2InvT (ftaG d1)) *c a1) <c polyTerm q1 k₀ r1)) ∧ₜ
         forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ (polyTerm (q1 ∘ Mor.fst) Mor.snd (r1 ∘ Mor.fst) ≤c realCHalfT (a1 ∘ Mor.fst))))) :=
      andSubst σw _ _ ⟫ andCong
        (andSubst σw _ _ ⟫ andCong
          (natLeSubst σw _ _ ⟫ natLeCong eqK eqD1w)
          (realCLtSubst σw _ _ ⟫ realCLtCong
            (binComp realCMul σw _ _ ⟫ binCong realCMul (realCOfRatSubst σw _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σw _ ⟫ ratPow2InvCong (ftaGSubst σw _ ⟫ ftaGCong eqD1w))) eqA1w)
            (polyTermSubst σw _ _ _ ⟫ polyTermCong eqQ1w eqK eqR0w)))
        (forallSubst σw _ ⟫ forallCong (impSubst mw _ _ ⟫ impCong
          (natLeSubst mw _ _ ⟫ natLeCong eqJ2w eqD2w)
          (realCLeSubst mw _ _ ⟫ realCLeCong
            (polyTermSubst mw _ _ _ ⟫ polyTermCong eqQ2w eqJ2w eqR2w)
            (realCHalfSubst mw _ ⟫ realCHalfCong eqA2w))))
    existsIntroCtxAt Mor.fst wit (predCong (Protop.Proof.sym eqBody) (andIntro (andIntro hkLe hLowBound) hAll1)))

private theorem scanInitHelpers_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq},
      d'.isPure = Bool.true → q.isPure = Bool.true → (scanInitPred d' q).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq},
      σ.isPure = Bool.true → d'.isPure = Bool.true → q.isPure = Bool.true →
      (scanInitPredSubst σ d' q).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e b : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → b.isPure = Bool.true →
      h0.isPure = Bool.true → (polyScanInitCover d' q e b h0).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b e₀ : Γ ⟶ Ob.nat}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (e₀ ∘ Mor.fst) (b ∘ Mor.fst)) <c
          realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))))}
      {hExK : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ
        (realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))) <c
          polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale (natSucT e₀ ∘ Mor.fst) (b ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true → e₀.isPure = Bool.true →
      hAll.isPure = Bool.true → hExK.isPure = Bool.true →
      (polyScanInitFromWit d' q b e₀ hAll hExK).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCZeroUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; have _ := realCHalfMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatMul_cong_isPure; have _ := @realCOfNatLeIff_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure
  have _ := @realCPow2ScaleNonneg_isPure; have _ := @realCPow2MulInv_isPure
  have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := realCHalfLaws_isPure; have _ := @realCHalfPos_isPure; have _ := @realCHalfAddHalf_isPure
  have _ := @realCHalfEqMulHalf_isPure; have _ := realCOrderTransfers_isPure
  have _ := @realCLtLocated_isPure; have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLeOfLt_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := realCRingOps_isPure
  have _ := @natAddLeMono_isPure; have _ := @natLeRefl_isPure; have _ := @natPoly1_isPure
  have _ := @natNumAdd1_cong_isPure; have _ := @pow2Mono_isPure
  have _ := @orIntro1Ctx_isPure; have _ := @orIntro2Ctx_isPure; have _ := @orElimCtx_isPure
  have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have ⟨hCotrans, _, _⟩ := finiteScans_isPure; have _ := @hCotrans
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ d' q hd hq; dsimp only [scanInitPred]; prove_pure
  · intro Δ Γ σ d' q hσ hd hq; dsimp only [scanInitPredSubst, scanInitPred, realCHalfSubst, realCHalfCong]; prove_pure
  · intro Γ θ d' q e b h0 hd hq he hb hh0
    have _ := entails_ant_isPure hh0
    dsimp only [polyScanInitCover, realCHalfSubst, realCHalfCong]; prove_pure
  · intro Γ θ d' q b e₀ hAll hExK hd hq hb he0 h1 h2
    have _ := entails_ant_isPure h1
    dsimp only [polyScanInitFromWit, scanInitPred, realCHalfSubst, realCHalfCong]; prove_pure

private def polyScanInitQPred {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b : Γ ⟶ Ob.nat) :
    Pred (Γ ×ₜ Ob.nat) :=
  existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
    (realCHalfT (realCHalfT (complexAbs (cAt ((q ∘ Mor.fst) ∘ Mor.fst) natZeroT))) <c
      polyTerm ((q ∘ Mor.fst) ∘ Mor.fst) Mor.snd (realCPow2Scale (Mor.snd ∘ Mor.fst) ((b ∘ Mor.fst) ∘ Mor.fst))))

private def polyScanInitQSubst {Δ Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b : Γ ⟶ Ob.nat)
    (σ : Δ ⟶ Γ) (r : Δ ⟶ Ob.nat) :
    (polyScanInitQPred d' q b ∘ Mor.pair σ r) ≅
      existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ σ) ∘ Mor.fst)) ∧ₜ
        (realCHalfT (realCHalfT (complexAbs (cAt ((q ∘ σ) ∘ Mor.fst) natZeroT))) <c
          polyTerm ((q ∘ σ) ∘ Mor.fst) Mor.snd (realCPow2Scale (r ∘ Mor.fst) ((b ∘ σ) ∘ Mor.fst)))) :=
  let s := Mor.pair σ r; let m := s ×ₘ Mor.id (X := Ob.nat)
  let eqD : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ ((d' ∘ σ) ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass d' Mor.fst Mor.fst) m ⟫ Protop.Proof.ass d' _ m ⟫
    Proof.compCongR d' (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap s Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst s Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 σ r) Mor.fst) ⟫
    Protop.Proof.sym (Protop.Proof.ass d' σ Mor.fst)
  let eqQ : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ ((q ∘ σ) ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass q Mor.fst Mor.fst) m ⟫ Protop.Proof.ass q _ m ⟫
    Proof.compCongR q (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap s Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst s Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 σ r) Mor.fst) ⟫
    Protop.Proof.sym (Protop.Proof.ass q σ Mor.fst)
  let eqB : (((b ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ ((b ∘ σ) ∘ Mor.fst) :=
    Proof.compCongL (Protop.Proof.ass b Mor.fst Mor.fst) m ⟫ Protop.Proof.ass b _ m ⟫
    Proof.compCongR b (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap s Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst s Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 σ r) Mor.fst) ⟫
    Protop.Proof.sym (Protop.Proof.ass b σ Mor.fst)
  let eqE : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap s Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd s Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 σ r) Mor.fst
  let eqJ : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap s Mor.id ⟫ Protop.Proof.leftId Mor.snd
  existsSubst s _ ⟫ existsCong (andSubst m _ _ ⟫ andCong
    (natLeSubst m _ _ ⟫ natLeCong eqJ eqD)
    (realCLtSubst m _ _ ⟫ realCLtCong
      (realCHalfSubst m _ ⟫ realCHalfCong (realCHalfSubst m _ ⟫ realCHalfCong
        (complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqQ (natZeroSubst m)))))
      (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqJ
        (realCPow2ScaleSubst m _ _ ⟫ realCPow2ScaleCong eqE eqB))))

private def polyScanInitQNotZero {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b : Γ ⟶ Ob.nat)
    (hAllSmall : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
        realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))) :
    θ ⊢ₜ ¬ₜ (polyScanInitQPred d' q b ∘ Mor.pair Mor.id (natZeroT (Γ := Γ))) :=
  let Q := polyScanInitQPred d' q b
  let σ0 := Mor.pair (Mor.id (X := Γ)) (natZeroT (Γ := Γ))
  notIntro (
    let hEx0 := predCong (polyScanInitQSubst d' q b Mor.id natZeroT ⟫
      existsCong (andCong
        (natLeCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.rightId d') Mor.fst))
        (realCLtCong
          (realCHalfCong (realCHalfCong (complexAbsCong (cAtCong (Proof.compCongL (Protop.Proof.rightId q) Mor.fst) (Protop.Proof.refl _)))))
          (polyTermCong (Proof.compCongL (Protop.Proof.rightId q) Mor.fst) (Protop.Proof.refl _)
            (realCPow2ScaleCong (natZeroSubst Mor.fst) (Proof.compCongL (Protop.Proof.rightId b) Mor.fst))))))
      (andElim2 θ (Q ∘ σ0))
    existsElimCtx hEx0 (
      let Γ3 := Γ ×ₜ Ob.nat; let j : Γ3 ⟶ Ob.nat := Mor.snd
      let hQSmall3 := entailsTrans (andElim1 _ _) (entailsTrans (entailsSubst Mor.fst (andElim1 θ (Q ∘ σ0)))
        (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hAllSmall)))
      let mEta := Mor.pair (Mor.id (X := Γ3)) j
      let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
        Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
      let hSmallJ := impElim (entailsCong (Protop.Proof.refl _)
        (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _)
        (forallElim hQSmall3 j)) (entailsTrans (andElim2 _ _) (andElim1 _ _))
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (ffSubst Mor.fst))
        (realCLtIrrefl (realCLtTrans hSmallJ (entailsTrans (andElim2 _ _) (andElim2 _ _))))))

private def polyScanInitFromLargeE {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (b E : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hAllSmall : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
        realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT))))))
    (hBigE : θ ⊢ₜ (realCHalfT (realCHalfT (complexAbs (cAt q natZeroT))) <c polyTerm q d' (realCPow2Scale E b))) :
    θ ⊢ₜ scanInitPred d' q :=
  let a := complexAbs (cAt q natZeroT)
  let P : Pred (Γ ×ₜ Ob.nat) := forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d' ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
    (polyTerm ((q ∘ Mor.fst) ∘ Mor.fst) Mor.snd (realCPow2Scale (Mor.snd ∘ Mor.fst) ((b ∘ Mor.fst) ∘ Mor.fst)) <c
      realCHalfT (complexAbs (cAt ((q ∘ Mor.fst) ∘ Mor.fst) natZeroT))))
  let Q : Pred (Γ ×ₜ Ob.nat) := polyScanInitQPred d' q b
  let hCover : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (E ∘ Mor.fst)) ⇒ₜ (P ∨ₜ Q)) :=
    let Γ1 := Γ ×ₜ Ob.nat; let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (E ∘ Mor.fst))
    let h0_1 : θ1 ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ Mor.fst) natZeroT)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
          (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst Mor.fst))))
        (entailsSubst Mor.fst h0))
    forallIntro (impIntro (polyScanInitCover (d' ∘ Mor.fst) (q ∘ Mor.fst) Mor.snd (b ∘ Mor.fst) h0_1))
  let h0NotQ := polyScanInitQNotZero d' q b hAllSmall
  let hQE : θ ⊢ₜ (Q ∘ Mor.pair Mor.id E) :=
    let wit := Mor.pair (Mor.id (X := Γ)) d'
    let eqD : (((d' ∘ Mor.id) ∘ Mor.fst) ∘ wit) ≅ d' :=
      Protop.Proof.ass (d' ∘ Mor.id) Mor.fst wit ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ d') ⟫ Protop.Proof.rightId (d' ∘ Mor.id) ⟫ Protop.Proof.rightId d'
    let eqQ : (((q ∘ Mor.id) ∘ Mor.fst) ∘ wit) ≅ q :=
      Protop.Proof.ass (q ∘ Mor.id) Mor.fst wit ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ d') ⟫ Protop.Proof.rightId (q ∘ Mor.id) ⟫ Protop.Proof.rightId q
    let eqB : (((b ∘ Mor.id) ∘ Mor.fst) ∘ wit) ≅ b :=
      Protop.Proof.ass (b ∘ Mor.id) Mor.fst wit ⟫ Proof.compCongR _ (Protop.Proof.pair1 _ d') ⟫ Protop.Proof.rightId (b ∘ Mor.id) ⟫ Protop.Proof.rightId b
    let eqE : ((E ∘ Mor.fst) ∘ wit) ≅ E := Protop.Proof.ass E Mor.fst wit ⟫ Proof.compCongR E (Protop.Proof.pair1 _ d') ⟫ Protop.Proof.rightId E
    let eqWitness := andSubst wit _ _ ⟫ andCong (natLeSubst wit _ _ ⟫ natLeCong (Protop.Proof.pair2 _ d') eqD)
      (realCLtSubst wit _ _ ⟫ realCLtCong
        (realCHalfSubst wit _ ⟫ realCHalfCong (realCHalfSubst wit _ ⟫ realCHalfCong
          (complexAbsSubst wit _ ⟫ complexAbsCong (cAtSubst wit _ natZeroT ⟫ cAtCong eqQ (natZeroSubst wit)))))
        (polyTermSubst wit _ _ _ ⟫ polyTermCong eqQ (Protop.Proof.pair2 _ d')
          (realCPow2ScaleSubst wit _ _ ⟫ realCPow2ScaleCong eqE eqB)))
    predCong (Protop.Proof.sym (polyScanInitQSubst d' q b Mor.id E))
      (existsIntroCtx d' (predCong (Protop.Proof.sym eqWitness) (andIntro (natLeRefl θ d') hBigE)))
  let _ := a
  existsElimCtx (finiteTransition P Q E hCover h0NotQ hQE) (
    let e0 : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let hAll1 : _ ⊢ₜ P := entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _))
    let hExK1 := predCong (polyScanInitQSubst d' q b Mor.fst (natSucT e0)) (entailsTrans (andElim2 _ _) (andElim2 _ _))
    predCong (Protop.Proof.sym (scanInitPredSubst Mor.fst d' q))
      (polyScanInitFromWit (d' ∘ Mor.fst) (q ∘ Mor.fst) (b ∘ Mor.fst) e0 hAll1 hExK1))

private def polyScanInit {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))) :
    θ ⊢ₜ scanInitPred d' q :=
  existsElimCtx (polyScanSmallB0 d' q h0) (
    let Γ1 := Γ ×ₜ Ob.nat; let b0 : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q1 ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b0 ∘ Mor.fst)) <c
        realCHalfT (realCHalfT (complexAbs (cAt (q1 ∘ Mor.fst) natZeroT)))))
    let h0_1 : θ1 ⊢ₜ (realCZeroT <c complexAbs (cAt q1 natZeroT)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
          (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
        (entailsSubst Mor.fst h0))
    let hLead1 : θ1 ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q1) d1)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
          (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst (cShift q) d' ⟫ cAtCong (cShiftSubst Mor.fst q) (Protop.Proof.refl d1))))
        (entailsSubst Mor.fst hLead))
    let hInit1 : θ1 ⊢ₜ scanInitPred d1 q1 :=
      existsElimCtx (polyScanLargeE d1 q1 b0 h0_1 hLead1) (
        let Γ2 := Γ1 ×ₜ Ob.nat; let E : Γ2 ⟶ Ob.nat := Mor.snd; let b2 := b0 ∘ Mor.fst (Y := Ob.nat)
        let d2 := d1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat)
        let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ
          (realCHalfT (realCHalfT (complexAbs (cAt q2 natZeroT))) <c polyTerm q2 d2 (realCPow2Scale E b2))
        let h0_2 : θ2 ⊢ₜ (realCZeroT <c complexAbs (cAt q2 natZeroT)) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
              (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q1 natZeroT ⟫ cAtCong (Protop.Proof.refl q2) (natZeroSubst Mor.fst))))
            (entailsSubst Mor.fst h0_1))
        let m := Mor.fst (X := Γ1) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
        let eqD := Protop.Proof.ass d1 Mor.fst m ⟫ Proof.compCongR d1 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d1 Mor.fst Mor.fst)
        let eqQ := Protop.Proof.ass q1 Mor.fst m ⟫ Proof.compCongR q1 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q1 Mor.fst Mor.fst)
        let eqB := Protop.Proof.ass b0 Mor.fst m ⟫ Proof.compCongR b0 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass b0 Mor.fst Mor.fst)
        let eqJ := Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd
        let eqS := forallSubst Mor.fst _ ⟫ forallCong (impSubst m _ _ ⟫ impCong
          (natLeSubst m _ _ ⟫ natLeCong eqJ eqD)
          (realCLtSubst m _ _ ⟫ realCLtCong
            (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqJ (realCPow2ScaleSubst m natZeroT (b0 ∘ Mor.fst) ⟫ realCPow2ScaleCong (natZeroSubst m) eqB))
            (realCHalfSubst m _ ⟫ realCHalfCong (realCHalfSubst m _ ⟫ realCHalfCong (complexAbsSubst m _ ⟫
              complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqQ (natZeroSubst m)))))))
        let hAllSmall := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqS (entailsSubst Mor.fst (andElim2 _ _)))
        predCong (Protop.Proof.sym (scanInitPredSubst Mor.fst d1 q1))
          (polyScanInitFromLargeE d2 q2 b2 E h0_2 hAllSmall (andElim2 _ _)))
    predCong (Protop.Proof.sym (scanInitPredSubst Mor.fst d' q)) hInit1)

private theorem polyScanInit_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true →
      (polyScanInitQPred d' q b).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat} {σ : Δ ⟶ Γ} {r : Δ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true →
      σ.isPure = Bool.true → r.isPure = Bool.true → (polyScanInitQSubst d' q b σ r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
          realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true → hAll.isPure = Bool.true →
      (polyScanInitQNotZero d' q b hAll).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hAllSmall : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
          realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))}
      {hBigE : θ ⊢ₜ (realCHalfT (realCHalfT (complexAbs (cAt q natZeroT))) <c polyTerm q d' (realCPow2Scale E b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hAllSmall.isPure = Bool.true → hBigE.isPure = Bool.true →
      (polyScanInitFromLargeE d' q b E h0 hAllSmall hBigE).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))},
      d'.isPure = Bool.true → q.isPure = Bool.true → h0.isPure = Bool.true → hLead.isPure = Bool.true →
      (polyScanInit d' q h0 hLead).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := realCLtOp_isPure; have _ := realCHalfMor_isPure; have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure; have _ := polyTermLaws_isPure
  have _ := @natLeRefl_isPure; have _ := @realCLtTrans_isPure; have _ := @realCLtIrrefl_isPure; have _ := @ffSubst_isPure
  have _ := @existsIntroCtx_isPure; have _ := @existsElimCtx_isPure
  have _ := @polyScanSmallB0_isPure; have _ := @polyScanLargeE_isPure
  have ⟨hSI, hSIS, hCov, hWit⟩ := scanInitHelpers_isPure
  have _ := @hSI; have _ := @hSIS; have _ := @hCov; have _ := @hWit
  have ⟨_, _, hTrans⟩ := finiteScans_isPure; have _ := @hTrans
  have hp1 : ∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true →
      (polyScanInitQPred d' q b).isPure = Bool.true := by
    intro Γ d' q b hd hq hb; dsimp only [polyScanInitQPred]; prove_pure
  have _ := @hp1
  have hp2 : ∀ {Δ Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat} {σ : Δ ⟶ Γ} {r : Δ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true →
      σ.isPure = Bool.true → r.isPure = Bool.true → (polyScanInitQSubst d' q b σ r).isPure = Bool.true := by
    intro Δ Γ d' q b σ r hd hq hb hσ hr
    dsimp only [polyScanInitQSubst, polyScanInitQPred, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp2
  have hp3 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b : Γ ⟶ Ob.nat}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
          realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true → hAll.isPure = Bool.true →
      (polyScanInitQNotZero d' q b hAll).isPure = Bool.true := by
    intro Γ θ d' q b hAll hd hq hb hh
    have _ := entails_ant_isPure hh
    dsimp only [polyScanInitQNotZero, polyScanInitQPred, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp3
  have hp4 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hAllSmall : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale natZeroT (b ∘ Mor.fst)) <c
          realCHalfT (realCHalfT (complexAbs (cAt (q ∘ Mor.fst) natZeroT)))))}
      {hBigE : θ ⊢ₜ (realCHalfT (realCHalfT (complexAbs (cAt q natZeroT))) <c polyTerm q d' (realCPow2Scale E b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hAllSmall.isPure = Bool.true → hBigE.isPure = Bool.true →
      (polyScanInitFromLargeE d' q b E h0 hAllSmall hBigE).isPure = Bool.true := by
    intro Γ θ d' q b E h0 hAllSmall hBigE hd hq hb hE h1 h2 h3
    have _ := entails_ant_isPure h1
    dsimp only [polyScanInitFromLargeE, polyScanInitQPred, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp4
  have hp5 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))},
      d'.isPure = Bool.true → q.isPure = Bool.true → h0.isPure = Bool.true → hLead.isPure = Bool.true →
      (polyScanInit d' q h0 hLead).isPure = Bool.true := by
    intro Γ θ d' q h0 hLead hd hq hh0 hhL
    have _ := entails_ant_isPure hh0
    dsimp only [polyScanInit, realCHalfSubst, realCHalfCong, cShiftSubst]; prove_pure
  exact ⟨hp1, hp2, hp3, hp4, hp5⟩

private def kneserInvPred {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e k' b E : Γ ⟶ Ob.nat) : Pred Γ :=
  let a0 := complexAbs (cAt q natZeroT); let r := realCPow2Scale e b
  ((realCOfRat (ratPow2InvT E) *c a0) ≤c polyTerm q k' r) ∧ₜ
  ((forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
    (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c realCHalfT (a0 ∘ Mor.fst)))) ∧ₜ
   (forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((k' ∘ Mor.fst) <ₙ Mor.snd)) ⇒ₜ
     (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
       (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))))

private def kneserInvPredSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e k' b E : Γ ⟶ Ob.nat) :
    (kneserInvPred d' q e k' b E ∘ σ) ≅ kneserInvPred (d' ∘ σ) (q ∘ σ) (e ∘ σ) (k' ∘ σ) (b ∘ σ) (E ∘ σ) :=
  let m := σ ×ₘ Mor.id (X := Ob.nat)
  let eqA0 : (complexAbs (cAt q natZeroT) ∘ σ) ≅ complexAbs (cAt (q ∘ σ) natZeroT) :=
    complexAbsSubst σ _ ⟫ complexAbsCong (cAtSubst σ q natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst σ))
  let eqR : (realCPow2Scale e b ∘ σ) ≅ realCPow2Scale (e ∘ σ) (b ∘ σ) := realCPow2ScaleSubst σ e b
  let eqD1 : ((d' ∘ Mor.fst) ∘ m) ≅ ((d' ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' σ Mor.fst)
  let eqQ1 : ((q ∘ Mor.fst) ∘ m) ≅ ((q ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q σ Mor.fst)
  let eqK1 : ((k' ∘ Mor.fst) ∘ m) ≅ ((k' ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass k' Mor.fst m ⟫ Proof.compCongR k' (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass k' σ Mor.fst)
  let eqR1 : ((realCPow2Scale e b ∘ Mor.fst) ∘ m) ≅ (realCPow2Scale (e ∘ σ) (b ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass _ Mor.fst m ⟫ Proof.compCongR _ (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ σ Mor.fst) ⟫ Proof.compCongL eqR Mor.fst
  let eqA1 : ((complexAbs (cAt q natZeroT) ∘ Mor.fst) ∘ m) ≅ (complexAbs (cAt (q ∘ σ) natZeroT) ∘ Mor.fst) :=
    Protop.Proof.ass _ Mor.fst m ⟫ Proof.compCongR _ (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ σ Mor.fst) ⟫ Proof.compCongL eqA0 Mor.fst
  let eqJ : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  andSubst σ _ _ ⟫ andCong
    (realCLeSubst σ _ _ ⟫ realCLeCong
      (binComp realCMul σ _ _ ⟫ binCong realCMul (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σ E)) eqA0)
      (polyTermSubst σ _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) eqR))
    (andSubst σ _ _ ⟫ andCong
      (forallSubst σ _ ⟫ forallCong (impSubst m _ _ ⟫ impCong
        (natLeSubst m _ _ ⟫ natLeCong eqJ eqD1)
        (realCLeSubst m _ _ ⟫ realCLeCong (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ1 eqJ eqR1) (realCHalfSubst m _ ⟫ realCHalfCong eqA1))))
      (forallSubst σ _ ⟫ forallCong (impSubst m _ _ ⟫ impCong
        (andSubst m _ _ ⟫ andCong (natLeSubst m _ _ ⟫ natLeCong eqJ eqD1) (natLtSubst m _ _ ⟫ natLtCong eqK1 eqJ))
        (realCLeSubst m _ _ ⟫ realCLeCong
          (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ1 eqJ eqR1)
          (binComp realCMul m _ _ ⟫ binCong realCMul
            (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong (ftaGSubst m _ ⟫ ftaGCong eqD1)))
            (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ1 eqK1 eqR1))))))

private def polyScanPrimeMaxSub {Δ Γ : Ob} (q : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) (σ : Δ ⟶ Γ) (t : Δ ⟶ Ob.nat) :
    (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ∘ Mor.pair σ t) ≅ polyTerm (q ∘ σ) t (r ∘ σ) :=
  let m := Mor.pair σ t
  polyTermSubst m _ _ _ ⟫ polyTermCong
    (Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Protop.Proof.pair1 σ t))
    (Protop.Proof.pair2 σ t)
    (Protop.Proof.ass r Mor.fst m ⟫ Proof.compCongR r (Protop.Proof.pair1 σ t))

private def polyScanPrimeInstMax {Δ Γ : Ob} {θ : Pred Γ} {ψ : Pred Δ}
    (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (r : Γ ⟶ ℝ_C) (k₁ : Γ ⟶ Ob.nat) (ε : Γ ⟶ ℝ_C)
    (hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (r ∘ Mor.fst) +c (ε ∘ Mor.fst)))))
    (σ : Δ ⟶ Γ) (t : Δ ⟶ Ob.nat) (hSub : ψ ⊢ₜ (θ ∘ σ)) (ht : ψ ⊢ₜ (t ≤ₙ (d' ∘ σ))) :
    ψ ⊢ₜ (polyTerm (q ∘ σ) t (r ∘ σ) ≤c (polyTerm (q ∘ σ) (k₁ ∘ σ) (r ∘ σ) +c (ε ∘ σ))) :=
  let hElim := forallElim (entailsTrans hSub
    (entailsCong (Protop.Proof.refl _) (forallSubst σ _) (entailsSubst σ hAll))) t
  let m := Mor.pair (Mor.id (X := Δ)) t
  let σm : Δ ⟶ (Γ ×ₜ Ob.nat) := Mor.pair σ t
  let eqComp : ((σ ×ₘ Mor.id (X := Ob.nat)) ∘ m) ≅ σm :=
    Proof.prodMapPair σ Mor.id Mor.id t ⟫ Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId t)
  let eqSub := Protop.Proof.ass _ (σ ×ₘ Mor.id) m ⟫ Proof.compCongR _ eqComp ⟫
    impSubst σm _ _ ⟫ impCong
      (natLeSubst σm _ _ ⟫ natLeCong (Protop.Proof.pair2 σ t)
        (Protop.Proof.ass d' Mor.fst σm ⟫ Proof.compCongR d' (Protop.Proof.pair1 σ t)))
      (realCLeSubst σm _ _ ⟫ realCLeCong
        (polyTermSubst σm _ _ _ ⟫ polyTermCong
          (Protop.Proof.ass q Mor.fst σm ⟫ Proof.compCongR q (Protop.Proof.pair1 σ t))
          (Protop.Proof.pair2 σ t)
          (Protop.Proof.ass r Mor.fst σm ⟫ Proof.compCongR r (Protop.Proof.pair1 σ t)))
        (binComp realCAdd σm _ _ ⟫ binCong realCAdd
          (polyTermSubst σm _ _ _ ⟫ polyTermCong
            (Protop.Proof.ass q Mor.fst σm ⟫ Proof.compCongR q (Protop.Proof.pair1 σ t))
            (Protop.Proof.ass k₁ Mor.fst σm ⟫ Proof.compCongR k₁ (Protop.Proof.pair1 σ t))
            (Protop.Proof.ass r Mor.fst σm ⟫ Proof.compCongR r (Protop.Proof.pair1 σ t)))
          (Protop.Proof.ass ε Mor.fst σm ⟫ Proof.compCongR ε (Protop.Proof.pair1 σ t))))
  impElim (entailsCong (Protop.Proof.refl ψ) eqSub hElim) ht

private def polyScanPrimeLowBound {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e₀ b₀ k₁ : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hk1 : θ ⊢ₜ (k₁ ≤ₙ d'))
    (hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c
      polyTerm q k₁ (realCPow2Scale e₀ b₀))) :
    θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaStepExp d')) *c complexAbs (cAt q natZeroT)) ≤c
      polyTerm q k₁ (realCPow2Scale e₀ (b₀ +ₙ ftaTau d'))) :=
  let a := complexAbs (cAt q natZeroT); let τ := ftaTau d'
  let ε := realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c a
  let hLow := realCMulLeMonoL (realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
    (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ (τ *ₙ natSucT k₁))))) (realCLeOfLt hEpsLtTk1)
  let eqL : (realCOfRat (ratPow2InvT (τ *ₙ natSucT k₁)) *c ε) ≅
      (realCOfRat (ratPow2InvT ((τ *ₙ natSucT k₁) +ₙ (ftaG d' +ₙ natNumT 1))) *c a) :=
    realCPoly3 (realCOfRat (ratPow2InvT (τ *ₙ natSucT k₁))) (realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1))) a
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
    binCong realCMul (realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _)) (Protop.Proof.refl a)
  let hMulLe : θ ⊢ₜ ((τ *ₙ natSucT k₁) ≤ₙ (natSucT d' *ₙ τ)) :=
    predCong (natLeCong (Protop.Proof.refl _) (mulComm_cong τ (natSucT d')))
      (natMulLeMono (natLeRefl θ τ) (predCong (natLeCong (natPoly1 k₁ (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
        (natPoly1 d' (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)) (natAddLeMono hk1 (natLeRefl θ (natNumT 1)))))
  let hGLeR : θ ⊢ₜ ((ftaG d' +ₙ natNumT 1) ≤ₙ ftaR d') :=
    predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (ftaR_eq_G_add_2 d')))
      (natAddLeMono (natLeRefl θ (ftaG d')) (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 1))) (natLeSelfSuc θ (natNumT 1))))
  let hInvStep : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaStepExp d')) *c a) ≤c
      (realCOfRat (ratPow2InvT ((τ *ₙ natSucT k₁) +ₙ (ftaG d' +ₙ natNumT 1))) *c a)) :=
    realCMulLeMonoR (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvAnti (natAddLeMono hMulLe hGLeR))) (realCLeOfLt h0)
  realCLeTrans hInvStep (predCong (realCLeCong eqL (Protop.Proof.sym (polyTermShrink q k₁ e₀ b₀ τ))) hLow)

private def polyScanPrimeAllSmall {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e₀ b₀ : Γ ⟶ Ob.nat)
    (hAllOld : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c realCHalfT (complexAbs (cAt q natZeroT) ∘ Mor.fst)))) :
    θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ (b₀ +ₙ ftaTau d') ∘ Mor.fst) ≤c
        realCHalfT (complexAbs (cAt q natZeroT) ∘ Mor.fst))) :=
  let Γ1 := Γ ×ₜ Ob.nat; let j : Γ1 ⟶ Ob.nat := Mor.snd
  let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ (j ≤ₙ (d' ∘ Mor.fst))
  let hShrink := polyTermShrinkLe (θ := θ1) (q ∘ Mor.fst) j (e₀ ∘ Mor.fst) (b₀ ∘ Mor.fst) (ftaTau (d' ∘ Mor.fst))
  let eqR1 : (realCPow2Scale e₀ (b₀ +ₙ ftaTau d') ∘ Mor.fst) ≅ realCPow2Scale (e₀ ∘ Mor.fst) ((b₀ ∘ Mor.fst) +ₙ ftaTau (d' ∘ Mor.fst)) :=
    realCPow2ScaleSubst Mor.fst e₀ (b₀ +ₙ ftaTau d') ⟫ realCPow2ScaleCong (Protop.Proof.refl _)
      (binComp add Mor.fst b₀ (ftaTau d') ⟫ binCong add (Protop.Proof.refl _) (ftaTauSubst Mor.fst d'))
  let hAll1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hAllOld))
  let mEta := Mor.pair (Mor.id (X := Γ1)) j
  let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
    Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
  let hOldSmall := predCong (realCLeCong (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl j) (realCPow2ScaleSubst Mor.fst e₀ b₀)) (Protop.Proof.refl _))
    (impElim (entailsCong (Protop.Proof.refl θ1) (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _)
      (forallElim hAll1 j)) (andElim2 _ _))
  forallIntro (impIntro (predCong (realCLeCong (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl j) (Protop.Proof.sym eqR1)) (Protop.Proof.refl _))
    (realCLeTrans hShrink hOldSmall)))

private def polyScanPrimeAllDom {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e₀ b₀ k₁ : Γ ⟶ Ob.nat)
    (hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c
      polyTerm q k₁ (realCPow2Scale e₀ b₀)))
    (hAllMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c
        (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (realCPow2Scale e₀ b₀ ∘ Mor.fst) +c
          ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) ∘ Mor.fst))))) :
    θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((k₁ ∘ Mor.fst) <ₙ Mor.snd)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ (b₀ +ₙ ftaTau d') ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
          polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (realCPow2Scale e₀ (b₀ +ₙ ftaTau d') ∘ Mor.fst)))) :=
  let Γ1 := Γ ×ₜ Ob.nat; let j : Γ1 ⟶ Ob.nat := Mor.snd
  let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
  let e1 := e₀ ∘ Mor.fst (Y := Ob.nat); let b1 := b₀ ∘ Mor.fst (Y := Ob.nat); let k1_1 := k₁ ∘ Mor.fst (Y := Ob.nat)
  let r0_1 := realCPow2Scale e1 b1; let tK := polyTerm q1 k1_1 r0_1
  let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j ≤ₙ d1) ∧ₜ (k1_1 <ₙ j))
  let hJLe := predCong (realCLeCong
      (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl j) (realCPow2ScaleSubst Mor.fst e₀ b₀))
      (binCong realCAdd (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl k1_1) (realCPow2ScaleSubst Mor.fst e₀ b₀)) (Protop.Proof.refl _)))
    (polyScanPrimeInstMax d' q (realCPow2Scale e₀ b₀) k₁ _ hAllMax Mor.fst j (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _)))
  let hEpsLe := entailsTrans (andElim1 _ _) (realCLeOfLt (entailsCong (Protop.Proof.refl _)
    (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.refl _)
      (polyTermSubst Mor.fst q k₁ (realCPow2Scale e₀ b₀) ⟫ polyTermCong (Protop.Proof.refl q1) (Protop.Proof.refl k1_1) (realCPow2ScaleSubst Mor.fst e₀ b₀)))
    (entailsSubst Mor.fst hEpsLtTk1)))
  let eqTwo : (realCOfNat (natPow2T (natNumT (Γ := Γ1) 1))) ≅ (realCOneT +c realCOneT) :=
    realCOfNatCong (Proof.compCongR pow2 (natNumSucc_cong 0) ⟫ pow2Suc_cong natZeroT ⟫ binCong add pow2Zero_cong pow2Zero_cong) ⟫
    Protop.Proof.sym (realCOfNatAdd_cong _ _) ⟫ binCong realCAdd realCOfNatOne_cong realCOfNatOne_cong
  let eqSum2 : (tK +c tK) ≅ (realCOfNat (natPow2T (natNumT 1)) *c tK) :=
    Protop.Proof.sym (binCong realCMul eqTwo (Protop.Proof.refl tK) ⟫
      realCPoly1 tK (.mul (.add .one .one) (.atom 0)) (.add (.atom 0) (.atom 0)) rfl)
  let hOneLeR : θ1 ⊢ₜ (natNumT 1 ≤ₙ ftaR d1) :=
    predCong (natLeCong (Protop.Proof.sym (natNumSucc_cong 0))
      (natPoly1 d1 (.suc (.add (.atom 0) (.num 4))) (.add (.atom 0) (.num 5)) rfl)) (natZeroLtSuc θ1 (d1 +ₙ natNumT 4))
  let hTwoLePowR := iffValidBwd (realCOfNatLeIff _ _) (pow2Mono hOneLeR)
  let hDomRaw := realCLeTrans
    (realCLeTrans hJLe (predCong (realCLeCong (Protop.Proof.refl _) eqSum2) (realCAddLeMonoL tK hEpsLe)))
    (realCMulLeMonoR hTwoLePowR (polyTermNonneg θ1 q1 k1_1 (realCPow2ScaleNonneg θ1 e1 b1)))
  let hShrunk := polyTermShrinkDom d1 q1 k1_1 j e1 b1 (entailsTrans (andElim2 _ _) (andElim2 _ _)) hDomRaw
  let eqR1 : (realCPow2Scale e₀ (b₀ +ₙ ftaTau d') ∘ Mor.fst) ≅ realCPow2Scale e1 (b1 +ₙ ftaTau d1) :=
    realCPow2ScaleSubst Mor.fst e₀ (b₀ +ₙ ftaTau d') ⟫ realCPow2ScaleCong (Protop.Proof.refl _)
      (binComp add Mor.fst b₀ (ftaTau d') ⟫ binCong add (Protop.Proof.refl _) (ftaTauSubst Mor.fst d'))
  forallIntro (impIntro (predCong (realCLeCong
    (polyTermCong (Protop.Proof.refl q1) (Protop.Proof.refl j) (Protop.Proof.sym eqR1))
    (binCong realCMul (Protop.Proof.refl _) (polyTermCong (Protop.Proof.refl q1) (Protop.Proof.refl k1_1) (Protop.Proof.sym eqR1)))) hShrunk))

private def polyScanPrime {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))) :
    θ ⊢ₜ existsₜ (X := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
      (let e1 : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd
       let b1 : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
       let k1 : (Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
       let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst
       (k1 ≤ₙ d1) ∧ₜ kneserInvPred d1 q1 e1 k1 b1 (ftaStepExp d1)) :=
  existsElimCtx (polyScanInit d' q h0 hLead) (
    let Γ1 := Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
    let e0 : Γ1 ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd; let b0 : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let k0 : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.snd; let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst
    let a1 := complexAbs (cAt q1 natZeroT); let r0 := realCPow2Scale e0 b0
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ
      (((k0 ≤ₙ d1) ∧ₜ ((realCOfRat (ratPow2InvT (ftaG d1)) *c a1) <c polyTerm q1 k0 r0)) ∧ₜ
       forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ⇒ₜ (polyTerm (q1 ∘ Mor.fst) Mor.snd (r0 ∘ Mor.fst) ≤c realCHalfT (a1 ∘ Mor.fst))))
    let h0_1 : θ1 ⊢ₜ (realCZeroT <c a1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
          (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
        (entailsSubst Mor.fst h0))
    let f1 : (Γ1 ×ₜ Ob.nat) ⟶ ℝ_C := polyTerm (q1 ∘ Mor.fst) Mor.snd (r0 ∘ Mor.fst)
    let ε1 : Γ1 ⟶ ℝ_C := realCOfRat (ratPow2InvT (ftaG d1 +ₙ natNumT 1)) *c a1
    let hε1Pos : θ1 ⊢ₜ (realCZeroT <c ε1) :=
      realCMulPos (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ1 (ftaG d1 +ₙ natNumT 1)))) h0_1
    let hOut1 : θ1 ⊢ₜ existsₜ (X := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
        ((Mor.snd ∘ Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ
         kneserInvPred (d1 ∘ Mor.fst) (q1 ∘ Mor.fst) (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) (ftaStepExp (d1 ∘ Mor.fst))) :=
      existsElimCtx (finiteApproxMax d1 f1 ε1 hε1Pos) (
        let Γ2 := Γ1 ×ₜ Ob.nat; let k1 : Γ2 ⟶ Ob.nat := Mor.snd
        let e0_2 := e0 ∘ Mor.fst (Y := Ob.nat); let b0_2 := b0 ∘ Mor.fst (Y := Ob.nat); let k0_2 := k0 ∘ Mor.fst (Y := Ob.nat)
        let d2 := d1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat)
        let a2 := complexAbs (cAt q2 natZeroT); let r0_2 := realCPow2Scale e0_2 b0_2
        let ε2 := realCOfRat (ratPow2InvT (ftaG d2 +ₙ natNumT 1)) *c a2
        let θ2 : Pred Γ2 := (θ1 ∘ Mor.fst) ∧ₜ
          ((k1 ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ ((d1 ∘ Mor.fst) ∘ Mor.fst)) ⇒ₜ
            ((f1 ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f1 ∘ Mor.pair (Mor.fst ∘ Mor.fst) (k1 ∘ Mor.fst)) +c (ε1 ∘ (Mor.fst ∘ Mor.fst))))))
        let hk1Le : θ2 ⊢ₜ (k1 ≤ₙ d2) := entailsTrans (andElim2 _ _) (andElim1 _ _)
        let eqA2 := complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q1 natZeroT ⟫ cAtCong (Protop.Proof.refl q2) (natZeroSubst Mor.fst))
        let eqR0_2 := realCPow2ScaleSubst Mor.fst e0 b0
        let eqEps2 : (ε1 ∘ Mor.fst) ≅ ε2 :=
          binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
            (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫
              ratPow2InvCong (binComp add Mor.fst _ _ ⟫ binCong add (ftaGSubst Mor.fst d1) (natNumSubst 1 Mor.fst)))) eqA2
        let h0_2 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) eqA2) (entailsSubst Mor.fst h0_1))
        let hk0Le := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (natLeSubst Mor.fst k0 d1)
          (entailsSubst Mor.fst (entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim1 _ _)))))
        let hGLtK0 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (realCLtSubst Mor.fst _ _ ⟫ realCLtCong
            (binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
              (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (ftaGSubst Mor.fst d1))) eqA2)
            (polyTermSubst Mor.fst q1 k0 r0 ⟫ polyTermCong (Protop.Proof.refl q2) (Protop.Proof.refl k0_2) eqR0_2))
          (entailsSubst Mor.fst (entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _)))))
        let eqR0_3 := Protop.Proof.sym (Protop.Proof.ass r0 Mor.fst Mor.fst) ⟫ Proof.compCongL eqR0_2 Mor.fst
        let eqQ3 := Protop.Proof.sym (Protop.Proof.ass q1 Mor.fst Mor.fst)
        let eqMaxClean := forallCong (impCong (Protop.Proof.refl _) (realCLeCong
          (polyScanPrimeMaxSub q1 r0 (Mor.fst ∘ Mor.fst) Mor.snd ⟫ polyTermCong eqQ3 (Protop.Proof.refl _) eqR0_3)
          (binCong realCAdd
            (polyScanPrimeMaxSub q1 r0 (Mor.fst ∘ Mor.fst) (k1 ∘ Mor.fst) ⟫ polyTermCong eqQ3 (Protop.Proof.refl _) eqR0_3)
            (Protop.Proof.sym (Protop.Proof.ass ε1 Mor.fst Mor.fst) ⟫ Proof.compCongL eqEps2 Mor.fst))))
        let hMaxClean := entailsCong (Protop.Proof.refl θ2) eqMaxClean (entailsTrans (andElim2 _ _) (andElim2 _ _))
        let hK0Le := polyScanPrimeInstMax d2 q2 r0_2 k1 ε2 hMaxClean Mor.id k0_2
          (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.rightId θ2)) (entailsRefl θ2))
          (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.rightId d2))) hk0Le)
        let hK0LeClean := predCong (realCLeCong
          (polyTermCong (Protop.Proof.rightId q2) (Protop.Proof.refl _) (Protop.Proof.rightId r0_2))
          (binCong realCAdd (polyTermCong (Protop.Proof.rightId q2) (Protop.Proof.rightId k1) (Protop.Proof.rightId r0_2)) (Protop.Proof.rightId ε2))) hK0Le
        let eqSucG : natSucT (ftaG d2) ≅ (ftaG d2 +ₙ natNumT 1) :=
          Protop.Proof.sym (binCong add (Protop.Proof.refl (ftaG d2)) (natNumSucc_cong 0) ⟫ addSucR_cong (ftaG d2) natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong (ftaG d2)))
        let eqHalfG : (realCOfRat (ratPow2InvT (ftaG d2)) *c a2) ≅ (ε2 +c ε2) :=
          binCong realCMul (Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratPow2InvHalf_cong (ftaG d2)) ⟫ binCong ratAdd (ratPow2InvCong eqSucG) (ratPow2InvCong eqSucG)) ⟫ Protop.Proof.sym (realCOfRatAdd_cong _ _)) (Protop.Proof.refl a2) ⟫
          realCPoly2 (realCOfRat (ratPow2InvT (ftaG d2 +ₙ natNumT 1))) a2 (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl
        let hEpsLtTk1 : θ2 ⊢ₜ (ε2 <c polyTerm q2 k1 r0_2) :=
          let hSumLt := realCLtOfLtOfLe (predCong (realCLtCong eqHalfG (Protop.Proof.refl _)) hGLtK0) hK0LeClean
          predCong (realCLtCong (realCPoly2 ε2 (polyTerm q2 k1 r0_2) (.add (.add (.atom 0) (.atom 0)) (.neg (.atom 0))) (.atom 0) rfl)
            (realCPoly2 ε2 (polyTerm q2 k1 r0_2) (.add (.add (.atom 1) (.atom 0)) (.neg (.atom 0))) (.atom 1) rfl)) (realCAddLtMonoR hSumLt (realCNegT ε2))
        let m2 := Mor.fst (X := Γ1) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
        let eqPrevSub := forallSubst Mor.fst _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong
          (natLeSubst m2 _ _ ⟫ natLeCong (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Protop.Proof.ass d1 Mor.fst m2 ⟫ Proof.compCongR d1 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d1 Mor.fst Mor.fst)))
          (realCLeSubst m2 _ _ ⟫ realCLeCong
            (polyTermSubst m2 _ _ _ ⟫ polyTermCong (Protop.Proof.ass q1 Mor.fst m2 ⟫ Proof.compCongR q1 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q1 Mor.fst Mor.fst))
              (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
              (Protop.Proof.ass r0 Mor.fst m2 ⟫ Proof.compCongR r0 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r0 Mor.fst Mor.fst) ⟫ Proof.compCongL eqR0_2 Mor.fst))
            (realCHalfSubst m2 _ ⟫ realCHalfCong (Protop.Proof.ass a1 Mor.fst m2 ⟫ Proof.compCongR a1 (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass a1 Mor.fst Mor.fst) ⟫ Proof.compCongL eqA2 Mor.fst))))
        let hAllOld2 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) eqPrevSub (entailsSubst Mor.fst (entailsTrans (andElim2 _ _) (andElim2 _ _))))
        let hC := polyScanPrimeLowBound d2 q2 e0_2 b0_2 k1 h0_2 hk1Le hEpsLtTk1
        let hA := polyScanPrimeAllSmall d2 q2 e0_2 b0_2 hAllOld2
        let hB := polyScanPrimeAllDom d2 q2 e0_2 b0_2 k1 hEpsLtTk1 hMaxClean
        let b1 := b0_2 +ₙ ftaTau d2
        let wit := Mor.pair (Mor.pair e0_2 b1) k1; let σw := Mor.pair (Mor.fst (X := Γ1) (Y := Ob.nat)) wit
        let eqE1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ wit)) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ k1) ⟫ Protop.Proof.pair1 e0_2 b1
        let eqB1 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σw ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ wit)) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ k1) ⟫ Protop.Proof.pair2 e0_2 b1
        let eqK1 := Protop.Proof.ass Mor.snd Mor.snd σw ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ wit) ⟫ Protop.Proof.pair2 _ k1
        let eqD2 := Protop.Proof.ass d1 Mor.fst σw ⟫ Proof.compCongR d1 (Protop.Proof.pair1 _ wit)
        let eqQ2 := Protop.Proof.ass q1 Mor.fst σw ⟫ Proof.compCongR q1 (Protop.Proof.pair1 _ wit)
        let eInv := kneserInvPredSubst σw (d1 ∘ Mor.fst) (q1 ∘ Mor.fst) (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) (ftaStepExp (d1 ∘ Mor.fst)) ⟫
          andCong
            (realCLeCong (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaStepExpSubst σw _ ⟫ ftaStepExpCong eqD2))) (complexAbsCong (cAtCong eqQ2 (Protop.Proof.refl _)))) (polyTermCong eqQ2 eqK1 (realCPow2ScaleCong eqE1 eqB1)))
            (andCong
              (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD2 Mor.fst)) (realCLeCong (polyTermCong (Proof.compCongL eqQ2 Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE1 eqB1) Mor.fst)) (realCHalfCong (Proof.compCongL (complexAbsCong (cAtCong eqQ2 (Protop.Proof.refl _))) Mor.fst)))))
              (forallCong (impCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD2 Mor.fst)) (natLtCong (Proof.compCongL eqK1 Mor.fst) (Protop.Proof.refl _)))
                (realCLeCong (polyTermCong (Proof.compCongL eqQ2 Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE1 eqB1) Mor.fst)) (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaGCong (Proof.compCongL eqD2 Mor.fst)))) (polyTermCong (Proof.compCongL eqQ2 Mor.fst) (Proof.compCongL eqK1 Mor.fst) (Proof.compCongL (realCPow2ScaleCong eqE1 eqB1) Mor.fst)))))))
        existsIntroCtxAt Mor.fst wit (predCong (Protop.Proof.sym (andSubst σw _ _ ⟫ andCong (natLeSubst σw _ _ ⟫ natLeCong eqK1 eqD2) eInv)) (andIntro hk1Le (andIntro hC (andIntro hA hB)))))
    predCong (Protop.Proof.sym (
      let m1 := Mor.fst (X := Γ) (Y := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₘ Mor.id (X := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
      let eqE := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m1 ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.fst Mor.snd m1 ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let eqB := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m1 ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.fst Mor.snd m1 ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))
      let eqK := Protop.Proof.ass Mor.snd Mor.snd m1 ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqD := Protop.Proof.ass d' Mor.fst m1 ⟫ Proof.compCongR d' (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)
      let eqQ := Protop.Proof.ass q Mor.fst m1 ⟫ Proof.compCongR q (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
      existsSubst Mor.fst _ ⟫ existsCong (andSubst m1 _ _ ⟫ andCong (natLeSubst m1 _ _ ⟫ natLeCong eqK eqD)
        (kneserInvPredSubst m1 (d' ∘ Mor.fst) (q ∘ Mor.fst) (Mor.fst ∘ Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) (Mor.snd ∘ Mor.fst ∘ Mor.snd) (ftaStepExp (d' ∘ Mor.fst)) ⟫
         andCong
           (realCLeCong (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaStepExpSubst m1 _ ⟫ ftaStepExpCong eqD))) (complexAbsCong (cAtCong eqQ (Protop.Proof.refl _)))) (polyTermCong eqQ eqK (realCPow2ScaleCong eqE eqB)))
           (andCong
             (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD Mor.fst)) (realCLeCong (polyTermCong (Proof.compCongL eqQ Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst)) (realCHalfCong (Proof.compCongL (complexAbsCong (cAtCong eqQ (Protop.Proof.refl _))) Mor.fst)))))
             (forallCong (impCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD Mor.fst)) (natLtCong (Proof.compCongL eqK Mor.fst) (Protop.Proof.refl _)))
               (realCLeCong (polyTermCong (Proof.compCongL eqQ Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst)) (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaGCong (Proof.compCongL eqD Mor.fst)))) (polyTermCong (Proof.compCongL eqQ Mor.fst) (Proof.compCongL eqK Mor.fst) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst))))))))))) hOut1)

private theorem polyScanPrime_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      (kneserInvPred d' q e k' b E).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → q.isPure = Bool.true →
      e.isPure = Bool.true → k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      (kneserInvPredSubst σ d' q e k' b E).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {q : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {σ : Δ ⟶ Γ} {t : Δ ⟶ Ob.nat},
      q.isPure = Bool.true → r.isPure = Bool.true → σ.isPure = Bool.true → t.isPure = Bool.true →
      (polyScanPrimeMaxSub q r σ t).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {θ : Pred Γ} {ψ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {k₁ : Γ ⟶ Ob.nat} {ε : Γ ⟶ ℝ_C}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (r ∘ Mor.fst) +c (ε ∘ Mor.fst))))}
      {σ : Δ ⟶ Γ} {t : Δ ⟶ Ob.nat} {hSub : ψ ⊢ₜ (θ ∘ σ)} {ht : ψ ⊢ₜ (t ≤ₙ (d' ∘ σ))},
      d'.isPure = Bool.true → q.isPure = Bool.true → r.isPure = Bool.true → k₁.isPure = Bool.true → ε.isPure = Bool.true →
      hAll.isPure = Bool.true → σ.isPure = Bool.true → t.isPure = Bool.true → hSub.isPure = Bool.true → ht.isPure = Bool.true →
      (polyScanPrimeInstMax d' q r k₁ ε hAll σ t hSub ht).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ k₁ : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hk1 : θ ⊢ₜ (k₁ ≤ₙ d')}
      {hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c polyTerm q k₁ (realCPow2Scale e₀ b₀))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → k₁.isPure = Bool.true →
      h0.isPure = Bool.true → hk1.isPure = Bool.true → hEpsLtTk1.isPure = Bool.true →
      (polyScanPrimeLowBound d' q e₀ b₀ k₁ h0 hk1 hEpsLtTk1).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ : Γ ⟶ Ob.nat}
      {hAllOld : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c realCHalfT (complexAbs (cAt q natZeroT) ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → hAllOld.isPure = Bool.true →
      (polyScanPrimeAllSmall d' q e₀ b₀ hAllOld).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ k₁ : Γ ⟶ Ob.nat}
      {hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c polyTerm q k₁ (realCPow2Scale e₀ b₀))}
      {hAllMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c
          (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (realCPow2Scale e₀ b₀ ∘ Mor.fst) +c
            ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → k₁.isPure = Bool.true →
      hEpsLtTk1.isPure = Bool.true → hAllMax.isPure = Bool.true →
      (polyScanPrimeAllDom d' q e₀ b₀ k₁ hEpsLtTk1 hAllMax).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))},
      d'.isPure = Bool.true → q.isPure = Bool.true → h0.isPure = Bool.true → hLead.isPure = Bool.true →
      (polyScanPrime d' q h0 hLead).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; have _ := realCAdd_isPure
  have _ := realCNeg_isPure; have _ := realCHalfMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @realCOfNatLeIff_isPure; have _ := @realCOfNatAdd_cong_isPure
  have _ := @realCOfNatCong_isPure; have _ := fun {Δ : Ob} (hΔ : Δ.isPure = Bool.true) => (realCOfNatZeroOne_cong_isPure hΔ).2
  have _ := @realCZero_eq_ofRat_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure
  have _ := @realCPow2ScaleNonneg_isPure; have _ := polyTermLaws_isPure; have _ := ftaExps_isPure
  have _ := ftaExpsSubstCong_isPure; have _ := ftaBounds_isPure; have _ := realCOrderTransfers_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCAddLeMonoLR_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natLeSelfSuc_isPure
  have _ := @natLeRefl_isPure; have _ := @natAddLeMono_isPure; have _ := @natMulLeMono_isPure
  have _ := @natPoly1_isPure; have _ := @mulComm_cong_isPure; have _ := @pow2Zero_cong_isPure
  have _ := @pow2Suc_cong_isPure; have _ := @pow2Mono_isPure; have _ := @addZeroR_cong_isPure
  have _ := @addSucR_cong_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have ⟨_, hMax, _⟩ := finiteScans_isPure; have _ := @hMax
  have ⟨_, hSLe, hSDom⟩ := polyTermShrinkHelpers_isPure; have _ := @hSLe; have _ := @hSDom
  have ⟨_, _, _, _, hInit⟩ := polyScanInit_isPure; have _ := @hInit
  have hp1 : ∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      (kneserInvPred d' q e k' b E).isPure = Bool.true := by
    intro Γ d' q e k' b E hd hq he hk hb hE; dsimp only [kneserInvPred]; prove_pure
  have _ := @hp1
  have hp2 : ∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → q.isPure = Bool.true →
      e.isPure = Bool.true → k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      (kneserInvPredSubst σ d' q e k' b E).isPure = Bool.true := by
    intro Δ Γ σ d' q e k' b E hσ hd hq he hk hb hE
    dsimp only [kneserInvPredSubst, kneserInvPred, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp2
  have hp3 : ∀ {Δ Γ : Ob} {q : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {σ : Δ ⟶ Γ} {t : Δ ⟶ Ob.nat},
      q.isPure = Bool.true → r.isPure = Bool.true → σ.isPure = Bool.true → t.isPure = Bool.true →
      (polyScanPrimeMaxSub q r σ t).isPure = Bool.true := by
    intro Δ Γ q r σ t hq hr hσ ht; dsimp only [polyScanPrimeMaxSub]; prove_pure
  have _ := @hp3
  have hp4 : ∀ {Δ Γ : Ob} {θ : Pred Γ} {ψ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {r : Γ ⟶ ℝ_C} {k₁ : Γ ⟶ Ob.nat} {ε : Γ ⟶ ℝ_C}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (r ∘ Mor.fst) +c (ε ∘ Mor.fst))))}
      {σ : Δ ⟶ Γ} {t : Δ ⟶ Ob.nat} {hSub : ψ ⊢ₜ (θ ∘ σ)} {ht : ψ ⊢ₜ (t ≤ₙ (d' ∘ σ))},
      d'.isPure = Bool.true → q.isPure = Bool.true → r.isPure = Bool.true → k₁.isPure = Bool.true → ε.isPure = Bool.true →
      hAll.isPure = Bool.true → σ.isPure = Bool.true → t.isPure = Bool.true → hSub.isPure = Bool.true → ht.isPure = Bool.true →
      (polyScanPrimeInstMax d' q r k₁ ε hAll σ t hSub ht).isPure = Bool.true := by
    intro Δ Γ θ ψ d' q r k₁ ε hAll σ t hSub ht hd hq hr hk hε hh hσ htt h1 h2
    have _ := entails_ant_isPure hh; have _ := entails_ant_isPure h1
    dsimp only [polyScanPrimeInstMax]; prove_pure
  have _ := @hp4
  have hp5 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ k₁ : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hk1 : θ ⊢ₜ (k₁ ≤ₙ d')}
      {hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c polyTerm q k₁ (realCPow2Scale e₀ b₀))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → k₁.isPure = Bool.true →
      h0.isPure = Bool.true → hk1.isPure = Bool.true → hEpsLtTk1.isPure = Bool.true →
      (polyScanPrimeLowBound d' q e₀ b₀ k₁ h0 hk1 hEpsLtTk1).isPure = Bool.true := by
    intro Γ θ d' q e₀ b₀ k₁ h0 hk1 hEps hd hq he hb hk h1 h2 h3
    have _ := entails_ant_isPure h1
    dsimp only [polyScanPrimeLowBound]; prove_pure
  have _ := @hp5
  have hp6 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ : Γ ⟶ Ob.nat}
      {hAllOld : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c realCHalfT (complexAbs (cAt q natZeroT) ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → hAllOld.isPure = Bool.true →
      (polyScanPrimeAllSmall d' q e₀ b₀ hAllOld).isPure = Bool.true := by
    intro Γ θ d' q e₀ b₀ hAllOld hd hq he hb hh
    have _ := entails_ant_isPure hh
    dsimp only [polyScanPrimeAllSmall, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp6
  have hp7 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e₀ b₀ k₁ : Γ ⟶ Ob.nat}
      {hEpsLtTk1 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) <c polyTerm q k₁ (realCPow2Scale e₀ b₀))}
      {hAllMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e₀ b₀ ∘ Mor.fst) ≤c
          (polyTerm (q ∘ Mor.fst) (k₁ ∘ Mor.fst) (realCPow2Scale e₀ b₀ ∘ Mor.fst) +c
            ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c complexAbs (cAt q natZeroT)) ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e₀.isPure = Bool.true → b₀.isPure = Bool.true → k₁.isPure = Bool.true →
      hEpsLtTk1.isPure = Bool.true → hAllMax.isPure = Bool.true →
      (polyScanPrimeAllDom d' q e₀ b₀ k₁ hEpsLtTk1 hAllMax).isPure = Bool.true := by
    intro Γ θ d' q e₀ b₀ k₁ hEps hAllMax hd hq he hb hk h1 h2
    have _ := entails_ant_isPure h1
    dsimp only [polyScanPrimeAllDom]; prove_pure
  have _ := @hp7
  have hp8 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
      {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))},
      d'.isPure = Bool.true → q.isPure = Bool.true → h0.isPure = Bool.true → hLead.isPure = Bool.true →
      (polyScanPrime d' q h0 hLead).isPure = Bool.true := by
    intro Γ θ d' q h0 hLead hd hq hh0 hhL
    have _ := entails_ant_isPure hh0
    dsimp only [polyScanPrime, kneserInvPred, realCHalfSubst, realCHalfCong, cShiftSubst]; prove_pure
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8⟩

private def kneserScanGoal {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (E_tot : Γ ⟶ Ob.nat) : Pred Γ :=
  existsₜ (X := Ob.nat ×ₜ ℝ_C)
    (let k_out : (Γ ×ₜ (Ob.nat ×ₜ ℝ_C)) ⟶ Ob.nat := Mor.fst ∘ Mor.snd
     let r_out : (Γ ×ₜ (Ob.nat ×ₜ ℝ_C)) ⟶ ℝ_C := Mor.snd ∘ Mor.snd
     let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst; let E1 := E_tot ∘ Mor.fst
     let a1 := complexAbs (cAt q1 natZeroT)
     ((k_out ≤ₙ d1) ∧ₜ (realCZeroT <c r_out)) ∧ₜ
     ((polyTerm q1 k_out r_out ≤c realCHalfT a1) ∧ₜ
      (((realCOfRat (ratPow2InvT E1) *c a1) ≤c polyTerm q1 k_out r_out) ∧ₜ
       forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k_out ∘ Mor.fst))) ⇒ₜ
         (polyTerm (q1 ∘ Mor.fst) Mor.snd (r_out ∘ Mor.fst) ≤c
           (realCOfRat (ratPow2InvT (ftaG (d1 ∘ Mor.fst))) *c
             polyTerm (q1 ∘ Mor.fst) (k_out ∘ Mor.fst) (r_out ∘ Mor.fst)))))))

private def kneserScanGoalSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (E_tot : Γ ⟶ Ob.nat) :
    (kneserScanGoal d' q E_tot ∘ σ) ≅ kneserScanGoal (d' ∘ σ) (q ∘ σ) (E_tot ∘ σ) :=
  let m := σ ×ₘ Mor.id (X := Ob.nat ×ₜ ℝ_C); let m2 := m ×ₘ Mor.id (X := Ob.nat)
  let eqK := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
  let eqR := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
  let eqD := Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' σ Mor.fst)
  let eqQ := Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q σ Mor.fst)
  let eqE := Protop.Proof.ass E_tot Mor.fst m ⟫ Proof.compCongR E_tot (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass E_tot σ Mor.fst)
  let eqA := complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqQ (natZeroSubst m))
  let eqD2 := Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst m2 ⟫ Proof.compCongR (d' ∘ Mor.fst) (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (d' ∘ Mor.fst) m Mor.fst) ⟫ Proof.compCongL eqD Mor.fst
  let eqQ2 := Protop.Proof.ass (q ∘ Mor.fst) Mor.fst m2 ⟫ Proof.compCongR (q ∘ Mor.fst) (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (q ∘ Mor.fst) m Mor.fst) ⟫ Proof.compCongL eqQ Mor.fst
  let eqK2 := Protop.Proof.ass (Mor.fst ∘ Mor.snd) Mor.fst m2 ⟫ Proof.compCongR (Mor.fst ∘ Mor.snd) (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.snd) m Mor.fst) ⟫ Proof.compCongL eqK Mor.fst
  let eqR2 := Protop.Proof.ass (Mor.snd ∘ Mor.snd) Mor.fst m2 ⟫ Proof.compCongR (Mor.snd ∘ Mor.snd) (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.snd) m Mor.fst) ⟫ Proof.compCongL eqR Mor.fst
  let eqJ := Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd
  existsSubst σ _ ⟫ existsCong (andSubst m _ _ ⟫ andCong
    (andSubst m _ _ ⟫ andCong (natLeSubst m _ _ ⟫ natLeCong eqK eqD) (realCLtSubst m _ _ ⟫ realCLtCong (realCZeroSubst m) eqR))
    (andSubst m _ _ ⟫ andCong
      (realCLeSubst m _ _ ⟫ realCLeCong (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqK eqR) (realCHalfSubst m _ ⟫ realCHalfCong eqA))
      (andSubst m _ _ ⟫ andCong
        (realCLeSubst m _ _ ⟫ realCLeCong (binComp realCMul m _ _ ⟫ binCong realCMul (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong eqE)) eqA)
          (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqK eqR))
        (forallSubst m _ ⟫ forallCong (impSubst m2 _ _ ⟫ impCong
          (andSubst m2 _ _ ⟫ andCong (natLeSubst m2 _ _ ⟫ natLeCong eqJ eqD2) (notSubst m2 _ ⟫ notCong (eqSubstMap m2 _ _ ⟫ eqCongTerm eqJ eqK2)))
          (realCLeSubst m2 _ _ ⟫ realCLeCong
            (polyTermSubst m2 _ _ _ ⟫ polyTermCong eqQ2 eqJ eqR2)
            (binComp realCMul m2 _ _ ⟫ binCong realCMul
              (realCOfRatSubst m2 _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m2 _ ⟫ ratPow2InvCong (ftaGSubst m2 _ ⟫ ftaGCong eqD2)))
              (polyTermSubst m2 _ _ _ ⟫ polyTermCong eqQ2 eqK2 eqR2))))))))

private def kneserScanGoalWeaken {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (E₁ E₂ : Γ ⟶ Ob.nat) (hELe : θ ⊢ₜ (E₁ ≤ₙ E₂)) (hG : θ ⊢ₜ kneserScanGoal d' q E₁) :
    θ ⊢ₜ kneserScanGoal d' q E₂ :=
  existsElimCtx hG (
    let Γ1 := Γ ×ₜ (Ob.nat ×ₜ ℝ_C)
    let k_out : Γ1 ⟶ Ob.nat := Mor.fst ∘ Mor.snd; let r_out : Γ1 ⟶ ℝ_C := Mor.snd ∘ Mor.snd
    let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst; let E1_1 := E₁ ∘ Mor.fst; let E2_1 := E₂ ∘ Mor.fst
    let a1 := complexAbs (cAt q1 natZeroT)
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ
      (((k_out ≤ₙ d1) ∧ₜ (realCZeroT <c r_out)) ∧ₜ
       ((polyTerm q1 k_out r_out ≤c realCHalfT a1) ∧ₜ
        (((realCOfRat (ratPow2InvT E1_1) *c a1) ≤c polyTerm q1 k_out r_out) ∧ₜ
         forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k_out ∘ Mor.fst))) ⇒ₜ
           (polyTerm (q1 ∘ Mor.fst) Mor.snd (r_out ∘ Mor.fst) ≤c
             (realCOfRat (ratPow2InvT (ftaG (d1 ∘ Mor.fst))) *c
               polyTerm (q1 ∘ Mor.fst) (k_out ∘ Mor.fst) (r_out ∘ Mor.fst)))))))
    let body2 : Pred Γ1 :=
      ((k_out ≤ₙ d1) ∧ₜ (realCZeroT <c r_out)) ∧ₜ
      ((polyTerm q1 k_out r_out ≤c realCHalfT a1) ∧ₜ
       (((realCOfRat (ratPow2InvT E2_1) *c a1) ≤c polyTerm q1 k_out r_out) ∧ₜ
        forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k_out ∘ Mor.fst))) ⇒ₜ
          (polyTerm (q1 ∘ Mor.fst) Mor.snd (r_out ∘ Mor.fst) ≤c
            (realCOfRat (ratPow2InvT (ftaG (d1 ∘ Mor.fst))) *c
              polyTerm (q1 ∘ Mor.fst) (k_out ∘ Mor.fst) (r_out ∘ Mor.fst))))))
    let hELe1 : θ1 ⊢ₜ (E1_1 ≤ₙ E2_1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (natLeSubst Mor.fst E₁ E₂) (entailsSubst Mor.fst hELe))
    let hInvLe : θ1 ⊢ₜ ((realCOfRat (ratPow2InvT E2_1) *c a1) ≤c (realCOfRat (ratPow2InvT E1_1) *c a1)) :=
      realCMulLeMonoR (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvAnti hELe1)) (complexAbsNonneg θ1 _)
    let hOldBody := andElim2 (θ ∘ Mor.fst) _
    let hC2 := realCLeTrans hInvLe (entailsTrans hOldBody (entailsTrans (andElim2 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _))))
    let hNewBody : θ1 ⊢ₜ body2 :=
      andIntro (entailsTrans hOldBody (andElim1 _ _))
        (andIntro (entailsTrans hOldBody (entailsTrans (andElim2 _ _) (andElim1 _ _)))
          (andIntro hC2 (entailsTrans hOldBody (entailsTrans (andElim2 _ _) (entailsTrans (andElim2 _ _) (andElim2 _ _))))))
    existsIntroCtxAt Mor.fst Mor.snd
      (predCong (Protop.Proof.sym (Proof.compCongR body2 Proof.pairEta ⟫ Protop.Proof.rightId body2)) hNewBody))

private def polyTermEqIdx {Γ : Ob} {θ : Pred Γ} (q : Γ ⟶ ComplexSeq) {j₁ j₂ : Γ ⟶ Ob.nat} (r : Γ ⟶ ℝ_C)
    (hj : θ ⊢ₜ (j₁ =ₜ j₂)) : θ ⊢ₜ (polyTerm q j₁ r =ₜ polyTerm q j₂ r) :=
  eqBinCong realCMul (eqCong complexAbsMor (eqBinCong Mor.eval (eqReflEntails θ (cShift q)) hj))
    (eqBinCong realCPowMor (eqReflEntails θ r) (eqCong Mor.suc hj))

private def kneserInvPredEqK {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e k₁ k₂ b E : Γ ⟶ Ob.nat) (hk : θ ⊢ₜ (k₁ =ₜ k₂)) (hInv : θ ⊢ₜ kneserInvPred d' q e k₁ b E) :
    θ ⊢ₜ kneserInvPred d' q e k₂ b E :=
  let r := realCPow2Scale e b
  let hC := realCLeEqR (polyTermEqIdx q r hk) (entailsTrans hInv (andElim1 _ _))
  let hA := entailsTrans hInv (entailsTrans (andElim2 _ _) (andElim1 _ _))
  let hB : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((k₂ ∘ Mor.fst) <ₙ Mor.snd)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k₂ ∘ Mor.fst) (r ∘ Mor.fst)))) :=
    let Γ1 := Γ ×ₜ Ob.nat; let j : Γ1 ⟶ Ob.nat := Mor.snd
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((k₂ ∘ Mor.fst) <ₙ j))
    let hk1 : θ1 ⊢ₜ ((k₁ ∘ Mor.fst) =ₜ (k₂ ∘ Mor.fst)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst k₁ k₂) (entailsSubst Mor.fst hk))
    let hLtK1 := natLtEqL (eqSymm hk1) (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hB1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _)
      (entailsSubst Mor.fst (entailsTrans hInv (entailsTrans (andElim2 _ _) (andElim2 _ _)))))
    let mEta := Mor.pair (Mor.id (X := Γ1)) j
    let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    let hRaw := impElim (entailsCong (Protop.Proof.refl θ1) (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _)
      (forallElim hB1 j)) (andIntro (entailsTrans (andElim2 _ _) (andElim1 _ _)) hLtK1)
    forallIntro (impIntro (realCLeEqR (eqBinCong realCMul (eqReflEntails θ1 _) (polyTermEqIdx (q ∘ Mor.fst) (r ∘ Mor.fst) hk1)) hRaw))
  andIntro hC (andIntro hA hB)

private def kneserScanExit {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e k' b E E_tot : Γ ⟶ Ob.nat)
    (hkLe : θ ⊢ₜ (k' ≤ₙ d'))
    (hInv : θ ⊢ₜ kneserInvPred d' q e k' b E)
    (hExpLe : θ ⊢ₜ (E ≤ₙ E_tot))
    (hLower : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ (Mor.snd <ₙ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
          polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst))))) :
    θ ⊢ₜ kneserScanGoal d' q E_tot :=
  let r := realCPow2Scale e b; let a := complexAbs (cAt q natZeroT)
  let hRPos := realCPow2ScalePos θ e b
  let hLowC := entailsTrans hInv (andElim1 _ _)
  let hLowTot := realCLeTrans (realCMulLeMonoR (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvAnti hExpLe)) (complexAbsNonneg θ _)) hLowC
  let hSmallK : θ ⊢ₜ (polyTerm q k' r ≤c realCHalfT a) :=
    let m := Mor.pair (Mor.id (X := Γ)) k'
    let eqSub := impSubst m _ _ ⟫ impCong
      (natLeSubst m _ _ ⟫ natLeCong (Protop.Proof.pair2 _ k') (Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId d'))
      (realCLeSubst m _ _ ⟫ realCLeCong
        (polyTermSubst m _ _ _ ⟫ polyTermCong (Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId q) (Protop.Proof.pair2 _ k')
          (Protop.Proof.ass r Mor.fst m ⟫ Proof.compCongR r (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId r))
        (realCHalfSubst m _ ⟫ realCHalfCong (Protop.Proof.ass a Mor.fst m ⟫ Proof.compCongR a (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId a)))
    impElim (entailsCong (Protop.Proof.refl θ) eqSub (forallElim (entailsTrans hInv (entailsTrans (andElim2 _ _) (andElim1 _ _))) k')) hkLe
  let hAllNe : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst)))) :=
    let Γ1 := Γ ×ₜ Ob.nat; let j : Γ1 ⟶ Ob.nat := Mor.snd
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (j =ₜ (k' ∘ Mor.fst)))
    let mEta := Mor.pair (Mor.id (X := Γ1)) j
    let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    let eqSub (φ : Pred Γ1) : ((φ ∘ (Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat))) ∘ mEta) ≅ φ :=
      Protop.Proof.ass φ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR φ eqEta ⟫ Protop.Proof.rightId φ
    let hLow1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hLower))
    let hUp1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _)
      (entailsSubst Mor.fst (entailsTrans hInv (entailsTrans (andElim2 _ _) (andElim2 _ _)))))
    let hCaseLt : (θ1 ∧ₜ (j <ₙ (k' ∘ Mor.fst))) ⊢ₜ _ :=
      impElim (entailsCong (Protop.Proof.refl _) (eqSub _) (forallElim (entailsTrans (andElim1 _ _) hLow1) j))
        (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _))) (andElim2 _ _))
    let hCaseEq : (θ1 ∧ₜ (j =ₜ (k' ∘ Mor.fst))) ⊢ₜ _ :=
      notElim (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim2 _ _))) (andElim2 _ _) _
    let hCaseGt : (θ1 ∧ₜ ((k' ∘ Mor.fst) <ₙ j)) ⊢ₜ _ :=
      impElim (entailsCong (Protop.Proof.refl _) (eqSub _) (forallElim (entailsTrans (andElim1 _ _) hUp1) j))
        (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _))) (andElim2 _ _))
    forallIntro (impIntro (orElimCtx (entailsOfValid θ1 (natTrichotomy j (k' ∘ Mor.fst)))
      (orElimCtx (andElim2 _ _) (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) hCaseLt)
        (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) hCaseEq))
      hCaseGt))
  let wit := Mor.pair k' r; let σw := Mor.pair (Mor.id (X := Γ)) wit; let mw := σw ×ₘ Mor.id (X := Ob.nat)
  let eqK : ((Mor.fst ∘ Mor.snd) ∘ σw) ≅ k' := Protop.Proof.ass Mor.fst Mor.snd σw ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ wit) ⟫ Protop.Proof.pair1 k' r
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ σw) ≅ r := Protop.Proof.ass Mor.snd Mor.snd σw ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ wit) ⟫ Protop.Proof.pair2 k' r
  let eqD : ((d' ∘ Mor.fst) ∘ σw) ≅ d' := Protop.Proof.ass d' Mor.fst σw ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ wit) ⟫ Protop.Proof.rightId d'
  let eqQ : ((q ∘ Mor.fst) ∘ σw) ≅ q := Protop.Proof.ass q Mor.fst σw ⟫ Proof.compCongR q (Protop.Proof.pair1 _ wit) ⟫ Protop.Proof.rightId q
  let eqE : ((E_tot ∘ Mor.fst) ∘ σw) ≅ E_tot := Protop.Proof.ass E_tot Mor.fst σw ⟫ Proof.compCongR E_tot (Protop.Proof.pair1 _ wit) ⟫ Protop.Proof.rightId E_tot
  let eqA := complexAbsSubst σw _ ⟫ complexAbsCong (cAtSubst σw _ natZeroT ⟫ cAtCong eqQ (natZeroSubst σw))
  let eqD2 := Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst mw ⟫ Proof.compCongR (d' ∘ Mor.fst) (Proof.fstProdMap σw Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (d' ∘ Mor.fst) σw Mor.fst) ⟫ Proof.compCongL eqD Mor.fst
  let eqQ2 := Protop.Proof.ass (q ∘ Mor.fst) Mor.fst mw ⟫ Proof.compCongR (q ∘ Mor.fst) (Proof.fstProdMap σw Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (q ∘ Mor.fst) σw Mor.fst) ⟫ Proof.compCongL eqQ Mor.fst
  let eqK2 := Protop.Proof.ass (Mor.fst ∘ Mor.snd) Mor.fst mw ⟫ Proof.compCongR (Mor.fst ∘ Mor.snd) (Proof.fstProdMap σw Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.snd) σw Mor.fst) ⟫ Proof.compCongL eqK Mor.fst
  let eqR2 := Protop.Proof.ass (Mor.snd ∘ Mor.snd) Mor.fst mw ⟫ Proof.compCongR (Mor.snd ∘ Mor.snd) (Proof.fstProdMap σw Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.snd) σw Mor.fst) ⟫ Proof.compCongL eqR Mor.fst
  let eqJ := Proof.sndProdMap σw Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqSub := andSubst σw _ _ ⟫ andCong
    (andSubst σw _ _ ⟫ andCong (natLeSubst σw _ _ ⟫ natLeCong eqK eqD) (realCLtSubst σw _ _ ⟫ realCLtCong (realCZeroSubst σw) eqR))
    (andSubst σw _ _ ⟫ andCong
      (realCLeSubst σw _ _ ⟫ realCLeCong (polyTermSubst σw _ _ _ ⟫ polyTermCong eqQ eqK eqR) (realCHalfSubst σw _ ⟫ realCHalfCong eqA))
      (andSubst σw _ _ ⟫ andCong
        (realCLeSubst σw _ _ ⟫ realCLeCong (binComp realCMul σw _ _ ⟫ binCong realCMul (realCOfRatSubst σw _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σw _ ⟫ ratPow2InvCong eqE)) eqA)
          (polyTermSubst σw _ _ _ ⟫ polyTermCong eqQ eqK eqR))
        (forallSubst σw _ ⟫ forallCong (impSubst mw _ _ ⟫ impCong
          (andSubst mw _ _ ⟫ andCong (natLeSubst mw _ _ ⟫ natLeCong eqJ eqD2) (notSubst mw _ ⟫ notCong (eqSubstMap mw _ _ ⟫ eqCongTerm eqJ eqK2)))
          (realCLeSubst mw _ _ ⟫ realCLeCong
            (polyTermSubst mw _ _ _ ⟫ polyTermCong eqQ2 eqJ eqR2)
            (binComp realCMul mw _ _ ⟫ binCong realCMul
              (realCOfRatSubst mw _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst mw _ ⟫ ratPow2InvCong (ftaGSubst mw _ ⟫ ftaGCong eqD2)))
              (polyTermSubst mw _ _ _ ⟫ polyTermCong eqQ2 eqK2 eqR2)))))))
  existsIntroCtx wit (predCong (Protop.Proof.sym eqSub) (andIntro (andIntro hkLe hRPos) (andIntro hSmallK (andIntro hLowTot hAllNe))))

private theorem kneserExitHelpers_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E_tot : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → E_tot.isPure = Bool.true →
      (kneserScanGoal d' q E_tot).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E_tot : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → q.isPure = Bool.true → E_tot.isPure = Bool.true →
      (kneserScanGoalSubst σ d' q E_tot).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E₁ E₂ : Γ ⟶ Ob.nat}
      {hELe : θ ⊢ₜ (E₁ ≤ₙ E₂)} {hG : θ ⊢ₜ kneserScanGoal d' q E₁},
      d'.isPure = Bool.true → q.isPure = Bool.true → E₁.isPure = Bool.true → E₂.isPure = Bool.true →
      hELe.isPure = Bool.true → hG.isPure = Bool.true →
      (kneserScanGoalWeaken d' q E₁ E₂ hELe hG).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ComplexSeq} {j₁ j₂ : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {hj : θ ⊢ₜ (j₁ =ₜ j₂)},
      q.isPure = Bool.true → j₁.isPure = Bool.true → j₂.isPure = Bool.true → r.isPure = Bool.true → hj.isPure = Bool.true →
      (polyTermEqIdx q r hj).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k₁ k₂ b E : Γ ⟶ Ob.nat}
      {hk : θ ⊢ₜ (k₁ =ₜ k₂)} {hInv : θ ⊢ₜ kneserInvPred d' q e k₁ b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k₁.isPure = Bool.true →
      k₂.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true → hk.isPure = Bool.true → hInv.isPure = Bool.true →
      (kneserInvPredEqK d' q e k₁ k₂ b E hk hInv).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E E_tot : Γ ⟶ Ob.nat}
      {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E} {hExpLe : θ ⊢ₜ (E ≤ₙ E_tot)}
      {hLower : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ (Mor.snd <ₙ (k' ∘ Mor.fst))) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
          (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
            polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k'.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → E_tot.isPure = Bool.true →
      hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hExpLe.isPure = Bool.true → hLower.isPure = Bool.true →
      (kneserScanExit d' q e k' b E E_tot hkLe hInv hExpLe hLower).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure
  have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure
  have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure; have _ := realCPowMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := @realCPow2ScalePos_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure
  have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvAnti_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @complexAbsNonneg_isPure; have _ := realCOrderTransfers_isPure
  have _ := realCEqTransports_isPure; have _ := @realCLeTrans_isPure
  have _ := @natTrichotomy_isPure; have _ := @ffElimCtx_isPure; have _ := @notSubst_isPure; have _ := @notCong_isPure
  have _ := @existsIntroCtx_isPure; have _ := @existsIntroCtxAt_isPure; have _ := @existsElimCtx_isPure
  have ⟨hInvP, _, _, _, _, _, _, _⟩ := polyScanPrime_isPure; have _ := @hInvP
  have hp1 : ∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E_tot : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → E_tot.isPure = Bool.true →
      (kneserScanGoal d' q E_tot).isPure = Bool.true := by
    intro Γ d' q E_tot hd hq hE; dsimp only [kneserScanGoal]; prove_pure
  have _ := @hp1
  have hp2 : ∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E_tot : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → q.isPure = Bool.true → E_tot.isPure = Bool.true →
      (kneserScanGoalSubst σ d' q E_tot).isPure = Bool.true := by
    intro Δ Γ σ d' q E_tot hσ hd hq hE
    dsimp only [kneserScanGoalSubst, kneserScanGoal, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hp2
  have hp3 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {E₁ E₂ : Γ ⟶ Ob.nat}
      {hELe : θ ⊢ₜ (E₁ ≤ₙ E₂)} {hG : θ ⊢ₜ kneserScanGoal d' q E₁},
      d'.isPure = Bool.true → q.isPure = Bool.true → E₁.isPure = Bool.true → E₂.isPure = Bool.true →
      hELe.isPure = Bool.true → hG.isPure = Bool.true →
      (kneserScanGoalWeaken d' q E₁ E₂ hELe hG).isPure = Bool.true := by
    intro Γ θ d' q E₁ E₂ hELe hG hd hq h1 h2 hh1 hh2
    have _ := entails_ant_isPure hh1
    dsimp only [kneserScanGoalWeaken, kneserScanGoal]; prove_pure
  have _ := @hp3
  have hp4 : ∀ {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ComplexSeq} {j₁ j₂ : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {hj : θ ⊢ₜ (j₁ =ₜ j₂)},
      q.isPure = Bool.true → j₁.isPure = Bool.true → j₂.isPure = Bool.true → r.isPure = Bool.true → hj.isPure = Bool.true →
      (polyTermEqIdx q r hj).isPure = Bool.true := by
    intro Γ θ q j₁ j₂ r hj hq h1 h2 hr hhj; have _ := entails_ant_isPure hhj
    dsimp only [polyTermEqIdx, polyTerm]; prove_pure
  have _ := @hp4
  have hp5 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k₁ k₂ b E : Γ ⟶ Ob.nat}
      {hk : θ ⊢ₜ (k₁ =ₜ k₂)} {hInv : θ ⊢ₜ kneserInvPred d' q e k₁ b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k₁.isPure = Bool.true →
      k₂.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true → hk.isPure = Bool.true → hInv.isPure = Bool.true →
      (kneserInvPredEqK d' q e k₁ k₂ b E hk hInv).isPure = Bool.true := by
    intro Γ θ d' q e k₁ k₂ b E hk hInv hd hq he h1 h2 hb hE hhk hhI
    have _ := entails_ant_isPure hhk
    dsimp only [kneserInvPredEqK, kneserInvPred]; prove_pure
  have _ := @hp5
  have hp6 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E E_tot : Γ ⟶ Ob.nat}
      {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E} {hExpLe : θ ⊢ₜ (E ≤ₙ E_tot)}
      {hLower : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ (Mor.snd <ₙ (k' ∘ Mor.fst))) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
          (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
            polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k'.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → E_tot.isPure = Bool.true →
      hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hExpLe.isPure = Bool.true → hLower.isPure = Bool.true →
      (kneserScanExit d' q e k' b E E_tot hkLe hInv hExpLe hLower).isPure = Bool.true := by
    intro Γ θ d' q e k' b E E_tot hkLe hInv hExpLe hLower hd hq he hk hb hE hEt h1 h2 h3 h4
    have _ := entails_ant_isPure h1
    dsimp only [kneserScanExit, kneserScanGoal, kneserInvPred, realCHalfSubst, realCHalfCong]; prove_pure
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩

private def kneserShrinkStepDom {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (m e b k₂ E : Γ ⟶ Ob.nat)
    (hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E)
    (hMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
        (polyTerm (q ∘ Mor.fst) (k₂ ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst) +c
          ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) ∘ Mor.fst)))))
    (hRLtTk2 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
      polyTerm q k₂ (realCPow2Scale e b))) :
    θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ((k₂ ∘ Mor.fst) <ₙ Mor.snd)) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e (b +ₙ ftaTau d') ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
          polyTerm (q ∘ Mor.fst) (k₂ ∘ Mor.fst) (realCPow2Scale e (b +ₙ ftaTau d') ∘ Mor.fst)))) :=
  let Γ1 := Γ ×ₜ Ob.nat; let j : Γ1 ⟶ Ob.nat := Mor.snd
  let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
  let m1 := m ∘ Mor.fst (Y := Ob.nat); let e1 := e ∘ Mor.fst (Y := Ob.nat)
  let b1 := b ∘ Mor.fst (Y := Ob.nat); let k2_1 := k₂ ∘ Mor.fst (Y := Ob.nat)
  let r0 := realCPow2Scale e b; let r1 := realCPow2Scale e1 b1
  let eqR1 := realCPow2ScaleSubst Mor.fst e b
  let tM1 := polyTerm q1 (natSucT m1) r1; let tK2 := polyTerm q1 k2_1 r1
  let ε := realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) r0
  let ε1 := realCOfRat (ratPow2InvT (ftaR d1)) *c tM1
  let eqEps1 : (ε ∘ Mor.fst) ≅ ε1 :=
    binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
      (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (ftaRSubst Mor.fst d')))
      (polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst) eqR1)
  let eqTK2Sub : (polyTerm q k₂ r0 ∘ Mor.fst) ≅ tK2 :=
    polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) eqR1
  let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j ≤ₙ d1) ∧ₜ (k2_1 <ₙ j))
  let hRLtTk2_1 : θ1 ⊢ₜ (ε1 <c tK2) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong eqEps1 eqTK2Sub) (entailsSubst Mor.fst hRLtTk2))
  let hPowRPos : θ1 ⊢ₜ (realCZeroT <c realCOfNat (natPow2T (ftaR d1))) :=
    predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _)) (iffValidBwd (realCOfNatLtIff _ _) (pow2Pos θ1 (ftaR d1)))
  let eqPowRInv : (realCOfNat (natPow2T (ftaR d1)) *c ε1) ≅ tM1 :=
    realCPoly3 (realCOfNat (natPow2T (ftaR d1))) (realCOfRat (ratPow2InvT (ftaR d1))) tM1
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
    binCong realCMul (realCPow2MulInv (ftaR d1)) (Protop.Proof.refl tM1) ⟫ realCPoly1 tM1 (.mul .one (.atom 0)) (.atom 0) rfl
  let hTm1LePowR : θ1 ⊢ₜ (tM1 ≤c (realCOfNat (natPow2T (ftaR d1)) *c tK2)) :=
    predCong (realCLeCong eqPowRInv (Protop.Proof.refl _)) (realCLeOfLt (realCMulLtMonoL hPowRPos hRLtTk2_1))
  let hCaseLt : ((θ1 ∧ₜ ((j <ₙ natSucT m1) ∨ₜ (j =ₜ natSucT m1))) ∧ₜ (j <ₙ natSucT m1)) ⊢ₜ
      (polyTerm q1 j r1 ≤c (realCOfNat (natPow2T (ftaR d1)) *c tK2)) :=
    let ψ := ((θ1 ∧ₜ ((j <ₙ natSucT m1) ∨ₜ (j =ₜ natSucT m1))) ∧ₜ (j <ₙ natSucT m1))
    let hSubθ : ψ ⊢ₜ (θ ∘ Mor.fst) := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (andElim1 _ _))
    let hJLeM := natLeOfSucLeSuc (andElim2 _ _)
    let hJRaw := polyScanPrimeInstMax m q r0 k₂ ε hMax Mor.fst j hSubθ hJLeM
    let hJLe := predCong (realCLeCong
      (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl j) eqR1)
      (binCong realCAdd (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl k2_1) eqR1) eqEps1)) hJRaw
    let hEpsLe := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (realCLeOfLt hRLtTk2_1))
    let eqTwo : (realCOfNat (natPow2T (natNumT (Γ := Γ1) 1))) ≅ (realCOneT +c realCOneT) :=
      realCOfNatCong (Proof.compCongR pow2 (natNumSucc_cong 0) ⟫ pow2Suc_cong natZeroT ⟫ binCong add pow2Zero_cong pow2Zero_cong) ⟫
      Protop.Proof.sym (realCOfNatAdd_cong _ _) ⟫ binCong realCAdd realCOfNatOne_cong realCOfNatOne_cong
    let eqSum2 : (tK2 +c tK2) ≅ (realCOfNat (natPow2T (natNumT 1)) *c tK2) :=
      Protop.Proof.sym (binCong realCMul eqTwo (Protop.Proof.refl tK2) ⟫
        realCPoly1 tK2 (.mul (.add .one .one) (.atom 0)) (.add (.atom 0) (.atom 0)) rfl)
    let hOneLeR : ψ ⊢ₜ (natNumT 1 ≤ₙ ftaR d1) :=
      predCong (natLeCong (Protop.Proof.sym (natNumSucc_cong 0))
        (natPoly1 d1 (.suc (.add (.atom 0) (.num 4))) (.add (.atom 0) (.num 5)) rfl)) (natZeroLtSuc ψ (d1 +ₙ natNumT 4))
    let hTwoLePowR := iffValidBwd (realCOfNatLeIff _ _) (pow2Mono hOneLeR)
    realCLeTrans (realCLeTrans hJLe (predCong (realCLeCong (Protop.Proof.refl _) eqSum2) (realCAddLeMonoL tK2 hEpsLe)))
      (realCMulLeMonoR hTwoLePowR (polyTermNonneg ψ q1 k2_1 (realCPow2ScaleNonneg ψ e1 b1)))
  let hCaseEq : ((θ1 ∧ₜ ((j <ₙ natSucT m1) ∨ₜ (j =ₜ natSucT m1))) ∧ₜ (j =ₜ natSucT m1)) ⊢ₜ
      (polyTerm q1 j r1 ≤c (realCOfNat (natPow2T (ftaR d1)) *c tK2)) :=
    realCLeEqL (eqSymm (polyTermEqIdx q1 r1 (andElim2 _ _))) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hTm1LePowR))
  let hCaseGt : (θ1 ∧ₜ (natSucT m1 <ₙ j)) ⊢ₜ
      (polyTerm q1 j r1 ≤c (realCOfNat (natPow2T (ftaR d1)) *c tK2)) :=
    let ψ := θ1 ∧ₜ (natSucT m1 <ₙ j)
    let hUp := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _)
      (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _)
        (entailsSubst Mor.fst (entailsTrans hInv (entailsTrans (andElim2 _ _) (andElim2 _ _))))))
    let mEta := Mor.pair (Mor.id (X := Γ1)) j
    let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    let hJLeG := impElim (entailsCong (Protop.Proof.refl ψ) (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _)
      (forallElim hUp j)) (andIntro (entailsTrans (andElim1 _ _) (entailsTrans (andElim2 _ _) (andElim1 _ _)))
        (natLtEqL (entailsOfValid ψ (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc m Mor.fst)))) (andElim2 _ _)))
    let hJLeG_clean := predCong (realCLeCong
      (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) eqR1)
      (binCong realCMul (Protop.Proof.refl _) (polyTermCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst) eqR1))) hJLeG
    let hInvLeOne : ψ ⊢ₜ (realCOfRat (ratPow2InvT (ftaG d1)) ≤c realCOneT) :=
      predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym realCOne_eq_ofRat)) (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvLeOne ψ (ftaG d1)))
    let hJLeM1 := realCLeTrans hJLeG_clean (predCong (realCLeCong (Protop.Proof.refl _) (realCPoly1 tM1 (.mul .one (.atom 0)) (.atom 0) rfl))
      (realCMulLeMonoR hInvLeOne (polyTermNonneg ψ q1 (natSucT m1) (realCPow2ScaleNonneg ψ e1 b1))))
    realCLeTrans hJLeM1 (entailsTrans (andElim1 _ _) hTm1LePowR)
  let hDomRaw := orElimCtx (entailsOfValid θ1 (natTrichotomy j (natSucT m1)))
    (orElimCtx (andElim2 _ _) hCaseLt hCaseEq) hCaseGt
  let hShrunk := polyTermShrinkDom d1 q1 k2_1 j e1 b1 (entailsTrans (andElim2 _ _) (andElim2 _ _)) hDomRaw
  let eqR1' : (realCPow2Scale e (b +ₙ ftaTau d') ∘ Mor.fst) ≅ realCPow2Scale e1 (b1 +ₙ ftaTau d1) :=
    realCPow2ScaleSubst Mor.fst e (b +ₙ ftaTau d') ⟫ realCPow2ScaleCong (Protop.Proof.refl _)
      (binComp add Mor.fst b (ftaTau d') ⟫ binCong add (Protop.Proof.refl _) (ftaTauSubst Mor.fst d'))
  forallIntro (impIntro (predCong (realCLeCong
    (polyTermCong (Protop.Proof.refl q1) (Protop.Proof.refl j) (Protop.Proof.sym eqR1'))
    (binCong realCMul (Protop.Proof.refl _) (polyTermCong (Protop.Proof.refl q1) (Protop.Proof.refl k2_1) (Protop.Proof.sym eqR1')))) hShrunk))

private def kneserShrinkStepWithWit {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (m e b E j₀ : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hkLe : θ ⊢ₜ (natSucT m ≤ₙ d'))
    (hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E)
    (hj0 : θ ⊢ₜ (j₀ ≤ₙ m))
    (hBigJ0 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
      polyTerm q j₀ (realCPow2Scale e b))) :
    θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
      kneserInvPred (d' ∘ Mor.fst) (q ∘ Mor.fst) (e ∘ Mor.fst) Mor.snd
        ((b ∘ Mor.fst) +ₙ ftaTau (d' ∘ Mor.fst)) ((E ∘ Mor.fst) +ₙ ftaStepExp (d' ∘ Mor.fst))) :=
  let r0 := realCPow2Scale e b; let tM := polyTerm q (natSucT m) r0
  let hInvPos := predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
    (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ E))
  let hTMPos := realCLtOfLtOfLe (realCMulPos hInvPos h0) (entailsTrans hInv (andElim1 _ _))
  let ε := realCOfRat (ratPow2InvT (ftaR d')) *c tM
  let hεPos := realCMulPos (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
    (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ (ftaR d')))) hTMPos
  let f : (Γ ×ₜ Ob.nat) ⟶ ℝ_C := polyTerm (q ∘ Mor.fst) Mor.snd (r0 ∘ Mor.fst)
  existsElimCtx (finiteApproxMax m f ε hεPos) (
    let Γ1 := Γ ×ₜ Ob.nat; let k₂ : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let m1 := m ∘ Mor.fst (Y := Ob.nat); let e1 := e ∘ Mor.fst (Y := Ob.nat)
    let b1 := b ∘ Mor.fst (Y := Ob.nat); let E1 := E ∘ Mor.fst (Y := Ob.nat); let j0_1 := j₀ ∘ Mor.fst (Y := Ob.nat)
    let r0_1 := realCPow2Scale e1 b1; let a1 := complexAbs (cAt q1 natZeroT)
    let tM1 := polyTerm q1 (natSucT m1) r0_1; let tK2 := polyTerm q1 k₂ r0_1
    let ε1 := realCOfRat (ratPow2InvT (ftaR d1)) *c tM1
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ
      ((k₂ ≤ₙ m1) ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m1 ∘ Mor.fst)) ⇒ₜ
        ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≤c ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (k₂ ∘ Mor.fst)) +c (ε ∘ (Mor.fst ∘ Mor.fst))))))
    let hk2Le : θ1 ⊢ₜ (k₂ ≤ₙ m1) := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let eqA1 := complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))
    let eqR0_1 := realCPow2ScaleSubst Mor.fst e b
    let eqEps1 : (ε ∘ Mor.fst) ≅ ε1 :=
      binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
        (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (ftaRSubst Mor.fst d')))
        (polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst) eqR0_1)
    let eqR0_2 := Protop.Proof.sym (Protop.Proof.ass r0 Mor.fst Mor.fst) ⟫ Proof.compCongL eqR0_1 Mor.fst
    let eqQ2 := Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
    let eqMaxClean := forallCong (impCong (Protop.Proof.refl _) (realCLeCong
      (polyScanPrimeMaxSub q r0 (Mor.fst ∘ Mor.fst) Mor.snd ⟫ polyTermCong eqQ2 (Protop.Proof.refl _) eqR0_2)
      (binCong realCAdd
        (polyScanPrimeMaxSub q r0 (Mor.fst ∘ Mor.fst) (k₂ ∘ Mor.fst) ⟫ polyTermCong eqQ2 (Protop.Proof.refl _) eqR0_2)
        (Protop.Proof.sym (Protop.Proof.ass ε Mor.fst Mor.fst) ⟫ Proof.compCongL eqEps1 Mor.fst))))
    let hMaxClean := entailsCong (Protop.Proof.refl θ1) eqMaxClean (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hj0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (natLeSubst Mor.fst j₀ m) (entailsSubst Mor.fst hj0))
    let hJ0Max := predCong (realCLeCong
        (polyTermCong (Protop.Proof.rightId q1) (Protop.Proof.refl _) (Protop.Proof.rightId r0_1))
        (binCong realCAdd (polyTermCong (Protop.Proof.rightId q1) (Protop.Proof.rightId k₂) (Protop.Proof.rightId r0_1)) (Protop.Proof.rightId ε1)))
      (polyScanPrimeInstMax m1 q1 r0_1 k₂ ε1 hMaxClean Mor.id j0_1
        (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.rightId θ1)) (entailsRefl θ1))
        (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.rightId m1))) hj0_1))
    let eqHalfR : (realCOfRat (ratPow2InvT (ftaG d1 +ₙ natNumT 1)) *c tM1) ≅ (ε1 +c ε1) :=
      let eqSuc : natSucT (ftaG d1 +ₙ natNumT 1) ≅ ftaR d1 :=
        natPoly1 d1 (.suc (.add (.add (.atom 0) (.num 3)) (.num 1))) (.add (.atom 0) (.num 5)) rfl
      binCong realCMul (Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratPow2InvHalf_cong (ftaG d1 +ₙ natNumT 1)) ⟫
        binCong ratAdd (ratPow2InvCong eqSuc) (ratPow2InvCong eqSuc)) ⟫ Protop.Proof.sym (realCOfRatAdd_cong _ _)) (Protop.Proof.refl tM1) ⟫
      realCPoly2 (realCOfRat (ratPow2InvT (ftaR d1))) tM1 (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl
    let hBigJ0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong
        (binComp realCMul Mor.fst _ _ ⟫ binCong realCMul
          (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (binComp add Mor.fst _ _ ⟫ binCong add (ftaGSubst Mor.fst d') (natNumSubst 1 Mor.fst))))
          (polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst) eqR0_1))
        (polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) eqR0_1))
      (entailsSubst Mor.fst hBigJ0))
    let hRLtTk2 : θ1 ⊢ₜ (ε1 <c tK2) :=
      let hSumLt := realCLtOfLtOfLe (predCong (realCLtCong eqHalfR (Protop.Proof.refl _)) hBigJ0_1) hJ0Max
      predCong (realCLtCong (realCPoly2 ε1 tK2 (.add (.add (.atom 0) (.atom 0)) (.neg (.atom 0))) (.atom 0) rfl)
        (realCPoly2 ε1 tK2 (.add (.add (.atom 1) (.atom 0)) (.neg (.atom 0))) (.atom 1) rfl)) (realCAddLtMonoR hSumLt (realCNegT ε1))
    let hInvM1Raw := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (kneserInvPredSubst Mor.fst d' q e (natSucT m) b E) (entailsSubst Mor.fst hInv))
    let hInv1 := kneserInvPredEqK d1 q1 e1 (natSucT m ∘ Mor.fst) (natSucT m1) b1 E1
      (entailsOfValid θ1 (eqOfProof (Protop.Proof.ass Mor.suc m Mor.fst))) hInvM1Raw
    let h0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) eqA1) (entailsSubst Mor.fst h0))
    let hkLe1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (natLeSubst Mor.fst _ _ ⟫ natLeCong (Protop.Proof.ass Mor.suc m Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hkLe))
    let τ1 := ftaTau d1; let b1' := b1 +ₙ τ1; let E1' := E1 +ₙ ftaStepExp d1
    let hC' : θ1 ⊢ₜ ((realCOfRat (ratPow2InvT E1') *c a1) ≤c polyTerm q1 k₂ (realCPow2Scale e1 b1')) :=
      let hC_old := entailsTrans hInv1 (andElim1 _ _)
      let hMulR := realCLeTrans (realCMulLeMonoL (realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ1 (ftaR d1))))) hC_old) (realCLeOfLt hRLtTk2)
      let hMulTau := realCMulLeMonoL (realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ1 (τ1 *ₙ natSucT k₂))))) hMulR
      let eqL := realCPoly4 (realCOfRat (ratPow2InvT (τ1 *ₙ natSucT k₂))) (realCOfRat (ratPow2InvT (ftaR d1))) (realCOfRat (ratPow2InvT E1)) a1
          (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 2) (.atom 3)))) (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)) rfl ⟫
        binCong realCMul (binCong realCMul (realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _)) (Protop.Proof.refl _) ⟫
          realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong _ _)) (Protop.Proof.refl a1)
      let hK2LeD : θ1 ⊢ₜ (k₂ ≤ₙ d1) := natLeTrans hk2Le (natLeTrans (natLeSelfSuc θ1 m1) hkLe1)
      let hKSucLeDSuc := predCong (natLeCong (natPoly1 k₂ (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
        (natPoly1 d1 (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)) (natAddLeMono hK2LeD (natLeRefl θ1 (natNumT 1)))
      let hMulLe := predCong (natLeCong (Protop.Proof.refl _) (mulComm_cong τ1 (natSucT d1))) (natMulLeMono (natLeRefl θ1 τ1) hKSucLeDSuc)
      let hExpLe := predCong (natLeCong (Protop.Proof.refl _) (addComm_cong (ftaStepExp d1) E1)) (natAddLeMono (natAddLeMono hMulLe (natLeRefl θ1 (ftaR d1))) (natLeRefl θ1 E1))
      let hInvStep := realCMulLeMonoR (iffValidBwd (realCOfRatLeIff _ _) (ratPow2InvAnti hExpLe)) (realCLeOfLt h0_1)
      realCLeTrans hInvStep (predCong (realCLeCong eqL (Protop.Proof.sym (polyTermShrink q1 k₂ e1 b1 τ1))) hMulTau)
    let hA' := polyScanPrimeAllSmall d1 q1 e1 b1 (entailsTrans hInv1 (entailsTrans (andElim2 _ _) (andElim1 _ _)))
    let hB' := kneserShrinkStepDom d1 q1 m1 e1 b1 k₂ E1 hInv1 hMaxClean hRLtTk2
    let body : Pred Γ1 := (Mor.snd ≤ₙ m1) ∧ₜ kneserInvPred d1 q1 e1 Mor.snd (b1 +ₙ ftaTau d1) (E1 +ₙ ftaStepExp d1)
    existsIntroCtxAt Mor.fst k₂ (predCong (Protop.Proof.sym (Proof.compCongR body Proof.pairEta ⟫ Protop.Proof.rightId body))
      (andIntro hk2Le (andIntro hC' (andIntro hA' hB')))))

private def kneserInvPredCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq}
    {e₁ e₂ k₁ k₂ b₁ b₂ E₁ E₂ : Γ ⟶ Ob.nat}
    (hd : d₁ ≅ d₂) (hq : q₁ ≅ q₂) (he : e₁ ≅ e₂) (hk : k₁ ≅ k₂) (hb : b₁ ≅ b₂) (hE : E₁ ≅ E₂) :
    kneserInvPred d₁ q₁ e₁ k₁ b₁ E₁ ≅ kneserInvPred d₂ q₂ e₂ k₂ b₂ E₂ :=
  let eqA := complexAbsCong (cAtCong hq (Protop.Proof.refl _))
  let eqR := realCPow2ScaleCong he hb
  let eqD1 := Proof.compCongL hd Mor.fst; let eqQ1 := Proof.compCongL hq Mor.fst
  let eqK1 := Proof.compCongL hk Mor.fst; let eqR1 := Proof.compCongL eqR Mor.fst
  let eqA1 := Proof.compCongL eqA Mor.fst
  andCong
    (realCLeCong (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong hE)) eqA) (polyTermCong hq hk eqR))
    (andCong
      (forallCong (impCong (natLeCong (Protop.Proof.refl _) eqD1)
        (realCLeCong (polyTermCong eqQ1 (Protop.Proof.refl _) eqR1) (realCHalfCong eqA1))))
      (forallCong (impCong (andCong (natLeCong (Protop.Proof.refl _) eqD1) (natLtCong eqK1 (Protop.Proof.refl _)))
        (realCLeCong (polyTermCong eqQ1 (Protop.Proof.refl _) eqR1)
          (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaGCong eqD1))) (polyTermCong eqQ1 eqK1 eqR1))))))

private def kneserShrinkStepInv {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (m e b E : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hkLe : θ ⊢ₜ (natSucT m ≤ₙ d'))
    (hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E)
    (hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
      ((realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst) +ₙ natNumT 1)) *c
          polyTerm (q ∘ Mor.fst) (natSucT (m ∘ Mor.fst)) (realCPow2Scale e b ∘ Mor.fst)) <c
        polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst)))) :
    θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
      kneserInvPred (d' ∘ Mor.fst) (q ∘ Mor.fst) (e ∘ Mor.fst) Mor.snd
        ((b ∘ Mor.fst) +ₙ ftaTau (d' ∘ Mor.fst)) ((E ∘ Mor.fst) +ₙ ftaStepExp (d' ∘ Mor.fst))) :=
  existsElimCtx hEx (
    let Γ1 := Γ ×ₜ Ob.nat; let j₀ : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let m1 := m ∘ Mor.fst (Y := Ob.nat); let e1 := e ∘ Mor.fst (Y := Ob.nat)
    let b1 := b ∘ Mor.fst (Y := Ob.nat); let E1 := E ∘ Mor.fst (Y := Ob.nat)
    let θ1 : Pred Γ1 := (θ ∘ Mor.fst) ∧ₜ ((j₀ ≤ₙ m1) ∧ₜ
      ((realCOfRat (ratPow2InvT (ftaG d1 +ₙ natNumT 1)) *c polyTerm q1 (natSucT m1) (realCPow2Scale e b ∘ Mor.fst)) <c
        polyTerm q1 j₀ (realCPow2Scale e b ∘ Mor.fst)))
    let h0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
        (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
      (entailsSubst Mor.fst h0))
    let hkLe1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (natLeSubst Mor.fst _ _ ⟫ natLeCong (Protop.Proof.ass Mor.suc m Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hkLe))
    let hInv1 := kneserInvPredEqK d1 q1 e1 (natSucT m ∘ Mor.fst) (natSucT m1) b1 E1
      (entailsOfValid θ1 (eqOfProof (Protop.Proof.ass Mor.suc m Mor.fst)))
      (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (kneserInvPredSubst Mor.fst d' q e (natSucT m) b E) (entailsSubst Mor.fst hInv)))
    let hBigJ0 := predCong (realCLtCong
      (binCong realCMul (Protop.Proof.refl _) (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) (realCPow2ScaleSubst Mor.fst e b)))
      (polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) (realCPow2ScaleSubst Mor.fst e b)))
      (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hWit := kneserShrinkStepWithWit d1 q1 m1 e1 b1 E1 j₀ h0_1 hkLe1 hInv1 (entailsTrans (andElim2 _ _) (andElim1 _ _)) hBigJ0
    let m1p := Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)
    let eqD := Protop.Proof.ass d' Mor.fst m1p ⟫ Proof.compCongR d' (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)
    let eqQ := Protop.Proof.ass q Mor.fst m1p ⟫ Proof.compCongR q (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
    let eqM := Protop.Proof.ass m Mor.fst m1p ⟫ Proof.compCongR m (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass m Mor.fst Mor.fst)
    let eqE := Protop.Proof.ass e Mor.fst m1p ⟫ Proof.compCongR e (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass e Mor.fst Mor.fst)
    let eqB := Protop.Proof.ass b Mor.fst m1p ⟫ Proof.compCongR b (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass b Mor.fst Mor.fst)
    let eqEv := Protop.Proof.ass E Mor.fst m1p ⟫ Proof.compCongR E (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass E Mor.fst Mor.fst)
    let eqK := Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let eqB' := binComp add m1p _ _ ⟫ binCong add eqB (ftaTauSubst m1p _ ⟫ ftaTauCong eqD)
    let eqEv' := binComp add m1p _ _ ⟫ binCong add eqEv (ftaStepExpSubst m1p _ ⟫ ftaStepExpCong eqD)
    let eqGoalSub := existsSubst Mor.fst _ ⟫ existsCong (andSubst m1p _ _ ⟫ andCong
      (natLeSubst m1p _ _ ⟫ natLeCong eqK eqM)
      (kneserInvPredSubst m1p _ _ _ _ _ _ ⟫ kneserInvPredCong eqD eqQ eqE eqK eqB' eqEv'))
    predCong (Protop.Proof.sym eqGoalSub) hWit)

private theorem kneserStepHelpers_isPure :
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {e₁ e₂ k₁ k₂ b₁ b₂ E₁ E₂ : Γ ⟶ Ob.nat}
      {hd : d₁ ≅ d₂} {hq : q₁ ≅ q₂} {he : e₁ ≅ e₂} {hk : k₁ ≅ k₂} {hb : b₁ ≅ b₂} {hE : E₁ ≅ E₂},
      hd.isPure = Bool.true → hq.isPure = Bool.true → he.isPure = Bool.true →
      hk.isPure = Bool.true → hb.isPure = Bool.true → hE.isPure = Bool.true →
      (kneserInvPredCong hd hq he hk hb hE).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b k₂ E : Γ ⟶ Ob.nat}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E}
      {hMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
          (polyTerm (q ∘ Mor.fst) (k₂ ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst) +c
            ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) ∘ Mor.fst))))}
      {hRLtTk2 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
        polyTerm q k₂ (realCPow2Scale e b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → k₂.isPure = Bool.true → E.isPure = Bool.true →
      hInv.isPure = Bool.true → hMax.isPure = Bool.true → hRLtTk2.isPure = Bool.true →
      (kneserShrinkStepDom d' q m e b k₂ E hInv hMax hRLtTk2).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b E j₀ : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (natSucT m ≤ₙ d')}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E} {hj0 : θ ⊢ₜ (j₀ ≤ₙ m)}
      {hBigJ0 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
        polyTerm q j₀ (realCPow2Scale e b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → j₀.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hj0.isPure = Bool.true → hBigJ0.isPure = Bool.true →
      (kneserShrinkStepWithWit d' q m e b E j₀ h0 hkLe hInv hj0 hBigJ0).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (natSucT m ≤ₙ d')}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E}
      {hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
        ((realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst) +ₙ natNumT 1)) *c
            polyTerm (q ∘ Mor.fst) (natSucT (m ∘ Mor.fst)) (realCPow2Scale e b ∘ Mor.fst)) <c
          polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hEx.isPure = Bool.true →
      (kneserShrinkStepInv d' q m e b E h0 hkLe hInv hEx).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realCMul_isPure; have _ := realCAdd_isPure
  have _ := realCNeg_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := realCHalfMor_isPure; have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := @realCPow2ScaleNonneg_isPure
  have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure; have _ := @realCPow2MulInv_isPure
  have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure; have _ := ftaBounds_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @realCOfNatLeIff_isPure; have _ := @realCOfNatLtIff_isPure
  have _ := @realCOfNatAdd_cong_isPure; have _ := @realCOfNatCong_isPure
  have _ := fun {Δ : Ob} (hΔ : Δ.isPure = Bool.true) => (realCOfNatZeroOne_cong_isPure hΔ).1
  have _ := fun {Δ : Ob} (hΔ : Δ.isPure = Bool.true) => (realCOfNatZeroOne_cong_isPure hΔ).2
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := realCOrderTransfers_isPure; have _ := realCEqTransports_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCAddLeMonoLR_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure; have _ := @realCPoly4_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeOfSucLeSuc_isPure
  have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure; have _ := @natAddLeMono_isPure; have _ := @natMulLeMono_isPure
  have _ := @natPoly1_isPure; have _ := @addComm_cong_isPure; have _ := @mulComm_cong_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2Suc_cong_isPure; have _ := @pow2Pos_isPure; have _ := @pow2Mono_isPure
  have _ := @natTrichotomy_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have ⟨_, hMax, _⟩ := finiteScans_isPure; have _ := @hMax
  have ⟨_, hSLe, hSDom⟩ := polyTermShrinkHelpers_isPure; have _ := @hSLe; have _ := @hSDom
  have ⟨hInvP, hInvS, hMaxS, hInst, _, hAllS, _, _⟩ := polyScanPrime_isPure
  have _ := @hInvP; have _ := @hInvS; have _ := @hMaxS; have _ := @hInst; have _ := @hAllS
  have ⟨_, _, _, hEqIdx, hEqK, _⟩ := kneserExitHelpers_isPure; have _ := @hEqIdx; have _ := @hEqK
  have hs0 : ∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {e₁ e₂ k₁ k₂ b₁ b₂ E₁ E₂ : Γ ⟶ Ob.nat}
      {hd : d₁ ≅ d₂} {hq : q₁ ≅ q₂} {he : e₁ ≅ e₂} {hk : k₁ ≅ k₂} {hb : b₁ ≅ b₂} {hE : E₁ ≅ E₂},
      hd.isPure = Bool.true → hq.isPure = Bool.true → he.isPure = Bool.true →
      hk.isPure = Bool.true → hb.isPure = Bool.true → hE.isPure = Bool.true →
      (kneserInvPredCong hd hq he hk hb hE).isPure = Bool.true := by
    intro Γ d₁ d₂ q₁ q₂ e₁ e₂ k₁ k₂ b₁ b₂ E₁ E₂ hd hq he hk hb hE h1 h2 h3 h4 h5 h6
    dsimp only [kneserInvPredCong, kneserInvPred, realCHalfCong]; prove_pure
  have _ := @hs0
  have hs1 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b k₂ E : Γ ⟶ Ob.nat}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E}
      {hMax : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
          (polyTerm (q ∘ Mor.fst) (k₂ ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst) +c
            ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) ∘ Mor.fst))))}
      {hRLtTk2 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaR d')) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
        polyTerm q k₂ (realCPow2Scale e b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → k₂.isPure = Bool.true → E.isPure = Bool.true →
      hInv.isPure = Bool.true → hMax.isPure = Bool.true → hRLtTk2.isPure = Bool.true →
      (kneserShrinkStepDom d' q m e b k₂ E hInv hMax hRLtTk2).isPure = Bool.true := by
    intro Γ θ d' q m e b k₂ E hInv hMax hRLt hd hq hm he hb hk hE h1 h2 h3
    have _ := entails_ant_isPure h1
    dsimp only [kneserShrinkStepDom, kneserInvPred]; prove_pure
  have _ := @hs1
  have hs2 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b E j₀ : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (natSucT m ≤ₙ d')}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E} {hj0 : θ ⊢ₜ (j₀ ≤ₙ m)}
      {hBigJ0 : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaG d' +ₙ natNumT 1)) *c polyTerm q (natSucT m) (realCPow2Scale e b)) <c
        polyTerm q j₀ (realCPow2Scale e b))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → j₀.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hj0.isPure = Bool.true → hBigJ0.isPure = Bool.true →
      (kneserShrinkStepWithWit d' q m e b E j₀ h0 hkLe hInv hj0 hBigJ0).isPure = Bool.true := by
    intro Γ θ d' q m e b E j₀ h0 hkLe hInv hj0 hBig hd hq hm he hb hE hj h1 h2 h3 h4 h5
    have _ := entails_ant_isPure h1
    dsimp only [kneserShrinkStepWithWit, kneserInvPred]; prove_pure
  have _ := @hs2
  have hs3 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {m e b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (natSucT m ≤ₙ d')}
      {hInv : θ ⊢ₜ kneserInvPred d' q e (natSucT m) b E}
      {hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
        ((realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst) +ₙ natNumT 1)) *c
            polyTerm (q ∘ Mor.fst) (natSucT (m ∘ Mor.fst)) (realCPow2Scale e b ∘ Mor.fst)) <c
          polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → m.isPure = Bool.true → e.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hEx.isPure = Bool.true →
      (kneserShrinkStepInv d' q m e b E h0 hkLe hInv hEx).isPure = Bool.true := by
    intro Γ θ d' q m e b E h0 hkLe hInv hEx hd hq hm he hb hE h1 h2 h3 h4
    have _ := entails_ant_isPure h1
    dsimp only [kneserShrinkStepInv, kneserInvPred, realCHalfSubst, realCHalfCong]; prove_pure
  exact ⟨hs0, hs1, hs2, hs3⟩

private def kneserScanGoalCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {E₁ E₂ : Γ ⟶ Ob.nat}
    (hd : d₁ ≅ d₂) (hq : q₁ ≅ q₂) (hE : E₁ ≅ E₂) :
    kneserScanGoal d₁ q₁ E₁ ≅ kneserScanGoal d₂ q₂ E₂ :=
  let eqD := Proof.compCongL hd Mor.fst; let eqQ := Proof.compCongL hq Mor.fst; let eqE := Proof.compCongL hE Mor.fst
  let eqA := complexAbsCong (cAtCong eqQ (Protop.Proof.refl _))
  let eqD2 := Proof.compCongL eqD Mor.fst; let eqQ2 := Proof.compCongL eqQ Mor.fst
  existsCong (andCong
    (andCong (natLeCong (Protop.Proof.refl _) eqD) (Protop.Proof.refl _))
    (andCong (realCLeCong (polyTermCong eqQ (Protop.Proof.refl _) (Protop.Proof.refl _)) (realCHalfCong eqA))
      (andCong
        (realCLeCong (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong eqE)) eqA)
          (polyTermCong eqQ (Protop.Proof.refl _) (Protop.Proof.refl _)))
        (forallCong (impCong
          (andCong (natLeCong (Protop.Proof.refl _) eqD2) (Protop.Proof.refl _))
          (realCLeCong (polyTermCong eqQ2 (Protop.Proof.refl _) (Protop.Proof.refl _))
            (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaGCong eqD2)))
              (polyTermCong eqQ2 (Protop.Proof.refl _) (Protop.Proof.refl _)))))))))

private def kneserShrinkIndPred {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat) :
    Pred (Γ ×ₜ Ob.nat) :=
  let d1 := d' ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat); let e1 := e ∘ Mor.fst (Y := Ob.nat)
  let k' : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  forallₜ (X := Ob.nat ×ₜ Ob.nat)
    (let b : ((Γ ×ₜ Ob.nat) ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.fst ∘ Mor.snd
     let E : ((Γ ×ₜ Ob.nat) ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ Ob.nat := Mor.snd ∘ Mor.snd
     let d2 := d1 ∘ Mor.fst; let q2 := q1 ∘ Mor.fst; let e2 := e1 ∘ Mor.fst; let k2 := k' ∘ Mor.fst
     (((realCZeroT <c complexAbs (cAt q2 natZeroT)) ∧ₜ (k2 ≤ₙ d2)) ∧ₜ kneserInvPred d2 q2 e2 k2 b E) ⇒ₜ
       kneserScanGoal d2 q2 (E +ₙ (k2 *ₙ ftaStepExp d2)))

private def kneserShrinkIndZero {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e k' b E : Γ ⟶ Ob.nat)
    (hk0 : θ ⊢ₜ (k' =ₜ natZeroT)) (hkLe : θ ⊢ₜ (k' ≤ₙ d')) (hInv : θ ⊢ₜ kneserInvPred d' q e k' b E) :
    θ ⊢ₜ kneserScanGoal d' q (E +ₙ (k' *ₙ ftaStepExp d')) :=
  let hExpLe := natLeOfAdd E (E +ₙ (k' *ₙ ftaStepExp d')) (k' *ₙ ftaStepExp d') (eqReflEntails θ _)
  let hLower : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ (Mor.snd <ₙ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (realCPow2Scale e b ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c
          polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (realCPow2Scale e b ∘ Mor.fst)))) :=
    let θ1 := (θ ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ (Mor.snd <ₙ (k' ∘ Mor.fst)))
    let hk0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst k' natZeroT ⟫ eqCongTerm (Protop.Proof.refl _) (natZeroSubst Mor.fst)) (entailsSubst Mor.fst hk0))
    let hLt0 := natLtEqR hk0_1 (entailsTrans (andElim2 _ _) (andElim2 _ _))
    forallIntro (impIntro (notElim (natLtToNotLe hLt0) (natZeroLe θ1 Mor.snd) _))
  kneserScanExit d' q e k' b E (E +ₙ (k' *ₙ ftaStepExp d')) hkLe hInv hExpLe hLower

private def kneserShrinkCallIH {Δ Γ : Ob} {θ : Pred Δ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat)
    (σ : Δ ⟶ (Γ ×ₜ Ob.nat))
    (k_new b_new E_new : Δ ⟶ Ob.nat)
    (hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ))
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT)))
    (hkNewLe : θ ⊢ₜ (k_new ≤ₙ (d' ∘ (Mor.fst ∘ σ))))
    (hkNewLt : θ ⊢ₜ (k_new <ₙ (Mor.snd ∘ σ)))
    (hInvNew : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) k_new b_new E_new) :
    θ ⊢ₜ kneserScanGoal (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (E_new +ₙ (k_new *ₙ ftaStepExp (d' ∘ (Mor.fst ∘ σ)))) :=
  let P := kneserShrinkIndPred d' q e
  let hIHa := entailsCong (Protop.Proof.refl θ) (forallSubst σ _) hIH
  let mk := Mor.pair (Mor.id (X := Δ)) k_new
  let σk : Δ ⟶ ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) := Mor.pair σ k_new
  let eqCompK := Proof.prodMapPair σ Mor.id Mor.id k_new ⟫ Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId k_new)
  let τ : Δ ⟶ (Γ ×ₜ Ob.nat) := Mor.pair (Mor.fst ∘ σ) k_new
  let eqTau : (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd ∘ σk) ≅ τ :=
    Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd σk ⟫
    Protop.Proof.pairCong (Protop.Proof.ass Mor.fst Mor.fst σk ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ k_new)) (Protop.Proof.pair2 σ k_new)
  let eqStepK := Protop.Proof.ass _ (σ ×ₘ Mor.id) mk ⟫ Proof.compCongR _ eqCompK ⟫ impSubst σk _ _ ⟫ impCong
    (natLtSubst σk _ _ ⟫ natLtCong (Protop.Proof.pair2 σ k_new) (Protop.Proof.ass Mor.snd Mor.fst σk ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ k_new)))
    (Protop.Proof.ass P _ σk ⟫ Proof.compCongR P eqTau)
  let hPTau : θ ⊢ₜ (P ∘ τ) := impElim (entailsCong (Protop.Proof.refl θ) eqStepK (forallElim hIHa k_new)) hkNewLt
  let be := Mor.pair b_new E_new; let mbe := Mor.pair (Mor.id (X := Δ)) be
  let τw : Δ ⟶ ((Γ ×ₜ Ob.nat) ×ₜ (Ob.nat ×ₜ Ob.nat)) := Mor.pair τ be
  let eqCompBE := Proof.prodMapPair τ Mor.id Mor.id be ⟫ Protop.Proof.pairCong (Protop.Proof.rightId τ) (Protop.Proof.leftId be)
  let d_σ := d' ∘ (Mor.fst ∘ σ); let q_σ := q ∘ (Mor.fst ∘ σ); let e_σ := e ∘ (Mor.fst ∘ σ)
  let eqD : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ τw) ≅ d_σ :=
    Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst τw ⟫ Proof.compCongR (d' ∘ Mor.fst) (Protop.Proof.pair1 τ be) ⟫
    Protop.Proof.ass d' Mor.fst τ ⟫ Proof.compCongR d' (Protop.Proof.pair1 (Mor.fst ∘ σ) k_new)
  let eqQ : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ τw) ≅ q_σ :=
    Protop.Proof.ass (q ∘ Mor.fst) Mor.fst τw ⟫ Proof.compCongR (q ∘ Mor.fst) (Protop.Proof.pair1 τ be) ⟫
    Protop.Proof.ass q Mor.fst τ ⟫ Proof.compCongR q (Protop.Proof.pair1 (Mor.fst ∘ σ) k_new)
  let eqE : (((e ∘ Mor.fst) ∘ Mor.fst) ∘ τw) ≅ e_σ :=
    Protop.Proof.ass (e ∘ Mor.fst) Mor.fst τw ⟫ Proof.compCongR (e ∘ Mor.fst) (Protop.Proof.pair1 τ be) ⟫
    Protop.Proof.ass e Mor.fst τ ⟫ Proof.compCongR e (Protop.Proof.pair1 (Mor.fst ∘ σ) k_new)
  let eqK : ((Mor.snd ∘ Mor.fst) ∘ τw) ≅ k_new :=
    Protop.Proof.ass Mor.snd Mor.fst τw ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 τ be) ⟫ Protop.Proof.pair2 (Mor.fst ∘ σ) k_new
  let eqB : ((Mor.fst ∘ Mor.snd) ∘ τw) ≅ b_new :=
    Protop.Proof.ass Mor.fst Mor.snd τw ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 τ be) ⟫ Protop.Proof.pair1 b_new E_new
  let eqEv : ((Mor.snd ∘ Mor.snd) ∘ τw) ≅ E_new :=
    Protop.Proof.ass Mor.snd Mor.snd τw ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 τ be) ⟫ Protop.Proof.pair2 b_new E_new
  let eqStepBE := Protop.Proof.ass _ (τ ×ₘ Mor.id) mbe ⟫ Proof.compCongR _ eqCompBE ⟫ impSubst τw _ _ ⟫ impCong
    (andSubst τw _ _ ⟫ andCong
      (andSubst τw _ _ ⟫ andCong
        (realCLtSubst τw _ _ ⟫ realCLtCong (realCZeroSubst τw)
          (complexAbsSubst τw _ ⟫ complexAbsCong (cAtSubst τw _ natZeroT ⟫ cAtCong eqQ (natZeroSubst τw))))
        (natLeSubst τw _ _ ⟫ natLeCong eqK eqD))
      (kneserInvPredSubst τw _ _ _ _ _ _ ⟫ andCong
        (realCLeCong (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong eqEv)) (complexAbsCong (cAtCong eqQ (Protop.Proof.refl _))))
          (polyTermCong eqQ eqK (realCPow2ScaleCong eqE eqB)))
        (andCong
          (forallCong (impCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD Mor.fst))
            (realCLeCong (polyTermCong (Proof.compCongL eqQ Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst))
              (realCHalfCong (Proof.compCongL (complexAbsCong (cAtCong eqQ (Protop.Proof.refl _))) Mor.fst)))))
          (forallCong (impCong (andCong (natLeCong (Protop.Proof.refl _) (Proof.compCongL eqD Mor.fst)) (natLtCong (Proof.compCongL eqK Mor.fst) (Protop.Proof.refl _)))
            (realCLeCong (polyTermCong (Proof.compCongL eqQ Mor.fst) (Protop.Proof.refl _) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst))
              (binCong realCMul (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaGCong (Proof.compCongL eqD Mor.fst))))
                (polyTermCong (Proof.compCongL eqQ Mor.fst) (Proof.compCongL eqK Mor.fst) (Proof.compCongL (realCPow2ScaleCong eqE eqB) Mor.fst)))))))))
    (kneserScanGoalSubst τw _ _ _ ⟫ kneserScanGoalCong eqD eqQ (binComp add τw _ _ ⟫ binCong add eqEv
      (binComp mul τw _ _ ⟫ binCong mul eqK (ftaStepExpSubst τw _ ⟫ ftaStepExpCong eqD))))
  impElim (entailsCong (Protop.Proof.refl θ) eqStepBE (forallElim (entailsCong (Protop.Proof.refl θ) (forallSubst τ _) hPTau) be))
    (andIntro (andIntro h0 hkNewLe) hInvNew)

private def kneserShrinkIndSucEarly {Δ Γ : Ob} {θ : Pred Δ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat)
    (σ : Δ ⟶ (Γ ×ₜ Ob.nat)) (m b E : Δ ⟶ Ob.nat)
    (hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m))
    (hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E)
    (hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ))))
    (hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
      (polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst) <c
        (realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst))) *c
          (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst))))) :
    θ ⊢ₜ kneserScanGoal (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (E +ₙ ((Mor.snd ∘ σ) *ₙ ftaStepExp (d' ∘ (Mor.fst ∘ σ)))) :=
  let d_σ := d' ∘ (Mor.fst ∘ σ); let q_σ := q ∘ (Mor.fst ∘ σ); let e_σ := e ∘ (Mor.fst ∘ σ); let k_σ := Mor.snd ∘ σ
  let r := realCPow2Scale e_σ b
  let hInv := kneserInvPredEqK d_σ q_σ e_σ (natSucT m) k_σ b E (eqSymm hkEq) hInvSuc
  let hExpLe := natLeOfAdd E (E +ₙ (k_σ *ₙ ftaStepExp d_σ)) (k_σ *ₙ ftaStepExp d_σ) (eqReflEntails θ _)
  let Δ1 := Δ ×ₜ Ob.nat; let j : Δ1 ⟶ Ob.nat := Mor.snd
  let θ1 : Pred Δ1 := (θ ∘ Mor.fst) ∧ₜ ((j ≤ₙ (d_σ ∘ Mor.fst)) ∧ₜ (j <ₙ (k_σ ∘ Mor.fst)))
  let hkEq1 : θ1 ⊢ₜ ((k_σ ∘ Mor.fst) =ₜ natSucT (m ∘ Mor.fst)) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (eqSubstMap Mor.fst k_σ (natSucT m) ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst)) (entailsSubst Mor.fst hkEq))
  let hJLeM := natLeOfSucLeSuc (natLtEqR hkEq1 (entailsTrans (andElim2 _ _) (andElim2 _ _)))
  let hAll1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hAll))
  let mEta := Mor.pair (Mor.id (X := Δ1)) j
  let eqEta : ((Mor.fst (X := Δ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ mEta) ≅ Mor.id :=
    Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
  let hPLt := impElim (entailsCong (Protop.Proof.refl θ1) (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) mEta ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _)
    (forallElim hAll1 j)) hJLeM
  let eqRhs := eqBinCong realCMul (eqReflEntails θ1 _)
    (eqTrans (entailsOfValid θ1 (eqOfProof (polyTermSubst Mor.fst _ _ _ ⟫ polyTermCong (Protop.Proof.refl _) (Protop.Proof.refl _) (Protop.Proof.refl _))))
      (polyTermEqIdx (q_σ ∘ Mor.fst) (r ∘ Mor.fst) (eqSymm (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst k_σ (natSucT m)) (entailsSubst Mor.fst hkEq))))))
  let hLower := forallIntro (impIntro (realCLeEqR eqRhs (realCLeOfLt hPLt)))
  kneserScanExit d_σ q_σ e_σ k_σ b E (E +ₙ (k_σ *ₙ ftaStepExp d_σ)) hkLe hInv hExpLe hLower

private def kneserShrinkIndSucShrink {Δ Γ : Ob} {θ : Pred Δ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat)
    (σ : Δ ⟶ (Γ ×ₜ Ob.nat)) (m b E : Δ ⟶ Ob.nat)
    (hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ))
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT)))
    (hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ))))
    (hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m))
    (hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E)
    (hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
      ((realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) +ₙ natNumT 1)) *c
          (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst)) <c
        polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst)))) :
    θ ⊢ₜ kneserScanGoal (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (E +ₙ ((Mor.snd ∘ σ) *ₙ ftaStepExp (d' ∘ (Mor.fst ∘ σ)))) :=
  let d_σ := d' ∘ (Mor.fst ∘ σ); let q_σ := q ∘ (Mor.fst ∘ σ); let e_σ := e ∘ (Mor.fst ∘ σ); let k_σ := Mor.snd ∘ σ
  let hkSucLe := natLeEqL hkEq hkLe
  let eqExNorm := existsCong (andCong (Protop.Proof.refl _) (realCLtCong
    (binCong realCMul (Protop.Proof.refl _) (polyTermSubst Mor.fst q_σ (natSucT m) (realCPow2Scale e_σ b) ⟫
      polyTermCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst) (Protop.Proof.refl _)))
    (Protop.Proof.refl _)))
  let hSteps := kneserShrinkStepInv d_σ q_σ m e_σ b E h0 hkSucLe hInvSuc (predCong eqExNorm hEx)
  existsElimCtx hSteps (
    let Δ1 := Δ ×ₜ Ob.nat; let k_new : Δ1 ⟶ Ob.nat := Mor.snd
    let σ1 := σ ∘ Mor.fst (Y := Ob.nat)
    let d1 := d' ∘ (Mor.fst ∘ σ1); let q1 := q ∘ (Mor.fst ∘ σ1); let e1 := e ∘ (Mor.fst ∘ σ1)
    let d_σ1 := d_σ ∘ Mor.fst (Y := Ob.nat); let q_σ1 := q_σ ∘ Mor.fst (Y := Ob.nat); let e_σ1 := e_σ ∘ Mor.fst (Y := Ob.nat)
    let m1 := m ∘ Mor.fst (Y := Ob.nat); let b1 := b ∘ Mor.fst (Y := Ob.nat); let E1 := E ∘ Mor.fst (Y := Ob.nat)
    let k_σ1 := k_σ ∘ Mor.fst (Y := Ob.nat)
    let b_new := b1 +ₙ ftaTau d_σ1; let E_new := E1 +ₙ ftaStepExp d_σ1
    let eqD1 : d1 ≅ d_σ1 := Protop.Proof.sym (Protop.Proof.ass d' (Mor.fst ∘ σ) Mor.fst ⟫ Proof.compCongR d' (Protop.Proof.ass Mor.fst σ Mor.fst))
    let eqQ1 : q1 ≅ q_σ1 := Protop.Proof.sym (Protop.Proof.ass q (Mor.fst ∘ σ) Mor.fst ⟫ Proof.compCongR q (Protop.Proof.ass Mor.fst σ Mor.fst))
    let eqE1 : e1 ≅ e_σ1 := Protop.Proof.sym (Protop.Proof.ass e (Mor.fst ∘ σ) Mor.fst ⟫ Proof.compCongR e (Protop.Proof.ass Mor.fst σ Mor.fst))
    let eqK1 : (Mor.snd ∘ σ1) ≅ k_σ1 := Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst)
    let hkNewLe := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let hkSucLe1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (natLeSubst Mor.fst _ _ ⟫ natLeCong (Protop.Proof.ass Mor.suc m Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hkSucLe))
    let hkNewLeD := natLeTrans hkNewLe (natLeTrans (natLeSelfSuc _ m1) hkSucLe1)
    let hkEq1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (eqSubstMap Mor.fst k_σ (natSucT m) ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc m Mor.fst)) (entailsSubst Mor.fst hkEq))
    let hkNewLtK := natLtEqR (eqSymm hkEq1) (natLtOfLeOfLt hkNewLe (natLtSelfSuc _ m1))
    let h0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
        (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q_σ natZeroT ⟫ cAtCong (Protop.Proof.sym eqQ1) (natZeroSubst Mor.fst))))
      (entailsSubst Mor.fst h0))
    let hInv1 := predCong (kneserInvPredCong (Protop.Proof.sym eqD1) (Protop.Proof.sym eqQ1) (Protop.Proof.sym eqE1)
      (Protop.Proof.refl _) (Protop.Proof.refl _) (Protop.Proof.refl _)) (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hIH1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass _ σ Mor.fst) (entailsSubst Mor.fst hIH))
    let hCall := kneserShrinkCallIH d' q e σ1 k_new b_new E_new hIH1 h0_1
      (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqD1)) hkNewLeD)
      (predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqK1)) hkNewLtK) hInv1
    let S1 := ftaStepExp d_σ1
    let hCallClean := predCong (kneserScanGoalCong eqD1 eqQ1 (binCong add (Protop.Proof.refl E_new) (binCong mul (Protop.Proof.refl k_new) (ftaStepExpCong eqD1)))) hCall
    let eqExpL : (E_new +ₙ (k_new *ₙ S1)) ≅ (E1 +ₙ (natSucT k_new *ₙ S1)) :=
      natPoly3 E1 S1 (k_new *ₙ S1) (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 2) (.atom 1))) rfl ⟫
      binCong add (Protop.Proof.refl E1)
        (binCong add (mulComm_cong k_new S1) (Protop.Proof.refl S1) ⟫ Protop.Proof.sym (mulSucR_cong S1 k_new) ⟫ mulComm_cong S1 (natSucT k_new))
    let hExpLe := predCong (natLeCong (Protop.Proof.sym eqExpL) (Protop.Proof.refl _))
      (natAddLeMono (natLeRefl _ E1) (natMulLeMono hkNewLtK (natLeRefl _ S1)))
    let hWeak := kneserScanGoalWeaken d_σ1 q_σ1 _ (E1 +ₙ (k_σ1 *ₙ S1)) hExpLe hCallClean
    predCong (Protop.Proof.sym (kneserScanGoalSubst Mor.fst d_σ q_σ (E +ₙ (k_σ *ₙ ftaStepExp d_σ)) ⟫
      kneserScanGoalCong (Protop.Proof.refl _) (Protop.Proof.refl _)
        (binComp add Mor.fst _ _ ⟫ binCong add (Protop.Proof.refl E1) (binComp mul Mor.fst _ _ ⟫ binCong mul (Protop.Proof.refl k_σ1) (ftaStepExpSubst Mor.fst d_σ))))) hWeak)

private def kneserShrinkIndSucBody {Δ Γ : Ob} {θ : Pred Δ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat)
    (σ : Δ ⟶ (Γ ×ₜ Ob.nat)) (m b E : Δ ⟶ Ob.nat)
    (hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ))
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT)))
    (hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ))))
    (hInv : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (Mor.snd ∘ σ) b E)
    (hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)) :
    θ ⊢ₜ kneserScanGoal (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (E +ₙ ((Mor.snd ∘ σ) *ₙ ftaStepExp (d' ∘ (Mor.fst ∘ σ)))) :=
  let d_σ := d' ∘ (Mor.fst ∘ σ); let q_σ := q ∘ (Mor.fst ∘ σ); let e_σ := e ∘ (Mor.fst ∘ σ)
  let hInvSuc := kneserInvPredEqK d_σ q_σ e_σ (Mor.snd ∘ σ) (natSucT m) b E hkEq hInv
  let r := realCPow2Scale e_σ b; let tM := polyTerm q_σ (natSucT m) r
  let hInvPos := predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
    (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvPos θ E))
  let hTmPos := realCLtOfLtOfLe (realCMulPos hInvPos h0) (entailsTrans hInvSuc (andElim1 _ _))
  let Pj : Pred (Δ ×ₜ Ob.nat) := polyTerm (q_σ ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) <c
    (realCOfRat (ratPow2InvT (ftaG (d_σ ∘ Mor.fst))) *c (tM ∘ Mor.fst))
  let Qj : Pred (Δ ×ₜ Ob.nat) := (realCOfRat (ratPow2InvT (ftaG (d_σ ∘ Mor.fst) +ₙ natNumT 1)) *c (tM ∘ Mor.fst)) <c
    polyTerm (q_σ ∘ Mor.fst) Mor.snd (r ∘ Mor.fst)
  let Δ1 := Δ ×ₜ Ob.nat; let θ1 : Pred Δ1 := (θ ∘ Mor.fst) ∧ₜ (Mor.snd ≤ₙ (m ∘ Mor.fst))
  let hTmPos1 : θ1 ⊢ₜ (realCZeroT <c (tM ∘ Mor.fst)) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _))
      (entailsSubst Mor.fst hTmPos))
  let eqSucG : natSucT (ftaG (d_σ ∘ Mor.fst)) ≅ (ftaG (d_σ ∘ Mor.fst) +ₙ natNumT 1) :=
    Protop.Proof.sym (binCong add (Protop.Proof.refl _) (natNumSucc_cong 0) ⟫ addSucR_cong _ natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong _))
  let hGap := realCMulLtMonoR
    (predCong (realCLtCong (Proof.compCongR realCOfRatMor (ratPow2InvCong eqSucG)) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff _ _) (ratPow2InvSucLt θ1 (ftaG (d_σ ∘ Mor.fst))))) hTmPos1
  let hCover := forallIntro (impIntro (orElimCtx (realCLtLocated (polyTerm (q_σ ∘ Mor.fst) Mor.snd (r ∘ Mor.fst)) hGap)
    (orIntro2Ctx (andElim2 _ _)) (orIntro1Ctx (andElim2 _ _))))
  let goalPred : Pred Δ := kneserScanGoal d_σ q_σ (E +ₙ ((Mor.snd ∘ σ) *ₙ ftaStepExp d_σ))
  let hEarly : (θ ∧ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ Pj)) ⊢ₜ goalPred :=
    kneserShrinkIndSucEarly d' q e σ m b E (entailsTrans (andElim1 _ _) hkEq) (entailsTrans (andElim1 _ _) hInvSuc)
      (entailsTrans (andElim1 _ _) hkLe) (andElim2 _ _)
  let hShrink : (θ ∧ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ Qj)) ⊢ₜ goalPred :=
    kneserShrinkIndSucShrink d' q e σ m b E (entailsTrans (andElim1 _ _) hIH) (entailsTrans (andElim1 _ _) h0)
      (entailsTrans (andElim1 _ _) hkLe) (entailsTrans (andElim1 _ _) hkEq) (entailsTrans (andElim1 _ _) hInvSuc) (andElim2 _ _)
  orElimCtx (finiteCotransScan Pj Qj m hCover) hEarly hShrink

private theorem kneserIndHelpers_isPure :
    (∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {E₁ E₂ : Γ ⟶ Ob.nat}
      {hd : d₁ ≅ d₂} {hq : q₁ ≅ q₂} {hE : E₁ ≅ E₂},
      hd.isPure = Bool.true → hq.isPure = Bool.true → hE.isPure = Bool.true →
      (kneserScanGoalCong hd hq hE).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      (kneserShrinkIndPred d' q e).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat}
      {hk0 : θ ⊢ₜ (k' =ₜ natZeroT)} {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k'.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → hk0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true →
      (kneserShrinkIndZero d' q e k' b E hk0 hkLe hInv).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {k_new b_new E_new : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkNewLe : θ ⊢ₜ (k_new ≤ₙ (d' ∘ (Mor.fst ∘ σ)))} {hkNewLt : θ ⊢ₜ (k_new <ₙ (Mor.snd ∘ σ))}
      {hInvNew : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) k_new b_new E_new},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      k_new.isPure = Bool.true → b_new.isPure = Bool.true → E_new.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkNewLe.isPure = Bool.true → hkNewLt.isPure = Bool.true → hInvNew.isPure = Bool.true →
      (kneserShrinkCallIH d' q e σ k_new b_new E_new hIH h0 hkNewLe hkNewLt hInvNew).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)}
      {hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
        (polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst) <c
          (realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst))) *c
            (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hkEq.isPure = Bool.true → hInvSuc.isPure = Bool.true → hkLe.isPure = Bool.true → hAll.isPure = Bool.true →
      (kneserShrinkIndSucEarly d' q e σ m b E hkEq hInvSuc hkLe hAll).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))} {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)}
      {hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E}
      {hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
        ((realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) +ₙ natNumT 1)) *c
            (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst)) <c
          polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkLe.isPure = Bool.true → hkEq.isPure = Bool.true → hInvSuc.isPure = Bool.true → hEx.isPure = Bool.true →
      (kneserShrinkIndSucShrink d' q e σ m b E hIH h0 hkLe hkEq hInvSuc hEx).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))}
      {hInv : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (Mor.snd ∘ σ) b E}
      {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hkEq.isPure = Bool.true →
      (kneserShrinkIndSucBody d' q e σ m b E hIH h0 hkLe hInv hkEq).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCMul_isPure; have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := @realCPow2ScaleSubst_isPure; have _ := @realCPow2ScaleCong_isPure
  have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCZero_eq_ofRat_isPure
  have _ := realCOrderTransfers_isPure; have _ := realCEqTransports_isPure
  have _ := @realCLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLtLocated_isPure
  have _ := @natLeOfAdd_isPure; have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeOfSucLeSuc_isPure; have _ := @natLtSelfSuc_isPure
  have _ := @natLtOfLeOfLt_isPure; have _ := @natZeroLe_isPure; have _ := @natLtToNotLe_isPure
  have _ := @natAddLeMono_isPure; have _ := @natMulLeMono_isPure; have _ := @natNumSucc_cong_isPure
  have _ := @addZeroR_cong_isPure; have _ := @addSucR_cong_isPure; have _ := @mulComm_cong_isPure; have _ := @mulSucR_cong_isPure
  have _ := @natPoly3_isPure; have _ := @ffElimCtx_isPure; have _ := @notSubst_isPure; have _ := @notCong_isPure
  have _ := @orIntro1Ctx_isPure; have _ := @orIntro2Ctx_isPure; have _ := @orElimCtx_isPure
  have _ := @existsElimCtx_isPure; have _ := @natStrongIndHyp_isPure
  have ⟨hCotrans, _, _⟩ := finiteScans_isPure; have _ := @hCotrans
  have ⟨hSLe, _⟩ := polyTermShrinkHelpers_isPure; have _ := @hSLe
  have ⟨hInvP, hInvS, _, _, _, _, _, _⟩ := polyScanPrime_isPure; have _ := @hInvP; have _ := @hInvS
  have ⟨hG, hGS, hGW, hEqIdx, hEqK, hExit⟩ := kneserExitHelpers_isPure
  have _ := @hG; have _ := @hGS; have _ := @hGW; have _ := @hEqIdx; have _ := @hEqK; have _ := @hExit
  have ⟨hIC, _, _, hStepInv⟩ := kneserStepHelpers_isPure; have _ := @hIC; have _ := @hStepInv
  have hi1 : ∀ {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {q₁ q₂ : Γ ⟶ ComplexSeq} {E₁ E₂ : Γ ⟶ Ob.nat}
      {hd : d₁ ≅ d₂} {hq : q₁ ≅ q₂} {hE : E₁ ≅ E₂},
      hd.isPure = Bool.true → hq.isPure = Bool.true → hE.isPure = Bool.true →
      (kneserScanGoalCong hd hq hE).isPure = Bool.true := by
    intro Γ d₁ d₂ q₁ q₂ E₁ E₂ hd hq hE h1 h2 h3
    dsimp only [kneserScanGoalCong, kneserScanGoal, realCHalfCong]; prove_pure
  have _ := @hi1
  have hi3 : ∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      (kneserShrinkIndPred d' q e).isPure = Bool.true := by
    intro Γ d' q e hd hq he; dsimp only [kneserShrinkIndPred]; prove_pure
  have _ := @hi3
  have hi4 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat}
      {hk0 : θ ⊢ₜ (k' =ₜ natZeroT)} {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → k'.isPure = Bool.true →
      b.isPure = Bool.true → E.isPure = Bool.true → hk0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true →
      (kneserShrinkIndZero d' q e k' b E hk0 hkLe hInv).isPure = Bool.true := by
    intro Γ θ d' q e k' b E hk0 hkLe hInv hd hq he hk hb hE h1 h2 h3
    have _ := entails_ant_isPure h1; dsimp only [kneserShrinkIndZero]; prove_pure
  have _ := @hi4
  have hi5 : ∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {k_new b_new E_new : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkNewLe : θ ⊢ₜ (k_new ≤ₙ (d' ∘ (Mor.fst ∘ σ)))} {hkNewLt : θ ⊢ₜ (k_new <ₙ (Mor.snd ∘ σ))}
      {hInvNew : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) k_new b_new E_new},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      k_new.isPure = Bool.true → b_new.isPure = Bool.true → E_new.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkNewLe.isPure = Bool.true → hkNewLt.isPure = Bool.true → hInvNew.isPure = Bool.true →
      (kneserShrinkCallIH d' q e σ k_new b_new E_new hIH h0 hkNewLe hkNewLt hInvNew).isPure = Bool.true := by
    intro Δ Γ θ d' q e σ k_new b_new E_new hIH h0 hkNewLe hkNewLt hInvNew hd hq he hσ hk hb hE h1 h2 h3 h4 h5
    have _ := entails_ant_isPure h1
    dsimp only [kneserShrinkCallIH, kneserShrinkIndPred, realCHalfSubst, realCHalfCong]; prove_pure
  have _ := @hi5
  have hi6 : ∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)}
      {hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))}
      {hAll : θ ⊢ₜ forallₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ⇒ₜ
        (polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst) <c
          (realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst))) *c
            (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hkEq.isPure = Bool.true → hInvSuc.isPure = Bool.true → hkLe.isPure = Bool.true → hAll.isPure = Bool.true →
      (kneserShrinkIndSucEarly d' q e σ m b E hkEq hInvSuc hkLe hAll).isPure = Bool.true := by
    intro Δ Γ θ d' q e σ m b E hkEq hInvSuc hkLe hAll hd hq he hσ hm hb hE h1 h2 h3 h4
    have _ := entails_ant_isPure h1; dsimp only [kneserShrinkIndSucEarly]; prove_pure
  have _ := @hi6
  have hi7 : ∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))} {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)}
      {hInvSuc : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (natSucT m) b E}
      {hEx : θ ⊢ₜ existsₜ (X := Ob.nat) ((Mor.snd ≤ₙ (m ∘ Mor.fst)) ∧ₜ
        ((realCOfRat (ratPow2InvT (ftaG ((d' ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) +ₙ natNumT 1)) *c
            (polyTerm (q ∘ (Mor.fst ∘ σ)) (natSucT m) (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b) ∘ Mor.fst)) <c
          polyTerm ((q ∘ (Mor.fst ∘ σ)) ∘ Mor.fst) Mor.snd (realCPow2Scale (e ∘ (Mor.fst ∘ σ)) b ∘ Mor.fst)))},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkLe.isPure = Bool.true → hkEq.isPure = Bool.true → hInvSuc.isPure = Bool.true → hEx.isPure = Bool.true →
      (kneserShrinkIndSucShrink d' q e σ m b E hIH h0 hkLe hkEq hInvSuc hEx).isPure = Bool.true := by
    intro Δ Γ θ d' q e σ m b E hIH h0 hkLe hkEq hInvSuc hEx hd hq he hσ hm hb hE h1 h2 h3 h4 h5 h6
    have _ := entails_ant_isPure h1; dsimp only [kneserShrinkIndSucShrink]; prove_pure
  have _ := @hi7
  have hi8 : ∀ {Δ Γ : Ob} {θ : Pred Δ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat}
      {σ : Δ ⟶ (Γ ×ₜ Ob.nat)} {m b E : Δ ⟶ Ob.nat}
      {hIH : θ ⊢ₜ (natStrongIndHyp (kneserShrinkIndPred d' q e) ∘ σ)}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (q ∘ (Mor.fst ∘ σ)) natZeroT))}
      {hkLe : θ ⊢ₜ ((Mor.snd ∘ σ) ≤ₙ (d' ∘ (Mor.fst ∘ σ)))}
      {hInv : θ ⊢ₜ kneserInvPred (d' ∘ (Mor.fst ∘ σ)) (q ∘ (Mor.fst ∘ σ)) (e ∘ (Mor.fst ∘ σ)) (Mor.snd ∘ σ) b E}
      {hkEq : θ ⊢ₜ ((Mor.snd ∘ σ) =ₜ natSucT m)},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true → σ.isPure = Bool.true →
      m.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      hIH.isPure = Bool.true → h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true → hkEq.isPure = Bool.true →
      (kneserShrinkIndSucBody d' q e σ m b E hIH h0 hkLe hInv hkEq).isPure = Bool.true := by
    intro Δ Γ θ d' q e σ m b E hIH h0 hkLe hInv hkEq hd hq he hσ hm hb hE h1 h2 h3 h4 h5
    have _ := entails_ant_isPure h1; dsimp only [kneserShrinkIndSucBody]; prove_pure
  exact ⟨hi1, hi3, hi4, hi5, hi6, hi7, hi8⟩

private def polyScanShrinkValid {Γ : Ob} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (e : Γ ⟶ Ob.nat) :
    Valid (kneserShrinkIndPred d' q e) :=
  Protop.Proof.delayFalse (fun () =>
    let ctx := Γ ×ₜ Ob.nat; let k' : ctx ⟶ Ob.nat := Mor.snd
    let P := kneserShrinkIndPred d' q e
    let hZ : (natStrongIndHyp P ∧ₜ (k' =ₜ natZeroT)) ⊢ₜ P :=
      let Γ1 := ctx ×ₜ (Ob.nat ×ₜ Ob.nat)
      let b : Γ1 ⟶ Ob.nat := Mor.fst ∘ Mor.snd; let E : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.snd
      let d2 := (d' ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst; let q2 := (q ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst
      let e2 := (e ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst; let k2 := k' ∘ Mor.fst (Y := Ob.nat ×ₜ Ob.nat)
      let hk0 := entailsTrans (andElim1 _ _) (entailsTrans (entailsSubst Mor.fst (andElim2 _ _))
        (predCong (eqSubstMap Mor.fst k' natZeroT ⟫ eqCongTerm (Protop.Proof.refl _) (natZeroSubst Mor.fst)) (entailsRefl _)))
      let hkLe := entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _))
      let hInv := entailsTrans (andElim2 _ _) (andElim2 _ _)
      forallIntro (impIntro (kneserShrinkIndZero d2 q2 e2 k2 b E hk0 hkLe hInv))
    let hS : ((natStrongIndHyp P ∘ Mor.fst) ∧ₜ ((k' ∘ Mor.fst) =ₜ natSucT Mor.snd)) ⊢ₜ (P ∘ Mor.fst) :=
      let σ_m : (ctx ×ₜ Ob.nat) ⟶ ctx := Mor.fst; let m : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let Γ2 := (ctx ×ₜ Ob.nat) ×ₜ (Ob.nat ×ₜ Ob.nat)
      let b : Γ2 ⟶ Ob.nat := Mor.fst ∘ Mor.snd; let E : Γ2 ⟶ Ob.nat := Mor.snd ∘ Mor.snd
      let p := σ_m ×ₘ Mor.id (X := Ob.nat ×ₜ Ob.nat)
      let σ_ind : Γ2 ⟶ ctx := Mor.fst ∘ Mor.fst
      let eqD := Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst p ⟫ Proof.compCongR (d' ∘ Mor.fst) (Proof.fstProdMap σ_m Mor.id) ⟫ Protop.Proof.ass d' Mor.fst σ_ind
      let eqQ := Protop.Proof.ass (q ∘ Mor.fst) Mor.fst p ⟫ Proof.compCongR (q ∘ Mor.fst) (Proof.fstProdMap σ_m Mor.id) ⟫ Protop.Proof.ass q Mor.fst σ_ind
      let eqE := Protop.Proof.ass (e ∘ Mor.fst) Mor.fst p ⟫ Proof.compCongR (e ∘ Mor.fst) (Proof.fstProdMap σ_m Mor.id) ⟫ Protop.Proof.ass e Mor.fst σ_ind
      let eqK := Protop.Proof.ass k' Mor.fst p ⟫ Proof.compCongR k' (Proof.fstProdMap σ_m Mor.id)
      let eqB := Protop.Proof.ass Mor.fst Mor.snd p ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ_m Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqEv := Protop.Proof.ass Mor.snd Mor.snd p ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ_m Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let eqBody := impSubst p _ _ ⟫ impCong
        (andSubst p _ _ ⟫ andCong
          (andSubst p _ _ ⟫ andCong (realCLtSubst p _ _ ⟫ realCLtCong (realCZeroSubst p)
            (complexAbsSubst p _ ⟫ complexAbsCong (cAtSubst p _ natZeroT ⟫ cAtCong eqQ (natZeroSubst p))))
            (natLeSubst p _ _ ⟫ natLeCong eqK eqD))
          (kneserInvPredSubst p _ _ _ _ _ _ ⟫ kneserInvPredCong eqD eqQ eqE eqK eqB eqEv))
        (kneserScanGoalSubst p _ _ _ ⟫ kneserScanGoalCong eqD eqQ (binComp add p _ _ ⟫ binCong add eqEv (binComp mul p _ _ ⟫ binCong mul eqK (ftaStepExpSubst p _ ⟫ ftaStepExpCong eqD))))
      let h0 := entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim1 _ _))
      let hkLe := entailsTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _))
      let hInv := entailsTrans (andElim2 _ _) (andElim2 _ _)
      let hIH := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass (natStrongIndHyp P) σ_m Mor.fst) (entailsSubst Mor.fst (andElim1 _ _)))
      let hkEq := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst (k' ∘ σ_m) (natSucT m) ⟫
        eqCongTerm (Protop.Proof.ass k' σ_m Mor.fst) (Protop.Proof.ass Mor.suc m Mor.fst)) (entailsSubst Mor.fst (andElim2 _ _)))
      let hGoal := kneserShrinkIndSucBody d' q e σ_ind (m ∘ Mor.fst) b E hIH h0 hkLe hInv hkEq
      predCong (Protop.Proof.sym (forallSubst σ_m _)) (forallIntro (predCong (Protop.Proof.sym eqBody) (impIntro hGoal)))
    natStrongInd P (natCaseAtInd k' hZ hS))
  (by exact natStrongInd_extEq _ _)

private def polyScanShrinkInd {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (e k' b E : Γ ⟶ Ob.nat)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hkLe : θ ⊢ₜ (k' ≤ₙ d'))
    (hInv : θ ⊢ₜ kneserInvPred d' q e k' b E) :
    θ ⊢ₜ kneserScanGoal d' q (E +ₙ (k' *ₙ ftaStepExp d')) :=
  let σk : Γ ⟶ (Γ ×ₜ Ob.nat) := Mor.pair (Mor.id (X := Γ)) k'
  let hValid := entailsOfValid θ (validCong (forallSubst σk _) (validSubst σk (polyScanShrinkValid d' q e)))
  let be := Mor.pair b E; let mbe := Mor.pair (Mor.id (X := Γ)) be; let σbe : Γ ⟶ ((Γ ×ₜ Ob.nat) ×ₜ (Ob.nat ×ₜ Ob.nat)) := Mor.pair σk be
  let eqComp := Proof.prodMapPair σk Mor.id Mor.id be ⟫ Protop.Proof.pairCong (Protop.Proof.rightId σk) (Protop.Proof.leftId be)
  let eqD : (((d' ∘ Mor.fst) ∘ Mor.fst) ∘ σbe) ≅ d' :=
    Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst σbe ⟫ Proof.compCongR (d' ∘ Mor.fst) (Protop.Proof.pair1 σk be) ⟫ Protop.Proof.ass d' Mor.fst σk ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId d'
  let eqQ : (((q ∘ Mor.fst) ∘ Mor.fst) ∘ σbe) ≅ q :=
    Protop.Proof.ass (q ∘ Mor.fst) Mor.fst σbe ⟫ Proof.compCongR (q ∘ Mor.fst) (Protop.Proof.pair1 σk be) ⟫ Protop.Proof.ass q Mor.fst σk ⟫ Proof.compCongR q (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId q
  let eqE : (((e ∘ Mor.fst) ∘ Mor.fst) ∘ σbe) ≅ e :=
    Protop.Proof.ass (e ∘ Mor.fst) Mor.fst σbe ⟫ Proof.compCongR (e ∘ Mor.fst) (Protop.Proof.pair1 σk be) ⟫ Protop.Proof.ass e Mor.fst σk ⟫ Proof.compCongR e (Protop.Proof.pair1 _ k') ⟫ Protop.Proof.rightId e
  let eqK : ((Mor.snd ∘ Mor.fst) ∘ σbe) ≅ k' :=
    Protop.Proof.ass Mor.snd Mor.fst σbe ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σk be) ⟫ Protop.Proof.pair2 _ k'
  let eqB : ((Mor.fst ∘ Mor.snd) ∘ σbe) ≅ b :=
    Protop.Proof.ass Mor.fst Mor.snd σbe ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 σk be) ⟫ Protop.Proof.pair1 b E
  let eqEv : ((Mor.snd ∘ Mor.snd) ∘ σbe) ≅ E :=
    Protop.Proof.ass Mor.snd Mor.snd σbe ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 σk be) ⟫ Protop.Proof.pair2 b E
  let eqStep := Protop.Proof.ass _ (σk ×ₘ Mor.id) mbe ⟫ Proof.compCongR _ eqComp ⟫ impSubst σbe _ _ ⟫ impCong
    (andSubst σbe _ _ ⟫ andCong
      (andSubst σbe _ _ ⟫ andCong (realCLtSubst σbe _ _ ⟫ realCLtCong (realCZeroSubst σbe)
        (complexAbsSubst σbe _ ⟫ complexAbsCong (cAtSubst σbe _ natZeroT ⟫ cAtCong eqQ (natZeroSubst σbe))))
        (natLeSubst σbe _ _ ⟫ natLeCong eqK eqD))
      (kneserInvPredSubst σbe _ _ _ _ _ _ ⟫ kneserInvPredCong eqD eqQ eqE eqK eqB eqEv))
    (kneserScanGoalSubst σbe _ _ _ ⟫ kneserScanGoalCong eqD eqQ (binComp add σbe _ _ ⟫ binCong add eqEv (binComp mul σbe _ _ ⟫ binCong mul eqK (ftaStepExpSubst σbe _ ⟫ ftaStepExpCong eqD))))
  impElim (entailsCong (Protop.Proof.refl θ) eqStep (forallElim hValid be)) (andIntro (andIntro h0 hkLe) hInv)

private theorem polyScanShrink_isPure :
    (∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      (polyScanShrinkValid d' q e).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true →
      (polyScanShrinkInd d' q e k' b E h0 hkLe hInv).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCMul_isPure; have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure
  have _ := @polyTerm_isPure; have _ := @realCPow2Scale_isPure; have _ := @realCPow2ScaleCong_isPure
  have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @natCaseAtInd_isPure; have _ := @natStrongInd_isPure; have _ := @natStrongIndHyp_isPure
  have ⟨hInvP, hInvS, _, _, _, _, _, _⟩ := polyScanPrime_isPure; have _ := @hInvP; have _ := @hInvS
  have ⟨hIC, _, _, _⟩ := kneserStepHelpers_isPure; have _ := @hIC
  have ⟨hG, hGS, _, _, _, _⟩ := kneserExitHelpers_isPure; have _ := @hG; have _ := @hGS
  have ⟨hGC, hP, hZ, _, _, _, hSuc⟩ := kneserIndHelpers_isPure
  have _ := @hGC; have _ := @hP; have _ := @hZ; have _ := @hSuc
  have hs1 : ∀ {Γ : Ob} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e : Γ ⟶ Ob.nat},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      (polyScanShrinkValid d' q e).isPure = Bool.true := by
    intro Γ d' q e hd hq he
    have _ : Γ.isPure = Bool.true := Ob.dom_isPure_of_mor hd
    dsimp only [polyScanShrinkValid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  have _ := @hs1
  have hs2 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {e k' b E : Γ ⟶ Ob.nat}
      {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))} {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hInv : θ ⊢ₜ kneserInvPred d' q e k' b E},
      d'.isPure = Bool.true → q.isPure = Bool.true → e.isPure = Bool.true →
      k'.isPure = Bool.true → b.isPure = Bool.true → E.isPure = Bool.true →
      h0.isPure = Bool.true → hkLe.isPure = Bool.true → hInv.isPure = Bool.true →
      (polyScanShrinkInd d' q e k' b E h0 hkLe hInv).isPure = Bool.true := by
    intro Γ θ d' q e k' b E h0 hkLe hInv hd hq he hk hb hE h1 h2 h3
    have _ := entails_ant_isPure h1; dsimp only [polyScanShrinkInd]; prove_pure
  exact ⟨hs1, hs2⟩

def polyScanKneser {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))) :
    θ ⊢ₜ existsₜ (X := Ob.nat) (existsₜ (X := ℝ_C)
      (let k' : ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
       let r : ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
       let d2 := (d' ∘ Mor.fst) ∘ Mor.fst; let q2 := (q ∘ Mor.fst) ∘ Mor.fst
       let a2 := complexAbs (cAt q2 natZeroT)
       ((k' ≤ₙ d2) ∧ₜ (realCZeroT <c r)) ∧ₜ
       ((polyTerm q2 k' r ≤c realCHalfT a2) ∧ₜ
        (((realCOfRat (ratPow2InvT (ftaTotalExp d2)) *c a2) ≤c polyTerm q2 k' r) ∧ₜ
         forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d2 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
           (polyTerm (q2 ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
             (realCOfRat (ratPow2InvT (ftaG (d2 ∘ Mor.fst))) *c polyTerm (q2 ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst)))))))) :=
  let targetBody : Pred ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) :=
    let k' : ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let r : ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
    let d2 := (d' ∘ Mor.fst) ∘ Mor.fst; let q2 := (q ∘ Mor.fst) ∘ Mor.fst
    let a2 := complexAbs (cAt q2 natZeroT)
    ((k' ≤ₙ d2) ∧ₜ (realCZeroT <c r)) ∧ₜ
    ((polyTerm q2 k' r ≤c realCHalfT a2) ∧ₜ
     (((realCOfRat (ratPow2InvT (ftaTotalExp d2)) *c a2) ≤c polyTerm q2 k' r) ∧ₜ
      forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d2 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
        (polyTerm (q2 ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
          (realCOfRat (ratPow2InvT (ftaG (d2 ∘ Mor.fst))) *c polyTerm (q2 ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))))
  existsElimCtx (polyScanPrime d' q h0 hLead) (
    let Γ1 := Γ ×ₜ ((Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat)
    let e1 : Γ1 ⟶ Ob.nat := Mor.fst ∘ Mor.fst ∘ Mor.snd
    let b1 : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.fst ∘ Mor.snd
    let k1 : Γ1 ⟶ Ob.nat := Mor.snd ∘ Mor.snd
    let d1 := d' ∘ Mor.fst; let q1 := q ∘ Mor.fst; let S1 := ftaStepExp d1
    let h0_1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
        (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst Mor.fst))))
      (entailsSubst Mor.fst h0))
    let hk1Le := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let hInv1 := entailsTrans (andElim2 _ _) (andElim2 _ _)
    let hGoalS := polyScanShrinkInd d1 q1 e1 k1 b1 S1 h0_1 hk1Le hInv1
    let eqExpL : (S1 +ₙ (k1 *ₙ S1)) ≅ (natSucT k1 *ₙ S1) :=
      addComm_cong S1 (k1 *ₙ S1) ⟫ binCong add (mulComm_cong k1 S1) (Protop.Proof.refl S1) ⟫
      Protop.Proof.sym (mulSucR_cong S1 k1) ⟫ mulComm_cong S1 (natSucT k1)
    let hKSucLeD := predCong (natLeCong (natPoly1 k1 (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
      (natPoly1 d1 (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)) (natAddLeMono hk1Le (natLeRefl _ (natNumT 1)))
    let hExpLe := predCong (natLeCong (Protop.Proof.sym eqExpL) (Protop.Proof.refl _))
      (natLeTrans (natMulLeMono hKSucLeD (natLeRefl _ S1)) (natLeOfAdd (natSucT d1 *ₙ S1) (ftaTotalExp d1) (ftaG d1) (eqReflEntails _ _)))
    let hGoalTot := kneserScanGoalWeaken d1 q1 _ (ftaTotalExp d1) hExpLe hGoalS
    existsElimCtx hGoalTot (
      let Γ2 := Γ1 ×ₜ (Ob.nat ×ₜ ℝ_C)
      let k_out : Γ2 ⟶ Ob.nat := Mor.fst ∘ Mor.snd; let r_out : Γ2 ⟶ ℝ_C := Mor.snd ∘ Mor.snd
      let σ_inner : Γ2 ⟶ (Γ ×ₜ Ob.nat) := Mor.pair (Mor.fst ∘ Mor.fst) k_out
      let σkr : Γ2 ⟶ ((Γ ×ₜ Ob.nat) ×ₜ ℝ_C) := Mor.pair σ_inner r_out
      let mkr := σkr ×ₘ Mor.id (X := Ob.nat)
      let eqKt := Protop.Proof.ass Mor.snd Mor.fst σkr ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ_inner r_out) ⟫ Protop.Proof.pair2 _ k_out
      let eqRt := Protop.Proof.pair2 σ_inner r_out
      let eqDt := Protop.Proof.ass (d' ∘ Mor.fst) Mor.fst σkr ⟫ Proof.compCongR (d' ∘ Mor.fst) (Protop.Proof.pair1 σ_inner r_out) ⟫
        Protop.Proof.ass d' Mor.fst σ_inner ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ k_out) ⟫ Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)
      let eqQt := Protop.Proof.ass (q ∘ Mor.fst) Mor.fst σkr ⟫ Proof.compCongR (q ∘ Mor.fst) (Protop.Proof.pair1 σ_inner r_out) ⟫
        Protop.Proof.ass q Mor.fst σ_inner ⟫ Proof.compCongR q (Protop.Proof.pair1 _ k_out) ⟫ Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
      let eqAt := complexAbsSubst σkr _ ⟫ complexAbsCong (cAtSubst σkr _ natZeroT ⟫ cAtCong eqQt (natZeroSubst σkr))
      let eqD2t := Protop.Proof.ass ((d' ∘ Mor.fst) ∘ Mor.fst) Mor.fst mkr ⟫ Proof.compCongR ((d' ∘ Mor.fst) ∘ Mor.fst) (Proof.fstProdMap σkr Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass ((d' ∘ Mor.fst) ∘ Mor.fst) σkr Mor.fst) ⟫ Proof.compCongL eqDt Mor.fst
      let eqQ2t := Protop.Proof.ass ((q ∘ Mor.fst) ∘ Mor.fst) Mor.fst mkr ⟫ Proof.compCongR ((q ∘ Mor.fst) ∘ Mor.fst) (Proof.fstProdMap σkr Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass ((q ∘ Mor.fst) ∘ Mor.fst) σkr Mor.fst) ⟫ Proof.compCongL eqQt Mor.fst
      let eqK2t := Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst mkr ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Proof.fstProdMap σkr Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σkr Mor.fst) ⟫ Proof.compCongL eqKt Mor.fst
      let eqR2t := Protop.Proof.ass Mor.snd Mor.fst mkr ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σkr Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd σkr Mor.fst) ⟫ Proof.compCongL eqRt Mor.fst
      let eqJ := Proof.sndProdMap σkr Mor.id ⟫ Protop.Proof.leftId Mor.snd
      let eqSub := andSubst σkr _ _ ⟫ andCong
        (andSubst σkr _ _ ⟫ andCong (natLeSubst σkr _ _ ⟫ natLeCong eqKt eqDt) (realCLtSubst σkr _ _ ⟫ realCLtCong (realCZeroSubst σkr) eqRt))
        (andSubst σkr _ _ ⟫ andCong
          (realCLeSubst σkr _ _ ⟫ realCLeCong (polyTermSubst σkr _ _ _ ⟫ polyTermCong eqQt eqKt eqRt) (realCHalfSubst σkr _ ⟫ realCHalfCong eqAt))
          (andSubst σkr _ _ ⟫ andCong
            (realCLeSubst σkr _ _ ⟫ realCLeCong (binComp realCMul σkr _ _ ⟫ binCong realCMul
              (realCOfRatSubst σkr _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst σkr _ ⟫ ratPow2InvCong (ftaTotalExpSubst σkr _ ⟫ ftaTotalExpCong eqDt ⟫ Protop.Proof.sym (ftaTotalExpSubst Mor.fst d1)))) eqAt)
              (polyTermSubst σkr _ _ _ ⟫ polyTermCong eqQt eqKt eqRt))
            (forallSubst σkr _ ⟫ forallCong (impSubst mkr _ _ ⟫ impCong
              (andSubst mkr _ _ ⟫ andCong (natLeSubst mkr _ _ ⟫ natLeCong eqJ eqD2t) (notSubst mkr _ ⟫ notCong (eqSubstMap mkr _ _ ⟫ eqCongTerm eqJ eqK2t)))
              (realCLeSubst mkr _ _ ⟫ realCLeCong (polyTermSubst mkr _ _ _ ⟫ polyTermCong eqQ2t eqJ eqR2t)
                (binComp realCMul mkr _ _ ⟫ binCong realCMul
                  (realCOfRatSubst mkr _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst mkr _ ⟫ ratPow2InvCong (ftaGSubst mkr _ ⟫ ftaGCong eqD2t)))
                  (polyTermSubst mkr _ _ _ ⟫ polyTermCong eqQ2t eqK2t eqR2t)))))))
      let hExInner := existsIntroCtxAt (φ := targetBody) σ_inner r_out (predCong (Protop.Proof.sym eqSub) (andElim2 _ _))
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass (existsₜ (X := Ob.nat) (existsₜ (X := ℝ_C) targetBody)) Mor.fst Mor.fst))
        (existsIntroCtxAt (φ := existsₜ (X := ℝ_C) targetBody) (Mor.fst (X := Γ) (Y := (Ob.nat ×ₜ Ob.nat) ×ₜ Ob.nat) ∘ Mor.fst) k_out hExInner)))

theorem polyScanKneser_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq}
    {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
    {hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d'))}
    (hd : d'.isPure = Bool.true) (hq : q.isPure = Bool.true)
    (hh0 : h0.isPure = Bool.true) (hhL : hLead.isPure = Bool.true) :
    (polyScanKneser d' q h0 hLead).isPure = Bool.true := by
  have _ := hd; have _ := hq; have _ := hh0; have _ := hhL; have _ := entails_ant_isPure hh0
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := complexSeqOb_isPure
  have _ := ratPow2Inv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCMul_isPure; have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := complexAbsMor_isPure; have _ := cShiftMor_isPure
  have _ := @polyTerm_isPure; have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @natZeroSubst_isPure
  have _ := @realCZeroSubst_isPure; have _ := @complexAbsSubst_isPure; have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure; have _ := @natLeOfAdd_isPure
  have _ := @natAddLeMono_isPure; have _ := @natMulLeMono_isPure; have _ := @natPoly1_isPure
  have _ := @addComm_cong_isPure; have _ := @mulComm_cong_isPure; have _ := @mulSucR_cong_isPure
  have _ := @notSubst_isPure; have _ := @notCong_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have ⟨_, _, _, _, _, _, _, hPrime⟩ := polyScanPrime_isPure; have _ := @hPrime
  have ⟨_, _, hGW, _, _, _⟩ := kneserExitHelpers_isPure; have _ := @hGW
  have ⟨_, hShrink⟩ := polyScanShrink_isPure; have _ := @hShrink
  dsimp only [polyScanKneser, realCHalfSubst, realCHalfCong]
  prove_pure

-- ============================================================
-- 4. Complex Polynomial Descent (`complexPolyDescent`)
-- ============================================================

private def complexOfRealPowUniv :
    Valid (complexOfReal (realCPow (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) =ₜ
      complexPow (complexOfReal (Mor.fst (X := ℝ_C) (Y := Ob.nat))) Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let ctx := ℝ_C ×ₜ Ob.nat
    let x0 : ℝ_C ⟶ ℝ_C := Mor.id
    let x : ctx ⟶ ℝ_C := Mor.fst; let n : ctx ⟶ Ob.nat := Mor.snd
    let φ : Pred ctx := complexOfReal (realCPow x n) =ₜ complexPow (complexOfReal x) n
    let hz : (tt (Γ := ℝ_C)) ⊢ₜ (φ ∘ Mor.pair Mor.id (natZeroT (Γ := ℝ_C))) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := ℝ_C))
      let hxS : (x ∘ σ) ≅ x0 := Protop.Proof.pair1 Mor.id natZeroT
      let hnS : (n ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := Protop.Proof.ass complexOfRealMor (realCPow x n) σ ⟫
        Proof.compCongR complexOfRealMor (realCPowSubst σ x n ⟫ realCPowCong hxS hnS ⟫ realCPowZero x0) ⟫
        Protop.Proof.sym complexOne_eq_ofReal
      let pR := complexPowSubst σ (complexOfReal x) n ⟫
        complexPowCong (Protop.Proof.ass complexOfRealMor x σ ⟫ Proof.compCongR complexOfRealMor hxS) hnS ⟫
        complexPowZero (complexOfReal x0)
      entailsOfValid tt (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl (complexOneT (Γ := ℝ_C))))
    let hs : (((tt (Γ := ℝ_C)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := ℝ_C) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := ℝ_C) ×ₘ Mor.suc
      let hxS : (x ∘ σ) ≅ x := Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst
      let hnS : (n ∘ σ) ≅ natSucT n := Proof.sndProdMap Mor.id Mor.suc
      let pL := Protop.Proof.ass complexOfRealMor (realCPow x n) σ ⟫
        Proof.compCongR complexOfRealMor (realCPowSubst σ x n ⟫ realCPowCong hxS hnS ⟫ realCPowSuc x n) ⟫
        complexOfRealMul x (realCPow x n)
      let pR := complexPowSubst σ (complexOfReal x) n ⟫
        complexPowCong (Protop.Proof.ass complexOfRealMor x σ ⟫ Proof.compCongR complexOfRealMor hxS) hnS ⟫
        complexPowSuc (complexOfReal x) n
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong complexMul (eqReflEntails _ (complexOfReal x)) (andElim2 _ _))
    validOfTt (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs)))
  (by exact validOfTt_extEq (entailsCong_extEq_of_h _ _ _ (natInd_extEq _ _ _)))

private theorem complexOfRealPowUniv_isPure : complexOfRealPowUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexPowMor_isPure; have _ := realCPowMor_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hORM, _⟩ := complexAlgebraLaws_isPure
  have hORMul : ∀ {Γ : Ob} {x y : Γ ⟶ ℝ_C}, x.isPure = Bool.true → y.isPure = Bool.true →
      (complexOfRealMul x y).isPure = Bool.true := fun hx hy => (hORM hx hy).2.2.2.1
  have _ := @hORMul; have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  have _ := @realCPowZero_isPure; have _ := @realCPowSuc_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @complexPowZero_isPure; have _ := @complexPowSuc_isPure
  have _ := @natInd_isPure; have _ := @validOfTt_isPure
  dsimp only [complexOfRealPowUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexOfRealPow {Γ : Ob} (x : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) :
    complexOfReal (realCPow x n) ≅ complexPow (complexOfReal x) n :=
  Protop.Proof.delayFalse (fun () =>
    let σ := Mor.pair x n
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm
      (Protop.Proof.ass complexOfRealMor (realCPow Mor.fst Mor.snd) σ ⟫
        Proof.compCongR complexOfRealMor (realCPowSubst σ Mor.fst Mor.snd ⟫ realCPowCong (Protop.Proof.pair1 x n) (Protop.Proof.pair2 x n)))
      (complexPowSubst σ (complexOfReal Mor.fst) Mor.snd ⟫
        complexPowCong (Protop.Proof.ass complexOfRealMor Mor.fst σ ⟫ Proof.compCongR complexOfRealMor (Protop.Proof.pair1 x n)) (Protop.Proof.pair2 x n))
    proofOfEq (validCong eqSub (validSubst σ complexOfRealPowUniv)))
  (by exact proofOfEq_extEq _ rfl)

theorem complexOfRealPow_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexOfRealPow x n).isPure = Bool.true := by
  have _ := hx; have _ := hn; have _ := complexOfRealPowUniv_isPure
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexPowMor_isPure; have _ := realCPowMor_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure
  have _ := @complexPowSubst_isPure; have _ := @complexPowCong_isPure; have _ := @proofOfEq_isPure
  dsimp only [complexOfRealPow]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realCPosOfMulPosL {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hMul : θ ⊢ₜ (realCZeroT <c (x *c y))) (hx : θ ⊢ₜ (realCZeroT ≤c x)) :
    θ ⊢ₜ (realCZeroT <c x) :=
  existsElimCtx (realCUpperNat θ y) (
    let Γ1 := Γ ×ₜ Ob.nat
    let θ1 := (θ ∘ Mor.fst) ∧ₜ ((y ∘ Mor.fst) <c realCOfNat Mor.snd)
    let K : Γ1 ⟶ Ob.nat := Mor.snd
    let x1 : Γ1 ⟶ ℝ_C := x ∘ Mor.fst; let y1 : Γ1 ⟶ ℝ_C := y ∘ Mor.fst
    let hMul1 : θ1 ⊢ₜ (realCZeroT <c (x1 *c y1)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) (binComp realCMul Mor.fst x y)) (entailsSubst Mor.fst hMul))
    let hx1 : θ1 ⊢ₜ (realCZeroT ≤c x1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
        (realCLeSubst Mor.fst _ _ ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hx))
    let hKLePow : θ1 ⊢ₜ (realCOfNat K ≤c realCOfNat (natPow2T K)) :=
      iffValidBwd (realCOfNatLeIff K (natPow2T K)) (natLeTrans (natLeSelfSuc θ1 K) (pow2GeSucc θ1 K))
    let hYLePow : θ1 ⊢ₜ (y1 ≤c realCOfNat (natPow2T K)) := realCLeOfLt (realCLtOfLtOfLe (andElim2 _ _) hKLePow)
    let hPosPow : θ1 ⊢ₜ (realCZeroT <c (x1 *c realCOfNat (natPow2T K))) :=
      realCLtOfLtOfLe hMul1 (realCMulLeMonoL hx1 hYLePow)
    let invK := realCOfRat (ratPow2InvT K)
    let h0LtInvK : θ1 ⊢ₜ (realCZeroT <c invK) :=
      predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT K)) (ratPow2InvPos θ1 K))
    let hScaledPos : θ1 ⊢ₜ ((realCZeroT *c invK) <c ((x1 *c realCOfNat (natPow2T K)) *c invK)) :=
      realCMulLtMonoR hPosPow h0LtInvK
    let eqZeroL : (realCZeroT *c invK) ≅ (realCZeroT (Γ := Γ1)) := realCPoly1 invK (.mul .zero (.atom 0)) .zero rfl
    let eqCancelR : ((x1 *c realCOfNat (natPow2T K)) *c invK) ≅ x1 :=
      realCPoly3 x1 (realCOfNat (natPow2T K)) invK
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
      binCong realCMul (Protop.Proof.refl x1) (realCPow2MulInv K) ⟫
      realCPoly1 x1 (.mul (.atom 0) .one) (.atom 0) rfl
    let h0LtX1 : θ1 ⊢ₜ (realCZeroT <c x1) := predCong (realCLtCong eqZeroL eqCancelR) hScaledPos
    let eqBack : ((realCZeroT <c x) ∘ Mor.fst (Y := Ob.nat)) ≅ (realCZeroT <c x1) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)
    predCong (Protop.Proof.sym eqBack) h0LtX1)

private theorem realCPosOfMulPosL_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hMul : θ ⊢ₜ (realCZeroT <c (x *c y))} {hx : θ ⊢ₜ (realCZeroT ≤c x)}
    (hhM : hMul.isPure = Bool.true) (hhx : hx.isPure = Bool.true) :
    (realCPosOfMulPosL hMul hx).isPure = Bool.true := by
  have _ := hhM; have _ := hhx; have _ := entails_ant_isPure hhx
  have _ := realCOb_isPure; have _ := ratOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCMul_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := @realCUpperNat_isPure; have _ := @realCOfNatLeIff_isPure; have _ := @natLeSelfSuc_isPure; have _ := @pow2GeSucc_isPure
  have _ := @natLeTrans_isPure; have _ := @iffValidBwd_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @realCMulLtMonoR_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := @realCPow2MulInv_isPure
  have _ := realCEqTransports_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLeSubst_isPure; have _ := @realCZeroSubst_isPure
  have _ := @existsElimCtx_isPure; prove_pure

private def complexAbsAddSqId {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℂ) :
    θ ⊢ₜ ((complexAbs (a +ℂ b) *c complexAbs (a +ℂ b)) =ₜ
      (((complexAbs a *c complexAbs a) +c (complexAbs b *c complexAbs b)) +c
        (complexRe (complexConjT a *ℂ b) +c complexRe (complexConjT a *ℂ b)))) :=
  let a1 := complexRe a; let a2 := complexIm a; let b1 := complexRe b; let b2 := complexIm b
  let eqSqN : complexNormSq (a +ℂ b) ≅
      ((complexNormSq a +c complexNormSq b) +c
        (complexRe (complexConjT a *ℂ b) +c complexRe (complexConjT a *ℂ b))) :=
    let eqReX : complexRe (complexConjT a *ℂ b) ≅ ((a1 *c b1) -c (realCNegT a2 *c b2)) :=
      complexReMul (complexConjT a) b ⟫
      binCong realCAdd (binCong realCMul (complexReConj a) (Protop.Proof.refl b1))
        (Proof.compCongR realCNeg (binCong realCMul (complexImConj a) (Protop.Proof.refl b2)))
    complexNormSqDef_cong (a +ℂ b) ⟫
    binCong realCAdd (binCong realCMul (complexReAdd a b) (complexReAdd a b))
      (binCong realCMul (complexImAdd a b) (complexImAdd a b)) ⟫
    realCPoly4 a1 a2 b1 b2
      (.add (.mul (.add (.atom 0) (.atom 2)) (.add (.atom 0) (.atom 2)))
            (.mul (.add (.atom 1) (.atom 3)) (.add (.atom 1) (.atom 3))))
      (.add (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
                  (.add (.mul (.atom 2) (.atom 2)) (.mul (.atom 3) (.atom 3))))
            (.add (.sub (.mul (.atom 0) (.atom 2)) (.mul (.neg (.atom 1)) (.atom 3)))
                  (.sub (.mul (.atom 0) (.atom 2)) (.mul (.neg (.atom 1)) (.atom 3))))) rfl ⟫
    binCong realCAdd (binCong realCAdd (Protop.Proof.sym (complexNormSqDef_cong a)) (Protop.Proof.sym (complexNormSqDef_cong b)))
      (binCong realCAdd (Protop.Proof.sym eqReX) (Protop.Proof.sym eqReX))
  let hABSq : θ ⊢ₜ ((complexNormSq a +c complexNormSq b) =ₜ ((complexAbs a *c complexAbs a) +c (complexAbs b *c complexAbs b))) :=
    eqBinCong realCAdd (eqSymm (complexAbsSq (θ := θ) a)) (eqSymm (complexAbsSq (θ := θ) b))
  eqTrans (complexAbsSq (θ := θ) (a +ℂ b))
    (eqTrans (entailsOfValid θ (eqOfProof eqSqN)) (eqBinCong realCAdd hABSq (eqReflEntails θ _)))

private theorem complexAbsAddSqId_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (complexAbsAddSqId θ a b).isPure = Bool.true := by
  have _ := hθ; have _ := ha; have _ := hb
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexAbsMor_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure
  have _ := @realCPoly4_isPure; have _ := @complexAbsSq_isPure; have _ := @complexNormSqLaws_isPure
  dsimp only [complexAbsAddSqId]; prove_pure

private def complexAbsAddResidualNN {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    (hAbs : θ ⊢ₜ (complexAbs b ≤c realCHalfT (complexAbs a))) :
    θ ⊢ₜ ((((complexAbs a *c complexAbs a) +c (complexAbs b *c complexAbs b)) -c (complexAbs a *c complexAbs b)) ≤c
      ((complexAbs a -c realCHalfT (realCHalfT (complexAbs b))) *c (complexAbs a -c realCHalfT (realCHalfT (complexAbs b))))) :=
  let A := complexAbs a; let B := complexAbs b; let hA := realCHalfT A
  let h := realCHalfT B; let q := realCHalfT h; let y := A -c q
  let hBNN := complexAbsNonneg θ b
  let hHNN := realCHalfNonneg hBNN
  let hQNN := realCHalfNonneg hHNN
  let hDiffNN : θ ⊢ₜ (realCZeroT ≤c (hA -c B)) := iffValidFwd (realCSubNonnegIff B hA) hAbs
  let hTermNN : θ ⊢ₜ (realCZeroT ≤c (q *c (hA -c B))) := realCMulNonneg hQNN hDiffNN
  let hPairNN : θ ⊢ₜ (realCZeroT ≤c ((q *c (hA -c B)) +c (q *c (hA -c B)))) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps realCZeroT) (Protop.Proof.refl _)) (realCAddLeMono hTermNN hTermNN)
  let hFourNN : θ ⊢ₜ (realCZeroT ≤c (((q *c (hA -c B)) +c (q *c (hA -c B))) +c ((q *c (hA -c B)) +c (q *c (hA -c B))))) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps realCZeroT) (Protop.Proof.refl _)) (realCAddLeMono hPairNN hPairNN)
  let res := (((q *c (hA -c B)) +c (q *c (hA -c B))) +c ((q *c (hA -c B)) +c (q *c (hA -c B)))) +c (q *c q)
  let hResNN : θ ⊢ₜ (realCZeroT ≤c res) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps realCZeroT) (Protop.Proof.refl _)) (realCAddLeMono hFourNN (realCSqNonneg θ q))
  let lhs := ((A *c A) +c (B *c B)) -c (A *c B)
  let hAddRes : θ ⊢ₜ (lhs ≤c (lhs +c res)) :=
    predCong (realCLeCong (rAddZeroR_cong realCRingOps lhs) (Protop.Proof.refl _)) (realCAddLeMonoL lhs hResNN)
  let eqA := Protop.Proof.sym (realCHalfAddHalf A)
  let eqB : B ≅ ((q +c q) +c (q +c q)) :=
    Protop.Proof.sym (realCHalfAddHalf B) ⟫ binCong realCAdd (Protop.Proof.sym (realCHalfAddHalf h)) (Protop.Proof.sym (realCHalfAddHalf h))
  let qDiff := q *c (hA -c ((q +c q) +c (q +c q)))
  let eqId : (((((hA +c hA) *c (hA +c hA)) +c (((q +c q) +c (q +c q)) *c ((q +c q) +c (q +c q)))) -c
      ((hA +c hA) *c ((q +c q) +c (q +c q)))) +c (((qDiff +c qDiff) +c (qDiff +c qDiff)) +c (q *c q))) ≅
      (((hA +c hA) -c q) *c ((hA +c hA) -c q)) :=
    realCPoly2 hA q
      (.add (.sub (.add (.mul (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0)))
                        (.mul (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))
                              (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
                  (.mul (.add (.atom 0) (.atom 0)) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
            (.add (.add (.add (.mul (.atom 1) (.sub (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
                              (.mul (.atom 1) (.sub (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1))))))
                        (.add (.mul (.atom 1) (.sub (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
                              (.mul (.atom 1) (.sub (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))))
                  (.mul (.atom 1) (.atom 1))))
      (.mul (.sub (.add (.atom 0) (.atom 0)) (.atom 1)) (.sub (.add (.atom 0) (.atom 0)) (.atom 1))) rfl
  let eqLhsExpand : lhs ≅ ((((hA +c hA) *c (hA +c hA)) +c (((q +c q) +c (q +c q)) *c ((q +c q) +c (q +c q)))) -c
      ((hA +c hA) *c ((q +c q) +c (q +c q)))) :=
    binCong realCAdd (binCong realCAdd (binCong realCMul eqA eqA) (binCong realCMul eqB eqB)) (Proof.compCongR realCNeg (binCong realCMul eqA eqB))
  let eqQDiff : (q *c (hA -c B)) ≅ qDiff := binCong realCMul (Protop.Proof.refl q) (binCong realCAdd (Protop.Proof.refl hA) (Proof.compCongR realCNeg eqB))
  let eqFull : (lhs +c res) ≅ (y *c y) :=
    binCong realCAdd eqLhsExpand (binCong realCAdd (binCong realCAdd (binCong realCAdd eqQDiff eqQDiff) (binCong realCAdd eqQDiff eqQDiff)) (Protop.Proof.refl _)) ⟫
    eqId ⟫ Protop.Proof.sym (binCong realCMul (binCong realCAdd eqA (Protop.Proof.refl _)) (binCong realCAdd eqA (Protop.Proof.refl _)))
  predCong (realCLeCong (Protop.Proof.refl lhs) eqFull) hAddRes

private theorem complexAbsAddResidualNN_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    {hAbs : θ ⊢ₜ (complexAbs b ≤c realCHalfT (complexAbs a))} (hh : hAbs.isPure = Bool.true) :
    (complexAbsAddResidualNN hAbs).isPure = Bool.true := by
  have _ := hh; have _ := entails_ant_isPure hh
  have hPair := Mor.comp_rhs_isPure (entails_cons_isPure hh)
  have _ := Mor.comp_rhs_isPure (Mor.pair_fst_isPure hPair)
  have _ := Mor.comp_rhs_isPure (Mor.comp_rhs_isPure (Mor.pair_snd_isPure hPair))
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexAbsMor_isPure; have _ := realCHalfMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCRingOps_isPure; have _ := @realCPoly2_isPure
  have _ := @realCSubNonnegIff_isPure; have _ := @iffValidFwd_isPure; have _ := @realCSqNonneg_isPure; have _ := @realCMulNonneg_isPure
  have _ := @realCHalfAddHalf_isPure; have _ := @realCHalfNonneg_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCAddLeMono_isPure; have ⟨hAddLeL, _⟩ := realCAddLeMonoLR_isPure; have _ := @hAddLeL
  have _ := @rAddZeroR_cong_isPure
  dsimp only [complexAbsAddResidualNN]; prove_pure

def complexAbsAddLeOfReConj {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    (hRe : θ ⊢ₜ (complexRe (complexConjT a *ℂ b) ≤c realCNegT (realCHalfT (complexAbs a *c complexAbs b))))
    (hAbs : θ ⊢ₜ (complexAbs b ≤c realCHalfT (complexAbs a))) :
    θ ⊢ₜ (complexAbs (a +ℂ b) ≤c (complexAbs a -c realCHalfT (realCHalfT (complexAbs b)))) :=
  let A := complexAbs a; let B := complexAbs b; let hA := realCHalfT A
  let h := realCHalfT B; let q := realCHalfT h; let y := A -c q; let x := complexRe (complexConjT a *ℂ b)
  let hrANN := complexAbsNonneg θ a; let hrBNN := complexAbsNonneg θ b
  let hHNN := realCHalfNonneg hrBNN; let hQNN := realCHalfNonneg hHNN; let hHANNN := realCHalfNonneg hrANN
  let hQLeH : θ ⊢ₜ (q ≤c h) := predCong (realCLeCong (rAddZeroR_cong realCRingOps q) (realCHalfAddHalf h)) (realCAddLeMonoL q hQNN)
  let hHLeB : θ ⊢ₜ (h ≤c B) := predCong (realCLeCong (rAddZeroR_cong realCRingOps h) (realCHalfAddHalf B)) (realCAddLeMonoL h hHNN)
  let hHALeA : θ ⊢ₜ (hA ≤c A) := predCong (realCLeCong (rAddZeroR_cong realCRingOps hA) (realCHalfAddHalf A)) (realCAddLeMonoL hA hHANNN)
  let hYNN : θ ⊢ₜ (realCZeroT ≤c y) := iffValidFwd (realCSubNonnegIff q A) (realCLeTrans hQLeH (realCLeTrans hHLeB (realCLeTrans hAbs hHALeA)))
  let hTwoXLe : θ ⊢ₜ ((x +c x) ≤c realCNegT (A *c B)) :=
    predCong (realCLeCong (Protop.Proof.refl _)
      (realCPoly1 (realCHalfT (A *c B)) (.add (.neg (.atom 0)) (.neg (.atom 0))) (.neg (.add (.atom 0) (.atom 0))) rfl ⟫
       Proof.compCongR realCNeg (realCHalfAddHalf (A *c B))))
      (realCAddLeMono hRe hRe)
  let hSumLe : θ ⊢ₜ ((((A *c A) +c (B *c B)) +c (x +c x)) ≤c (((A *c A) +c (B *c B)) -c (A *c B))) :=
    realCAddLeMonoL ((A *c A) +c (B *c B)) hTwoXLe
  let hSqLeMid := realCLeEqL (eqSymm (complexAbsAddSqId θ a b)) hSumLe
  realCLeOfSqLeNonneg hYNN (realCLeTrans hSqLeMid (complexAbsAddResidualNN hAbs))

theorem complexAbsAddLeOfReConj_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    {hRe : θ ⊢ₜ (complexRe (complexConjT a *ℂ b) ≤c realCNegT (realCHalfT (complexAbs a *c complexAbs b)))}
    {hAbs : θ ⊢ₜ (complexAbs b ≤c realCHalfT (complexAbs a))}
    (h1 : hRe.isPure = Bool.true) (h2 : hAbs.isPure = Bool.true) :
    (complexAbsAddLeOfReConj hRe hAbs).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have hMulPair := Mor.comp_rhs_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))))
  have _ := Mor.comp_rhs_isPure (Mor.pair_fst_isPure hMulPair)
  have _ := Mor.pair_snd_isPure hMulPair
  have _ := h2
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexAbsMor_isPure; have _ := realCHalfMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCSubNonnegIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @realCHalfAddHalf_isPure; have _ := @realCHalfNonneg_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCLeOfSqLeNonneg_isPure; have _ := @realCEqTransports_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCAddLeMono_isPure; have ⟨hAddLeL, _⟩ := realCAddLeMonoLR_isPure; have _ := @hAddLeL
  have _ := @rAddZeroR_cong_isPure; have _ := @complexAbsAddSqId_isPure; have _ := @complexAbsAddResidualNN_isPure
  dsimp only [complexAbsAddLeOfReConj]; prove_pure

private def complexPolyDescentMain {Γ : Ob} {θ : Pred Γ}
    (q : Γ ⟶ ComplexSeq) (k' : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C) (u : Γ ⟶ ℂ)
    (hrPos : θ ⊢ₜ (realCZeroT <c r))
    (hUpper : θ ⊢ₜ (polyTerm q k' r ≤c realCHalfT (complexAbs (cAt q natZeroT))))
    (huAbs : θ ⊢ₜ (complexAbs u =ₜ realCOneT))
    (hReW : θ ⊢ₜ (complexRe ((complexConjT (cAt q natZeroT) *ℂ cAt (cShift q) k') *ℂ complexPow u (natSucT k')) ≤c
      realCNegT (realCHalfT (complexAbs (complexConjT (cAt q natZeroT) *ℂ cAt (cShift q) k'))))) :
    θ ⊢ₜ (complexAbs (cAt q natZeroT +ℂ (cAt q (natSucT k') *ℂ complexPow (complexOfReal r *ℂ u) (natSucT k'))) ≤c
      (complexAbs (cAt q natZeroT) -c realCHalfT (realCHalfT (polyTerm q k' r)))) :=
  let a₀ := cAt q natZeroT; let cₖ := cAt (cShift q) k'; let T := polyTerm q k' r
  let δ := complexOfReal r *ℂ u; let p := realCPow r (natSucT k')
  let main := cAt q (natSucT k') *ℂ complexPow δ (natSucT k')
  let hAbsDelta : θ ⊢ₜ (complexAbs δ =ₜ r) :=
    eqTrans (complexAbsMul θ (complexOfReal r) u)
      (eqTrans (eqBinCong realCMul (complexAbsOfRealNonneg (realCLeOfLt hrPos)) huAbs)
        (entailsOfValid θ (eqOfProof (realCPoly1 r (.mul (.atom 0) .one) (.atom 0) rfl))))
  let hAbsMain : θ ⊢ₜ (complexAbs main =ₜ T) :=
    eqTrans (complexAbsMul θ (cAt q (natSucT k')) (complexPow δ (natSucT k')))
      (eqBinCong realCMul
        (eqCong complexAbsMor (entailsOfValid θ (eqOfProof (Protop.Proof.sym (cAtShift q k')))))
        (eqTrans (complexAbsPow θ δ (natSucT k')) (eqCong realCPowMor (eqPairIntro hAbsDelta (eqReflEntails θ _)))))
  let uPow := complexPow u (natSucT k')
  let eqConjMain : (complexConjT a₀ *ℂ main) ≅ complexScaleRealT p ((complexConjT a₀ *ℂ cₖ) *ℂ uPow) :=
    binCong complexMul (Protop.Proof.refl (complexConjT a₀))
      (binCong complexMul (Protop.Proof.sym (cAtShift q k'))
        (complexPowMulBase (complexOfReal r) u (natSucT k') ⟫
         binCong complexMul (Protop.Proof.sym (complexOfRealPow r (natSucT k'))) (Protop.Proof.refl uPow))) ⟫
    complexPoly4 (complexConjT a₀) cₖ (complexOfReal p) uPow
      (.mul (.atom 0) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.mul (.atom 2) (.mul (.mul (.atom 0) (.atom 1)) (.atom 3))) rfl ⟫
    Protop.Proof.sym (complexScaleReal_eq_mul p ((complexConjT a₀ *ℂ cₖ) *ℂ uPow))
  let eqReMain : complexRe (complexConjT a₀ *ℂ main) ≅ (p *c complexRe ((complexConjT a₀ *ℂ cₖ) *ℂ uPow)) :=
    complexReCong eqConjMain ⟫ complexReScaleReal p ((complexConjT a₀ *ℂ cₖ) *ℂ uPow)
  let hReMulLe := realCMulLeMonoL (realCPowNonneg (realCLeOfLt hrPos) (natSucT k')) hReW
  let M := complexAbs (complexConjT a₀ *ℂ cₖ); let h2 := realCOfRat (ratPow2InvT (natNumT (Γ := Γ) 1))
  let eqMNegL : (p *c realCNegT (realCHalfT M)) ≅ realCNegT (h2 *c (p *c M)) :=
    binCong realCMul (Protop.Proof.refl p) (Proof.compCongR realCNeg (realCHalfEqMulHalf M)) ⟫
    realCPoly3 p h2 M (.mul (.atom 0) (.neg (.mul (.atom 1) (.atom 2)))) (.neg (.mul (.atom 1) (.mul (.atom 0) (.atom 2)))) rfl
  let eqMNegR : realCNegT (realCHalfT (complexAbs a₀ *c complexAbs main)) ≅ realCNegT (h2 *c (complexAbs a₀ *c complexAbs main)) :=
    Proof.compCongR realCNeg (realCHalfEqMulHalf (complexAbs a₀ *c complexAbs main))
  let hMEq : θ ⊢ₜ ((p *c M) =ₜ (complexAbs a₀ *c complexAbs main)) :=
    let hMProd : θ ⊢ₜ (M =ₜ (complexAbs a₀ *c complexAbs cₖ)) :=
      eqTrans (complexAbsMul θ (complexConjT a₀) cₖ)
        (eqBinCong realCMul (entailsOfValid θ (eqOfProof (complexAbsConj a₀))) (eqReflEntails θ _))
    eqTrans (eqBinCong realCMul (eqReflEntails θ p) hMProd)
      (eqTrans (entailsOfValid θ (eqOfProof (realCPoly3 p (complexAbs a₀) (complexAbs cₖ)
          (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 2) (.atom 0))) rfl)))
        (eqBinCong realCMul (eqReflEntails θ (complexAbs a₀)) (eqSymm hAbsMain)))
  let hRHS_eq : θ ⊢ₜ ((p *c realCNegT (realCHalfT M)) =ₜ realCNegT (realCHalfT (complexAbs a₀ *c complexAbs main))) :=
    eqTrans (entailsOfValid θ (eqOfProof eqMNegL))
      (eqTrans (eqCong realCNeg (eqBinCong realCMul (eqReflEntails θ h2) hMEq)) (entailsOfValid θ (eqOfProof (Protop.Proof.sym eqMNegR))))
  let hReLe := realCLeEqR hRHS_eq (realCLeEqL (entailsOfValid θ (eqOfProof (Protop.Proof.sym eqReMain))) hReMulLe)
  let hAbsMainLe := realCLeEqL (eqSymm hAbsMain) hUpper
  let hTri := complexAbsAddLeOfReConj hReLe hAbsMainLe
  realCLeEqR (eqCong realCAdd (eqPairIntro (eqReflEntails θ _) (eqCong realCNeg (eqCong realCHalfMor (eqCong realCHalfMor hAbsMain))))) hTri

private def complexPolyDescentRem {Γ : Ob} {θ : Pred Γ}
    (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (k' : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C) (u : Γ ⟶ ℂ)
    (hkLe : θ ⊢ₜ (k' ≤ₙ d')) (hrPos : θ ⊢ₜ (realCZeroT <c r)) (huAbs : θ ⊢ₜ (complexAbs u =ₜ realCOneT))
    (hGap : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))) :
    θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q (complexOfReal r *ℂ u) -ℂ cAt q natZeroT) -ℂ
        (cAt q (natSucT k') *ℂ complexPow (complexOfReal r *ℂ u) (natSucT k'))) ≤c
      (realCOfRat (ratPow2InvT (natNumT 3)) *c polyTerm q k' r)) :=
  let δ := complexOfReal r *ℂ u; let T := polyTerm q k' r
  let gRat := realCOfRat (ratPow2InvT (ftaG d')); let B := gRat *c T
  let hAbsDelta : θ ⊢ₜ (complexAbs δ =ₜ r) :=
    eqTrans (complexAbsMul θ (complexOfReal r) u)
      (eqTrans (eqBinCong realCMul (complexAbsOfRealNonneg (realCLeOfLt hrPos)) huAbs)
        (entailsOfValid θ (eqOfProof (realCPoly1 r (.mul (.atom 0) .one) (.atom 0) rfl))))
  let hGRatPos : θ ⊢ₜ (realCZeroT <c gRat) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT (ftaG d'))) (ratPow2InvPos θ (ftaG d')))
  let hTNN : θ ⊢ₜ (realCZeroT ≤c T) := polyTermNonneg θ q k' (realCLeOfLt hrPos)
  let hB : θ ⊢ₜ (realCZeroT ≤c B) := realCMulNonneg (realCLeOfLt hGRatPos) hTNN
  let hTerms : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      ((complexAbs (cAt (cShift (q ∘ Mor.fst)) Mor.snd) *c realCPow (complexAbs (δ ∘ Mor.fst)) (natSucT Mor.snd)) ≤c (B ∘ Mor.fst))) :=
    let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let m := Mor.pair (Mor.id (X := Γ ×ₜ Ob.nat)) j
    let hElim := forallElim (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hGap))) j
    let eqEta : ((Mor.fst (X := Γ) (Y := Ob.nat) ×ₘ Mor.id (X := Ob.nat)) ∘ m) ≅ Mor.id (X := Γ ×ₜ Ob.nat) :=
      Proof.prodMapPair Mor.fst Mor.id Mor.id j ⟫ Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId j) ⟫ Proof.pairEta
    let hBnd := impElim (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass _ (Mor.fst ×ₘ Mor.id) m ⟫ Proof.compCongR _ eqEta ⟫ Protop.Proof.rightId _) hElim) (andElim2 _ _)
    let hAbsD1 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (eqSubstMap Mor.fst _ _ ⟫ eqCongTerm (complexAbsSubst Mor.fst δ) (Protop.Proof.refl _)) (entailsSubst Mor.fst hAbsDelta))
    let eqL := eqBinCong realCMul (eqReflEntails _ _) (eqCong realCPowMor (eqPairIntro hAbsD1 (eqReflEntails _ (natSucT j))))
    let eqBR : (B ∘ Mor.fst (Y := Ob.nat)) ≅ (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst)) :=
      binComp realCMul Mor.fst gRat T ⟫ binCong realCMul
        (realCOfRatSubst Mor.fst _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (ftaGSubst Mor.fst d')))
        (polyTermSubst Mor.fst q k' r)
    forallIntro (impIntro (realCLeEqR (entailsOfValid _ (eqOfProof (Protop.Proof.sym eqBR))) (realCLeEqL (eqSymm eqL) hBnd)))
  let hSkip := polyAbsSkipBound d' k' q δ B hkLe hB hTerms
  let hScale := realCLeEqL (entailsOfValid θ (eqOfProof
      (realCPoly3 (realCOfNat (natSucT d')) gRat T (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl)))
    (realCMulLeMonoR (ftaGBound θ d') hTNN)
  realCLeTrans hSkip hScale

private def complexPolyDescentShrink {Γ : Ob} {θ : Pred Γ}
    (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (k' : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C) (δ : Γ ⟶ ℂ)
    (hrPos : θ ⊢ₜ (realCZeroT <c r))
    (hMain : θ ⊢ₜ (complexAbs (cAt q natZeroT +ℂ (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c
      (complexAbs (cAt q natZeroT) -c realCHalfT (realCHalfT (polyTerm q k' r)))))
    (hRem : θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q δ -ℂ cAt q natZeroT) -ℂ
        (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c
      (realCOfRat (ratPow2InvT (natNumT 3)) *c polyTerm q k' r)))
    (hLower : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d')) *c complexAbs (cAt q natZeroT)) ≤c polyTerm q k' r)) :
    θ ⊢ₜ (complexAbs (polyEval (natSucT d') q δ) ≤c
      ((realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp d'))) *c complexAbs (cAt q natZeroT))) :=
  let a₀ := cAt q natZeroT; let main := cAt q (natSucT k') *ℂ complexPow δ (natSucT k')
  let rem := (polyEval (natSucT d') q δ -ℂ a₀) -ℂ main; let T := polyTerm q k' r
  let A := complexAbs a₀; let r3 := realCOfRat (ratPow2InvT (natNumT (Γ := Γ) 3))
  let Y := r3 *c T; let s := realCOfRat (ratPow2InvT (ftaShrinkExp d')); let X := s *c A
  let eqPolySplit : polyEval (natSucT d') q δ ≅ ((a₀ +ℂ main) +ℂ rem) :=
    complexPoly3 (polyEval (natSucT d') q δ) a₀ main
      (.atom 0) (.add (.add (.atom 1) (.atom 2)) (.sub (.sub (.atom 0) (.atom 1)) (.atom 2))) rfl
  let eqSubCancel : ((A -c realCHalfT (realCHalfT T)) +c Y) ≅ (A -c Y) :=
    realCPoly3 A (realCHalfT (realCHalfT T)) Y (.add (.sub (.atom 0) (.atom 1)) (.atom 2)) (.sub (.atom 0) (.sub (.atom 1) (.atom 2))) rfl ⟫
    binCong realCAdd (Protop.Proof.refl A) (Proof.compCongR realCNeg (ftaQuarterSubEighth T))
  let hPLeSubY := predCong (realCLeCong (complexAbsCong (Protop.Proof.sym eqPolySplit)) eqSubCancel)
    (realCLeTrans (complexAbsAddLe θ (a₀ +ℂ main) rem) (realCAddLeMono hMain hRem))
  let hR3NN : θ ⊢ₜ (realCZeroT ≤c r3) :=
    realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT (natNumT 3))) (ratPow2InvPos θ (natNumT 3))))
  let eqMulX : (r3 *c (realCOfRat (ratPow2InvT (ftaTotalExp d')) *c A)) ≅ X :=
    realCPoly3 r3 (realCOfRat (ratPow2InvT (ftaTotalExp d'))) A
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
    binCong realCMul (realCOfRatMul_cong (ratPow2InvT (natNumT 3)) (ratPow2InvT (ftaTotalExp d')) ⟫
      Proof.compCongR realCOfRatMor (ratPow2InvAdd_cong (natNumT 3) (ftaTotalExp d') ⟫
        ratPow2InvCong (addComm_cong (natNumT 3) (ftaTotalExp d')))) (Protop.Proof.refl A)
  let hXLeY : θ ⊢ₜ (X ≤c Y) :=
    predCong (realCLeCong eqMulX (Protop.Proof.refl Y)) (realCMulLeMonoL hR3NN hLower)
  let hSubSwap : θ ⊢ₜ ((A -c Y) ≤c ((realCOneT -c s) *c A)) :=
    predCong (realCLeCong
        (realCPoly3 A X Y (.add (.atom 1) (.sub (.sub (.atom 0) (.atom 1)) (.atom 2))) (.sub (.atom 0) (.atom 2)) rfl)
        (realCPoly3 A X Y (.add (.atom 2) (.sub (.sub (.atom 0) (.atom 1)) (.atom 2))) (.sub (.atom 0) (.atom 1)) rfl ⟫
         realCPoly2 A s (.sub (.atom 0) (.mul (.atom 1) (.atom 0))) (.mul (.sub .one (.atom 1)) (.atom 0)) rfl))
      (realCAddLeMonoR hXLeY ((A -c X) -c Y))
  let _ := hrPos
  realCLeTrans hPLeSubY hSubSwap

private theorem complexPolyDescentHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ComplexSeq} {k' : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {u : Γ ⟶ ℂ}
      {hrPos : θ ⊢ₜ (realCZeroT <c r)} {hUpper : θ ⊢ₜ (polyTerm q k' r ≤c realCHalfT (complexAbs (cAt q natZeroT)))}
      {huAbs : θ ⊢ₜ (complexAbs u =ₜ realCOneT)}
      {hReW : θ ⊢ₜ (complexRe ((complexConjT (cAt q natZeroT) *ℂ cAt (cShift q) k') *ℂ complexPow u (natSucT k')) ≤c
        realCNegT (realCHalfT (complexAbs (complexConjT (cAt q natZeroT) *ℂ cAt (cShift q) k'))))},
      q.isPure = Bool.true → k'.isPure = Bool.true → r.isPure = Bool.true → u.isPure = Bool.true →
      hrPos.isPure = Bool.true → hUpper.isPure = Bool.true → huAbs.isPure = Bool.true → hReW.isPure = Bool.true →
      (complexPolyDescentMain q k' r u hrPos hUpper huAbs hReW).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {k' : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {u : Γ ⟶ ℂ}
      {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hrPos : θ ⊢ₜ (realCZeroT <c r)} {huAbs : θ ⊢ₜ (complexAbs u =ₜ realCOneT)}
      {hGap : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
        (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
          (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))},
      d'.isPure = Bool.true → q.isPure = Bool.true → k'.isPure = Bool.true → r.isPure = Bool.true → u.isPure = Bool.true →
      hkLe.isPure = Bool.true → hrPos.isPure = Bool.true → huAbs.isPure = Bool.true → hGap.isPure = Bool.true →
      (complexPolyDescentRem d' q k' r u hkLe hrPos huAbs hGap).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {k' : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C} {δ : Γ ⟶ ℂ}
      {hrPos : θ ⊢ₜ (realCZeroT <c r)}
      {hMain : θ ⊢ₜ (complexAbs (cAt q natZeroT +ℂ (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c
        (complexAbs (cAt q natZeroT) -c realCHalfT (realCHalfT (polyTerm q k' r))))}
      {hRem : θ ⊢ₜ (complexAbs ((polyEval (natSucT d') q δ -ℂ cAt q natZeroT) -ℂ
          (cAt q (natSucT k') *ℂ complexPow δ (natSucT k'))) ≤c
        (realCOfRat (ratPow2InvT (natNumT 3)) *c polyTerm q k' r))}
      {hLower : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d')) *c complexAbs (cAt q natZeroT)) ≤c polyTerm q k' r)},
      d'.isPure = Bool.true → q.isPure = Bool.true → k'.isPure = Bool.true → r.isPure = Bool.true → δ.isPure = Bool.true →
      hrPos.isPure = Bool.true → hMain.isPure = Bool.true → hRem.isPure = Bool.true → hLower.isPure = Bool.true →
      (complexPolyDescentShrink d' q k' r δ hrPos hMain hRem hLower).isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := complexPowMor_isPure; have _ := realCPowMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := cShiftMor_isPure; have _ := polyEvalMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have hSR : ∀ {Γ : Ob} {c : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}, c.isPure = Bool.true → z.isPure = Bool.true →
      (complexScaleReal_eq_mul c z).isPure = Bool.true := fun hc hz => complexAlgebraLaws_isPure.2.1 hc hz
  have _ := @hSR; have _ := @complexOfRealPow_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure
  have _ := @polyTerm_isPure; have _ := polyTermLaws_isPure
  have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure; have _ := ftaBounds_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @complexPoly3_isPure; have _ := @complexPoly4_isPure; have _ := @complexPowMulBase_isPure
  have _ := @complexAbsMul_isPure; have _ := @complexAbsPow_isPure; have _ := @complexAbsConj_isPure
  have _ := @complexAbsOfRealNonneg_isPure; have _ := @complexAbsAddLe_isPure; have _ := @complexAbsAddLeOfReConj_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @realCPowNonneg_isPure; have _ := @realCMulNonneg_isPure; have _ := @realCMulLeMonoL_isPure; have _ := @realCMulLeMonoR_isPure
  have _ := @realCAddLeMono_isPure; have ⟨_, hAddLeR⟩ := realCAddLeMonoLR_isPure; have _ := @hAddLeR; have _ := @realCHalfEqMulHalf_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatMul_cong_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @addComm_cong_isPure
  have _ := @realCLeOfLt_isPure; have _ := @realCLeTrans_isPure; have _ := realCEqTransports_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @polyAbsSkipBound_isPure; have _ := @notSubst_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ θ q k' r u hrPos hUpper huAbs hReW hq hk hr hu h1 h2 h3 h4
    have _ := entails_ant_isPure h1; dsimp only [complexPolyDescentMain, cShiftSubst]; prove_pure
  · intro Γ θ d' q k' r u hkLe hrPos huAbs hGap hd hq hk hr hu h1 h2 h3 h4
    have _ := entails_ant_isPure h1; dsimp only [complexPolyDescentRem, cShiftSubst]; prove_pure
  · intro Γ θ d' q k' r δ hrPos hMain hRem hLower hd hq hk hr hδ h1 h2 h3 h4
    have _ := entails_ant_isPure h1; dsimp only [complexPolyDescentShrink]; prove_pure

private def complexPolyDescentAtOrigin {Γ : Ob} {θ : Pred Γ}
    (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (k' : Γ ⟶ Ob.nat) (r : Γ ⟶ ℝ_C)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hkLe : θ ⊢ₜ (k' ≤ₙ d')) (hrPos : θ ⊢ₜ (realCZeroT <c r))
    (hUpper : θ ⊢ₜ (polyTerm q k' r ≤c realCHalfT (complexAbs (cAt q natZeroT))))
    (hLower : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d')) *c complexAbs (cAt q natZeroT)) ≤c polyTerm q k' r))
    (hGap : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))) :
    θ ⊢ₜ existsₜ (X := ℂ)
      (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (q ∘ Mor.fst) Mor.snd) ≤c
        ((realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) *c complexAbs (cAt (q ∘ Mor.fst) natZeroT))) :=
  let a₀ := cAt q natZeroT; let cₖ := cAt (cShift q) k'; let T := polyTerm q k' r
  let h0LtRat : θ ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT (ftaTotalExp d'))) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT _) (ratPow2InvPos θ (ftaTotalExp d')))
  let hTPos : θ ⊢ₜ (realCZeroT <c T) := realCLtOfLtOfLe (realCMulPos h0LtRat h0) hLower
  let hCkPos : θ ⊢ₜ (realCZeroT <c complexAbs cₖ) := realCPosOfMulPosL hTPos (complexAbsNonneg θ cₖ)
  let w := complexConjT a₀ *ℂ cₖ
  let hwEqAbs : θ ⊢ₜ (complexAbs w =ₜ (complexAbs a₀ *c complexAbs cₖ)) :=
    eqTrans (complexAbsMul θ (complexConjT a₀) cₖ)
      (eqBinCong realCMul (entailsOfValid θ (eqOfProof (complexAbsConj a₀))) (eqReflEntails θ _))
  let hwApart : θ ⊢ₜ (w #ℂ complexZeroT) :=
    iffValidBwd (complexApartZeroIffAbsPos w) (realCLtEqR (eqSymm hwEqAbs) (realCMulPos h0 hCkPos))
  existsElimCtx (complexUnitDir (natZeroLtSuc θ k') hwApart) (
    let Γ1 := Γ ×ₜ ℂ; let pF : Γ1 ⟶ Γ := Mor.fst; let u : Γ1 ⟶ ℂ := Mor.snd
    let d1 := d' ∘ pF; let q1 := q ∘ pF; let k1 := k' ∘ pF; let r1 := r ∘ pF
    let lift {φ : Pred Γ} (h : θ ⊢ₜ φ) : _ ⊢ₜ (φ ∘ pF) := entailsTrans (andElim1 _ _) (entailsSubst pF h)
    let eqA0 := cAtSubst pF q natZeroT ⟫ cAtCong (Protop.Proof.refl q1) (natZeroSubst pF)
    let eqCk := cAtSubst pF (cShift q) k' ⟫ cAtCong (cShiftSubst pF q) (Protop.Proof.refl k1)
    let eqW : (w ∘ pF) ≅ (complexConjT (cAt q1 natZeroT) *ℂ cAt (cShift q1) k1) :=
      binComp complexMul pF _ _ ⟫ binCong complexMul (Protop.Proof.ass complexConj a₀ pF ⟫ Proof.compCongR complexConj eqA0) eqCk
    let eqT : (T ∘ pF) ≅ polyTerm q1 k1 r1 := polyTermSubst pF q k' r
    let hkLe1 : _ ⊢ₜ (k1 ≤ₙ d1) := predCong (natLeSubst pF k' d') (lift hkLe)
    let hrPos1 : _ ⊢ₜ (realCZeroT <c r1) := predCong (realCLtSubst pF realCZeroT r ⟫ realCLtCong (realCZeroSubst pF) (Protop.Proof.refl _)) (lift hrPos)
    let hUpper1 : _ ⊢ₜ (polyTerm q1 k1 r1 ≤c realCHalfT (complexAbs (cAt q1 natZeroT))) :=
      predCong (realCLeSubst pF _ _ ⟫ realCLeCong eqT (realCHalfSubst pF _ ⟫ realCHalfCong (complexAbsSubst pF _ ⟫ complexAbsCong eqA0))) (lift hUpper)
    let hLower1 : _ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d1)) *c complexAbs (cAt q1 natZeroT)) ≤c polyTerm q1 k1 r1) :=
      predCong (realCLeSubst pF _ _ ⟫ realCLeCong (binComp realCMul pF _ _ ⟫ binCong realCMul
        (realCOfRatSubst pF _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst pF _ ⟫ ratPow2InvCong (ftaTotalExpSubst pF d')))
        (complexAbsSubst pF _ ⟫ complexAbsCong eqA0)) eqT) (lift hLower)
    let huAbs : _ ⊢ₜ (complexAbs u =ₜ realCOneT) := entailsTrans (andElim2 _ _) (andElim1 _ _)
    let hReW : _ ⊢ₜ (complexRe ((complexConjT (cAt q1 natZeroT) *ℂ cAt (cShift q1) k1) *ℂ complexPow u (natSucT k1)) ≤c
        realCNegT (realCHalfT (complexAbs (complexConjT (cAt q1 natZeroT) *ℂ cAt (cShift q1) k1)))) :=
      predCong (realCLeCong
        (complexReCong (binCong complexMul eqW (complexPowCong (Protop.Proof.refl u) (Protop.Proof.ass Mor.suc k' pF))))
        (Proof.compCongR realCNeg (realCHalfCong (complexAbsCong eqW)))) (entailsTrans (andElim2 _ _) (andElim2 _ _))
    let hGap1 : _ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d1 ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k1 ∘ Mor.fst))) ⇒ₜ
        (polyTerm (q1 ∘ Mor.fst) Mor.snd (r1 ∘ Mor.fst) ≤c
          (realCOfRat (ratPow2InvT (ftaG (d1 ∘ Mor.fst))) *c polyTerm (q1 ∘ Mor.fst) (k1 ∘ Mor.fst) (r1 ∘ Mor.fst)))) :=
      let m := pF ×ₘ Mor.id (X := Ob.nat)
      let eqD : ((d' ∘ Mor.fst) ∘ m) ≅ (d1 ∘ Mor.fst) :=
        Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Proof.fstProdMap pF Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' pF Mor.fst)
      let eqK : ((k' ∘ Mor.fst) ∘ m) ≅ (k1 ∘ Mor.fst) :=
        Protop.Proof.ass k' Mor.fst m ⟫ Proof.compCongR k' (Proof.fstProdMap pF Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass k' pF Mor.fst)
      let eqQ : ((q ∘ Mor.fst) ∘ m) ≅ (q1 ∘ Mor.fst) :=
        Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q (Proof.fstProdMap pF Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q pF Mor.fst)
      let eqR : ((r ∘ Mor.fst) ∘ m) ≅ (r1 ∘ Mor.fst) :=
        Protop.Proof.ass r Mor.fst m ⟫ Proof.compCongR r (Proof.fstProdMap pF Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r pF Mor.fst)
      let eqJ := Proof.sndProdMap pF Mor.id ⟫ Protop.Proof.leftId (Mor.snd (X := Γ1) (Y := Ob.nat))
      let eqFG := forallSubst pF _ ⟫ forallCong (impSubst m _ _ ⟫ impCong
        (andSubst m _ _ ⟫ andCong (natLeSubst m _ _ ⟫ natLeCong eqJ eqD) (notSubst m _ ⟫ notCong (eqSubstMap m _ _ ⟫ eqCongTerm eqJ eqK)))
        (realCLeSubst m _ _ ⟫ realCLeCong (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqJ eqR)
          (binComp realCMul m _ _ ⟫ binCong realCMul
            (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong (ftaGSubst m _ ⟫ ftaGCong eqD)))
            (polyTermSubst m _ _ _ ⟫ polyTermCong eqQ eqK eqR))))
      predCong eqFG (lift hGap)
    let δ := complexOfReal r1 *ℂ u
    let hMain := complexPolyDescentMain q1 k1 r1 u hrPos1 hUpper1 huAbs hReW
    let hRem := complexPolyDescentRem d1 q1 k1 r1 u hkLe1 hrPos1 huAbs hGap1
    let hRes := complexPolyDescentShrink d1 q1 k1 r1 δ hrPos1 hMain hRem hLower1
    let mOut := Mor.pair pF δ
    let eqBody := realCLeSubst mOut _ _ ⟫ realCLeCong
      (complexAbsSubst mOut _ ⟫ complexAbsCong (polyEvalSubst mOut (natSucT (d' ∘ Mor.fst)) (q ∘ Mor.fst) Mor.snd ⟫ polyEvalCong
        (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) mOut ⟫ Proof.compCongR Mor.suc (Protop.Proof.ass d' Mor.fst mOut ⟫ Proof.compCongR d' (Protop.Proof.pair1 pF δ)))
        (Protop.Proof.ass q Mor.fst mOut ⟫ Proof.compCongR q (Protop.Proof.pair1 pF δ)) (Protop.Proof.pair2 pF δ)))
      (binComp realCMul mOut _ _ ⟫ binCong realCMul
        (binComp realCAdd mOut _ _ ⟫ binCong realCAdd (realCOneSubst mOut)
          (Protop.Proof.ass realCNeg _ mOut ⟫ Proof.compCongR realCNeg
            (realCOfRatSubst mOut _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst mOut _ ⟫ ratPow2InvCong
              (ftaShrinkExpSubst mOut _ ⟫ ftaShrinkExpCong (Protop.Proof.ass d' Mor.fst mOut ⟫ Proof.compCongR d' (Protop.Proof.pair1 pF δ)))))))
        (complexAbsSubst mOut _ ⟫ complexAbsCong (cAtSubst mOut _ natZeroT ⟫ cAtCong
          (Protop.Proof.ass q Mor.fst mOut ⟫ Proof.compCongR q (Protop.Proof.pair1 pF δ)) (natZeroSubst mOut))))
    existsIntroCtxAt pF δ (predCong (Protop.Proof.sym eqBody) hRes))

private theorem complexPolyDescentAtOrigin_isPure {Γ : Ob} {θ : Pred Γ}
    {d' : Γ ⟶ Ob.nat} {q : Γ ⟶ ComplexSeq} {k' : Γ ⟶ Ob.nat} {r : Γ ⟶ ℝ_C}
    {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT))}
    {hkLe : θ ⊢ₜ (k' ≤ₙ d')} {hrPos : θ ⊢ₜ (realCZeroT <c r)}
    {hUpper : θ ⊢ₜ (polyTerm q k' r ≤c realCHalfT (complexAbs (cAt q natZeroT)))}
    {hLower : θ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d')) *c complexAbs (cAt q natZeroT)) ≤c polyTerm q k' r)}
    {hGap : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      (polyTerm (q ∘ Mor.fst) Mor.snd (r ∘ Mor.fst) ≤c
        (realCOfRat (ratPow2InvT (ftaG (d' ∘ Mor.fst))) *c polyTerm (q ∘ Mor.fst) (k' ∘ Mor.fst) (r ∘ Mor.fst))))}
    (hd : d'.isPure = Bool.true) (hq : q.isPure = Bool.true) (hk : k'.isPure = Bool.true) (hr : r.isPure = Bool.true)
    (hh0 : h0.isPure = Bool.true) (hhK : hkLe.isPure = Bool.true) (hhR : hrPos.isPure = Bool.true)
    (hhU : hUpper.isPure = Bool.true) (hhL : hLower.isPure = Bool.true) (hhG : hGap.isPure = Bool.true) :
    (complexPolyDescentAtOrigin d' q k' r h0 hkLe hrPos hUpper hLower hGap).isPure = Bool.true := by
  have _ := hd; have _ := hq; have _ := hk; have _ := hr
  have _ := hh0; have _ := hhK; have _ := hhR; have _ := hhU; have _ := hhL; have _ := hhG
  have _ := entails_ant_isPure hh0
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := complexPowMor_isPure; have _ := realCHalfMor_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := cShiftMor_isPure; have _ := polyEvalMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @realCPosOfMulPosL_isPure; have _ := @complexUnitDir_isPure; have _ := @complexApartZeroIffAbsPos_isPure
  have _ := @complexAbsNonneg_isPure; have _ := @complexAbsMul_isPure; have _ := @complexAbsConj_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure; have _ := @realCZeroSubst_isPure; have _ := @realCOneSubst_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @realCMulPos_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := realCEqTransports_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natZeroSubst_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have _ := @polyTerm_isPure; have _ := polyTermLaws_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := @notSubst_isPure; have _ := @notCong_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := @iffValidBwd_isPure
  have ⟨hpM, hpR, hpS⟩ := complexPolyDescentHelpers_isPure; have _ := @hpM; have _ := @hpR; have _ := @hpS
  dsimp only [complexPolyDescentAtOrigin, realCHalfSubst, realCHalfCong, cShiftSubst]; prove_pure

def complexPolyDescent {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (polyEval (natSucT d') c z)))
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)) :
    θ ⊢ₜ existsₜ (X := ℂ)
      (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
        ((realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) *c
          complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) (z ∘ Mor.fst)))) :=
  let q := polyShift (natSucT d') c z
  let hq0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)) :=
    realCLtEqR (entailsOfValid θ (eqOfProof (Proof.compCongR complexAbsMor (Protop.Proof.sym (polyShiftZeroAt (natSucT d') c z))))) h0
  let hqLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d')) :=
    let eqCL : cAt (cShift q) d' ≅ cAt c (natSucT d') := cAtShift q d' ⟫ polyShiftLead (natSucT d') c z
    realCLtEqR (entailsOfValid θ (eqOfProof (Proof.compCongR complexAbsMor (Protop.Proof.sym eqCL))))
      (iffValidFwd (complexApartZeroIffAbsPos _) hLead)
  existsElimCtx (polyScanKneser d' q hq0 hqLead) (
    let hq0_1 := entailsTrans (andElim1 _ _) (predCong (realCLtSubst Mor.fst realCZeroT _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
      (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst q natZeroT ⟫ cAtCong (Protop.Proof.refl _) (natZeroSubst Mor.fst))))
      (entailsSubst Mor.fst hq0))
    existsElimCtx (andElim2 _ _) (
      let Γ1 := Γ ×ₜ Ob.nat; let Γ2 := Γ1 ×ₜ ℝ_C
      let d2 := (d' ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := ℝ_C)
      let c2 := (c ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := ℝ_C)
      let z2 := (z ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := ℝ_C)
      let q2 := (q ∘ Mor.fst (Y := Ob.nat)) ∘ Mor.fst (Y := ℝ_C)
      let k2 : Γ2 ⟶ Ob.nat := Mor.snd ∘ Mor.fst; let r2 : Γ2 ⟶ ℝ_C := Mor.snd
      let hScan := andElim2 _ _
      let hkLe := entailsTrans (andElim1 _ _) (andElim1 _ _)
      let hTail := entailsTrans (andElim2 _ _) (andElim2 _ _)
      let p1 : _ ⊢ₜ (k2 ≤ₙ d2) := entailsTrans hScan hkLe
      let p2 : _ ⊢ₜ (realCZeroT <c r2) := entailsTrans hScan (entailsTrans (andElim1 _ _) (andElim2 _ _))
      let p3 : _ ⊢ₜ (polyTerm q2 k2 r2 ≤c realCHalfT (complexAbs (cAt q2 natZeroT))) :=
        entailsTrans hScan (entailsTrans (andElim2 _ _) (andElim1 _ _))
      let p4 : _ ⊢ₜ ((realCOfRat (ratPow2InvT (ftaTotalExp d2)) *c complexAbs (cAt q2 natZeroT)) ≤c polyTerm q2 k2 r2) :=
        entailsTrans hScan (entailsTrans hTail (andElim1 _ _))
      let p5 := entailsTrans hScan (entailsTrans hTail (andElim2 _ _))
      let hq0_2 := entailsTrans (andElim1 _ _) (predCong (realCLtSubst Mor.fst realCZeroT _ ⟫ realCLtCong (realCZeroSubst Mor.fst)
        (complexAbsSubst Mor.fst _ ⟫ complexAbsCong (cAtSubst Mor.fst _ natZeroT ⟫ cAtCong (Protop.Proof.refl q2) (natZeroSubst Mor.fst))))
        (entailsSubst Mor.fst hq0_1))
      let target : Pred Γ := existsₜ (X := ℂ) (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
        ((realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) *c
          complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) (z ∘ Mor.fst))))
      let hAt0 := complexPolyDescentAtOrigin d2 q2 k2 r2 hq0_2 p1 p2 p3 p4 p5
      let hEx3 := existsElimCtx hAt0 (
        let Γ3 := Γ2 ×ₜ ℂ; let pF := Mor.fst (X := Γ2) (Y := ℂ)
        let d3 := d2 ∘ pF; let c3 := c2 ∘ pF; let z3 := z2 ∘ pF; let q3 := q2 ∘ pF; let δ := Mor.snd (X := Γ2) (Y := ℂ)
        let σ12 : Γ2 ⟶ Γ := Mor.fst (X := Γ) (Y := Ob.nat) ∘ Mor.fst (X := Γ1) (Y := ℝ_C)
        let σ_out : Γ3 ⟶ Γ := σ12 ∘ pF
        let eqD3 : (d' ∘ σ_out) ≅ d3 :=
          Protop.Proof.sym (Protop.Proof.ass d' σ12 pF) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass d' Mor.fst Mor.fst)) pF
        let eqC3 : (c ∘ σ_out) ≅ c3 :=
          Protop.Proof.sym (Protop.Proof.ass c σ12 pF) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass c Mor.fst Mor.fst)) pF
        let eqZ3 : (z ∘ σ_out) ≅ z3 :=
          Protop.Proof.sym (Protop.Proof.ass z σ12 pF) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst)) pF
        let eqQ3 : q3 ≅ polyShift (natSucT d3) c3 z3 :=
          Protop.Proof.sym (Protop.Proof.sym (Protop.Proof.ass q σ12 pF) ⟫
            Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) pF) ⟫
          polyShiftSubst σ_out (natSucT d') c z ⟫ polyShiftCong (Protop.Proof.ass Mor.suc d' σ_out ⟫ Proof.compCongR Mor.suc eqD3) eqC3 eqZ3
        let eqLHS : polyEval (natSucT d3) q3 δ ≅ polyEval (natSucT d3) c3 (z3 +ℂ δ) :=
          polyEvalCong (Protop.Proof.refl _) eqQ3 (Protop.Proof.refl δ) ⟫ polyShiftSpec (natSucT d3) c3 z3 δ
        let eqRHS : cAt q3 natZeroT ≅ polyEval (natSucT d3) c3 z3 :=
          cAtCong eqQ3 (Protop.Proof.refl natZeroT) ⟫ polyShiftZeroAt (natSucT d3) c3 z3
        let hStep := predCong (realCLeCong (complexAbsCong eqLHS) (binCong realCMul (Protop.Proof.refl _) (complexAbsCong eqRHS))) (andElim2 _ _)
        let mOut := Mor.pair σ_out (z3 +ℂ δ)
        let eqOut := realCLeSubst mOut _ _ ⟫ realCLeCong
          (complexAbsSubst mOut _ ⟫ complexAbsCong (polyEvalSubst mOut (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd ⟫ polyEvalCong
            (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) mOut ⟫ Proof.compCongR Mor.suc (Protop.Proof.ass d' Mor.fst mOut ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ _) ⟫ eqD3))
            (Protop.Proof.ass c Mor.fst mOut ⟫ Proof.compCongR c (Protop.Proof.pair1 _ _) ⟫ eqC3) (Protop.Proof.pair2 _ _)))
          (binComp realCMul mOut _ _ ⟫ binCong realCMul
            (binComp realCAdd mOut _ _ ⟫ binCong realCAdd (realCOneSubst mOut)
              (Protop.Proof.ass realCNeg _ mOut ⟫ Proof.compCongR realCNeg
                (realCOfRatSubst mOut _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst mOut _ ⟫ ratPow2InvCong
                  (ftaShrinkExpSubst mOut _ ⟫ ftaShrinkExpCong (Protop.Proof.ass d' Mor.fst mOut ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ _) ⟫ eqD3))))))
            (complexAbsSubst mOut _ ⟫ complexAbsCong (polyEvalSubst mOut (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) (z ∘ Mor.fst) ⟫ polyEvalCong
              (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) mOut ⟫ Proof.compCongR Mor.suc (Protop.Proof.ass d' Mor.fst mOut ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ _) ⟫ eqD3))
              (Protop.Proof.ass c Mor.fst mOut ⟫ Proof.compCongR c (Protop.Proof.pair1 _ _) ⟫ eqC3)
              (Protop.Proof.ass z Mor.fst mOut ⟫ Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ eqZ3))))
        predCong (Protop.Proof.sym (Protop.Proof.ass target σ12 pF)) (existsIntroCtxAt σ_out (z3 +ℂ δ) (predCong (Protop.Proof.sym eqOut) hStep)))
      predCong (Protop.Proof.sym (Protop.Proof.ass target Mor.fst Mor.fst)) hEx3))

theorem complexPolyDescent_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {z : Γ ⟶ ℂ}
    {h0 : θ ⊢ₜ (realCZeroT <c complexAbs (polyEval (natSucT d') c z))}
    {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true)
    (hh0 : h0.isPure = Bool.true) (hhL : hLead.isPure = Bool.true) :
    (complexPolyDescent d' c z h0 hLead).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hz; have _ := hh0; have _ := hhL; have _ := entails_ant_isPure hh0
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := cShiftMor_isPure; have _ := polyEvalMor_isPure; have _ := polyShiftMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have ⟨_, hCA, _, _⟩ := complexOps_isPure; have _ := @polyShift_isPure; have ⟨hShS, hShC, _, _⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC
  have _ := @polyShiftZeroAt_isPure; have _ := @polyShiftLead_isPure; have _ := @polyShiftSpec_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @cAtShift_isPure; have _ := @natZeroSubst_isPure
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @realCZeroSubst_isPure; have _ := @realCOneSubst_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure; have _ := @complexApartZeroIffAbsPos_isPure; have _ := @iffValidFwd_isPure
  have _ := @realCEqTransports_isPure; have _ := @polyTerm_isPure; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @polyScanKneser_isPure; have _ := @complexPolyDescentAtOrigin_isPure; have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure
  dsimp only [complexPolyDescent]; prove_pure

-- ============================================================
-- 5. Iterated Descent & Constructive Approximate FTA Theorems
-- ============================================================

private def descentIterBody {Γ : Ob} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) : Pred Γ :=
  existsₜ (X := ℂ)
    ((complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) ∨ₜ
     (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
       (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) (n ∘ Mor.fst) *c
         complexAbs (cAt (c ∘ Mor.fst) natZeroT))))

private def descentIterBodySubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) :
    (descentIterBody d' c ε n ∘ σ) ≅ descentIterBody (d' ∘ σ) (c ∘ σ) (ε ∘ σ) (n ∘ σ) :=
  let m := σ ×ₘ Mor.id (X := ℂ)
  let eqD := Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass d' σ Mor.fst)
  let eqC := Protop.Proof.ass c Mor.fst m ⟫ Proof.compCongR c (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass c σ Mor.fst)
  let eqE := Protop.Proof.ass ε Mor.fst m ⟫ Proof.compCongR ε (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass ε σ Mor.fst)
  let eqN := Protop.Proof.ass n Mor.fst m ⟫ Proof.compCongR n (Proof.fstProdMap σ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass n σ Mor.fst)
  let eqZ := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId (Mor.snd (X := Δ) (Y := ℂ))
  let eqAbsP := complexAbsSubst m _ ⟫ complexAbsCong
    (polyEvalSubst m (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd ⟫
      polyEvalCong (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) m ⟫ Proof.compCongR Mor.suc eqD) eqC eqZ)
  let eqBase := binComp realCAdd m _ _ ⟫ binCong realCAdd (realCOneSubst m)
    (Protop.Proof.ass realCNeg _ m ⟫ Proof.compCongR realCNeg
      (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong (ftaShrinkExpSubst m _ ⟫ ftaShrinkExpCong eqD))))
  let eqPow := realCPowSubst m _ (n ∘ Mor.fst) ⟫ realCPowCong eqBase eqN
  let eqA0 := complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqC (natZeroSubst m))
  existsSubst σ _ ⟫ existsCong (orSubst m _ _ ⟫ orCong
    (realCLtSubst m _ _ ⟫ realCLtCong eqAbsP eqE)
    (realCLeSubst m _ _ ⟫ realCLeCong eqAbsP (binComp realCMul m _ _ ⟫ binCong realCMul eqPow eqA0)))

private def complexPolyDescentIterBase {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) :
    θ ⊢ₜ descentIterBody d' c ε natZeroT :=
  let z0 : Γ ⟶ ℂ := complexZeroT
  let b := realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp d'))
  let A0 := complexAbs (cAt c natZeroT)
  let eqL : complexAbs (polyEval (natSucT d') c z0) ≅ A0 := complexAbsCong (polyEvalAtZero (natSucT d') c)
  let eqR : (realCPow b natZeroT *c A0) ≅ A0 :=
    binCong realCMul (realCPowZero b) (Protop.Proof.refl A0) ⟫ realCPoly1 A0 (.mul .one (.atom 0)) (.atom 0) rfl
  let hLe0 : θ ⊢ₜ (complexAbs (polyEval (natSucT d') c z0) ≤c (realCPow b natZeroT *c A0)) :=
    predCong (realCLeCong (Protop.Proof.sym eqL) (Protop.Proof.sym eqR)) (realCLeRefl θ A0)
  let m := Mor.pair (Mor.id (X := Γ)) z0
  let eqD := Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Protop.Proof.pair1 _ z0) ⟫ Protop.Proof.rightId d'
  let eqC := Protop.Proof.ass c Mor.fst m ⟫ Proof.compCongR c (Protop.Proof.pair1 _ z0) ⟫ Protop.Proof.rightId c
  let eqE := Protop.Proof.ass ε Mor.fst m ⟫ Proof.compCongR ε (Protop.Proof.pair1 _ z0) ⟫ Protop.Proof.rightId ε
  let eqN := Protop.Proof.ass natZeroT Mor.fst m ⟫ natZeroSubst (Mor.fst ∘ m)
  let eqAbsP := complexAbsSubst m _ ⟫ complexAbsCong
    (polyEvalSubst m (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd ⟫
      polyEvalCong (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) m ⟫ Proof.compCongR Mor.suc eqD) eqC (Protop.Proof.pair2 _ z0))
  let eqBase := binComp realCAdd m _ _ ⟫ binCong realCAdd (realCOneSubst m)
    (Protop.Proof.ass realCNeg _ m ⟫ Proof.compCongR realCNeg
      (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong (ftaShrinkExpSubst m _ ⟫ ftaShrinkExpCong eqD))))
  let eqSub := orSubst m _ _ ⟫ orCong
    (realCLtSubst m _ _ ⟫ realCLtCong eqAbsP eqE)
    (realCLeSubst m _ _ ⟫ realCLeCong eqAbsP (binComp realCMul m _ _ ⟫ binCong realCMul
      (realCPowSubst m _ (natZeroT ∘ Mor.fst) ⟫ realCPowCong eqBase eqN)
      (complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqC (natZeroSubst m)))))
  existsIntroCtx z0 (predCong (Protop.Proof.sym eqSub) (orIntro2Ctx hLe0))

private def descentIterBodyWitness {Γ Δ : Ob} {θ : Pred Δ} (σ : Δ ⟶ Γ)
    (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) (w : Δ ⟶ ℂ)
    (h : θ ⊢ₜ ((complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) <c (ε ∘ σ)) ∨ₜ
      (complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) ≤c
        (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ σ)))) (n ∘ σ) *c
          complexAbs (cAt (c ∘ σ) natZeroT))))) :
    θ ⊢ₜ (descentIterBody d' c ε n ∘ σ) :=
  let m := Mor.pair σ w
  let eqD := Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Protop.Proof.pair1 σ w)
  let eqC := Protop.Proof.ass c Mor.fst m ⟫ Proof.compCongR c (Protop.Proof.pair1 σ w)
  let eqE := Protop.Proof.ass ε Mor.fst m ⟫ Proof.compCongR ε (Protop.Proof.pair1 σ w)
  let eqN := Protop.Proof.ass n Mor.fst m ⟫ Proof.compCongR n (Protop.Proof.pair1 σ w)
  let eqAbsP := complexAbsSubst m _ ⟫ complexAbsCong
    (polyEvalSubst m (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd ⟫
      polyEvalCong (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) m ⟫ Proof.compCongR Mor.suc eqD) eqC (Protop.Proof.pair2 σ w))
  let eqBase := binComp realCAdd m _ _ ⟫ binCong realCAdd (realCOneSubst m)
    (Protop.Proof.ass realCNeg _ m ⟫ Proof.compCongR realCNeg
      (realCOfRatSubst m _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst m _ ⟫ ratPow2InvCong (ftaShrinkExpSubst m _ ⟫ ftaShrinkExpCong eqD))))
  let eqSub := orSubst m _ _ ⟫ orCong
    (realCLtSubst m _ _ ⟫ realCLtCong eqAbsP eqE)
    (realCLeSubst m _ _ ⟫ realCLeCong eqAbsP (binComp realCMul m _ _ ⟫ binCong realCMul
      (realCPowSubst m _ (n ∘ Mor.fst) ⟫ realCPowCong eqBase eqN)
      (complexAbsSubst m _ ⟫ complexAbsCong (cAtSubst m _ natZeroT ⟫ cAtCong eqC (natZeroSubst m)))))
  existsIntroCtxAt σ w (predCong (Protop.Proof.sym eqSub) h)

private def complexPolyDescentIterStepRight {Γ : Ob} {ψ : Pred (Γ ×ₜ ℂ)}
    (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat)
    (hLead : ψ ⊢ₜ (cAt (c ∘ Mor.fst) (natSucT (d' ∘ Mor.fst)) #ℂ complexZeroT))
    (hPos : ψ ⊢ₜ (realCZeroT <c complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd)))
    (hIH : ψ ⊢ₜ (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
      (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) (n ∘ Mor.fst) *c
        complexAbs (cAt (c ∘ Mor.fst) natZeroT)))) :
    ψ ⊢ₜ (descentIterBody d' c ε (natSucT n) ∘ (Mor.fst (X := Γ) (Y := ℂ))) :=
  let Γ1 := Γ ×ₜ ℂ; let pF : Γ1 ⟶ Γ := Mor.fst; let z : Γ1 ⟶ ℂ := Mor.snd
  let d1 := d' ∘ pF; let c1 := c ∘ pF; let n1 := n ∘ pF
  existsElimCtx (complexPolyDescent d1 c1 z hPos hLead) (
    let Γ2 := Γ1 ×ₜ ℂ; let pF2 : Γ2 ⟶ Γ1 := Mor.fst; let z' : Γ2 ⟶ ℂ := Mor.snd
    let d2 := d1 ∘ pF2; let c2 := c1 ∘ pF2; let n2 := n1 ∘ pF2; let σ2 : Γ2 ⟶ Γ := pF ∘ pF2
    let s2 := realCOfRat (ratPow2InvT (ftaShrinkExp d2)); let b2 := realCOneT -c s2; let A2 := complexAbs (cAt c2 natZeroT)
    let descPred : Pred Γ2 := complexAbs (polyEval (natSucT d2) c2 z') ≤c (b2 *c complexAbs (polyEval (natSucT d2) c2 (z ∘ pF2)))
    let θ2 : Pred Γ2 := (ψ ∘ pF2) ∧ₜ descPred
    let hIHR2 : θ2 ⊢ₜ (complexAbs (polyEval (natSucT d2) c2 (z ∘ pF2)) ≤c (realCPow b2 n2 *c A2)) :=
      let eqB2 := binComp realCAdd pF2 _ _ ⟫ binCong realCAdd (realCOneSubst pF2)
        (Protop.Proof.ass realCNeg _ pF2 ⟫ Proof.compCongR realCNeg (realCOfRatSubst pF2 _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst pF2 _ ⟫ ratPow2InvCong (ftaShrinkExpSubst pF2 d1))))
      entailsTrans (andElim1 (ψ ∘ pF2) descPred) (predCong (realCLeSubst pF2 _ _ ⟫ realCLeCong
        (complexAbsSubst pF2 _ ⟫ complexAbsCong (polyEvalSubst pF2 (natSucT d1) c1 z ⟫ polyEvalCong (Protop.Proof.ass Mor.suc d1 pF2) (Protop.Proof.refl c2) (Protop.Proof.refl _)))
        (binComp realCMul pF2 _ _ ⟫ binCong realCMul (realCPowSubst pF2 _ n1 ⟫ realCPowCong eqB2 (Protop.Proof.refl n2))
          (complexAbsSubst pF2 _ ⟫ complexAbsCong (cAtSubst pF2 c1 natZeroT ⟫ cAtCong (Protop.Proof.refl c2) (natZeroSubst pF2)))))
        (entailsSubst pF2 hIH))
    let hs2Le1 : θ2 ⊢ₜ (s2 ≤c realCOneT) :=
      predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym realCOne_eq_ofRat))
        (iffValidBwd (realCOfRatLeIff (ratPow2InvT (ftaShrinkExp d2)) ratOneT) (ratPow2InvLeOne θ2 (ftaShrinkExp d2)))
    let hb2NN : θ2 ⊢ₜ (realCZeroT ≤c b2) := iffValidFwd (realCSubNonnegIff s2 realCOneT) hs2Le1
    let hMul : θ2 ⊢ₜ ((b2 *c complexAbs (polyEval (natSucT d2) c2 (z ∘ pF2))) ≤c (realCPow b2 (natSucT n2) *c A2)) :=
      predCong (realCLeCong (Protop.Proof.refl _)
          (realCPoly3 b2 (realCPow b2 n2) A2 (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
           binCong realCMul (Protop.Proof.sym (realCPowSuc b2 n2)) (Protop.Proof.refl A2)))
        (realCMulLeMonoL hb2NN hIHR2)
    let eqStepTarget : ((natSucT n ∘ σ2) ≅ natSucT n2) :=
      Protop.Proof.ass Mor.suc n σ2 ⟫ Proof.compCongR Mor.suc (Protop.Proof.sym (Protop.Proof.ass n pF pF2))
    let hPow : θ2 ⊢ₜ (complexAbs (polyEval (natSucT d2) c2 z') ≤c (realCPow b2 (natSucT n2) *c A2)) :=
      realCLeTrans (andElim2 (ψ ∘ pF2) descPred) hMul
    let eqD := Protop.Proof.ass d' pF pF2; let eqC := Protop.Proof.ass c pF pF2
    let eqLHS := complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc eqD) eqC (Protop.Proof.refl z'))
    let eqRHS := binCong realCMul
      (realCPowCong (binCong realCAdd (Protop.Proof.refl (realCOneT (Γ := Γ2))) (Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaShrinkExpCong eqD))))) (Protop.Proof.sym eqStepTarget))
      (complexAbsCong (cAtCong eqC (Protop.Proof.refl natZeroT)))
    let hIn : θ2 ⊢ₜ ((complexAbs (polyEval (natSucT (d' ∘ σ2)) (c ∘ σ2) z') <c (ε ∘ σ2)) ∨ₜ
        (complexAbs (polyEval (natSucT (d' ∘ σ2)) (c ∘ σ2) z') ≤c
          (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ σ2)))) (natSucT n ∘ σ2) *c complexAbs (cAt (c ∘ σ2) natZeroT)))) :=
      orIntro2Ctx (φ := (complexAbs (polyEval (natSucT (d' ∘ σ2)) (c ∘ σ2) z') <c (ε ∘ σ2)))
        (predCong (realCLeCong eqLHS eqRHS) hPow)
    predCong (Protop.Proof.sym (Protop.Proof.ass (descentIterBody d' c ε (natSucT n)) pF pF2)) (descentIterBodyWitness σ2 d' c ε (natSucT n) z' hIn))

private def complexPolyDescentIterStep {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)) (hε : θ ⊢ₜ (realCZeroT <c ε))
    (hIH : θ ⊢ₜ descentIterBody d' c ε n) :
    θ ⊢ₜ descentIterBody d' c ε (natSucT n) :=
  existsElimCtx hIH (
    let Γ1 := Γ ×ₜ ℂ; let pF : Γ1 ⟶ Γ := Mor.fst; let z : Γ1 ⟶ ℂ := Mor.snd
    let d1 := d' ∘ pF; let c1 := c ∘ pF; let ε1 := ε ∘ pF
    let hLead1 : ((θ ∘ pF) ∧ₜ _) ⊢ₜ (cAt c1 (natSucT d1) #ℂ complexZeroT) :=
      entailsTrans (andElim1 _ _) (predCong (complexApartSubst pF _ complexZeroT ⟫
        complexApartCong (cAtSubst pF c (natSucT d') ⟫ cAtCong (Protop.Proof.refl c1) (Protop.Proof.ass Mor.suc d' pF)) (complexZeroSubst pF))
        (entailsSubst pF hLead))
    let hε1 : ((θ ∘ pF) ∧ₜ _) ⊢ₜ (realCZeroT <c ε1) :=
      entailsTrans (andElim1 _ _) (predCong (realCLtSubst pF realCZeroT ε ⟫ realCLtCong (realCZeroSubst pF) (Protop.Proof.refl ε1)) (entailsSubst pF hε))
    let hCaseLt := descentIterBodyWitness pF d' c ε (natSucT n) z (orIntro1Ctx (andElim2 _ _))
    let hCaseGe :=
      let hPosOrLt := realCLtLocated (complexAbs (polyEval (natSucT d1) c1 z)) (entailsTrans (andElim1 _ _) hε1)
      orElimCtx hPosOrLt
        (complexPolyDescentIterStepRight d' c ε n (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hLead1))
          (andElim2 _ _) (entailsTrans (andElim1 _ _) (andElim2 _ _)))
        (descentIterBodyWitness pF d' c ε (natSucT n) z (orIntro1Ctx (andElim2 _ _)))
    orElimCtx (andElim2 _ _) hCaseLt hCaseGe)

private def complexPolyDescentIterUniv :
    Valid ((((cAt ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (natSucT ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) #ℂ complexZeroT) ∧ₜ
        (realCZeroT <c (Mor.snd ∘ Mor.fst))) ⇒ₜ
      descentIterBody (((Mor.fst (X := Ob.nat) (Y := ComplexSeq)) ∘ Mor.fst (X := Ob.nat ×ₜ ComplexSeq) (Y := ℝ_C)) ∘ Mor.fst (X := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℝ_C) (Y := Ob.nat))
        ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γb := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℝ_C; let ctx := Γb ×ₜ Ob.nat
    let d0 : Γb ⟶ Ob.nat := Mor.fst ∘ Mor.fst; let c0 : Γb ⟶ ComplexSeq := Mor.snd ∘ Mor.fst; let ε0 : Γb ⟶ ℝ_C := Mor.snd
    let θ0 : Pred Γb := (cAt c0 (natSucT d0) #ℂ complexZeroT) ∧ₜ (realCZeroT <c ε0)
    let d1 : ctx ⟶ Ob.nat := d0 ∘ Mor.fst; let c1 : ctx ⟶ ComplexSeq := c0 ∘ Mor.fst; let ε1 : ctx ⟶ ℝ_C := ε0 ∘ Mor.fst; let n1 : ctx ⟶ Ob.nat := Mor.snd
    let inv := descentIterBody d1 c1 ε1 n1
    let hz : θ0 ⊢ₜ (inv ∘ Mor.pair Mor.id (natZeroT (Γ := Γb))) :=
      let σZ := Mor.pair Mor.id (natZeroT (Γ := Γb))
      let eqSub := descentIterBodySubst σZ d1 c1 ε1 n1
      let eqArgD : (d1 ∘ σZ) ≅ d0 := Protop.Proof.ass d0 Mor.fst σZ ⟫ Proof.compCongR d0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId d0
      let eqArgC : (c1 ∘ σZ) ≅ c0 := Protop.Proof.ass c0 Mor.fst σZ ⟫ Proof.compCongR c0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId c0
      let eqArgE : (ε1 ∘ σZ) ≅ ε0 := Protop.Proof.ass ε0 Mor.fst σZ ⟫ Proof.compCongR ε0 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId ε0
      let eqArgN : (n1 ∘ σZ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let eqBody : (inv ∘ σZ) ≅ descentIterBody d0 c0 ε0 natZeroT :=
        eqSub ⟫ existsCong (orCong
          (realCLtCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL eqArgD Mor.fst)) (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl _))) (Proof.compCongL eqArgE Mor.fst))
          (realCLeCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL eqArgD Mor.fst)) (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl _)))
            (binCong realCMul
              (realCPowCong (binCong realCAdd (Protop.Proof.refl _) (Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaShrinkExpCong (Proof.compCongL eqArgD Mor.fst)))))) (Proof.compCongL eqArgN Mor.fst))
              (complexAbsCong (cAtCong (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl natZeroT))))))
      predCong (Protop.Proof.sym eqBody) (complexPolyDescentIterBase d0 c0 ε0)
    let hs : ((θ0 ∘ Mor.fst) ∧ₜ inv) ⊢ₜ (inv ∘ (Mor.id (X := Γb) ×ₘ Mor.suc)) :=
      let σS := Mor.id (X := Γb) ×ₘ Mor.suc
      let eqAnt : (θ0 ∘ Mor.fst) ≅ ((cAt c1 (natSucT d1) #ℂ complexZeroT) ∧ₜ (realCZeroT <c ε1)) :=
        andSubst Mor.fst _ _ ⟫ andCong
          (complexApartSubst Mor.fst _ complexZeroT ⟫ complexApartCong (cAtSubst Mor.fst c0 (natSucT d0) ⟫ cAtCong (Protop.Proof.refl c1) (Protop.Proof.ass Mor.suc d0 Mor.fst)) (complexZeroSubst Mor.fst))
          (realCLtSubst Mor.fst realCZeroT ε0 ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl ε1))
      let hAnt := predCong eqAnt (andElim1 (θ0 ∘ Mor.fst) inv)
      let hL := entailsTrans hAnt (andElim1 _ _)
      let hE := entailsTrans hAnt (andElim2 _ _)
      let eqArgD : (d1 ∘ σS) ≅ d1 := Protop.Proof.ass d0 Mor.fst σS ⟫ Proof.compCongR d0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let eqArgC : (c1 ∘ σS) ≅ c1 := Protop.Proof.ass c0 Mor.fst σS ⟫ Proof.compCongR c0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let eqArgE : (ε1 ∘ σS) ≅ ε1 := Protop.Proof.ass ε0 Mor.fst σS ⟫ Proof.compCongR ε0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let eqArgN : (n1 ∘ σS) ≅ natSucT n1 := Proof.sndProdMap Mor.id Mor.suc
      let eqBody : (inv ∘ σS) ≅ descentIterBody d1 c1 ε1 (natSucT n1) :=
        descentIterBodySubst σS d1 c1 ε1 n1 ⟫ existsCong (orCong
          (realCLtCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL eqArgD Mor.fst)) (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl _))) (Proof.compCongL eqArgE Mor.fst))
          (realCLeCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL eqArgD Mor.fst)) (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl _)))
            (binCong realCMul
              (realCPowCong (binCong realCAdd (Protop.Proof.refl _) (Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaShrinkExpCong (Proof.compCongL eqArgD Mor.fst)))))) (Proof.compCongL eqArgN Mor.fst))
              (complexAbsCong (cAtCong (Proof.compCongL eqArgC Mor.fst) (Protop.Proof.refl natZeroT))))))
      predCong (Protop.Proof.sym eqBody) (complexPolyDescentIterStep d1 c1 ε1 n1 hL hE (andElim2 _ _))
    let hInd := natInd inv hz hs
    let eqAntF : (θ0 ∘ Mor.fst) ≅ ((cAt c1 (natSucT d1) #ℂ complexZeroT) ∧ₜ (realCZeroT <c ε1)) :=
      andSubst Mor.fst _ _ ⟫ andCong
        (complexApartSubst Mor.fst _ complexZeroT ⟫ complexApartCong (cAtSubst Mor.fst c0 (natSucT d0) ⟫ cAtCong (Protop.Proof.refl c1) (Protop.Proof.ass Mor.suc d0 Mor.fst)) (complexZeroSubst Mor.fst))
        (realCLtSubst Mor.fst realCZeroT ε0 ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl ε1))
    impIntroValid (entailsCong eqAntF (Protop.Proof.refl inv) hInd))
  (by exact impIntroValid_extEq _)

private theorem complexPolyDescentIterHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      (descentIterBodySubst σ d' c ε n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C},
      θ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true →
      (complexPolyDescentIterBase (θ := θ) d' c ε).isPure = Bool.true) ∧
    (∀ {Γ Δ : Ob} {θ : Pred Δ} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat} {w : Δ ⟶ ℂ}
      {h : θ ⊢ₜ ((complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) <c (ε ∘ σ)) ∨ₜ
        (complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) ≤c
          (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ σ)))) (n ∘ σ) *c complexAbs (cAt (c ∘ σ) natZeroT))))},
      σ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      w.isPure = Bool.true → h.isPure = Bool.true →
      (descentIterBodyWitness σ d' c ε n w h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
      {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)} {hε : θ ⊢ₜ (realCZeroT <c ε)} {hIH : θ ⊢ₜ descentIterBody d' c ε n},
      d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      hLead.isPure = Bool.true → hε.isPure = Bool.true → hIH.isPure = Bool.true →
      (complexPolyDescentIterStep d' c ε n hLead hε hIH).isPure = Bool.true) ∧
    complexPolyDescentIterUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure; have _ := polyEvalMor_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := @polyEvalAtZero_isPure
  have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure; have _ := @complexZeroSubst_isPure
  have _ := @realCPowSubst_isPure; have _ := @realCPowCong_isPure; have _ := @realCPowZero_isPure; have _ := @realCPowSuc_isPure
  have _ := @realCOneSubst_isPure; have _ := @realCZeroSubst_isPure; have _ := @natZeroSubst_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := @realCLeRefl_isPure
  have _ := @realCLtLocated_isPure; have _ := @complexPolyDescent_isPure
  have _ := @ratPow2InvLeOne_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @realCSubNonnegIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCLeTrans_isPure
  have _ := @existsElimCtx_isPure; have _ := @existsIntroCtx_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := @orSubst_isPure; have _ := @orIntro1Ctx_isPure; have _ := @orIntro2Ctx_isPure; have _ := @orElimCtx_isPure
  have _ := @andSubst_isPure; have _ := @natInd_isPure; have _ := @impIntroValid_isPure
  have hi1 : ∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      (descentIterBodySubst σ d' c ε n).isPure = Bool.true := by
    intro Δ Γ σ d' c ε n hs hd hc he hn; dsimp only [descentIterBodySubst, descentIterBody]; prove_pure
  have _ := @hi1
  have hi2 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C},
      θ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true →
      (complexPolyDescentIterBase (θ := θ) d' c ε).isPure = Bool.true := by
    intro Γ θ d' c ε hθ hd hc he; dsimp only [complexPolyDescentIterBase]; prove_pure
  have _ := @hi2
  have hi3 : ∀ {Γ Δ : Ob} {θ : Pred Δ} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat} {w : Δ ⟶ ℂ}
      {h : θ ⊢ₜ ((complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) <c (ε ∘ σ)) ∨ₜ
        (complexAbs (polyEval (natSucT (d' ∘ σ)) (c ∘ σ) w) ≤c
          (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ σ)))) (n ∘ σ) *c complexAbs (cAt (c ∘ σ) natZeroT))))},
      σ.isPure = Bool.true → d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      w.isPure = Bool.true → h.isPure = Bool.true →
      (descentIterBodyWitness σ d' c ε n w h).isPure = Bool.true := by
    intro Γ Δ θ σ d' c ε n w h hs hd hc he hn hw hh
    have _ := entails_ant_isPure hh; dsimp only [descentIterBodyWitness, descentIterBody]; prove_pure
  have _ := @hi3
  have hiStepR : ∀ {Γ : Ob} {ψ : Pred (Γ ×ₜ ℂ)} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
      {hLead : ψ ⊢ₜ (cAt (c ∘ Mor.fst) (natSucT (d' ∘ Mor.fst)) #ℂ complexZeroT)}
      {hPos : ψ ⊢ₜ (realCZeroT <c complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd))}
      {hIH : ψ ⊢ₜ (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
        (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) (n ∘ Mor.fst) *c complexAbs (cAt (c ∘ Mor.fst) natZeroT)))},
      d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      hLead.isPure = Bool.true → hPos.isPure = Bool.true → hIH.isPure = Bool.true →
      (complexPolyDescentIterStepRight d' c ε n hLead hPos hIH).isPure = Bool.true := by
    intro Γ ψ d' c ε n hLead hPos hIH hd hc he hn h1 h2 h3
    have _ := entails_ant_isPure h1; dsimp only [complexPolyDescentIterStepRight, descentIterBody]; prove_pure
  have _ := @hiStepR
  have hi4 : ∀ {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
      {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)} {hε : θ ⊢ₜ (realCZeroT <c ε)} {hIH : θ ⊢ₜ descentIterBody d' c ε n},
      d'.isPure = Bool.true → c.isPure = Bool.true → ε.isPure = Bool.true → n.isPure = Bool.true →
      hLead.isPure = Bool.true → hε.isPure = Bool.true → hIH.isPure = Bool.true →
      (complexPolyDescentIterStep d' c ε n hLead hε hIH).isPure = Bool.true := by
    intro Γ θ d' c ε n hLead hε hIH hd hc he hn h1 h2 h3
    have _ := entails_ant_isPure h1; dsimp only [complexPolyDescentIterStep, descentIterBody]; prove_pure
  have _ := @hi4
  have hi5 : complexPolyDescentIterUniv.isPure = Bool.true := by
    dsimp only [complexPolyDescentIterUniv, descentIterBody]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  exact ⟨hi1, hi2, hi3, hi4, hi5⟩

def complexPolyDescentIter {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hε : θ ⊢ₜ (realCZeroT <c ε)) (N : Γ ⟶ Ob.nat) :
    θ ⊢ₜ existsₜ (X := ℂ)
      ((complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) ∨ₜ
       (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) ≤c
         (realCPow (realCOneT -c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))) (N ∘ Mor.fst) *c
           complexAbs (cAt (c ∘ Mor.fst) natZeroT)))) :=
  let σ := Mor.pair (Mor.pair (Mor.pair d' c) ε) N
  let pB : Γ ⟶ ((Ob.nat ×ₜ ComplexSeq) ×ₜ ℝ_C) := Mor.pair (Mor.pair d' c) ε
  let hPB : (Mor.fst (X := (Ob.nat ×ₜ ComplexSeq) ×ₜ ℝ_C) (Y := Ob.nat) ∘ σ) ≅ pB := Protop.Proof.pair1 pB N
  let hd : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ σ) ≅ d' :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR _ hPB ⟫ Protop.Proof.ass Mor.fst Mor.fst pB ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ ε) ⟫ Protop.Proof.pair1 d' c
  let hc : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ σ) ≅ c :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR _ hPB ⟫ Protop.Proof.ass Mor.snd Mor.fst pB ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ ε) ⟫ Protop.Proof.pair2 d' c
  let he : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ ε :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd hPB ⟫ Protop.Proof.pair2 (Mor.pair d' c) ε
  let hn : (Mor.snd ∘ σ) ≅ N := Protop.Proof.pair2 pB N
  let eqAnt : ((((cAt ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) (natSucT ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) #ℂ complexZeroT) ∧ₜ
      (realCZeroT <c (Mor.snd ∘ Mor.fst))) ∘ σ)) ≅
      ((cAt c (natSucT d') #ℂ complexZeroT) ∧ₜ (realCZeroT <c ε)) :=
    andSubst σ _ _ ⟫ andCong
      (complexApartSubst σ _ complexZeroT ⟫ complexApartCong (cAtSubst σ _ _ ⟫ cAtCong hc (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc hd)) (complexZeroSubst σ))
      (realCLtSubst σ realCZeroT (Mor.snd ∘ Mor.fst) ⟫ realCLtCong (realCZeroSubst σ) he)
  let eqCon := descentIterBodySubst σ _ _ _ Mor.snd ⟫ existsCong (orCong
    (realCLtCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL hd Mor.fst)) (Proof.compCongL hc Mor.fst) (Protop.Proof.refl _))) (Proof.compCongL he Mor.fst))
    (realCLeCong (complexAbsCong (polyEvalCong (Proof.compCongR Mor.suc (Proof.compCongL hd Mor.fst)) (Proof.compCongL hc Mor.fst) (Protop.Proof.refl _)))
      (binCong realCMul
        (realCPowCong (binCong realCAdd (Protop.Proof.refl _) (Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor (ratPow2InvCong (ftaShrinkExpCong (Proof.compCongL hd Mor.fst)))))) (Proof.compCongL hn Mor.fst))
        (complexAbsCong (cAtCong (Proof.compCongL hc Mor.fst) (Protop.Proof.refl natZeroT))))))
  impElim (entailsOfValid θ (validCong (impSubst σ _ _ ⟫ impCong eqAnt eqCon) (validSubst σ complexPolyDescentIterUniv))) (andIntro hLead hε)

theorem complexPolyDescentIter_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C}
    {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)} {hε : θ ⊢ₜ (realCZeroT <c ε)} {N : Γ ⟶ Ob.nat}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (hεp : ε.isPure = Bool.true)
    (hhL : hLead.isPure = Bool.true) (hhE : hε.isPure = Bool.true) (hN : N.isPure = Bool.true) :
    (complexPolyDescentIter d' c ε hLead hε N).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hεp; have _ := hN; have _ := hhL; have _ := hhE; have _ := entails_ant_isPure hhL
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCPowMor_isPure; have _ := polyEvalMor_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure; have _ := @complexZeroSubst_isPure
  have _ := @realCPowCong_isPure; have _ := @ratPow2InvCong_isPure; have _ := @realCLtSubst_isPure; have _ := @realCZeroSubst_isPure
  have _ := @andSubst_isPure; have _ := @orSubst_isPure
  have ⟨hi1, _, _, _, hi5⟩ := complexPolyDescentIterHelpers_isPure; have _ := @hi1; have _ := hi5
  dsimp only [complexPolyDescentIter, descentIterBody]; prove_pure

private def complexFTA_approxBody {Γ : Ob} {θ : Pred (Γ ×ₜ Ob.nat)}
    (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C) (N : (Γ ×ₜ Ob.nat) ⟶ Ob.nat)
    (hLead1 : θ ⊢ₜ (cAt (c ∘ Mor.fst) (natSucT (d' ∘ Mor.fst)) #ℂ complexZeroT))
    (hε1 : θ ⊢ₜ (realCZeroT <c (ε ∘ Mor.fst)))
    (hs1Pos : θ ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst)))))
    (hHalfPos1 : θ ⊢ₜ (realCZeroT <c realCHalfT (ε ∘ Mor.fst)))
    (hA1Bound : θ ⊢ₜ (complexAbs (cAt (c ∘ Mor.fst) natZeroT) ≤c
      ((realCOneT +c realCScaleNatT N (realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst))))) *c realCHalfT (ε ∘ Mor.fst)))) :
    θ ⊢ₜ (existsₜ (X := ℂ) (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) ∘ Mor.fst) :=
  let Γ1 := Γ ×ₜ Ob.nat; let d1 := d' ∘ Mor.fst (Y := Ob.nat); let c1 := c ∘ Mor.fst (Y := Ob.nat); let ε1 := ε ∘ Mor.fst (Y := Ob.nat)
  existsElimCtx (complexPolyDescentIter d1 c1 ε1 hLead1 hε1 N) (
    let Γ2 := Γ1 ×ₜ ℂ; let pF2 : Γ2 ⟶ Γ1 := Mor.fst; let z : Γ2 ⟶ ℂ := Mor.snd
    let d2 := d1 ∘ pF2; let c2 := c1 ∘ pF2; let ε2 := ε1 ∘ pF2; let N2 := N ∘ pF2
    let s2 := realCOfRat (ratPow2InvT (ftaShrinkExp d2)); let he2 := realCHalfT ε2; let A2 := complexAbs (cAt c2 natZeroT)
    let lift2R {φ : Pred Γ1} (h : θ ⊢ₜ φ) : _ ⊢ₜ (φ ∘ pF2) :=
      entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsSubst pF2 h))
    let witZ {ψ : Pred Γ2} (hLt : ψ ⊢ₜ (complexAbs (polyEval (natSucT d2) c2 z) <c ε2)) :
        ψ ⊢ₜ ((existsₜ (X := ℂ) (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) ∘ Mor.fst) ∘ pF2) :=
      let σOut : Γ2 ⟶ Γ := Mor.fst ∘ pF2; let m := Mor.pair σOut z
      let eqD2 : (d' ∘ σOut) ≅ d2 := Protop.Proof.sym (Protop.Proof.ass d' Mor.fst pF2)
      let eqC2 : (c ∘ σOut) ≅ c2 := Protop.Proof.sym (Protop.Proof.ass c Mor.fst pF2)
      let eqE2 : (ε ∘ σOut) ≅ ε2 := Protop.Proof.sym (Protop.Proof.ass ε Mor.fst pF2)
      let eqSub := realCLtSubst m _ _ ⟫ realCLtCong (complexAbsSubst m _ ⟫ complexAbsCong (polyEvalSubst m (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd ⟫
        polyEvalCong (Protop.Proof.ass Mor.suc (d' ∘ Mor.fst) m ⟫ Proof.compCongR Mor.suc (Protop.Proof.ass d' Mor.fst m ⟫ Proof.compCongR d' (Protop.Proof.pair1 σOut z) ⟫ eqD2))
          (Protop.Proof.ass c Mor.fst m ⟫ Proof.compCongR c (Protop.Proof.pair1 σOut z) ⟫ eqC2) (Protop.Proof.pair2 σOut z)))
        (Protop.Proof.ass ε Mor.fst m ⟫ Proof.compCongR ε (Protop.Proof.pair1 σOut z) ⟫ eqE2)
      predCong (Protop.Proof.sym (Protop.Proof.ass _ (Mor.fst (X := Γ) (Y := Ob.nat)) pF2)) (existsIntroCtxAt σOut z (predCong (Protop.Proof.sym eqSub) hLt))
    let hCaseR :=
      let eqS2 := realCOfRatSubst pF2 _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst pF2 _ ⟫ ratPow2InvCong (ftaShrinkExpSubst pF2 d1))
      let hs2Pos : _ ⊢ₜ (realCZeroT <c s2) :=
        predCong (realCLtSubst pF2 realCZeroT _ ⟫ realCLtCong (realCZeroSubst pF2) eqS2) (lift2R hs1Pos)
      let hs2NN : _ ⊢ₜ (realCZeroT ≤c s2) := realCLeOfLt hs2Pos
      let hs2Le1 : _ ⊢ₜ (s2 ≤c realCOneT) :=
        predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym realCOne_eq_ofRat))
          (iffValidBwd (realCOfRatLeIff (ratPow2InvT (ftaShrinkExp d2)) ratOneT) (ratPow2InvLeOne _ (ftaShrinkExp d2)))
      let hr2NN : _ ⊢ₜ (realCZeroT ≤c (realCOneT -c s2)) := iffValidFwd (realCSubNonnegIff s2 realCOneT) hs2Le1
      let hHalfPos2 : _ ⊢ₜ (realCZeroT <c he2) :=
        predCong (realCLtSubst pF2 realCZeroT _ ⟫ realCLtCong (realCZeroSubst pF2) (realCHalfSubst pF2 ε1)) (lift2R hHalfPos1)
      let hA2Bound : _ ⊢ₜ (A2 ≤c ((realCOneT +c realCScaleNatT N2 s2) *c he2)) :=
        predCong (realCLeSubst pF2 _ _ ⟫ realCLeCong
          (complexAbsSubst pF2 _ ⟫ complexAbsCong (cAtSubst pF2 c1 natZeroT ⟫ cAtCong (Protop.Proof.refl c2) (natZeroSubst pF2)))
          (binComp realCMul pF2 _ _ ⟫ binCong realCMul
            (binComp realCAdd pF2 _ _ ⟫ binCong realCAdd (realCOneSubst pF2) (realCScaleNatSubst pF2 N _ ⟫ realCScaleNatCong (Protop.Proof.refl N2) eqS2))
            (realCHalfSubst pF2 ε1))) (lift2R hA1Bound)
      let hPowMul : _ ⊢ₜ ((realCPow (realCOneT -c s2) N2 *c A2) ≤c (realCPow (realCOneT -c s2) N2 *c ((realCOneT +c realCScaleNatT N2 s2) *c he2))) :=
        realCMulLeMonoL (realCPowNonneg hr2NN N2) hA2Bound
      let hBern := realCMulLeMonoR (realCBernoulli hs2NN hs2Le1 N2) (realCLeOfLt hHalfPos2)
      let hPowLeHalf : _ ⊢ₜ (complexAbs (polyEval (natSucT d2) c2 z) ≤c he2) :=
        realCLeTrans (andElim2 _ _) (realCLeTrans (predCong (realCLeCong (Protop.Proof.refl _)
          (realCPoly3 (realCPow (realCOneT -c s2) N2) (realCOneT +c realCScaleNatT N2 s2) he2
            (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl)) hPowMul)
          (predCong (realCLeCong (Protop.Proof.refl _) (realCPoly1 he2 (.mul .one (.atom 0)) (.atom 0) rfl)) hBern))
      let hHalfLtEps : _ ⊢ₜ (he2 <c ε2) :=
        predCong (realCLtCong (rAddZeroR_cong realCRingOps he2) (realCHalfAddHalf ε2)) (realCAddLtMonoL he2 hHalfPos2)
      witZ (realCLtOfLeOfLt hPowLeHalf hHalfLtEps)
    orElimCtx (andElim2 _ _) (witZ (andElim2 _ _)) hCaseR)

private theorem complexFTA_approxBody_isPure {Γ : Ob} {θ : Pred (Γ ×ₜ Ob.nat)}
    {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C} {N : (Γ ×ₜ Ob.nat) ⟶ Ob.nat}
    {hLead1 : θ ⊢ₜ (cAt (c ∘ Mor.fst) (natSucT (d' ∘ Mor.fst)) #ℂ complexZeroT)} {hε1 : θ ⊢ₜ (realCZeroT <c (ε ∘ Mor.fst))}
    {hs1Pos : θ ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst))))}
    {hHalfPos1 : θ ⊢ₜ (realCZeroT <c realCHalfT (ε ∘ Mor.fst))}
    {hA1Bound : θ ⊢ₜ (complexAbs (cAt (c ∘ Mor.fst) natZeroT) ≤c
      ((realCOneT +c realCScaleNatT N (realCOfRat (ratPow2InvT (ftaShrinkExp (d' ∘ Mor.fst))))) *c realCHalfT (ε ∘ Mor.fst)))}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (he : ε.isPure = Bool.true) (hN : N.isPure = Bool.true)
    (h1 : hLead1.isPure = Bool.true) (h2 : hε1.isPure = Bool.true) (h3 : hs1Pos.isPure = Bool.true)
    (h4 : hHalfPos1.isPure = Bool.true) (h5 : hA1Bound.isPure = Bool.true) :
    (complexFTA_approxBody d' c ε N hLead1 hε1 hs1Pos hHalfPos1 hA1Bound).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := he; have _ := hN; have _ := h1; have _ := h2; have _ := h3; have _ := h4; have _ := h5
  have _ := entails_ant_isPure h1
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := polyEvalMor_isPure; have _ := realCPowMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCScaleNat_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have ⟨hSN, _⟩ := realCScaleNatLaws_isPure; have _ := @hSN
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @realCOfRatSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @realCOne_eq_ofRat_isPure; have _ := @realCSubNonnegIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @realCZeroSubst_isPure; have _ := @realCOneSubst_isPure
  have _ := @natZeroSubst_isPure; have _ := @realCLeOfLt_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCMulLeMonoL_isPure; have _ := @realCMulLeMonoR_isPure; have _ := @realCPowNonneg_isPure; have _ := @realCBernoulli_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @realCHalfAddHalf_isPure; have _ := @realCAddLtMonoL_isPure; have _ := @complexPolyDescentIter_isPure
  have _ := @existsElimCtx_isPure; have _ := @existsIntroCtxAt_isPure; have _ := @orElimCtx_isPure
  dsimp only [complexFTA_approxBody, realCHalfSubst, realCHalfCong]; prove_pure

def complexFTA_approx {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ existsₜ (X := ℂ)
      (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) :=
  let s := realCOfRat (ratPow2InvT (ftaShrinkExp d')); let A0 := complexAbs (cAt c natZeroT)
  let hsPos : θ ⊢ₜ (realCZeroT <c s) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl s))
      (iffValidBwd (realCOfRatLtIff ratZeroT _) (ratPow2InvPos θ (ftaShrinkExp d')))
  let hHalfPos := realCHalfPos hε
  let hStepPos := realCMulPos hsPos hHalfPos
  existsElimCtx (realCArchimedean A0 (s *c realCHalfT ε) hStepPos) (
    let Γ1 := Γ ×ₜ Ob.nat; let pF : Γ1 ⟶ Γ := Mor.fst; let N : Γ1 ⟶ Ob.nat := Mor.snd
    let d1 := d' ∘ pF; let c1 := c ∘ pF; let ε1 := ε ∘ pF
    let lift1 {φ : Pred Γ} (h : θ ⊢ₜ φ) : _ ⊢ₜ (φ ∘ pF) := entailsTrans (andElim1 _ _) (entailsSubst pF h)
    let hLead1 : _ ⊢ₜ (cAt c1 (natSucT d1) #ℂ complexZeroT) :=
      predCong (complexApartSubst pF _ complexZeroT ⟫ complexApartCong
        (cAtSubst pF c (natSucT d') ⟫ cAtCong (Protop.Proof.refl c1) (Protop.Proof.ass Mor.suc d' pF)) (complexZeroSubst pF)) (lift1 hLead)
    let hε1 : _ ⊢ₜ (realCZeroT <c ε1) :=
      predCong (realCLtSubst pF realCZeroT ε ⟫ realCLtCong (realCZeroSubst pF) (Protop.Proof.refl ε1)) (lift1 hε)
    let eqS1 : (s ∘ pF) ≅ realCOfRat (ratPow2InvT (ftaShrinkExp d1)) :=
      realCOfRatSubst pF _ ⟫ Proof.compCongR realCOfRatMor (ratPow2InvSubst pF _ ⟫ ratPow2InvCong (ftaShrinkExpSubst pF d'))
    let hs1Pos : _ ⊢ₜ (realCZeroT <c realCOfRat (ratPow2InvT (ftaShrinkExp d1))) :=
      predCong (realCLtSubst pF realCZeroT s ⟫ realCLtCong (realCZeroSubst pF) eqS1) (lift1 hsPos)
    let hHalfPos1 : _ ⊢ₜ (realCZeroT <c realCHalfT ε1) :=
      predCong (realCLtSubst pF realCZeroT _ ⟫ realCLtCong (realCZeroSubst pF) (realCHalfSubst pF ε)) (lift1 hHalfPos)
    let s1 := realCOfRat (ratPow2InvT (ftaShrinkExp d1)); let he1 := realCHalfT ε1
    let eqSc := realCScaleNatEqMul N (s1 *c he1) ⟫
      realCPoly3 (realCOfNat N) s1 he1 (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
      binCong realCMul (Protop.Proof.sym (realCScaleNatEqMul N s1)) (Protop.Proof.refl he1)
    let hArch : _ ⊢ₜ (complexAbs (cAt c1 natZeroT) <c (realCScaleNatT N s1 *c he1)) :=
      predCong (realCLtCong (complexAbsSubst pF _ ⟫ complexAbsCong (cAtSubst pF c natZeroT ⟫ cAtCong (Protop.Proof.refl c1) (natZeroSubst pF)))
        (realCScaleNatCong (Protop.Proof.refl N)
          (binComp realCMul pF s (realCHalfT ε) ⟫ binCong realCMul eqS1 (realCHalfSubst pF ε)) ⟫ eqSc)) (andElim2 _ _)
    let hGrow := predCong (realCLeCong (rAddZeroL_cong realCRingOps _) (Protop.Proof.refl _))
      (realCAddLeMonoR (realCLeOfLt (realCZeroLtOne _)) (realCScaleNatT N s1))
    let hA1Bound := realCLeTrans (realCLeOfLt hArch) (realCMulLeMonoR hGrow (realCLeOfLt hHalfPos1))
    complexFTA_approxBody d' c ε N hLead1 hε1 hs1Pos hHalfPos1 hA1Bound)

theorem complexFTA_approx_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C}
    {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)} {hε : θ ⊢ₜ (realCZeroT <c ε)}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (he : ε.isPure = Bool.true)
    (hhL : hLead.isPure = Bool.true) (hhE : hε.isPure = Bool.true) :
    (complexFTA_approx d' c ε hLead hε).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := he; have _ := hhL; have _ := hhE; have _ := entails_ant_isPure hhL
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := ratOb_isPure
  have _ := complexAbsMor_isPure; have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCScaleNat_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := ftaExps_isPure; have _ := ftaExpsSubstCong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @iffValidBwd_isPure
  have _ := @realCHalfPos_isPure; have _ := @realCMulPos_isPure; have _ := @realCArchimedean_isPure; have _ := @complexAbsSubst_isPure
  have _ := @complexAbsCong_isPure; have _ := @complexZeroSubst_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @realCZeroSubst_isPure; have _ := @natZeroSubst_isPure
  have _ := @realCScaleNatEqMul_isPure; have _ := @realCPoly3_isPure; have _ := @rAddZeroL_cong_isPure; have ⟨_, hAddLeR⟩ := realCAddLeMonoLR_isPure
  have _ := @hAddLeR; have _ := @realCLeOfLt_isPure; have _ := @realCZeroLtOne_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCMulLeMonoR_isPure; have _ := @existsElimCtx_isPure; have _ := @complexFTA_approxBody_isPure
  dsimp only [complexFTA_approx, realCHalfSubst, realCHalfCong]; prove_pure

def complexFTA_approx_monic {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hMonic : θ ⊢ₜ (cAt c (natSucT d') =ₜ complexOneT))
    (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ existsₜ (X := ℂ)
      (complexAbs (polyEval (natSucT (d' ∘ Mor.fst)) (c ∘ Mor.fst) Mor.snd) <c (ε ∘ Mor.fst)) :=
  let hAbs1 : θ ⊢ₜ (complexAbs (cAt c (natSucT d')) =ₜ realCOneT) :=
    eqTrans (eqCong complexAbsMor hMonic) (complexAbsOne θ)
  let hAbsPos : θ ⊢ₜ (realCZeroT <c complexAbs (cAt c (natSucT d'))) :=
    realCLtEqR (eqSymm hAbs1) (realCZeroLtOne θ)
  let hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT) :=
    iffValidBwd (complexApartZeroIffAbsPos (cAt c (natSucT d'))) hAbsPos
  complexFTA_approx d' c ε hLead hε

theorem complexFTA_approx_monic_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq} {ε : Γ ⟶ ℝ_C}
    {hMonic : θ ⊢ₜ (cAt c (natSucT d') =ₜ complexOneT)} {hε : θ ⊢ₜ (realCZeroT <c ε)}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (he : ε.isPure = Bool.true)
    (hhM : hMonic.isPure = Bool.true) (hhE : hε.isPure = Bool.true) :
    (complexFTA_approx_monic d' c ε hMonic hε).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := he; have _ := hhM; have _ := hhE; have _ := entails_ant_isPure hhM
  have _ := realCOb_isPure; have _ := complexAbsMor_isPure; have _ := @complexAbsOne_isPure
  have _ := @realCZeroLtOne_isPure; have _ := realCEqTransports_isPure
  have _ := @complexApartZeroIffAbsPos_isPure; have _ := @iffValidBwd_isPure; have _ := @complexFTA_approx_isPure
  dsimp only [complexFTA_approx_monic]; prove_pure

def complexFTA_inf_zero {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)) :
    θ ⊢ₜ forallₜ (X := ℝ_C) ((realCZeroT <c Mor.snd) ⇒ₜ
      existsₜ (X := ℂ)
        (complexAbs (polyEval (natSucT ((d' ∘ Mor.fst) ∘ Mor.fst)) ((c ∘ Mor.fst) ∘ Mor.fst) Mor.snd) <c
          (Mor.snd (X := Γ) (Y := ℝ_C) ∘ Mor.fst))) :=
  let θ1 := (θ ∘ Mor.fst (Y := ℝ_C)) ∧ₜ (realCZeroT <c Mor.snd (X := Γ) (Y := ℝ_C))
  let hLead1 : θ1 ⊢ₜ (cAt (c ∘ Mor.fst) (natSucT (d' ∘ Mor.fst)) #ℂ complexZeroT) :=
    entailsTrans (andElim1 _ _) (predCong
      (complexApartSubst Mor.fst _ complexZeroT ⟫ complexApartCong
        (cAtSubst Mor.fst c (natSucT d') ⟫ cAtCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc d' Mor.fst))
        (complexZeroSubst Mor.fst))
      (entailsSubst Mor.fst hLead))
  forallIntro (impIntro (complexFTA_approx (d' ∘ Mor.fst) (c ∘ Mor.fst) Mor.snd hLead1 (andElim2 _ _)))

theorem complexFTA_inf_zero_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat} {c : Γ ⟶ ComplexSeq}
    {hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT)}
    (hd : d'.isPure = Bool.true) (hc : c.isPure = Bool.true) (hhL : hLead.isPure = Bool.true) :
    (complexFTA_inf_zero d' c hLead).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hhL; have _ := entails_ant_isPure hhL
  have _ := realCOb_isPure; have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have _ := @complexZeroSubst_isPure; have _ := @complexFTA_approx_isPure
  dsimp only [complexFTA_inf_zero]; prove_pure






