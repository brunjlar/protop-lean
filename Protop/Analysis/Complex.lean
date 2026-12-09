/-
  Protop/Analysis/Complex.lean — Internal complex numbers `ℂ := ℝ_C ×ₜ ℝ_C`,
  pure CommRingOps, conjugation, modulus, triangle inequality, constructive Heyting
  field reciprocal, slit square root, and complex quadratic roots.
  All constructions and proofs are strictly pure (`isPure = true`) with zero Lean axioms.
  Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.RealSqrt

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop Protop.Internal

-- ============================================================
-- 0. `ℝ_C` Bridge Helpers & Generic CommRing Power Combinators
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

-- Thin purity-friendly wrappers for bundled `ℝ_C` order, sqrt, and inverse helpers
private def rCAddLtMonoR {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} (h : θ ⊢ₜ (a <c b)) (c : Γ ⟶ ℝ_C) :
    θ ⊢ₜ ((a +c c) <c (b +c c)) := realCAddLtMonoR h c
private theorem rCAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)}
    (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) : (rCAddLtMonoR h c).isPure = Bool.true :=
  (realCOrderTransfers_isPure.1 c hh hc).1

private def rCAddLtMonoL {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℝ_C) {b c : Γ ⟶ ℝ_C} (h : θ ⊢ₜ (b <c c)) :
    θ ⊢ₜ ((a +c b) <c (a +c c)) := realCAddLtMonoL a h
private theorem rCAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (b <c c)}
    (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) : (rCAddLtMonoL a h).isPure = Bool.true :=
  (realCOrderTransfers_isPure.1 a hh ha).2

private def rCSubPosIff {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Valid ((a <c b) ⇔ₜ (realCZeroT <c (b -c a))) :=
  realCSubPosIff a b
private theorem rCSubPosIff_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) : (rCSubPosIff a b).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.1 ha hb).1

private def rCSumSqPosIffApart {Γ : Ob} (a b : Γ ⟶ ℝ_C) :
    Valid ((realCZeroT <c ((a *c a) +c (b *c b))) ⇔ₜ ((a #c realCZeroT) ∨ₜ (b #c realCZeroT))) :=
  realCSumSqPosIffApart a b
private theorem rCSumSqPosIffApart_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) : (rCSumSqPosIffApart a b).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.1 ha hb).2.2

private def rCSqPosIffApartZero {Γ : Ob} (x : Γ ⟶ ℝ_C) : Valid ((realCZeroT <c (x *c x)) ⇔ₜ (x #c realCZeroT)) :=
  realCSqPosIffApartZero x
private theorem rCSqPosIffApartZero_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (rCSqPosIffApartZero x).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.1 hx

private def rCSqNonneg {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) : θ ⊢ₜ (realCZeroT ≤c (x *c x)) :=
  realCSqNonneg θ x
private theorem rCSqNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) : (rCSqNonneg θ x).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.1 x hθ hx

private def rCMulPos {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) (hy : θ ⊢ₜ (realCZeroT <c y)) : θ ⊢ₜ (realCZeroT <c (x *c y)) :=
  realCMulPos hx hy
private theorem rCMulPos_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} {hy : θ ⊢ₜ (realCZeroT <c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) : (rCMulPos hx hy).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.1 h1 h2

private def rCMulNonneg {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) : θ ⊢ₜ (realCZeroT ≤c (x *c y)) :=
  realCMulNonneg hx hy
private theorem rCMulNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) : (rCMulNonneg hx hy).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.1 h1 h2

private def rCMulLtMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hc : θ ⊢ₜ (realCZeroT <c c)) (hab : θ ⊢ₜ (a <c b)) : θ ⊢ₜ ((c *c a) <c (c *c b)) :=
  realCMulLtMonoL hc hab
private theorem rCMulLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hc : θ ⊢ₜ (realCZeroT <c c)} {hab : θ ⊢ₜ (a <c b)}
    (h1 : hc.isPure = Bool.true) (h2 : hab.isPure = Bool.true) : (rCMulLtMonoL hc hab).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.1 h2 h1).2

private def rCSqLtOfLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hxy : θ ⊢ₜ (x <c y)) : θ ⊢ₜ ((x *c x) <c (y *c y)) :=
  realCSqLtOfLt hx hxy
private theorem rCSqLtOfLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hxy : θ ⊢ₜ (x <c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hxy.isPure = Bool.true) : (rCSqLtOfLt hx hxy).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.2.2.1 h1 h2

private def rCLtOfSqLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) (hsq : θ ⊢ₜ ((x *c x) <c (y *c y))) :
    θ ⊢ₜ (x <c y) := realCLtOfSqLt hx hy hsq
private theorem rCLtOfSqLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) <c (y *c y))}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) (h3 : hsq.isPure = Bool.true) :
    (rCLtOfSqLt hx hy hsq).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.2.2.2.2.1 h1 h2 h3

private def rCLeOfSqLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) (hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))) :
    θ ⊢ₜ (x ≤c y) := realCLeOfSqLe hx hy hsq
private theorem rCLeOfSqLe_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) (h3 : hsq.isPure = Bool.true) :
    (rCLeOfSqLe hx hy hsq).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.2.2.2.2.2 h1 h2 h3

private def rCSqrtZeroOfNonpos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (x ≤c realCZeroT)) : θ ⊢ₜ (realCSqrtT x =ₜ realCZeroT) :=
  realCSqrtZeroOfNonpos hx
private theorem rCSqrtZeroOfNonpos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (x ≤c realCZeroT)} (hhx : hx.isPure = Bool.true) : (rCSqrtZeroOfNonpos hx).isPure = Bool.true :=
  realCSqrtLaws_isPure.1 hhx

private def rCSqrtSq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) : θ ⊢ₜ ((realCSqrtT x *c realCSqrtT x) =ₜ x) :=
  realCSqrtSq hx
private theorem rCSqrtSq_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} (hhx : hx.isPure = Bool.true) : (rCSqrtSq hx).isPure = Bool.true :=
  (realCSqrtLaws_isPure.2.1 hhx).1

private def rCSqrtPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) : θ ⊢ₜ (realCZeroT <c realCSqrtT x) :=
  realCSqrtPos hx
private theorem rCSqrtPos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} (hhx : hx.isPure = Bool.true) : (rCSqrtPos hx).isPure = Bool.true :=
  realCSqrtLaws_isPure.2.2.1 hhx

private def rCSqrtUnique {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hy : θ ⊢ₜ (realCZeroT ≤c y)) (hsq : θ ⊢ₜ ((y *c y) =ₜ x)) : θ ⊢ₜ (y =ₜ realCSqrtT x) :=
  realCSqrtUnique hy hsq
private theorem rCSqrtUnique_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((y *c y) =ₜ x)}
    (h1 : hy.isPure = Bool.true) (h2 : hsq.isPure = Bool.true) : (rCSqrtUnique hy hsq).isPure = Bool.true :=
  realCSqrtLaws_isPure.2.2.2.1 h1 h2

private def rCSqrtMul {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) :
    θ ⊢ₜ (realCSqrtT (x *c y) =ₜ (realCSqrtT x *c realCSqrtT y)) :=
  realCSqrtMul hx hy
private theorem rCSqrtMul_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) : (rCSqrtMul hx hy).isPure = Bool.true :=
  realCSqrtLaws_isPure.2.2.2.2.2 h1 h2

private def rCMulInvR {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    θ ⊢ₜ ((x *c realCInvT x h) =ₜ realCOneT) :=
  realCMulInvR θ x h
private theorem rCMulInvR_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (rCMulInvR θ x h).isPure = Bool.true :=
  (realCMulInv_helpers_isPure.1 hθ hx hh).1

private def rCMulInvL {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    θ ⊢ₜ ((realCInvT x h *c x) =ₜ realCOneT) :=
  realCMulInvL θ x h
private theorem rCMulInvL_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (rCMulInvL θ x h).isPure = Bool.true :=
  (realCMulInv_helpers_isPure.1 hθ hx hh).2

private def rCInvUnique {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (ha : Valid (a #c realCZeroT)) (h : θ ⊢ₜ ((a *c b) =ₜ realCOneT)) : θ ⊢ₜ (b =ₜ realCInvT a ha) :=
  realCInvUnique ha h
private theorem rCInvUnique_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {ha : Valid (a #c realCZeroT)} {h : θ ⊢ₜ ((a *c b) =ₜ realCOneT)}
    (haP : a.isPure = Bool.true) (hbP : b.isPure = Bool.true) (hha : ha.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (rCInvUnique ha h).isPure = Bool.true :=
  realCMulInv_helpers_isPure.2 haP hbP hha hh

private def rCInvApart {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    Valid (realCInvT x h #c realCZeroT) :=
  realCInvApart x h
private theorem rCInvApart_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) : (rCInvApart x h).isPure = Bool.true :=
  realCInvLaws_isPure.1 hx hh

private def rCInvNeg {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) (hNeg : Valid (realCNegT x #c realCZeroT)) :
    Valid (realCInvT (realCNegT x) hNeg =ₜ realCNegT (realCInvT x h)) :=
  realCInvNeg x h hNeg
private theorem rCInvNeg_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)} {hNeg : Valid (realCNegT x #c realCZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) (hhNeg : hNeg.isPure = Bool.true) :
    (rCInvNeg x h hNeg).isPure = Bool.true :=
  realCInvLaws_isPure.2.1 hx hh hhNeg

private def rCInvInv {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    Valid (realCInvT (realCInvT x h) (realCInvApart x h) =ₜ x) :=
  realCInvInv x h
private theorem rCInvInv_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) : (rCInvInv x h).isPure = Bool.true :=
  realCInvLaws_isPure.2.2 hx hh

private def realCZero_eq_ofRatUniv :
    realCZeroT (Γ := Ob.top) ≅ realCOfRat (ratZeroT (Γ := Ob.top)) := Protop.Proof.delayFalse (fun () =>
  let z := realCOfNat (natNumT (Γ := Ob.top) 0)
  let eqRat : ratOfNat (natNumT (Γ := Ob.top) 0) ≅ ratZeroT :=
    Protop.Proof.sym ratZero_eq_ratOfNatZero
  let eqZOfRat : z ≅ realCOfRat (ratZeroT (Γ := Ob.top)) :=
    Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 0) ⟫ Proof.compCongR realCOfRatMor eqRat
  let eqAdd : (z +c z) ≅ z :=
    binCong realCAdd eqZOfRat eqZOfRat ⟫
    realCOfRatAdd_cong ratZeroT ratZeroT ⟫
    Proof.compCongR realCOfRatMor (rAddZeroL_cong ratRingOps ratZeroT) ⟫
    Protop.Proof.sym eqZOfRat
  let eqZ0 : z ≅ realCZeroT (Γ := Ob.top) :=
    realCPoly1 z (.atom 0) (.sub (.add (.atom 0) (.atom 0)) (.atom 0)) rfl ⟫
    binCong realCAdd eqAdd (Protop.Proof.refl _) ⟫
    realCPoly1 z (.sub (.atom 0) (.atom 0)) .zero rfl
  Protop.Proof.sym eqZ0 ⟫ eqZOfRat)
  (by exact Protop.Proof.trans_extEq_of_left _ _ rfl (Protop.Proof.sym_extEq _ rfl (Protop.Proof.trans_extEq_of_left _ _ rfl rfl)))

private theorem realCZero_eq_ofRatUniv_isPure : realCZero_eq_ofRatUniv.isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := ratZeroUniv_isPure; have _ := realCZeroUniv_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := @ratZero_eq_ratOfNatZero_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := realCRingOps_isPure
  dsimp only [realCZero_eq_ofRatUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCZero_eq_ofRat {Γ : Ob} : (realCZeroT (Γ := Γ)) ≅ realCOfRat (ratZeroT (Γ := Γ)) :=
  Protop.Proof.sym (realCZeroSubst (Γ := Ob.top) (Mor.bang Γ)) ⟫
  Proof.compCongL realCZero_eq_ofRatUniv (Mor.bang Γ) ⟫
  realCOfRatSubst (Mor.bang Γ) ratZeroT ⟫
  Proof.compCongR realCOfRatMor (ratZeroSubst (Γ := Ob.top) (Mor.bang Γ))

theorem realCZero_eq_ofRat_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCZero_eq_ofRat (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ
  have _ := realCZero_eq_ofRatUniv_isPure; have _ := realCOfRatMor_isPure
  have _ := ratZeroUniv_isPure; have _ := realCZeroUniv_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCOfRatSubst_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

private def realCOne_eq_ofRatUniv :
    realCOneT (Γ := Ob.top) ≅ realCOfRat (ratOneT (Γ := Ob.top)) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := Ob.top)
  let u := realCOfRat (ratOneT (Γ := Ob.top))
  let hOnePosR : θ ⊢ₜ (ratZeroT <ᵣ ratOneT) :=
    predCong (ratLtCong (Protop.Proof.refl _) ratPow2InvZero_cong) (ratPow2InvPos θ natZeroT)
  let hOnePos : θ ⊢ₜ (realCZeroT <c u) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRatUniv) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT ratOneT) hOnePosR)
  let hApart : Valid (u #c realCZeroT) := validOfTtEntails (orIntro2Ctx hOnePos)
  let uInv := realCInvT u hApart
  let eqUU : (u *c u) ≅ u :=
    realCOfRatMul_cong ratOneT ratOneT ⟫ Proof.compCongR realCOfRatMor (rMulOneL_cong ratRingOps ratOneT)
  let hOne : (u *c uInv) ≅ realCOneT := proofOfEq (validOfTtEntails (realCMulInvR θ u hApart))
  Protop.Proof.sym hOne ⟫
  binCong realCMul (Protop.Proof.sym eqUU) (Protop.Proof.refl uInv) ⟫
  realCPoly2 u uInv (.mul (.mul (.atom 0) (.atom 0)) (.atom 1)) (.mul (.atom 0) (.mul (.atom 0) (.atom 1))) rfl ⟫
  binCong realCMul (Protop.Proof.refl u) hOne ⟫
  realCPoly1 u (.mul (.atom 0) .one) (.atom 0) rfl)
  (by exact Protop.Proof.trans_extEq_of_left _ _ rfl (Protop.Proof.sym_extEq _ rfl (proofOfEq_extEq _ rfl)))

private theorem realCOne_eq_ofRatUniv_isPure : realCOne_eq_ofRatUniv.isPure = Bool.true := by
  have _ := realCZero_eq_ofRatUniv_isPure
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := realCMul_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @realCInvT_isPure; have _ := @realCOfRatMul_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := ratRingOps_isPure; have ⟨_, _⟩ := @realCMulInv_helpers_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @proofOfEq_isPure
  dsimp only [realCOne_eq_ofRatUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCOne_eq_ofRat {Γ : Ob} : (realCOneT (Γ := Γ)) ≅ realCOfRat (ratOneT (Γ := Γ)) :=
  Protop.Proof.sym (realCOneSubst (Γ := Ob.top) (Mor.bang Γ)) ⟫
  Proof.compCongL realCOne_eq_ofRatUniv (Mor.bang Γ) ⟫
  realCOfRatSubst (Mor.bang Γ) ratOneT ⟫
  Proof.compCongR realCOfRatMor (ratOneSubst (Γ := Ob.top) (Mor.bang Γ))

theorem realCOne_eq_ofRat_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCOne_eq_ofRat (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ
  have _ := realCOne_eq_ofRatUniv_isPure; have _ := realCOfRatMor_isPure
  have _ := ratOneUniv_isPure; have _ := realCOneUniv_isPure
  have _ := @realCOneSubst_isPure; have _ := @realCOfRatSubst_isPure; have _ := @ratOneSubst_isPure
  prove_pure

def realCOfNatZero_cong {Γ : Ob} : realCOfNat (natZeroT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.ass realCOfRatMor ratOfNatMor natZeroT ⟫
  Proof.compCongR realCOfRatMor (Protop.Proof.sym ratZero_eq_ratOfNatZero) ⟫
  Protop.Proof.sym realCZero_eq_ofRat

def realCOfNatOne_cong {Γ : Ob} : realCOfNat (natNumT (Γ := Γ) 1) ≅ realCOneT :=
  Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 1) ⟫
  Proof.compCongR realCOfRatMor (Protop.Proof.sym ratOne_eq_ratOfNatOne) ⟫
  Protop.Proof.sym realCOne_eq_ofRat

theorem realCOfNatZeroOne_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCOfNatZero_cong (Γ := Γ)).isPure = Bool.true ∧ (realCOfNatOne_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := @ratZero_eq_ratOfNatZero_isPure; have _ := @ratOne_eq_ratOfNatOne_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOne_eq_ofRat_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def realCOfNatAdd_cong_loc {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (realCOfNat m +c realCOfNat n) ≅ realCOfNat (m +ₙ n) :=
  binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor m) (Protop.Proof.ass realCOfRatMor ratOfNatMor n) ⟫
  realCOfRatAdd_cong (ratOfNat m) (ratOfNat n) ⟫
  Proof.compCongR realCOfRatMor (ratOfNatAdd_cong m n) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (m +ₙ n))

private theorem realCOfNatAdd_cong_loc_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatAdd_cong_loc m n).isPure = Bool.true := by
  have _ := hm; have _ := hn; have _ := realCOfRatMor_isPure; have _ := realCAdd_isPure
  prove_pure

def realCZeroLtOne {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (realCZeroT <c realCOneT) :=
  let hOnePosR : θ ⊢ₜ (ratZeroT <ᵣ ratOneT) :=
    predCong (ratLtCong (Protop.Proof.refl _) ratPow2InvZero_cong) (ratPow2InvPos θ natZeroT)
  predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.sym realCOne_eq_ofRat))
    (iffValidBwd (realCOfRatLtIff ratZeroT ratOneT) hOnePosR)

theorem realCZeroLtOne_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (realCZeroLtOne θ).isPure = Bool.true := by
  have _ := hθ
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  prove_pure

/-- Real order locatedness (cotransitivity of `<c`). -/
def realCLtLocated {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} (z : Γ ⟶ ℝ_C)
    (h : θ ⊢ₜ (x <c y)) : θ ⊢ₜ ((x <c z) ∨ₜ (z <c y)) :=
  let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := Mor.pair (Mor.pair x y) z
  let hx : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ x :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 x y
  let hy : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ y :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 x y
  let hz : (Mor.snd ∘ σ) ≅ z := Protop.Proof.pair2 _ _
  let eqPrem := realCLtSubst σ _ _ ⟫ realCLtCong hx hy
  let eqCon := orSubst σ _ _ ⟫ orCong (realCLtSubst σ _ _ ⟫ realCLtCong hx hz) (realCLtSubst σ _ _ ⟫ realCLtCong hz hy)
  impElim (entailsCong (Protop.Proof.refl θ) (impSubst σ _ _ ⟫ impCong eqPrem eqCon)
    (entailsOfValid θ (validSubst σ realCLtLocatedUniv))) h

theorem realCLtLocated_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x <c y)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realCLtLocated z h).isPure = Bool.true := by
  have _ := realCLtLocatedUniv_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @orSubst_isPure; have _ := @orCong_isPure; have _ := @impSubst_isPure; have _ := @impCong_isPure
  have _ := @impElim_isPure; have _ := @validSubst_isPure
  have _ := realCOb_isPure; have _ := realCLtOp_isPure
  prove_pure

/-- Positivity of a sum yields constructive positivity of at least one summand. -/
def realCAddPosOr {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (realCZeroT <c (a +c b))) : θ ⊢ₜ ((realCZeroT <c a) ∨ₜ (realCZeroT <c b)) :=
  let hLoc := realCLtLocated a h
  orElimCtx hLoc
    (orIntro1Ctx (andElim2 _ _))
    (let hDiff : (θ ∧ₜ (a <c (a +c b))) ⊢ₜ (realCZeroT <c b) :=
       predCong
         (realCLtCong (realCPoly1 a (.add (.atom 0) (.neg (.atom 0))) .zero rfl)
           (realCPoly2 a b (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 0))) (.atom 1) rfl))
         (realCAddLtMonoR (andElim2 _ _) (realCNegT a))
     orIntro2Ctx hDiff)

theorem realCAddPosOr_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (realCZeroT <c (a +c b))}
    (hh : h.isPure = Bool.true) : (realCAddPosOr h).isPure = Bool.true := by
  have _ := @realCLtLocated_isPure; have ⟨hMono, _⟩ := realCOrderTransfers_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @predCong_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  prove_pure

/-- Multiplication by `1/2` on `ℝ_C`. -/
def realCHalfMor : ℝ_C ⟶ ℝ_C := Mor.delayOther (fun () =>
  realCOfRat (ratPow2InvT (natNumT 1)) *c Mor.id)
  (by dsimp only [realCMulT]; exact Mor.comp_shape_other _ _ (by dsimp only [realCMul]; exact Mor.delayOther_shape _ _))

theorem realCHalfMor_isPure : realCHalfMor.isPure = Bool.true := by
  have _ := realCMul_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := realCOb_isPure
  prove_pure

def realCHalfT {Γ : Ob} (x : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCHalfMor ∘ x

theorem realCHalfT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfT x).isPure = Bool.true := by
  have _ := realCHalfMor_isPure; prove_pure

def realCHalfSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_C) :
    (realCHalfT x ∘ σ) ≅ realCHalfT (x ∘ σ) :=
  Protop.Proof.ass realCHalfMor x σ

def realCHalfCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} (hx : x₁ ≅ x₂) :
    realCHalfT x₁ ≅ realCHalfT x₂ :=
  Proof.compCongR realCHalfMor hx

private def realCHalfDef_cong {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    realCHalfT x ≅ (realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1)) *c x) :=
  Protop.Proof.ass realCMul (Mor.pair (realCOfRat (ratPow2InvT (Γ := ℝ_C) (natNumT 1))) Mor.id) x ⟫
  Proof.compCongR realCMul
    (Protop.Proof.pairComp _ Mor.id x ⟫
     Protop.Proof.pairCong
       (realCOfRatSubst x (ratPow2InvT (natNumT 1)) ⟫
        Proof.compCongR realCOfRatMor (ratPow2InvSubst x (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 x)))
       (Protop.Proof.leftId x))

def realCHalfAddHalf {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    (realCHalfT x +c realCHalfT x) ≅ x :=
  let h := ratPow2InvT (Γ := Γ) (natNumT 1)
  let hC := realCOfRat h
  binCong realCAdd (realCHalfDef_cong x) (realCHalfDef_cong x) ⟫
  realCPoly2 hC x (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
    (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
  binCong realCMul (realCOfRatAdd_cong h h ⟫ Proof.compCongR realCOfRatMor ratHalfAddHalf_cong ⟫ Protop.Proof.sym realCOne_eq_ofRat)
    (Protop.Proof.refl x) ⟫
  realCPoly1 x (.mul .one (.atom 0)) (.atom 0) rfl

def realCHalfNonneg {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) : θ ⊢ₜ (realCZeroT ≤c realCHalfT x) :=
  let h := ratPow2InvT (Γ := Γ) (natNumT 1)
  let h0Half : θ ⊢ₜ (realCZeroT ≤c realCOfRat h) :=
    predCong (realCLeCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLeIff ratZeroT h) (ratLeOfLt (ratPow2InvPos θ (natNumT 1))))
  predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCHalfDef_cong x)))
    (realCMulNonneg h0Half hx)

def realCHalfPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) : θ ⊢ₜ (realCZeroT <c realCHalfT x) :=
  let h := ratPow2InvT (Γ := Γ) (natNumT 1)
  let h0Half : θ ⊢ₜ (realCZeroT <c realCOfRat h) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT h) (ratPow2InvPos θ (natNumT 1)))
  predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (realCHalfDef_cong x)))
    (realCMulPos h0Half hx)

def realCHalfZero {Γ : Ob} : realCHalfT (realCZeroT (Γ := Γ)) ≅ realCZeroT :=
  realCHalfDef_cong realCZeroT ⟫
  realCPoly1 (realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1))) (.mul (.atom 0) .zero) .zero rfl

theorem realCHalfLaws_isPure :
    (∀ {Γ : Ob} (x : Γ ⟶ ℝ_C), x.isPure = Bool.true → (realCHalfAddHalf x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)},
      hx.isPure = Bool.true → (realCHalfNonneg hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT <c x)},
      hx.isPure = Bool.true → (realCHalfPos hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realCHalfZero (Γ := Γ)).isPure = Bool.true) := by
  have _ := realCHalfMor_isPure; have _ := realCMul_isPure; have _ := realCAdd_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCOb_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @ratHalfAddHalf_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOne_eq_ofRat_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have ⟨_, _, _, _, _, _, _⟩ := realCOrderTransfers_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ x hx; prove_pure
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ hΓ; prove_pure

def realCPoly5 {Γ : Ob} (a b c d e : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a, b, c, d, e])
    (h : ringNF e₁ = ringNF e₂ := by rfl) :
    RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

def realCPoly6 {Γ : Ob} (a b c d e f : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a, b, c, d, e, f])
    (h : ringNF e₁ = ringNF e₂ := by rfl) :
    RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

theorem realCPoly5_isPure {Γ : Ob} {a b c d e : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c, d, e]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hd : d.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (realCPoly5 a b c d e e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd (ringAtomsPure_cons he ringAtomsPure_nil))))) e₁ e₂ h

theorem realCPoly6_isPure {Γ : Ob} {a b c d e f : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c, d, e, f]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hd : d.isPure = Bool.true) (he : e.isPure = Bool.true) (hf : f.isPure = Bool.true) :
    (realCPoly6 a b c d e f e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd (ringAtomsPure_cons he (ringAtomsPure_cons hf ringAtomsPure_nil)))))) e₁ e₂ h

theorem realCPoly56_isPure :
    (∀ {Γ : Ob} {a b c d e : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c, d, e]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → b.isPure = Bool.true → c.isPure = Bool.true → d.isPure = Bool.true → e.isPure = Bool.true →
      (realCPoly5 a b c d e e₁ e₂ h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a b c d e f : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c, d, e, f]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → b.isPure = Bool.true → c.isPure = Bool.true → d.isPure = Bool.true → e.isPure = Bool.true → f.isPure = Bool.true →
      (realCPoly6 a b c d e f e₁ e₂ h).isPure = Bool.true) :=
  ⟨@realCPoly5_isPure, @realCPoly6_isPure⟩

-- Generic internal ring power over any pure `CommRingOps R`
private def ringPowCurried {R : Ob} (ops : CommRingOps R) : Ob.nat ⟶ (R ^ₜ R) :=
  Mor.natRec
    (Mor.curry (ops.one ∘ Mor.bang (Ob.top ×ₜ R)))
    (Mor.curry (ops.mul ∘ Mor.pair Mor.snd Mor.eval))

private theorem ringPowCurried_isPure {R : Ob} {ops : CommRingOps R}
    (hR : R.isPure = Bool.true) (hops : ops.isPure = Bool.true) :
    (ringPowCurried ops).isPure = Bool.true := by
  have _ := hR; have _ := CommRingOps.one_isPure hops; have _ := CommRingOps.mul_isPure hops
  prove_pure

private def ringPowGenMor {R : Ob} (ops : CommRingOps R) : (R ×ₜ Ob.nat) ⟶ R := Mor.delay fun () =>
  Mor.uncurry (ringPowCurried ops) ∘ swap

private theorem ringPowGenMor_isPure {R : Ob} {ops : CommRingOps R}
    (hR : R.isPure = Bool.true) (hops : ops.isPure = Bool.true) :
    (ringPowGenMor ops).isPure = Bool.true := by
  have _ := hR; have _ := ringPowCurried_isPure hR hops
  exact Mor.delay_isPure (by prove_pure)

private def ringPowEval {Γ R : Ob} (ops : CommRingOps R) (r : Γ ⟶ R) (n : Γ ⟶ Ob.nat) :
    (ringPowGenMor ops ∘ Mor.pair r n) ≅ (Mor.eval ∘ Mor.pair (ringPowCurried ops ∘ n) r) :=
  let c := ringPowCurried ops
  Protop.Proof.ass (Mor.uncurry c) swap (Mor.pair r n) ⟫
  Proof.compCongR (Mor.uncurry c) (Proof.swapPair r n) ⟫
  Protop.Proof.ass Mor.eval (Mor.pair (c ∘ Mor.fst) Mor.snd) (Mor.pair n r) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (c ∘ Mor.fst) Mor.snd (Mor.pair n r) ⟫
     Protop.Proof.pairCong (Protop.Proof.ass c Mor.fst (Mor.pair n r) ⟫ Proof.compCongR c (Protop.Proof.pair1 n r))
       (Protop.Proof.pair2 n r))

private def ringPowZeroGen {Γ R : Ob} (ops : CommRingOps R) (r : Γ ⟶ R) :
    (ringPowGenMor ops ∘ Mor.pair r (natZeroT (Γ := Γ))) ≅ (ops.one ∘ Mor.bang Γ) :=
  let c := ringPowCurried ops
  let b := ops.one ∘ Mor.bang (Ob.top ×ₜ R)
  ringPowEval ops r natZeroT ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass c Mor.zero (Mor.bang Γ)) ⟫
       Proof.compCongL (Protop.Proof.recZ (Mor.curry b) (Mor.curry (ops.mul ∘ Mor.pair Mor.snd Mor.eval))) (Mor.bang Γ))
      (Protop.Proof.refl r)) ⟫
  Protop.Proof.betaExp b (Mor.bang Γ) r ⟫
  Protop.Proof.ass ops.one (Mor.bang (Ob.top ×ₜ R)) (Mor.pair (Mor.bang Γ) r) ⟫
  Proof.compCongR ops.one (Proof.bangComp (Mor.pair (Mor.bang Γ) r))

private def ringPowSucGen {Γ R : Ob} (ops : CommRingOps R) (r : Γ ⟶ R) (n : Γ ⟶ Ob.nat) :
    (ringPowGenMor ops ∘ Mor.pair r (natSucT n)) ≅
      (ops.mul ∘ Mor.pair r (ringPowGenMor ops ∘ Mor.pair r n)) :=
  let c := ringPowCurried ops
  let st := ops.mul ∘ Mor.pair Mor.snd Mor.eval
  ringPowEval ops r (natSucT n) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass c Mor.suc n) ⟫
       Proof.compCongL (Protop.Proof.recS (Mor.curry (ops.one ∘ Mor.bang (Ob.top ×ₜ R))) (Mor.curry st)) n ⟫
       Protop.Proof.ass (Mor.curry st) c n)
      (Protop.Proof.refl r)) ⟫
  Protop.Proof.betaExp st (c ∘ n) r ⟫
  Protop.Proof.ass ops.mul (Mor.pair Mor.snd Mor.eval) (Mor.pair (c ∘ n) r) ⟫
  Proof.compCongR ops.mul
    (Protop.Proof.pairComp Mor.snd Mor.eval (Mor.pair (c ∘ n) r) ⟫
     Protop.Proof.pairCong (Protop.Proof.pair2 (c ∘ n) r) (Protop.Proof.sym (ringPowEval ops r n)))

private def ringPowMulAssocComm {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    (a b c : Γ ⟶ R) :
    (ops.mul ∘ Mor.pair b (ops.mul ∘ Mor.pair a c)) ≅
      (ops.mul ∘ Mor.pair a (ops.mul ∘ Mor.pair b c)) :=
  ringPolyEqFalse ops hR hComm (atoms := [a, b, c])
    (.mul (.atom 1) (.mul (.atom 0) (.atom 2)))
    (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl

private theorem ringPowMulAssocComm_isPure {Γ R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    {a b c : Γ ⟶ R} (hops : ops.isPure = Bool.true)
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (ringPowMulAssocComm ops hR hComm a b c).isPure = Bool.true :=
  ringPolyEqFalse_isPure hops (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil)))
    (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl

private def ringPowAddUniv {R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false) :
    let ctx := (R ×ₜ Ob.nat) ×ₜ Ob.nat
    let r := Mor.fst (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)
    let m := Mor.snd (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)
    let n : ctx ⟶ Ob.nat := Mor.snd
    (ringPowGenMor ops ∘ Mor.pair r (m +ₙ n)) ≅
      (ops.mul ∘ Mor.pair (ringPowGenMor ops ∘ Mor.pair r m) (ringPowGenMor ops ∘ Mor.pair r n)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := R ×ₜ Ob.nat
    let r0 : Γ ⟶ R := Mor.fst; let m0 : Γ ⟶ Ob.nat := Mor.snd
    let ctx := Γ ×ₜ Ob.nat
    let r : ctx ⟶ R := r0 ∘ Mor.fst; let m : ctx ⟶ Ob.nat := m0 ∘ Mor.fst; let n : ctx ⟶ Ob.nat := Mor.snd
    let pow (x : ctx ⟶ R) (k : ctx ⟶ Ob.nat) := ringPowGenMor ops ∘ Mor.pair x k
    let φ : Pred ctx := pow r (m +ₙ n) =ₜ (ops.mul ∘ Mor.pair (pow r m) (pow r n))
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let rS : (r ∘ σ) ≅ r0 := Protop.Proof.ass r0 Mor.fst σ ⟫ Proof.compCongR r0 (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId r0
      let mS : (m ∘ σ) ≅ m0 := Protop.Proof.ass m0 Mor.fst σ ⟫ Proof.compCongR m0 (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId m0
      let nS : (n ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let subPow (k : ctx ⟶ Ob.nat) {k0 : Γ ⟶ Ob.nat} (hk : (k ∘ σ) ≅ k0) : (pow r k ∘ σ) ≅ (ringPowGenMor ops ∘ Mor.pair r0 k0) :=
        Protop.Proof.ass (ringPowGenMor ops) (Mor.pair r k) σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r k σ ⟫ Protop.Proof.pairCong rS hk)
      let pL := subPow (m +ₙ n) (binComp add σ m n ⟫ binCong add mS nS ⟫ addZeroR_cong m0)
      let pR := binComp ops.mul σ (pow r m) (pow r n) ⟫
        binCong ops.mul (subPow m mS) (subPow n nS ⟫ ringPowZeroGen ops r0) ⟫
        rMulOneR_cong ops (ringPowGenMor ops ∘ Mor.pair r0 m0)
      let eqSub := eqSubstMap σ (pow r (m +ₙ n)) (ops.mul ∘ Mor.pair (pow r m) (pow r n)) ⟫ eqCongTerm pL pR
      entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym eqSub) (eqRefl (ringPowGenMor ops ∘ Mor.pair r0 m0)))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let rS : (r ∘ σ) ≅ r := Protop.Proof.ass r0 Mor.fst σ ⟫ Proof.compCongR r0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let mS : (m ∘ σ) ≅ m := Protop.Proof.ass m0 Mor.fst σ ⟫ Proof.compCongR m0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let nS : (n ∘ σ) ≅ natSucT n := Proof.sndProdMap Mor.id Mor.suc
      let subPow (k : ctx ⟶ Ob.nat) {k' : ctx ⟶ Ob.nat} (hk : (k ∘ σ) ≅ k') : (pow r k ∘ σ) ≅ pow r k' :=
        Protop.Proof.ass (ringPowGenMor ops) (Mor.pair r k) σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r k σ ⟫ Protop.Proof.pairCong rS hk)
      let eqAddSuc := binComp add σ m n ⟫ binCong add mS nS ⟫ addSucR_cong m n
      let pL : (pow r (m +ₙ n) ∘ σ) ≅ (ops.mul ∘ Mor.pair r (pow r (m +ₙ n))) := subPow (m +ₙ n) eqAddSuc ⟫ ringPowSucGen ops r (m +ₙ n)
      let pR : ((ops.mul ∘ Mor.pair (pow r m) (pow r n)) ∘ σ) ≅ (ops.mul ∘ Mor.pair r (ops.mul ∘ Mor.pair (pow r m) (pow r n))) :=
        binComp ops.mul σ (pow r m) (pow r n) ⟫
        binCong ops.mul (subPow m mS) (subPow n nS ⟫ ringPowSucGen ops r n) ⟫
        ringPowMulAssocComm ops hR hComm r (pow r m) (pow r n)
      let eqSub := eqSubstMap σ (pow r (m +ₙ n)) (ops.mul ∘ Mor.pair (pow r m) (pow r n)) ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong ops.mul (eqReflEntails (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) r) (andElim2 _ φ))
    proofOfEq (validOfTtEntails (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs))))
    (by exact proofOfEq_extEq _ hR)

private theorem ringPowAddUniv_isPure {R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    (hRP : R.isPure = Bool.true) (hops : ops.isPure = Bool.true) :
    (ringPowAddUniv ops hR hComm).isPure = Bool.true := by
  have _ := hRP; have _ := hops
  dsimp only [ringPowAddUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def ringPowAddGen {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    (r : Γ ⟶ R) (m n : Γ ⟶ Ob.nat) :
    (ringPowGenMor ops ∘ Mor.pair r (m +ₙ n)) ≅
      (ops.mul ∘ Mor.pair (ringPowGenMor ops ∘ Mor.pair r m) (ringPowGenMor ops ∘ Mor.pair r n)) :=
  let σ := Mor.pair (Mor.pair r m) n
  let rS : ((Mor.fst (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair r m) n) ⟫ Protop.Proof.pair1 r m
  let mS : ((Mor.snd (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)) ∘ σ) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair r m) n) ⟫ Protop.Proof.pair2 r m
  let nS : (Mor.snd ∘ σ) ≅ n := Protop.Proof.pair2 (Mor.pair r m) n
  let eqL := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
    Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong rS (binComp add σ _ _ ⟫ binCong add mS nS))
  let eqR := binComp ops.mul σ _ _ ⟫ binCong ops.mul
    (Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong rS mS))
    (Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong rS nS))
  Protop.Proof.sym eqL ⟫ Proof.compCongL (ringPowAddUniv ops hR hComm) σ ⟫ eqR

private theorem ringPowAddGen_isPure {Γ R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    {r : Γ ⟶ R} {m n : Γ ⟶ Ob.nat}
    (hops : ops.isPure = Bool.true) (hr : r.isPure = Bool.true)
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ringPowAddGen ops hR hComm r m n).isPure = Bool.true := by
  have _ := hops; have _ := Ob.dom_isPure_of_mor hr; have _ := Ob.cod_isPure_of_mor hr
  prove_pure

private def ringPowMulUniv {R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false) :
    let ctx := (R ×ₜ Ob.nat) ×ₜ Ob.nat
    let r := Mor.fst (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)
    let m := Mor.snd (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)
    let n : ctx ⟶ Ob.nat := Mor.snd
    (ringPowGenMor ops ∘ Mor.pair r (m *ₙ n)) ≅
      (ringPowGenMor ops ∘ Mor.pair (ringPowGenMor ops ∘ Mor.pair r m) n) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := R ×ₜ Ob.nat
    let r0 : Γ ⟶ R := Mor.fst; let m0 : Γ ⟶ Ob.nat := Mor.snd
    let ctx := Γ ×ₜ Ob.nat
    let r : ctx ⟶ R := r0 ∘ Mor.fst; let m : ctx ⟶ Ob.nat := m0 ∘ Mor.fst; let n : ctx ⟶ Ob.nat := Mor.snd
    let pow (x : ctx ⟶ R) (k : ctx ⟶ Ob.nat) := ringPowGenMor ops ∘ Mor.pair x k
    let φ : Pred ctx := pow r (m *ₙ n) =ₜ pow (pow r m) n
    let hz : (tt (Γ := Γ)) ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
      let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
      let rS : (r ∘ σ) ≅ r0 := Protop.Proof.ass r0 Mor.fst σ ⟫ Proof.compCongR r0 (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId r0
      let mS : (m ∘ σ) ≅ m0 := Protop.Proof.ass m0 Mor.fst σ ⟫ Proof.compCongR m0 (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId m0
      let nS : (n ∘ σ) ≅ natZeroT := Protop.Proof.pair2 Mor.id natZeroT
      let pL := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
        Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r (m *ₙ n) σ ⟫ Protop.Proof.pairCong rS (binComp mul σ m n ⟫ binCong mul mS nS ⟫ mulZeroR_cong m0)) ⟫
        ringPowZeroGen ops r0
      let pR := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
        Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp (pow r m) n σ ⟫
          Protop.Proof.pairCong (Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r m σ ⟫ Protop.Proof.pairCong rS mS)) nS) ⟫
        ringPowZeroGen ops (ringPowGenMor ops ∘ Mor.pair r0 m0)
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsOfValid (tt (Γ := Γ)) (validCong (Protop.Proof.sym eqSub) (eqRefl (ops.one ∘ Mor.bang Γ)))
    let hs : (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
      let σ := Mor.id (X := Γ) ×ₘ Mor.suc
      let rS : (r ∘ σ) ≅ r := Protop.Proof.ass r0 Mor.fst σ ⟫ Proof.compCongR r0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let mS : (m ∘ σ) ≅ m := Protop.Proof.ass m0 Mor.fst σ ⟫ Proof.compCongR m0 (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let nS : (n ∘ σ) ≅ natSucT n := Proof.sndProdMap Mor.id Mor.suc
      let pL := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
        Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r (m *ₙ n) σ ⟫
          Protop.Proof.pairCong rS (binComp mul σ m n ⟫ binCong mul mS nS ⟫ mulSucR_cong m n)) ⟫
        ringPowAddGen ops hR hComm r (m *ₙ n) m
      let pR := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
        Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp (pow r m) n σ ⟫
          Protop.Proof.pairCong (Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp r m σ ⟫ Protop.Proof.pairCong rS mS)) nS) ⟫
        ringPowSucGen ops (pow r m) n ⟫ rMulComm_cong ops (pow r m) (pow (pow r m) n)
      let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
        (eqBinCong ops.mul (andElim2 _ φ) (eqReflEntails (((tt (Γ := Γ)) ∘ Mor.fst) ∧ₜ φ) (pow r m)))
    proofOfEq (validOfTtEntails (entailsCong (ttSubst Mor.fst) (Protop.Proof.refl φ) (natInd φ hz hs))))
    (by exact proofOfEq_extEq _ hR)

private theorem ringPowMulUniv_isPure {R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    (hRP : R.isPure = Bool.true) (hops : ops.isPure = Bool.true) :
    (ringPowMulUniv ops hR hComm).isPure = Bool.true := by
  have _ := hRP; have _ := hops
  dsimp only [ringPowMulUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private theorem ringPowZeroGen_isPure {Γ R : Ob} {ops : CommRingOps R}
    {r : Γ ⟶ R} (hΓ : Γ.isPure = Bool.true) (hops : ops.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (ringPowZeroGen ops r).isPure = Bool.true := by
  have _ := hΓ; have _ := hops; have _ := Ob.cod_isPure_of_mor hr; prove_pure

private theorem ringPowSucGen_isPure {Γ R : Ob} {ops : CommRingOps R}
    {r : Γ ⟶ R} {n : Γ ⟶ Ob.nat} (hops : ops.isPure = Bool.true)
    (hr : r.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ringPowSucGen ops r n).isPure = Bool.true := by
  have _ := hops; have _ := Ob.dom_isPure_of_mor hr; have _ := Ob.cod_isPure_of_mor hr; prove_pure

private def ringPowMulGen {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    (r : Γ ⟶ R) (m n : Γ ⟶ Ob.nat) :
    (ringPowGenMor ops ∘ Mor.pair r (m *ₙ n)) ≅
      (ringPowGenMor ops ∘ Mor.pair (ringPowGenMor ops ∘ Mor.pair r m) n) :=
  let σ := Mor.pair (Mor.pair r m) n
  let rS : ((Mor.fst (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair r m) n) ⟫ Protop.Proof.pair1 r m
  let mS : ((Mor.snd (X := R) (Y := Ob.nat) ∘ Mor.fst (X := R ×ₜ Ob.nat) (Y := Ob.nat)) ∘ σ) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair r m) n) ⟫ Protop.Proof.pair2 r m
  let nS : (Mor.snd ∘ σ) ≅ n := Protop.Proof.pair2 (Mor.pair r m) n
  let eqL := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
    Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong rS (binComp mul σ _ _ ⟫ binCong mul mS nS))
  let eqR := Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫
    Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass (ringPowGenMor ops) _ σ ⟫ Proof.compCongR (ringPowGenMor ops) (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong rS mS)) nS)
  Protop.Proof.sym eqL ⟫ Proof.compCongL (ringPowMulUniv ops hR hComm) σ ⟫ eqR

private theorem ringPowHelpers_isPure {R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    (hRP : R.isPure = Bool.true) (hops : ops.isPure = Bool.true) :
    (∀ {Γ : Ob} {r : Γ ⟶ R}, Γ.isPure = Bool.true → r.isPure = Bool.true →
      (ringPowZeroGen ops r).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {r : Γ ⟶ R} {n : Γ ⟶ Ob.nat}, r.isPure = Bool.true → n.isPure = Bool.true →
      (ringPowSucGen ops r n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {r : Γ ⟶ R} {m n : Γ ⟶ Ob.nat}, r.isPure = Bool.true → m.isPure = Bool.true → n.isPure = Bool.true →
      (ringPowAddGen ops hR hComm r m n).isPure = Bool.true ∧
      (ringPowMulGen ops hR hComm r m n).isPure = Bool.true) := by
  have _ := hRP; have _ := hops
  refine ⟨?_, ?_, ?_⟩
  · intro Γ r hΓ hr; exact ringPowZeroGen_isPure hΓ hops hr
  · intro Γ r n hr hn; exact ringPowSucGen_isPure hops hr hn
  · intro Γ r m n hr hm hn; exact ⟨ringPowAddGen_isPure hops hr hm hn, by prove_pure⟩

/-- Natural number exponentiation on `ℝ_C`. -/
def realCPowMor : (ℝ_C ×ₜ Ob.nat) ⟶ ℝ_C := ringPowGenMor realCRingOps

theorem realCPowMor_isPure : realCPowMor.isPure = Bool.true :=
  ringPowGenMor_isPure realCOb_isPure realCRingOps_isPure

def realCPow {Γ : Ob} (x : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_C :=
  realCPowMor ∘ Mor.pair x n

theorem realCPow_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPow x n).isPure = Bool.true := by
  have _ := realCPowMor_isPure; prove_pure

def realCPowSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) :
    (realCPow x n ∘ σ) ≅ realCPow (x ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass realCPowMor (Mor.pair x n) σ ⟫ Proof.compCongR realCPowMor (Protop.Proof.pairComp x n σ)

def realCPowCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hx : x₁ ≅ x₂) (hn : n₁ ≅ n₂) : realCPow x₁ n₁ ≅ realCPow x₂ n₂ :=
  Proof.compCongR realCPowMor (Protop.Proof.pairCong hx hn)

def realCPowZero {Γ : Ob} (x : Γ ⟶ ℝ_C) : realCPow x (natZeroT (Γ := Γ)) ≅ realCOneT :=
  ringPowZeroGen realCRingOps x

def realCPowSuc {Γ : Ob} (x : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) :
    realCPow x (natSucT n) ≅ (x *c realCPow x n) :=
  ringPowSucGen realCRingOps x n

def realCPowOne {Γ : Ob} (x : Γ ⟶ ℝ_C) : realCPow x (natNumT (Γ := Γ) 1) ≅ x :=
  Proof.compCongR realCPowMor (Protop.Proof.pairCong (Protop.Proof.refl x) (natNumSuc_cong 0)) ⟫
  realCPowSuc x natZeroT ⟫
  binCong realCMul (Protop.Proof.refl x) (realCPowZero x) ⟫
  realCPoly1 x (.mul (.atom 0) .one) (.atom 0) rfl

def realCPowAdd {Γ : Ob} (x : Γ ⟶ ℝ_C) (m n : Γ ⟶ Ob.nat) :
    realCPow x (m +ₙ n) ≅ (realCPow x m *c realCPow x n) :=
  ringPowAddGen realCRingOps rfl rfl x m n

def realCPowMul {Γ : Ob} (x : Γ ⟶ ℝ_C) (m n : Γ ⟶ Ob.nat) :
    realCPow x (m *ₙ n) ≅ realCPow (realCPow x m) n :=
  ringPowMulGen realCRingOps rfl rfl x m n

def realCPowNonneg {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCZeroT ≤c realCPow x n) :=
  let φ : Pred (Γ ×ₜ Ob.nat) := realCZeroT ≤c realCPow (x ∘ Mor.fst) Mor.snd
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let eqP := realCLeSubst (Mor.pair Mor.id natZeroT) realCZeroT (realCPow (x ∘ Mor.fst) Mor.snd) ⟫
      realCLeCong (realCZeroSubst _)
        (realCPowSubst _ _ _ ⟫
         realCPowCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
           (Protop.Proof.pair2 _ _) ⟫ realCPowZero x)
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqP) (realCLeOfLt (realCZeroLtOne θ))
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σ := Mor.id (X := Γ) ×ₘ Mor.suc
    let x1 : (Γ ×ₜ Ob.nat) ⟶ ℝ_C := x ∘ Mor.fst
    let hxS : (x1 ∘ σ) ≅ x1 := Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let eqP := realCLeSubst σ realCZeroT (realCPow x1 Mor.snd) ⟫
      realCLeCong (realCZeroSubst σ) (realCPowSubst σ x1 Mor.snd ⟫ realCPowCong hxS (Proof.sndProdMap Mor.id Mor.suc) ⟫ realCPowSuc x1 Mor.snd)
    let hMul := realCMulNonneg (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLeSubst Mor.fst realCZeroT x ⟫ realCLeCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hx))) (andElim2 _ _)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqP) hMul
  let eqAt := realCLeSubst (Mor.pair Mor.id n) realCZeroT (realCPow (x ∘ Mor.fst) Mor.snd) ⟫
    realCLeCong (realCZeroSubst _)
      (realCPowSubst _ _ _ ⟫ realCPowCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x) (Protop.Proof.pair2 _ _))
  entailsCong (Protop.Proof.refl θ) eqAt (natIndAt φ hz hs n)

def realCPowPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCZeroT <c realCPow x n) :=
  let φ : Pred (Γ ×ₜ Ob.nat) := realCZeroT <c realCPow (x ∘ Mor.fst) Mor.snd
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let eqP := realCLtSubst (Mor.pair Mor.id natZeroT) realCZeroT (realCPow (x ∘ Mor.fst) Mor.snd) ⟫
      realCLtCong (realCZeroSubst _)
        (realCPowSubst _ _ _ ⟫
         realCPowCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
           (Protop.Proof.pair2 _ _) ⟫ realCPowZero x)
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqP) (realCZeroLtOne θ)
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σ := Mor.id (X := Γ) ×ₘ Mor.suc
    let x1 : (Γ ×ₜ Ob.nat) ⟶ ℝ_C := x ∘ Mor.fst
    let hxS : (x1 ∘ σ) ≅ x1 := Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let eqP := realCLtSubst σ realCZeroT (realCPow x1 Mor.snd) ⟫
      realCLtCong (realCZeroSubst σ) (realCPowSubst σ x1 Mor.snd ⟫ realCPowCong hxS (Proof.sndProdMap Mor.id Mor.suc) ⟫ realCPowSuc x1 Mor.snd)
    let hMul := realCMulPos (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLtSubst Mor.fst realCZeroT x ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hx))) (andElim2 _ _)
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqP) hMul
  let eqAt := realCLtSubst (Mor.pair Mor.id n) realCZeroT (realCPow (x ∘ Mor.fst) Mor.snd) ⟫
    realCLtCong (realCZeroSubst _)
      (realCPowSubst _ _ _ ⟫ realCPowCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x) (Protop.Proof.pair2 _ _))
  entailsCong (Protop.Proof.refl θ) eqAt (natIndAt φ hz hs n)

theorem realCPowLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → x.isPure = Bool.true → n.isPure = Bool.true →
      (realCPowSubst σ x n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {n₁ n₂ : Γ ⟶ Ob.nat} {hx : x₁ ≅ x₂} {hn : n₁ ≅ n₂},
      hx.isPure = Bool.true → hn.isPure = Bool.true → (realCPowCong hx hn).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C}, Γ.isPure = Bool.true → x.isPure = Bool.true →
      (realCPowZero x).isPure = Bool.true ∧ (realCPowOne x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat},
      x.isPure = Bool.true → n.isPure = Bool.true → (realCPowSuc x n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {m n : Γ ⟶ Ob.nat},
      x.isPure = Bool.true → m.isPure = Bool.true → n.isPure = Bool.true →
      (realCPowAdd x m n).isPure = Bool.true ∧ (realCPowMul x m n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)} (n : Γ ⟶ Ob.nat),
      hx.isPure = Bool.true → n.isPure = Bool.true → (realCPowNonneg hx n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT <c x)} (n : Γ ⟶ Ob.nat),
      hx.isPure = Bool.true → n.isPure = Bool.true → (realCPowPos hx n).isPure = Bool.true) := by
  have ⟨hZ, hS, hAM⟩ := ringPowHelpers_isPure (ops := realCRingOps) (hR := rfl) (hComm := rfl) realCOb_isPure realCRingOps_isPure
  have _ := realCPowMor_isPure
  have _ := @natNumSuc_cong_isPure; have _ := @realCPoly1_isPure; have _ := realCRingOps_isPure
  have _ := @realCZeroLtOne_isPure; have _ := @realCLeOfLt_isPure
  have _ := @natIndAt_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := @predCong_isPure; have ⟨_, _, _, _, _, hP, hNN, _⟩ := realCOrderTransfers_isPure
  have _ := realCMul_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCLeOp_isPure; have _ := realCLtOp_isPure; have _ := realCOb_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ x n hσ hx hn; prove_pure
  · intro Γ x₁ x₂ n₁ n₂ hx hn hhx hhn; prove_pure
  · intro Γ x hΓ hx; exact ⟨hZ hΓ hx, by prove_pure⟩
  · intro Γ x n hx hn; exact hS hx hn
  · intro Γ x m n hx hm hn; exact hAM hx hm hn
  · intro Γ θ x hx n hhx hn; prove_pure
  · intro Γ θ x hx n hhx hn; prove_pure

theorem realCPowSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowSubst σ x n).isPure = Bool.true :=
  realCPowLaws_isPure.1 hσ hx hn

theorem realCPowCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {n₁ n₂ : Γ ⟶ Ob.nat} {hx : x₁ ≅ x₂} {hn : n₁ ≅ n₂}
    (hhx : hx.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (realCPowCong hx hn).isPure = Bool.true :=
  realCPowLaws_isPure.2.1 hhx hhn

theorem realCPowZero_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    (hΓ : Γ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCPowZero x).isPure = Bool.true :=
  (realCPowLaws_isPure.2.2.1 hΓ hx).1

theorem realCPowOne_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    (hΓ : Γ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCPowOne x).isPure = Bool.true :=
  (realCPowLaws_isPure.2.2.1 hΓ hx).2

theorem realCPowSuc_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowSuc x n).isPure = Bool.true :=
  realCPowLaws_isPure.2.2.2.1 hx hn

theorem realCPowAdd_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {m n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowAdd x m n).isPure = Bool.true :=
  (realCPowLaws_isPure.2.2.2.2.1 hx hm hn).1

theorem realCPowMul_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {m n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCPowMul x m n).isPure = Bool.true :=
  (realCPowLaws_isPure.2.2.2.2.1 hx hm hn).2

-- ============================================================
-- 1. Object `ℂ := ℝ_C ×ₜ ℝ_C`, Projections, Embedding & Scaling
-- ============================================================

abbrev ℂ : Ob := ℝ_C ×ₜ ℝ_C

theorem complexOb_isPure : ℂ.isPure = Bool.true := by
  have _ := realCOb_isPure; prove_pure

def complexRe {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℝ_C := Mor.fst ∘ z
def complexIm {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℝ_C := Mor.snd ∘ z
def complexMk {Γ : Ob} (x y : Γ ⟶ ℝ_C) : Γ ⟶ ℂ := Mor.pair x y

theorem complexReImMk_isPure :
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, z.isPure = Bool.true →
      (complexRe z).isPure = Bool.true ∧ (complexIm z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x y : Γ ⟶ ℝ_C}, x.isPure = Bool.true → y.isPure = Bool.true →
      (complexMk x y).isPure = Bool.true) := by
  refine ⟨fun hz => ⟨by prove_pure, by prove_pure⟩, fun hx hy => by prove_pure⟩

def complexReSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) :
    (complexRe z ∘ σ) ≅ complexRe (z ∘ σ) :=
  Protop.Proof.ass Mor.fst z σ

def complexImSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) :
    (complexIm z ∘ σ) ≅ complexIm (z ∘ σ) :=
  Protop.Proof.ass Mor.snd z σ

def complexMkSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_C) :
    (complexMk x y ∘ σ) ≅ complexMk (x ∘ σ) (y ∘ σ) :=
  Protop.Proof.pairComp x y σ

def complexReCong {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} (h : z₁ ≅ z₂) : complexRe z₁ ≅ complexRe z₂ :=
  Proof.compCongR Mor.fst h

def complexImCong {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} (h : z₁ ≅ z₂) : complexIm z₁ ≅ complexIm z₂ :=
  Proof.compCongR Mor.snd h

def complexMkCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_C} (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) :
    complexMk x₁ y₁ ≅ complexMk x₂ y₂ :=
  Protop.Proof.pairCong hx hy

def complexReMk {Γ : Ob} (x y : Γ ⟶ ℝ_C) : complexRe (complexMk x y) ≅ x :=
  Protop.Proof.pair1 x y

def complexImMk {Γ : Ob} (x y : Γ ⟶ ℝ_C) : complexIm (complexMk x y) ≅ y :=
  Protop.Proof.pair2 x y

def complexEta {Γ : Ob} (z : Γ ⟶ ℂ) : complexMk (complexRe z) (complexIm z) ≅ z :=
  Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd z) ⟫
  Proof.compCongL Proof.pairEta z ⟫ Protop.Proof.leftId z

def complexProofOfReIm {Γ : Ob} {z w : Γ ⟶ ℂ}
    (hRe : complexRe z ≅ complexRe w) (hIm : complexIm z ≅ complexIm w) : z ≅ w :=
  Protop.Proof.pairUnique hRe hIm

def complexEqIntro {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hRe : θ ⊢ₜ (complexRe z =ₜ complexRe w))
    (hIm : θ ⊢ₜ (complexIm z =ₜ complexIm w)) : θ ⊢ₜ (z =ₜ w) :=
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexEta z))))
    (eqTrans (eqPairIntro hRe hIm) (entailsOfValid θ (eqOfProof (complexEta w))))

def complexEqElimRe {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z =ₜ w)) : θ ⊢ₜ (complexRe z =ₜ complexRe w) :=
  eqCong Mor.fst h

def complexEqElimIm {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z =ₜ w)) : θ ⊢ₜ (complexIm z =ₜ complexIm w) :=
  eqCong Mor.snd h

def complexEqIff {Γ : Ob} (z w : Γ ⟶ ℂ) :
    Valid ((z =ₜ w) ⇔ₜ ((complexRe z =ₜ complexRe w) ∧ₜ (complexIm z =ₜ complexIm w))) :=
  iffIntroValid (andIntro (complexEqElimRe (entailsRefl (z =ₜ w))) (complexEqElimIm (entailsRefl (z =ₜ w))))
    (complexEqIntro (andElim1 _ _) (andElim2 _ _))

theorem complexEqHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z : Γ ⟶ ℂ}, σ.isPure = Bool.true → z.isPure = Bool.true →
      (complexReSubst σ z).isPure = Bool.true ∧ (complexImSubst σ z).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_C}, σ.isPure = Bool.true → x.isPure = Bool.true → y.isPure = Bool.true →
      (complexMkSubst σ x y).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, z.isPure = Bool.true → (complexEta z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x y : Γ ⟶ ℝ_C}, x.isPure = Bool.true → y.isPure = Bool.true →
      (complexReMk x y).isPure = Bool.true ∧ (complexImMk x y).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z w : Γ ⟶ ℂ} {hRe : complexRe z ≅ complexRe w} {hIm : complexIm z ≅ complexIm w},
      hRe.isPure = Bool.true → hIm.isPure = Bool.true → (complexProofOfReIm hRe hIm).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ} {hRe : θ ⊢ₜ (complexRe z =ₜ complexRe w)} {hIm : θ ⊢ₜ (complexIm z =ₜ complexIm w)},
      hRe.isPure = Bool.true → hIm.isPure = Bool.true → (complexEqIntro hRe hIm).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z w : Γ ⟶ ℂ}, z.isPure = Bool.true → w.isPure = Bool.true → (complexEqIff z w).isPure = Bool.true) := by
  have _ := complexOb_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ z hσ hz; exact ⟨by prove_pure, by prove_pure⟩
  · intro Δ Γ σ x y hσ hx hy; prove_pure
  · intro Γ z hz; prove_pure
  · intro Γ x y hx hy; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ z w hRe hIm h1 h2; prove_pure
  · intro Γ θ z w hRe hIm h1 h2; prove_pure
  · intro Γ z w hz hw; prove_pure

-- Real embedding, constants & real scalar multiplication
def complexOfRealMor : ℝ_C ⟶ ℂ := Mor.pair Mor.id realCZeroT

def complexOfReal {Γ : Ob} (x : Γ ⟶ ℝ_C) : Γ ⟶ ℂ := complexOfRealMor ∘ x

def complexZeroUniv : Ob.top ⟶ ℂ := Mor.pair realCZeroUniv realCZeroUniv

def complexOneUniv : Ob.top ⟶ ℂ := Mor.pair realCOneUniv realCZeroUniv

def complexIUniv : Ob.top ⟶ ℂ := Mor.pair realCZeroUniv realCOneUniv

def complexZeroT {Γ : Ob} : Γ ⟶ ℂ := complexZeroUniv ∘ Mor.bang Γ
def complexOneT  {Γ : Ob} : Γ ⟶ ℂ := complexOneUniv ∘ Mor.bang Γ
def complexIT    {Γ : Ob} : Γ ⟶ ℂ := complexIUniv ∘ Mor.bang Γ

def complexZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (complexZeroT (Γ := Γ) ∘ σ) ≅ complexZeroT :=
  Protop.Proof.ass complexZeroUniv (Mor.bang Γ) σ ⟫ Proof.compCongR complexZeroUniv (Proof.bangComp σ)

def complexOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (complexOneT (Γ := Γ) ∘ σ) ≅ complexOneT :=
  Protop.Proof.ass complexOneUniv (Mor.bang Γ) σ ⟫ Proof.compCongR complexOneUniv (Proof.bangComp σ)

def complexISubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (complexIT (Γ := Γ) ∘ σ) ≅ complexIT :=
  Protop.Proof.ass complexIUniv (Mor.bang Γ) σ ⟫ Proof.compCongR complexIUniv (Proof.bangComp σ)

def complexOfRat {Γ : Ob} (q : Γ ⟶ ℚₜ) : Γ ⟶ ℂ := complexOfReal (realCOfRat q)
def complexOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℂ := complexOfReal (realCOfNat n)
def complexNumT  {Γ : Ob} (n : Nat) : Γ ⟶ ℂ := complexOfNat (natNumT n)

def complexScaleRealMor : (ℝ_C ×ₜ ℂ) ⟶ ℂ :=
  Mor.pair (realCMulT Mor.fst (complexRe Mor.snd)) (realCMulT Mor.fst (complexIm Mor.snd))

def complexScaleRealT {Γ : Ob} (c : Γ ⟶ ℝ_C) (z : Γ ⟶ ℂ) : Γ ⟶ ℂ :=
  complexScaleRealMor ∘ Mor.pair c z

theorem complexConstEmbed_isPure :
    complexOfRealMor.isPure = Bool.true ∧ complexZeroUniv.isPure = Bool.true ∧
    complexOneUniv.isPure = Bool.true ∧ complexIUniv.isPure = Bool.true ∧
    complexScaleRealMor.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCMul_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

theorem complexZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (complexZeroSubst σ).isPure = Bool.true := by
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure; prove_pure

theorem complexOneSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (complexOneSubst σ).isPure = Bool.true := by
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure; prove_pure

theorem complexISubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (complexISubst σ).isPure = Bool.true := by
  have ⟨_, _, _, hI, _⟩ := complexConstEmbed_isPure; prove_pure

theorem complexOfReal_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (complexOfReal x).isPure = Bool.true := by
  have ⟨h, _, _, _, _⟩ := complexConstEmbed_isPure; prove_pure

theorem complexConsts_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexZeroT (Γ := Γ)).isPure = Bool.true ∧ (complexOneT (Γ := Γ)).isPure = Bool.true ∧
    (complexIT (Γ := Γ)).isPure = Bool.true := by
  have ⟨_, hZ, hO, hI, _⟩ := complexConstEmbed_isPure; have _ := hΓ
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

theorem complexScaleRealT_isPure {Γ : Ob} {c : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}
    (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexScaleRealT c z).isPure = Bool.true := by
  have ⟨_, _, _, _, hS⟩ := complexConstEmbed_isPure; prove_pure

-- Coordinate projections of constants, embeddings & scalings
def complexOfReal_eq_mk {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    complexOfReal x ≅ complexMk x realCZeroT :=
  Protop.Proof.ass (Mor.pair (Mor.id (X := ℝ_C)) realCZeroT) Mor.id x |> fun _ =>
  Protop.Proof.pairComp Mor.id realCZeroT x ⟫
  Protop.Proof.pairCong (Protop.Proof.leftId x) (realCZeroSubst x)

def complexReOfReal {Γ : Ob} (x : Γ ⟶ ℝ_C) : complexRe (complexOfReal x) ≅ x :=
  complexReCong (complexOfReal_eq_mk x) ⟫ complexReMk x realCZeroT

def complexImOfReal {Γ : Ob} (x : Γ ⟶ ℝ_C) : complexIm (complexOfReal x) ≅ realCZeroT :=
  complexImCong (complexOfReal_eq_mk x) ⟫ complexImMk x realCZeroT

def complexReZero {Γ : Ob} : complexRe (complexZeroT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexZeroUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair1 realCZeroUniv realCZeroUniv) (Mor.bang Γ)

def complexImZero {Γ : Ob} : complexIm (complexZeroT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexZeroUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair2 realCZeroUniv realCZeroUniv) (Mor.bang Γ)

def complexReOne {Γ : Ob} : complexRe (complexOneT (Γ := Γ)) ≅ realCOneT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexOneUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair1 realCOneUniv realCZeroUniv) (Mor.bang Γ)

def complexImOne {Γ : Ob} : complexIm (complexOneT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexOneUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair2 realCOneUniv realCZeroUniv) (Mor.bang Γ)

def complexReI {Γ : Ob} : complexRe (complexIT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexIUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair1 realCZeroUniv realCOneUniv) (Mor.bang Γ)

def complexImI {Γ : Ob} : complexIm (complexIT (Γ := Γ)) ≅ realCOneT :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexIUniv (Mor.bang Γ)) ⟫
  Proof.compCongL (Protop.Proof.pair2 realCZeroUniv realCOneUniv) (Mor.bang Γ)

def complexZero_eq_ofReal {Γ : Ob} : complexZeroT (Γ := Γ) ≅ complexOfReal realCZeroT :=
  complexProofOfReIm (complexReZero ⟫ Protop.Proof.sym (complexReOfReal realCZeroT))
    (complexImZero ⟫ Protop.Proof.sym (complexImOfReal realCZeroT))

def complexOne_eq_ofReal {Γ : Ob} : complexOneT (Γ := Γ) ≅ complexOfReal realCOneT :=
  complexProofOfReIm (complexReOne ⟫ Protop.Proof.sym (complexReOfReal realCOneT))
    (complexImOne ⟫ Protop.Proof.sym (complexImOfReal realCOneT))

def complexReScaleReal {Γ : Ob} (c : Γ ⟶ ℝ_C) (z : Γ ⟶ ℂ) :
    complexRe (complexScaleRealT c z) ≅ (c *c complexRe z) :=
  let σ := Mor.pair c z
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexScaleRealMor σ) ⟫
  Proof.compCongL (Protop.Proof.pair1 _ _) σ ⟫
  binComp realCMul σ Mor.fst (complexRe Mor.snd) ⟫
  binCong realCMul (Protop.Proof.pair1 c z) (complexReSubst σ Mor.snd ⟫ complexReCong (Protop.Proof.pair2 c z))

def complexImScaleReal {Γ : Ob} (c : Γ ⟶ ℝ_C) (z : Γ ⟶ ℂ) :
    complexIm (complexScaleRealT c z) ≅ (c *c complexIm z) :=
  let σ := Mor.pair c z
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexScaleRealMor σ) ⟫
  Proof.compCongL (Protop.Proof.pair2 _ _) σ ⟫
  binComp realCMul σ Mor.fst (complexIm Mor.snd) ⟫
  binCong realCMul (Protop.Proof.pair1 c z) (complexImSubst σ Mor.snd ⟫ complexImCong (Protop.Proof.pair2 c z))

-- ============================================================
-- 2. Complex Ring Operations, Conjugation, `CommRingOps ℂ`, Powers
-- ============================================================

def complexNeg : ℂ ⟶ ℂ :=
  Mor.pair (realCNegT Mor.fst) (realCNegT Mor.snd)

def complexAdd : (ℂ ×ₜ ℂ) ⟶ ℂ :=
  Mor.pair (realCAddT (complexRe Mor.fst) (complexRe Mor.snd))
           (realCAddT (complexIm Mor.fst) (complexIm Mor.snd))

def complexMul : (ℂ ×ₜ ℂ) ⟶ ℂ :=
  Mor.pair
    (realCSubT (realCMulT (complexRe Mor.fst) (complexRe Mor.snd)) (realCMulT (complexIm Mor.fst) (complexIm Mor.snd)))
    (realCAddT (realCMulT (complexRe Mor.fst) (complexIm Mor.snd)) (realCMulT (complexIm Mor.fst) (complexRe Mor.snd)))

def complexConj : ℂ ⟶ ℂ :=
  Mor.pair Mor.fst (realCNegT Mor.snd)

def complexNegT  {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexNeg ∘ z
def complexAddT  {Γ : Ob} (z w : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexAdd ∘ Mor.pair z w
def complexSubT  {Γ : Ob} (z w : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexAddT z (complexNegT w)
def complexMulT  {Γ : Ob} (z w : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexMul ∘ Mor.pair z w
def complexConjT {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexConj ∘ z

scoped infixl:65 " +ℂ " => complexAddT
scoped infixl:65 " -ℂ " => complexSubT
scoped infixl:70 " *ℂ " => complexMulT

theorem complexOps_isPure :
    complexNeg.isPure = Bool.true ∧ complexAdd.isPure = Bool.true ∧
    complexMul.isPure = Bool.true ∧ complexConj.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

theorem complexTerms_isPure {Γ : Ob} {z w : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexNegT z).isPure = Bool.true ∧ (z +ℂ w).isPure = Bool.true ∧
    (z -ℂ w).isPure = Bool.true ∧ (z *ℂ w).isPure = Bool.true ∧ (complexConjT z).isPure = Bool.true := by
  have ⟨hN, hA, hM, hC⟩ := complexOps_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

-- Coordinate reductions for complex operations
def complexReNeg {Γ : Ob} (z : Γ ⟶ ℂ) : complexRe (complexNegT z) ≅ realCNegT (complexRe z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexNeg z) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) z ⟫ Protop.Proof.ass realCNeg Mor.fst z

def complexImNeg {Γ : Ob} (z : Γ ⟶ ℂ) : complexIm (complexNegT z) ≅ realCNegT (complexIm z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexNeg z) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) z ⟫ Protop.Proof.ass realCNeg Mor.snd z

def complexReConj {Γ : Ob} (z : Γ ⟶ ℂ) : complexRe (complexConjT z) ≅ complexRe z :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexConj z) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) z

def complexImConj {Γ : Ob} (z : Γ ⟶ ℂ) : complexIm (complexConjT z) ≅ realCNegT (complexIm z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexConj z) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) z ⟫ Protop.Proof.ass realCNeg Mor.snd z

def complexReAdd {Γ : Ob} (z w : Γ ⟶ ℂ) : complexRe (z +ℂ w) ≅ (complexRe z +c complexRe w) :=
  let σ := Mor.pair z w
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexAdd σ) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) σ ⟫
  binComp realCAdd σ (complexRe Mor.fst) (complexRe Mor.snd) ⟫
  binCong realCAdd (complexReSubst σ Mor.fst ⟫ complexReCong (Protop.Proof.pair1 z w)) (complexReSubst σ Mor.snd ⟫ complexReCong (Protop.Proof.pair2 z w))

def complexImAdd {Γ : Ob} (z w : Γ ⟶ ℂ) : complexIm (z +ℂ w) ≅ (complexIm z +c complexIm w) :=
  let σ := Mor.pair z w
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexAdd σ) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) σ ⟫
  binComp realCAdd σ (complexIm Mor.fst) (complexIm Mor.snd) ⟫
  binCong realCAdd (complexImSubst σ Mor.fst ⟫ complexImCong (Protop.Proof.pair1 z w)) (complexImSubst σ Mor.snd ⟫ complexImCong (Protop.Proof.pair2 z w))

def complexReSub {Γ : Ob} (z w : Γ ⟶ ℂ) : complexRe (z -ℂ w) ≅ (complexRe z -c complexRe w) :=
  complexReAdd z (complexNegT w) ⟫ binCong realCAdd (Protop.Proof.refl _) (complexReNeg w)

def complexImSub {Γ : Ob} (z w : Γ ⟶ ℂ) : complexIm (z -ℂ w) ≅ (complexIm z -c complexIm w) :=
  complexImAdd z (complexNegT w) ⟫ binCong realCAdd (Protop.Proof.refl _) (complexImNeg w)

def complexReMul {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexRe (z *ℂ w) ≅ ((complexRe z *c complexRe w) -c (complexIm z *c complexIm w)) :=
  let σ := Mor.pair z w
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexMul σ) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) σ ⟫
  binComp realCAdd σ _ _ ⟫ binCong realCAdd
    (binComp realCMul σ (complexRe Mor.fst) (complexRe Mor.snd) ⟫
     binCong realCMul (complexReSubst σ Mor.fst ⟫ complexReCong (Protop.Proof.pair1 z w)) (complexReSubst σ Mor.snd ⟫ complexReCong (Protop.Proof.pair2 z w)))
    (Protop.Proof.ass realCNeg _ σ ⟫ Proof.compCongR realCNeg
      (binComp realCMul σ (complexIm Mor.fst) (complexIm Mor.snd) ⟫
       binCong realCMul (complexImSubst σ Mor.fst ⟫ complexImCong (Protop.Proof.pair1 z w)) (complexImSubst σ Mor.snd ⟫ complexImCong (Protop.Proof.pair2 z w))))

def complexImMul {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexIm (z *ℂ w) ≅ ((complexRe z *c complexIm w) +c (complexIm z *c complexRe w)) :=
  let σ := Mor.pair z w
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexMul σ) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) σ ⟫
  binComp realCAdd σ _ _ ⟫ binCong realCAdd
    (binComp realCMul σ (complexRe Mor.fst) (complexIm Mor.snd) ⟫
     binCong realCMul (complexReSubst σ Mor.fst ⟫ complexReCong (Protop.Proof.pair1 z w)) (complexImSubst σ Mor.snd ⟫ complexImCong (Protop.Proof.pair2 z w)))
    (binComp realCMul σ (complexIm Mor.fst) (complexRe Mor.snd) ⟫
     binCong realCMul (complexImSubst σ Mor.fst ⟫ complexImCong (Protop.Proof.pair1 z w)) (complexReSubst σ Mor.snd ⟫ complexReCong (Protop.Proof.pair2 z w)))

-- CommRingOps ℂ axioms
private def complexProofOfReImMid {Γ : Ob} {z w : Γ ⟶ ℂ} {x y : Γ ⟶ ℝ_C}
    (p₁ : complexRe z ≅ x) (p₂ : x ≅ y) (p₃ : complexRe w ≅ y)
    (q : complexIm z ≅ complexIm w) : z ≅ w :=
  complexProofOfReIm ((p₁ ⟫ p₂) ⟫ Protop.Proof.sym p₃) q

private theorem complexProofOfReImMid_extEq {Γ : Ob} {z w : Γ ⟶ ℂ} {x y : Γ ⟶ ℝ_C}
    {p₁ : complexRe z ≅ x} {p₂ : x ≅ y} {p₃ : complexRe w ≅ y}
    {q : complexIm z ≅ complexIm w} (hp₂ : p₂.extEq = false) :
    (complexProofOfReImMid p₁ p₂ p₃ q).extEq = false :=
  Protop.Proof.fibUnique_extEq_of_left _ _
    (Protop.Proof.trans_extEq_of_left _ _ rfl (Protop.Proof.trans_extEq_of_right _ _ rfl hp₂))

private def complexAddCommUniv : (complexAdd ∘ swap) ≅ complexAdd := Protop.Proof.delayFalse (fun () =>
  let Γ := ℂ ×ₜ ℂ
  let z₁ : Γ ⟶ ℂ := Mor.fst; let z₂ : Γ ⟶ ℂ := Mor.snd
  let a₁ := complexRe z₁; let b₁ := complexIm z₁; let a₂ := complexRe z₂; let b₂ := complexIm z₂
  let eqEta : complexAdd ≅ (z₁ +ℂ z₂) :=
    Protop.Proof.sym (Protop.Proof.rightId complexAdd) ⟫ Proof.compCongR complexAdd (Protop.Proof.sym Proof.pairEta)
  let eqSwapEta : (complexAdd ∘ swap) ≅ (complexAdd ∘ swap ∘ Mor.pair z₁ z₂) :=
    Protop.Proof.sym (Protop.Proof.rightId (complexAdd ∘ swap)) ⟫
    Proof.compCongR (complexAdd ∘ swap) (Protop.Proof.sym Proof.pairEta) ⟫
    Protop.Proof.ass complexAdd swap (Mor.pair z₁ z₂)
  let hIm := complexImCong (eqSwapEta ⟫ Proof.compCongR complexAdd (Proof.swapPair z₁ z₂)) ⟫
    complexImAdd z₂ z₁ ⟫ realCPoly2 b₁ b₂ (.add (.atom 1) (.atom 0)) (.add (.atom 0) (.atom 1)) rfl ⟫
    Protop.Proof.sym (complexImCong eqEta ⟫ complexImAdd z₁ z₂)
  complexProofOfReImMid
    (complexReCong (eqSwapEta ⟫ Proof.compCongR complexAdd (Proof.swapPair z₁ z₂)) ⟫ complexReAdd z₂ z₁)
    (realCPoly2 a₁ a₂ (.add (.atom 1) (.atom 0)) (.add (.atom 0) (.atom 1)) rfl)
    (complexReCong eqEta ⟫ complexReAdd z₁ z₂) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexAddAssocUniv :
    (complexAdd ∘ Mor.pair (complexAdd ∘ Mor.fst) Mor.snd) ≅
    (complexAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (complexAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let Γ := (ℂ ×ₜ ℂ) ×ₜ ℂ
  let z₁ : Γ ⟶ ℂ := Mor.fst ∘ Mor.fst; let z₂ : Γ ⟶ ℂ := Mor.snd ∘ Mor.fst; let z₃ : Γ ⟶ ℂ := Mor.snd
  let a₁ := complexRe z₁; let b₁ := complexIm z₁
  let a₂ := complexRe z₂; let b₂ := complexIm z₂
  let a₃ := complexRe z₃; let b₃ := complexIm z₃
  let eqFst : (complexAdd ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := ℂ)) ≅ (z₁ +ℂ z₂) :=
    Proof.compCongR complexAdd (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
      Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)
  let eqL := Proof.compCongR complexAdd (Protop.Proof.pairCong eqFst (Protop.Proof.refl z₃))
  let hIm := complexImCong eqL ⟫ complexImAdd (z₁ +ℂ z₂) z₃ ⟫ binCong realCAdd (complexImAdd z₁ z₂) (Protop.Proof.refl b₃) ⟫
    realCPoly3 b₁ b₂ b₃ (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl ⟫
    Protop.Proof.sym (complexImAdd z₁ (z₂ +ℂ z₃) ⟫ binCong realCAdd (Protop.Proof.refl b₁) (complexImAdd z₂ z₃))
  complexProofOfReImMid
    (complexReCong eqL ⟫ complexReAdd (z₁ +ℂ z₂) z₃ ⟫ binCong realCAdd (complexReAdd z₁ z₂) (Protop.Proof.refl a₃))
    (realCPoly3 a₁ a₂ a₃ (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl)
    (complexReAdd z₁ (z₂ +ℂ z₃) ⟫ binCong realCAdd (Protop.Proof.refl a₁) (complexReAdd z₂ z₃)) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexAddZeroLUniv :
    (complexAdd ∘ Mor.pair (complexZeroUniv ∘ Mor.bang ℂ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let a := complexRe (Mor.id (X := ℂ)); let b := complexIm (Mor.id (X := ℂ))
  let hIm := complexImAdd complexZeroT Mor.id ⟫ binCong realCAdd complexImZero (Protop.Proof.refl b) ⟫
    realCPoly1 b (.add .zero (.atom 0)) (.atom 0) rfl
  complexProofOfReImMid
    (complexReAdd complexZeroT Mor.id ⟫ binCong realCAdd complexReZero (Protop.Proof.refl a))
    (realCPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl)
    (Protop.Proof.refl a) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexAddNegLUniv :
    (complexAdd ∘ Mor.pair complexNeg Mor.id) ≅ (complexZeroUniv ∘ Mor.bang ℂ) := Protop.Proof.delayFalse (fun () =>
  let a := complexRe (Mor.id (X := ℂ)); let b := complexIm (Mor.id (X := ℂ))
  let eqEta : (complexAdd ∘ Mor.pair complexNeg Mor.id) ≅ (complexNegT Mor.id +ℂ Mor.id) :=
    Proof.compCongR complexAdd (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.rightId complexNeg)) (Protop.Proof.refl Mor.id))
  let hIm := complexImCong eqEta ⟫ complexImAdd (complexNegT Mor.id) Mor.id ⟫
    binCong realCAdd (complexImNeg Mor.id) (Protop.Proof.refl b) ⟫
    realCPoly1 b (.add (.neg (.atom 0)) (.atom 0)) .zero rfl ⟫ Protop.Proof.sym complexImZero
  complexProofOfReImMid
    (complexReCong eqEta ⟫ complexReAdd (complexNegT Mor.id) Mor.id ⟫ binCong realCAdd (complexReNeg Mor.id) (Protop.Proof.refl a))
    (realCPoly1 a (.add (.neg (.atom 0)) (.atom 0)) .zero rfl)
    complexReZero hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexMulCommUniv : (complexMul ∘ swap) ≅ complexMul := Protop.Proof.delayFalse (fun () =>
  let Γ := ℂ ×ₜ ℂ
  let z₁ : Γ ⟶ ℂ := Mor.fst; let z₂ : Γ ⟶ ℂ := Mor.snd
  let a₁ := complexRe z₁; let b₁ := complexIm z₁; let a₂ := complexRe z₂; let b₂ := complexIm z₂
  let eqEta : complexMul ≅ (z₁ *ℂ z₂) :=
    Protop.Proof.sym (Protop.Proof.rightId complexMul) ⟫ Proof.compCongR complexMul (Protop.Proof.sym Proof.pairEta)
  let eqSwapEta : (complexMul ∘ swap) ≅ (complexMul ∘ swap ∘ Mor.pair z₁ z₂) :=
    Protop.Proof.sym (Protop.Proof.rightId (complexMul ∘ swap)) ⟫
    Proof.compCongR (complexMul ∘ swap) (Protop.Proof.sym Proof.pairEta) ⟫
    Protop.Proof.ass complexMul swap (Mor.pair z₁ z₂)
  let hIm := complexImCong (eqSwapEta ⟫ Proof.compCongR complexMul (Proof.swapPair z₁ z₂)) ⟫
    complexImMul z₂ z₁ ⟫
    realCPoly4 a₁ b₁ a₂ b₂ (.add (.mul (.atom 2) (.atom 1)) (.mul (.atom 3) (.atom 0)))
      (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))) rfl ⟫
    Protop.Proof.sym (complexImCong eqEta ⟫ complexImMul z₁ z₂)
  complexProofOfReImMid
    (complexReCong (eqSwapEta ⟫ Proof.compCongR complexMul (Proof.swapPair z₁ z₂)) ⟫ complexReMul z₂ z₁)
    (realCPoly4 a₁ b₁ a₂ b₂ (.sub (.mul (.atom 2) (.atom 0)) (.mul (.atom 3) (.atom 1)))
      (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl)
    (complexReCong eqEta ⟫ complexReMul z₁ z₂) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexMulAssocUniv :
    (complexMul ∘ Mor.pair (complexMul ∘ Mor.fst) Mor.snd) ≅
    (complexMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (complexMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let Γ := (ℂ ×ₜ ℂ) ×ₜ ℂ
  let z₁ : Γ ⟶ ℂ := Mor.fst ∘ Mor.fst; let z₂ : Γ ⟶ ℂ := Mor.snd ∘ Mor.fst; let z₃ : Γ ⟶ ℂ := Mor.snd
  let a₁ := complexRe z₁; let b₁ := complexIm z₁
  let a₂ := complexRe z₂; let b₂ := complexIm z₂
  let a₃ := complexRe z₃; let b₃ := complexIm z₃
  let eqFst : (complexMul ∘ Mor.fst (X := ℂ ×ₜ ℂ) (Y := ℂ)) ≅ (z₁ *ℂ z₂) :=
    Proof.compCongR complexMul (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
      Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)
  let eqL := Proof.compCongR complexMul (Protop.Proof.pairCong eqFst (Protop.Proof.refl z₃))
  let eqRe12 := complexReMul z₁ z₂; let eqIm12 := complexImMul z₁ z₂
  let eqRe23 := complexReMul z₂ z₃; let eqIm23 := complexImMul z₂ z₃
  let hIm := complexImCong eqL ⟫ complexImMul (z₁ *ℂ z₂) z₃ ⟫
    binCong realCAdd (binCong realCMul eqRe12 (Protop.Proof.refl b₃)) (binCong realCMul eqIm12 (Protop.Proof.refl a₃)) ⟫
    realCPoly6 a₁ b₁ a₂ b₂ a₃ b₃
      (.add (.mul (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) (.atom 5))
            (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))) (.atom 4)))
      (.add (.mul (.atom 0) (.add (.mul (.atom 2) (.atom 5)) (.mul (.atom 3) (.atom 4))))
            (.mul (.atom 1) (.sub (.mul (.atom 2) (.atom 4)) (.mul (.atom 3) (.atom 5))))) rfl ⟫
    Protop.Proof.sym (complexImMul z₁ (z₂ *ℂ z₃) ⟫ binCong realCAdd
      (binCong realCMul (Protop.Proof.refl a₁) eqIm23) (binCong realCMul (Protop.Proof.refl b₁) eqRe23))
  complexProofOfReImMid
    (complexReCong eqL ⟫ complexReMul (z₁ *ℂ z₂) z₃ ⟫
      binCong realCAdd (binCong realCMul eqRe12 (Protop.Proof.refl a₃)) (Proof.compCongR realCNeg (binCong realCMul eqIm12 (Protop.Proof.refl b₃))))
    (realCPoly6 a₁ b₁ a₂ b₂ a₃ b₃
      (.sub (.mul (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) (.atom 4))
            (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))) (.atom 5)))
      (.sub (.mul (.atom 0) (.sub (.mul (.atom 2) (.atom 4)) (.mul (.atom 3) (.atom 5))))
            (.mul (.atom 1) (.add (.mul (.atom 2) (.atom 5)) (.mul (.atom 3) (.atom 4))))) rfl)
    (complexReMul z₁ (z₂ *ℂ z₃) ⟫ binCong realCAdd
      (binCong realCMul (Protop.Proof.refl a₁) eqRe23) (Proof.compCongR realCNeg (binCong realCMul (Protop.Proof.refl b₁) eqIm23)))
    hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexMulOneLUniv :
    (complexMul ∘ Mor.pair (complexOneUniv ∘ Mor.bang ℂ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let a := complexRe (Mor.id (X := ℂ)); let b := complexIm (Mor.id (X := ℂ))
  let hIm := complexImMul complexOneT Mor.id ⟫
    binCong realCAdd (binCong realCMul complexReOne (Protop.Proof.refl b)) (binCong realCMul complexImOne (Protop.Proof.refl a)) ⟫
    realCPoly2 a b (.add (.mul .one (.atom 1)) (.mul .zero (.atom 0))) (.atom 1) rfl
  complexProofOfReImMid
    (complexReMul complexOneT Mor.id ⟫
      binCong realCAdd (binCong realCMul complexReOne (Protop.Proof.refl a)) (Proof.compCongR realCNeg (binCong realCMul complexImOne (Protop.Proof.refl b))))
    (realCPoly2 a b (.sub (.mul .one (.atom 0)) (.mul .zero (.atom 1))) (.atom 0) rfl)
    (Protop.Proof.refl a) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private def complexMulDistribLUniv :
    (complexMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (complexAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ≅
    (complexAdd ∘ Mor.pair (complexMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                           (complexMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let Γ := (ℂ ×ₜ ℂ) ×ₜ ℂ
  let z₁ : Γ ⟶ ℂ := Mor.fst ∘ Mor.fst; let z₂ : Γ ⟶ ℂ := Mor.snd ∘ Mor.fst; let z₃ : Γ ⟶ ℂ := Mor.snd
  let a₁ := complexRe z₁; let b₁ := complexIm z₁
  let a₂ := complexRe z₂; let b₂ := complexIm z₂
  let a₃ := complexRe z₃; let b₃ := complexIm z₃
  let hIm := complexImMul z₁ (z₂ +ℂ z₃) ⟫
    binCong realCAdd (binCong realCMul (Protop.Proof.refl a₁) (complexImAdd z₂ z₃))
      (binCong realCMul (Protop.Proof.refl b₁) (complexReAdd z₂ z₃)) ⟫
    realCPoly6 a₁ b₁ a₂ b₂ a₃ b₃
      (.add (.mul (.atom 0) (.add (.atom 3) (.atom 5))) (.mul (.atom 1) (.add (.atom 2) (.atom 4))))
      (.add (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))
            (.add (.mul (.atom 0) (.atom 5)) (.mul (.atom 1) (.atom 4)))) rfl ⟫
    Protop.Proof.sym (complexImAdd (z₁ *ℂ z₂) (z₁ *ℂ z₃) ⟫ binCong realCAdd (complexImMul z₁ z₂) (complexImMul z₁ z₃))
  complexProofOfReImMid
    (complexReMul z₁ (z₂ +ℂ z₃) ⟫
      binCong realCAdd (binCong realCMul (Protop.Proof.refl a₁) (complexReAdd z₂ z₃))
        (Proof.compCongR realCNeg (binCong realCMul (Protop.Proof.refl b₁) (complexImAdd z₂ z₃))))
    (realCPoly6 a₁ b₁ a₂ b₂ a₃ b₃
      (.sub (.mul (.atom 0) (.add (.atom 2) (.atom 4))) (.mul (.atom 1) (.add (.atom 3) (.atom 5))))
      (.add (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
            (.sub (.mul (.atom 0) (.atom 4)) (.mul (.atom 1) (.atom 5)))) rfl)
    (complexReAdd (z₁ *ℂ z₂) (z₁ *ℂ z₃) ⟫ binCong realCAdd (complexReMul z₁ z₂) (complexReMul z₁ z₃)) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

private theorem complexRingAxioms_isPure :
    complexAddCommUniv.isPure = Bool.true ∧ complexAddAssocUniv.isPure = Bool.true ∧
    complexAddZeroLUniv.isPure = Bool.true ∧ complexAddNegLUniv.isPure = Bool.true ∧
    complexMulCommUniv.isPure = Bool.true ∧ complexMulAssocUniv.isPure = Bool.true ∧
    complexMulOneLUniv.isPure = Bool.true ∧ complexMulDistribLUniv.isPure = Bool.true := by
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure
  have ⟨_, hZ, hO, _, _⟩ := complexConstEmbed_isPure
  have _ := complexOb_isPure
  have _ := realCOb_isPure; have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @realCPoly4_isPure; have ⟨_, _⟩ := realCPoly56_isPure; have _ := realCRingOps_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [complexAddCommUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexAddAssocUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexAddZeroLUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexAddNegLUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexMulCommUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexMulAssocUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexMulOneLUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [complexMulDistribLUniv, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexRingOps : CommRingOps ℂ where
  zero := complexZeroUniv
  one := complexOneUniv
  neg := complexNeg
  add := complexAdd
  mul := complexMul
  addComm := complexAddCommUniv
  addAssoc := complexAddAssocUniv
  addZeroL := complexAddZeroLUniv
  addNegL := complexAddNegLUniv
  mulComm := complexMulCommUniv
  mulAssoc := complexMulAssocUniv
  mulOneL := complexMulOneLUniv
  mulDistribL := complexMulDistribLUniv

theorem complexRingOps_isPure : complexRingOps.isPure = Bool.true := by
  have ⟨_, hZ, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure
  have ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := complexRingAxioms_isPure
  exact CommRingOps.mk_isPure hZ hO hN hA hM c1 c2 c3 c4 c5 c6 c7 c8

def complexPoly1 {Γ : Ob} (a : Γ ⟶ ℂ) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval complexRingOps e₁ ≅ RingPoly.eval complexRingOps e₂ :=
  ringPolyEqFalse complexRingOps rfl rfl e₁ e₂ h

def complexPoly2 {Γ : Ob} (a b : Γ ⟶ ℂ) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval complexRingOps e₁ ≅ RingPoly.eval complexRingOps e₂ :=
  ringPolyEqFalse complexRingOps rfl rfl e₁ e₂ h

def complexPoly3 {Γ : Ob} (a b c : Γ ⟶ ℂ) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval complexRingOps e₁ ≅ RingPoly.eval complexRingOps e₂ :=
  ringPolyEqFalse complexRingOps rfl rfl e₁ e₂ h

def complexPoly4 {Γ : Ob} (a b c d : Γ ⟶ ℂ) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval complexRingOps e₁ ≅ RingPoly.eval complexRingOps e₂ :=
  ringPolyEqFalse complexRingOps rfl rfl e₁ e₂ h

theorem complexPoly1_isPure {Γ : Ob} {a : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a]} {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) : (complexPoly1 a e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure complexRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha ringAtomsPure_nil) e₁ e₂ h

theorem complexPoly2_isPure {Γ : Ob} {a b : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b]} {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (complexPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure complexRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb ringAtomsPure_nil)) e₁ e₂ h

theorem complexPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b, c]} {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (complexPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure complexRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil))) e₁ e₂ h

theorem complexPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b, c, d]} {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (complexPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure complexRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd ringAtomsPure_nil)))) e₁ e₂ h

theorem complexPoly_isPure :
    (∀ {Γ : Ob} {a : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → (complexPoly1 a e₁ e₂ h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a b : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → b.isPure = Bool.true → (complexPoly2 a b e₁ e₂ h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a b c : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b, c]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → b.isPure = Bool.true → c.isPure = Bool.true → (complexPoly3 a b c e₁ e₂ h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a b c d : Γ ⟶ ℂ} {e₁ e₂ : RingPoly [a, b, c, d]} {h : ringNF e₁ = ringNF e₂},
      a.isPure = Bool.true → b.isPure = Bool.true → c.isPure = Bool.true → d.isPure = Bool.true → (complexPoly4 a b c d e₁ e₂ h).isPure = Bool.true) :=
  ⟨@complexPoly1_isPure, @complexPoly2_isPure, @complexPoly3_isPure, @complexPoly4_isPure⟩

-- Core complex algebraic identities
def complexISq {Γ : Ob} : (complexIT (Γ := Γ) *ℂ complexIT) ≅ complexNegT complexOneT := Protop.Proof.delayFalse (fun () =>
  let o : Γ ⟶ ℝ_C := realCOneT
  let hIm := complexImMul (complexIT (Γ := Γ)) complexIT ⟫
    binCong realCAdd (binCong realCMul complexReI complexImI) (binCong realCMul complexImI complexReI) ⟫
    realCPoly1 o (.add (.mul .zero .one) (.mul .one .zero)) .zero rfl ⟫
    Protop.Proof.sym (complexImNeg complexOneT ⟫ Proof.compCongR realCNeg complexImOne ⟫ realCPoly1 o (.neg .zero) .zero rfl)
  complexProofOfReImMid
    (complexReMul (complexIT (Γ := Γ)) complexIT ⟫
      binCong realCAdd (binCong realCMul complexReI complexReI) (Proof.compCongR realCNeg (binCong realCMul complexImI complexImI)))
    (realCPoly1 o (.sub (.mul .zero .zero) (.mul .one .one)) (.neg .one) rfl)
    (complexReNeg complexOneT ⟫ Proof.compCongR realCNeg complexReOne) hIm)
  (by exact complexProofOfReImMid_extEq rfl)

def complexScaleReal_eq_mul {Γ : Ob} (c : Γ ⟶ ℝ_C) (z : Γ ⟶ ℂ) :
    complexScaleRealT c z ≅ (complexOfReal c *ℂ z) := Protop.Proof.delayFalse (fun () =>
  let a := complexRe z; let b := complexIm z
  let hIm := complexImScaleReal c z ⟫
    realCPoly3 c a b (.mul (.atom 0) (.atom 2)) (.add (.mul (.atom 0) (.atom 2)) (.mul .zero (.atom 1))) rfl ⟫
    Protop.Proof.sym (complexImMul (complexOfReal c) z ⟫
      binCong realCAdd (binCong realCMul (complexReOfReal c) (Protop.Proof.refl b)) (binCong realCMul (complexImOfReal c) (Protop.Proof.refl a)))
  complexProofOfReImMid
    (complexReScaleReal c z)
    (realCPoly3 c a b (.mul (.atom 0) (.atom 1)) (.sub (.mul (.atom 0) (.atom 1)) (.mul .zero (.atom 2))) rfl)
    (complexReMul (complexOfReal c) z ⟫
      binCong realCAdd (binCong realCMul (complexReOfReal c) (Protop.Proof.refl a)) (Proof.compCongR realCNeg (binCong realCMul (complexImOfReal c) (Protop.Proof.refl b))))
    hIm)
  (by exact complexProofOfReImMid_extEq rfl)

def complexOfRealNeg {Γ : Ob} (x : Γ ⟶ ℝ_C) : complexOfReal (realCNegT x) ≅ complexNegT (complexOfReal x) :=
  complexProofOfReIm
    (complexReOfReal (realCNegT x) ⟫ Proof.compCongR realCNeg (Protop.Proof.sym (complexReOfReal x)) ⟫ Protop.Proof.sym (complexReNeg (complexOfReal x)))
    (complexImOfReal (realCNegT x) ⟫ Protop.Proof.sym (realCPoly1 x (.neg .zero) .zero rfl) ⟫
     Proof.compCongR realCNeg (Protop.Proof.sym (complexImOfReal x)) ⟫ Protop.Proof.sym (complexImNeg (complexOfReal x)))

def complexOfRealAdd {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    complexOfReal (x +c y) ≅ (complexOfReal x +ℂ complexOfReal y) :=
  complexProofOfReIm
    (complexReOfReal (x +c y) ⟫ Protop.Proof.sym (complexReAdd (complexOfReal x) (complexOfReal y) ⟫ binCong realCAdd (complexReOfReal x) (complexReOfReal y)))
    (complexImOfReal (x +c y) ⟫ Protop.Proof.sym (realCPoly1 x (.add .zero .zero) .zero rfl) ⟫
     Protop.Proof.sym (complexImAdd (complexOfReal x) (complexOfReal y) ⟫ binCong realCAdd (complexImOfReal x) (complexImOfReal y)))

def complexOfRealSub {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    complexOfReal (x -c y) ≅ (complexOfReal x -ℂ complexOfReal y) :=
  complexOfRealAdd x (realCNegT y) ⟫ binCong complexAdd (Protop.Proof.refl _) (complexOfRealNeg y)

def complexOfRealMul {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    complexOfReal (x *c y) ≅ (complexOfReal x *ℂ complexOfReal y) :=
  Protop.Proof.delayFalse (fun () =>
    let hIm := complexImOfReal (x *c y) ⟫
      realCPoly2 x y .zero (.add (.mul (.atom 0) .zero) (.mul .zero (.atom 1))) rfl ⟫
      Protop.Proof.sym (complexImMul (complexOfReal x) (complexOfReal y) ⟫
        binCong realCAdd (binCong realCMul (complexReOfReal x) (complexImOfReal y)) (binCong realCMul (complexImOfReal x) (complexReOfReal y)))
    complexProofOfReImMid
      (complexReOfReal (x *c y))
      (realCPoly2 x y (.mul (.atom 0) (.atom 1)) (.sub (.mul (.atom 0) (.atom 1)) (.mul .zero .zero)) rfl)
      (complexReMul (complexOfReal x) (complexOfReal y) ⟫
        binCong realCAdd (binCong realCMul (complexReOfReal x) (complexReOfReal y)) (Proof.compCongR realCNeg (binCong realCMul (complexImOfReal x) (complexImOfReal y))))
      hIm)
    (by exact complexProofOfReImMid_extEq rfl)

-- Conjugation laws
def complexConjConj {Γ : Ob} (z : Γ ⟶ ℂ) : complexConjT (complexConjT z) ≅ z :=
  complexProofOfReIm (complexReConj (complexConjT z) ⟫ complexReConj z)
    (complexImConj (complexConjT z) ⟫ Proof.compCongR realCNeg (complexImConj z) ⟫
     realCPoly1 (complexIm z) (.neg (.neg (.atom 0))) (.atom 0) rfl)

def complexConjZero {Γ : Ob} : complexConjT (complexZeroT (Γ := Γ)) ≅ complexZeroT :=
  complexProofOfReIm (complexReConj complexZeroT ⟫ complexReZero ⟫ Protop.Proof.sym complexReZero)
    (complexImConj complexZeroT ⟫ Proof.compCongR realCNeg complexImZero ⟫
     realCPoly1 (realCZeroT (Γ := Γ)) (.neg .zero) .zero rfl ⟫ Protop.Proof.sym complexImZero)

def complexConjOne {Γ : Ob} : complexConjT (complexOneT (Γ := Γ)) ≅ complexOneT :=
  complexProofOfReIm (complexReConj complexOneT ⟫ complexReOne ⟫ Protop.Proof.sym complexReOne)
    (complexImConj complexOneT ⟫ Proof.compCongR realCNeg complexImOne ⟫
     realCPoly1 (realCOneT (Γ := Γ)) (.neg .zero) .zero rfl ⟫ Protop.Proof.sym complexImOne)

def complexConjI {Γ : Ob} : complexConjT (complexIT (Γ := Γ)) ≅ complexNegT complexIT :=
  complexProofOfReIm
    (complexReConj complexIT ⟫ complexReI ⟫ Protop.Proof.sym (realCPoly1 (realCOneT (Γ := Γ)) (.neg .zero) .zero rfl) ⟫
     Proof.compCongR realCNeg (Protop.Proof.sym complexReI) ⟫ Protop.Proof.sym (complexReNeg complexIT))
    (complexImConj complexIT ⟫ Proof.compCongR realCNeg complexImI ⟫
     Protop.Proof.sym (complexImNeg complexIT ⟫ Proof.compCongR realCNeg complexImI))

def complexConjOfReal {Γ : Ob} (x : Γ ⟶ ℝ_C) : complexConjT (complexOfReal x) ≅ complexOfReal x :=
  complexProofOfReIm (complexReConj (complexOfReal x) ⟫ complexReOfReal x ⟫ Protop.Proof.sym (complexReOfReal x))
    (complexImConj (complexOfReal x) ⟫ Proof.compCongR realCNeg (complexImOfReal x) ⟫
     realCPoly1 x (.neg .zero) .zero rfl ⟫ Protop.Proof.sym (complexImOfReal x))

def complexConjAdd {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexConjT (z +ℂ w) ≅ (complexConjT z +ℂ complexConjT w) :=
  let b₁ := complexIm z; let b₂ := complexIm w
  let hRe := complexReConj (z +ℂ w) ⟫ complexReAdd z w ⟫
    Protop.Proof.sym (complexReAdd (complexConjT z) (complexConjT w) ⟫ binCong realCAdd (complexReConj z) (complexReConj w))
  let hIm := complexImConj (z +ℂ w) ⟫ Proof.compCongR realCNeg (complexImAdd z w) ⟫
    realCPoly2 b₁ b₂ (.neg (.add (.atom 0) (.atom 1))) (.add (.neg (.atom 0)) (.neg (.atom 1))) rfl ⟫
    Protop.Proof.sym (complexImAdd (complexConjT z) (complexConjT w) ⟫ binCong realCAdd (complexImConj z) (complexImConj w))
  complexProofOfReIm hRe hIm

def complexConjNeg {Γ : Ob} (z : Γ ⟶ ℂ) : complexConjT (complexNegT z) ≅ complexNegT (complexConjT z) :=
  complexProofOfReIm
    (complexReConj (complexNegT z) ⟫ complexReNeg z ⟫ Proof.compCongR realCNeg (Protop.Proof.sym (complexReConj z)) ⟫ Protop.Proof.sym (complexReNeg (complexConjT z)))
    (complexImConj (complexNegT z) ⟫ Proof.compCongR realCNeg (complexImNeg z) ⟫
     realCPoly1 (complexIm z) (.neg (.neg (.atom 0))) (.neg (.neg (.atom 0))) rfl ⟫
     Protop.Proof.sym (complexImNeg (complexConjT z) ⟫ Proof.compCongR realCNeg (complexImConj z)))

def complexConjSub {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexConjT (z -ℂ w) ≅ (complexConjT z -ℂ complexConjT w) :=
  complexConjAdd z (complexNegT w) ⟫ binCong complexAdd (Protop.Proof.refl _) (complexConjNeg w)

def complexConjMul {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexConjT (z *ℂ w) ≅ (complexConjT z *ℂ complexConjT w) := Protop.Proof.delayFalse (fun () =>
  let a₁ := complexRe z; let b₁ := complexIm z; let a₂ := complexRe w; let b₂ := complexIm w
  let hIm := complexImConj (z *ℂ w) ⟫ Proof.compCongR realCNeg (complexImMul z w) ⟫
    realCPoly4 a₁ b₁ a₂ b₂ (.neg (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))))
      (.add (.mul (.atom 0) (.neg (.atom 3))) (.mul (.neg (.atom 1)) (.atom 2))) rfl ⟫
    Protop.Proof.sym (complexImMul (complexConjT z) (complexConjT w) ⟫
      binCong realCAdd (binCong realCMul (complexReConj z) (complexImConj w)) (binCong realCMul (complexImConj z) (complexReConj w)))
  complexProofOfReImMid
    (complexReConj (z *ℂ w) ⟫ complexReMul z w)
    (realCPoly4 a₁ b₁ a₂ b₂ (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
      (.sub (.mul (.atom 0) (.atom 2)) (.mul (.neg (.atom 1)) (.neg (.atom 3)))) rfl)
    (complexReMul (complexConjT z) (complexConjT w) ⟫
      binCong realCAdd (binCong realCMul (complexReConj z) (complexReConj w)) (Proof.compCongR realCNeg (binCong realCMul (complexImConj z) (complexImConj w))))
    hIm)
  (by exact complexProofOfReImMid_extEq rfl)

def complexAddConj {Γ : Ob} (z : Γ ⟶ ℂ) :
    (z +ℂ complexConjT z) ≅ complexOfReal (complexRe z +c complexRe z) :=
  complexProofOfReIm
    (complexReAdd z (complexConjT z) ⟫ binCong realCAdd (Protop.Proof.refl _) (complexReConj z) ⟫ Protop.Proof.sym (complexReOfReal _))
    (complexImAdd z (complexConjT z) ⟫ binCong realCAdd (Protop.Proof.refl _) (complexImConj z) ⟫
     realCPoly1 (complexIm z) (.add (.atom 0) (.neg (.atom 0))) .zero rfl ⟫ Protop.Proof.sym (complexImOfReal _))

def complexSubConj {Γ : Ob} (z : Γ ⟶ ℂ) :
    (z -ℂ complexConjT z) ≅ (complexIT *ℂ complexOfReal (complexIm z +c complexIm z)) := Protop.Proof.delayFalse (fun () =>
  let a := complexRe z; let b := complexIm z
  let hIm := complexImSub z (complexConjT z) ⟫ binCong realCAdd (Protop.Proof.refl b) (Proof.compCongR realCNeg (complexImConj z)) ⟫
    realCPoly2 a b (.sub (.atom 1) (.neg (.atom 1))) (.add (.mul .zero .zero) (.mul .one (.add (.atom 1) (.atom 1)))) rfl ⟫
    Protop.Proof.sym (complexImMul complexIT (complexOfReal (b +c b)) ⟫
      binCong realCAdd (binCong realCMul complexReI (complexImOfReal _)) (binCong realCMul complexImI (complexReOfReal _)))
  complexProofOfReImMid
    (complexReSub z (complexConjT z) ⟫ binCong realCAdd (Protop.Proof.refl a) (Proof.compCongR realCNeg (complexReConj z)))
    (realCPoly2 a b (.sub (.atom 0) (.atom 0)) (.sub (.mul .zero (.add (.atom 1) (.atom 1))) (.mul .one .zero)) rfl)
    (complexReMul complexIT (complexOfReal (b +c b)) ⟫
      binCong realCAdd (binCong realCMul complexReI (complexReOfReal _)) (Proof.compCongR realCNeg (binCong realCMul complexImI (complexImOfReal _))))
    hIm)
  (by exact complexProofOfReImMid_extEq rfl)

theorem complexAlgebraLaws_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (complexISq (Γ := Γ)).isPure = Bool.true ∧
      (complexConjZero (Γ := Γ)).isPure = Bool.true ∧ (complexConjOne (Γ := Γ)).isPure = Bool.true ∧ (complexConjI (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}, c.isPure = Bool.true → z.isPure = Bool.true →
      (complexScaleReal_eq_mul c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x y : Γ ⟶ ℝ_C}, x.isPure = Bool.true → y.isPure = Bool.true →
      (complexOfRealNeg x).isPure = Bool.true ∧ (complexOfRealAdd x y).isPure = Bool.true ∧
      (complexOfRealSub x y).isPure = Bool.true ∧ (complexOfRealMul x y).isPure = Bool.true ∧
      (complexConjOfReal x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z w : Γ ⟶ ℂ}, z.isPure = Bool.true → w.isPure = Bool.true →
      (complexConjConj z).isPure = Bool.true ∧ (complexConjAdd z w).isPure = Bool.true ∧
      (complexConjNeg z).isPure = Bool.true ∧ (complexConjSub z w).isPure = Bool.true ∧
      (complexConjMul z w).isPure = Bool.true ∧ (complexAddConj z).isPure = Bool.true ∧ (complexSubConj z).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, _, _⟩ := complexConsts_isPure Ob.top_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure; have _ := @realCPoly4_isPure
  have _ := realCRingOps_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    refine ⟨?_, by prove_pure, by prove_pure, by prove_pure⟩
    dsimp only [complexISq, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · intro Γ c z hc hz
    dsimp only [complexScaleReal_eq_mul, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · intro Γ x y hx hy
    refine ⟨by prove_pure, by prove_pure, by prove_pure, ?_, by prove_pure⟩
    dsimp only [complexOfRealMul, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · intro Γ z w hz hw
    refine ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, ?_, by prove_pure, ?_⟩
    · dsimp only [complexConjMul, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
    · dsimp only [complexSubConj, complexProofOfReImMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

/-- Natural number exponentiation on `ℂ`. -/
def complexPowMor : (ℂ ×ₜ Ob.nat) ⟶ ℂ := ringPowGenMor complexRingOps

theorem complexPowMor_isPure : complexPowMor.isPure = Bool.true :=
  ringPowGenMor_isPure complexOb_isPure complexRingOps_isPure

def complexPow {Γ : Ob} (z : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℂ :=
  complexPowMor ∘ Mor.pair z n

theorem complexPow_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat}
    (hz : z.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPow z n).isPure = Bool.true := by
  have _ := complexPowMor_isPure; prove_pure

def complexPowSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) :
    (complexPow z n ∘ σ) ≅ complexPow (z ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass complexPowMor (Mor.pair z n) σ ⟫ Proof.compCongR complexPowMor (Protop.Proof.pairComp z n σ)

def complexPowCong {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hz : z₁ ≅ z₂) (hn : n₁ ≅ n₂) : complexPow z₁ n₁ ≅ complexPow z₂ n₂ :=
  Proof.compCongR complexPowMor (Protop.Proof.pairCong hz hn)

def complexPowZero {Γ : Ob} (z : Γ ⟶ ℂ) : complexPow z (natZeroT (Γ := Γ)) ≅ complexOneT :=
  ringPowZeroGen complexRingOps z

def complexPowSuc {Γ : Ob} (z : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) :
    complexPow z (natSucT n) ≅ (z *ℂ complexPow z n) :=
  ringPowSucGen complexRingOps z n

def complexPowOne {Γ : Ob} (z : Γ ⟶ ℂ) : complexPow z (natNumT (Γ := Γ) 1) ≅ z :=
  Proof.compCongR complexPowMor (Protop.Proof.pairCong (Protop.Proof.refl z) (natNumSuc_cong 0)) ⟫
  complexPowSuc z natZeroT ⟫
  binCong complexMul (Protop.Proof.refl z) (complexPowZero z) ⟫
  complexPoly1 z (.mul (.atom 0) .one) (.atom 0) rfl

def complexPowAdd {Γ : Ob} (z : Γ ⟶ ℂ) (m n : Γ ⟶ Ob.nat) :
    complexPow z (m +ₙ n) ≅ (complexPow z m *ℂ complexPow z n) :=
  ringPowAddGen complexRingOps rfl rfl z m n

def complexPowMul {Γ : Ob} (z : Γ ⟶ ℂ) (m n : Γ ⟶ Ob.nat) :
    complexPow z (m *ₙ n) ≅ complexPow (complexPow z m) n :=
  ringPowMulGen complexRingOps rfl rfl z m n

def complexPowConj {Γ : Ob} (z : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) :
    complexConjT (complexPow z n) ≅ complexPow (complexConjT z) n := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := Γ)
  let z1 : (Γ ×ₜ Ob.nat) ⟶ ℂ := z ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := complexConjT (complexPow z1 Mor.snd) =ₜ complexPow (complexConjT z1) Mor.snd
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hz1 : (z1 ∘ σ) ≅ z := Protop.Proof.ass z Mor.fst σ ⟫ Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId z
    let pL := Protop.Proof.ass complexConj _ σ ⟫ Proof.compCongR complexConj (complexPowSubst σ z1 Mor.snd ⟫ complexPowCong hz1 (Protop.Proof.pair2 _ _) ⟫ complexPowZero z) ⟫ complexConjOne
    let pR := complexPowSubst σ (complexConjT z1) Mor.snd ⟫ complexPowCong (Protop.Proof.ass complexConj z1 σ ⟫ Proof.compCongR complexConj hz1) (Protop.Proof.pair2 _ _) ⟫ complexPowZero (complexConjT z)
    entailsOfValid θ (validCong (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (eqRefl complexOneT))
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σ := Mor.id (X := Γ) ×ₘ Mor.suc
    let hz1 : (z1 ∘ σ) ≅ z1 := Protop.Proof.ass z Mor.fst σ ⟫ Proof.compCongR z (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hn := Proof.sndProdMap (Mor.id (X := Γ)) Mor.suc
    let pL := Protop.Proof.ass complexConj _ σ ⟫ Proof.compCongR complexConj (complexPowSubst σ z1 Mor.snd ⟫ complexPowCong hz1 hn ⟫ complexPowSuc z1 Mor.snd) ⟫ complexConjMul z1 (complexPow z1 Mor.snd)
    let pR := complexPowSubst σ (complexConjT z1) Mor.snd ⟫ complexPowCong (Protop.Proof.ass complexConj z1 σ ⟫ Proof.compCongR complexConj hz1) hn ⟫ complexPowSuc (complexConjT z1) Mor.snd
    let eqSub := eqSubstMap σ _ _ ⟫ eqCongTerm pL pR
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqSub)
      (eqBinCong complexMul (eqReflEntails _ (complexConjT z1)) (andElim2 _ φ))
  let σA := Mor.pair Mor.id n
  let hzA : (z1 ∘ σA) ≅ z := Protop.Proof.ass z Mor.fst σA ⟫ Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId z
  let eqA := eqSubstMap σA _ _ ⟫
    eqCongTerm (Protop.Proof.ass complexConj _ σA ⟫ Proof.compCongR complexConj (complexPowSubst σA z1 Mor.snd ⟫ complexPowCong hzA (Protop.Proof.pair2 _ _)))
      (complexPowSubst σA (complexConjT z1) Mor.snd ⟫ complexPowCong (Protop.Proof.ass complexConj z1 σA ⟫ Proof.compCongR complexConj hzA) (Protop.Proof.pair2 _ _))
  proofOfEq (validOfTtEntails (entailsCong (Protop.Proof.refl θ) eqA (natIndAt φ hz hs n))))
  (by exact proofOfEq_extEq _ rfl)

theorem complexPowLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → z.isPure = Bool.true → n.isPure = Bool.true → (complexPowSubst σ z n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} {n₁ n₂ : Γ ⟶ Ob.nat} {hz : z₁ ≅ z₂} {hn : n₁ ≅ n₂},
      hz.isPure = Bool.true → hn.isPure = Bool.true → (complexPowCong hz hn).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, Γ.isPure = Bool.true → z.isPure = Bool.true →
      (complexPowZero z).isPure = Bool.true ∧ (complexPowOne z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat},
      z.isPure = Bool.true → n.isPure = Bool.true →
      (complexPowSuc z n).isPure = Bool.true ∧ (complexPowConj z n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {m n : Γ ⟶ Ob.nat},
      z.isPure = Bool.true → m.isPure = Bool.true → n.isPure = Bool.true →
      (complexPowAdd z m n).isPure = Bool.true ∧ (complexPowMul z m n).isPure = Bool.true) := by
  have ⟨hZ, hS, hAM⟩ := ringPowHelpers_isPure (ops := complexRingOps) (hR := rfl) (hComm := rfl) complexOb_isPure complexRingOps_isPure
  have _ := complexPowMor_isPure; have ⟨_, _, _, hConj⟩ := complexOps_isPure
  have ⟨_, _, hCO, _⟩ := complexConstEmbed_isPure
  have ⟨hC, _, _, hAlg⟩ := complexAlgebraLaws_isPure
  have ⟨hP1, _⟩ := complexPoly_isPure; have _ := @natNumSuc_cong_isPure
  have _ := @natIndAt_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := complexOb_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ z n hσ hz hn; prove_pure
  · intro Γ z₁ z₂ n₁ n₂ hz hn h1 h2; prove_pure
  · intro Γ z hΓ hz; exact ⟨hZ hΓ hz, by prove_pure⟩
  · intro Γ z n hz hn
    refine ⟨hS hz hn, ?_⟩
    have ⟨_, _, hConjO, _⟩ := hC (Ob.dom_isPure_of_mor hz)
    have hZ1 : (z ∘ Mor.fst (X := Γ) (Y := Ob.nat)).isPure = Bool.true := by prove_pure
    have hPows : (complexPow (z ∘ Mor.fst) Mor.snd).isPure = Bool.true := by prove_pure
    have ⟨_, _, _, _, hCM, _, _⟩ := hAlg hZ1 hPows
    dsimp only [complexPowConj]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · intro Γ z m n hz hm hn; exact hAM hz hm hn

theorem complexPowSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPowSubst σ z n).isPure = Bool.true :=
  complexPowLaws_isPure.1 hσ hz hn

theorem complexPowCong_isPure {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} {n₁ n₂ : Γ ⟶ Ob.nat} {hz : z₁ ≅ z₂} {hn : n₁ ≅ n₂}
    (hhz : hz.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (complexPowCong hz hn).isPure = Bool.true :=
  complexPowLaws_isPure.2.1 hhz hhn

theorem complexPowZero_isPure {Γ : Ob} {z : Γ ⟶ ℂ}
    (hΓ : Γ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexPowZero z).isPure = Bool.true :=
  (complexPowLaws_isPure.2.2.1 hΓ hz).1

theorem complexPowOne_isPure {Γ : Ob} {z : Γ ⟶ ℂ}
    (hΓ : Γ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexPowOne z).isPure = Bool.true :=
  (complexPowLaws_isPure.2.2.1 hΓ hz).2

theorem complexPowSuc_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat}
    (hz : z.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexPowSuc z n).isPure = Bool.true :=
  (complexPowLaws_isPure.2.2.2.1 hz hn).1

-- ============================================================
-- 3. Squared Modulus, Modulus, Cauchy–Schwarz & Triangle Inequality
-- ============================================================

/-- Squared modulus `|a + bi|² := a² + b²` on `ℂ`. -/
def complexNormSqMor : ℂ ⟶ ℝ_C := Mor.delayOther (fun () =>
  (Mor.fst (X := ℝ_C) (Y := ℝ_C) *c Mor.fst) +c (Mor.snd *c Mor.snd))
  (by dsimp only [realCAddT]; exact Mor.comp_shape_other _ _ (by dsimp only [realCAdd]; exact Mor.delayOther_shape _ _))

theorem complexNormSqMor_isPure : complexNormSqMor.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  prove_pure

def complexNormSq {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℝ_C := complexNormSqMor ∘ z

theorem complexNormSq_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexNormSq z).isPure = Bool.true := by
  have _ := complexNormSqMor_isPure; prove_pure

def complexNormSqSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) :
    (complexNormSq z ∘ σ) ≅ complexNormSq (z ∘ σ) :=
  Protop.Proof.ass complexNormSqMor z σ

theorem complexNormSqSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z : Γ ⟶ ℂ}
    (hσ : σ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexNormSqSubst σ z).isPure = Bool.true := by
  have _ := complexNormSqMor_isPure; prove_pure

def complexNormSqCong {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} (h : z₁ ≅ z₂) :
    complexNormSq z₁ ≅ complexNormSq z₂ :=
  Proof.compCongR complexNormSqMor h

theorem complexNormSqCong_isPure {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} {h : z₁ ≅ z₂}
    (hh : h.isPure = Bool.true) : (complexNormSqCong h).isPure = Bool.true := by
  have _ := complexNormSqMor_isPure; prove_pure

def complexNormSqDef_cong {Γ : Ob} (z : Γ ⟶ ℂ) :
    complexNormSq z ≅ ((complexRe z *c complexRe z) +c (complexIm z *c complexIm z)) :=
  binComp realCAdd z (Mor.fst *c Mor.fst) (Mor.snd *c Mor.snd) ⟫
  binCong realCAdd (binComp realCMul z Mor.fst Mor.fst) (binComp realCMul z Mor.snd Mor.snd)

theorem complexNormSqDef_cong_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexNormSqDef_cong z).isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  prove_pure

/-- Modulus `|z| := √(a² + b²)` on `ℂ`. -/
def complexAbsMor : ℂ ⟶ ℝ_C := Mor.delayOther (fun () =>
  realCSqrt ∘ complexNormSqMor)
  (Mor.comp_shape_other _ _ (by dsimp only [realCSqrt]; exact Mor.delayOther_shape _ _))

theorem complexAbsMor_isPure : complexAbsMor.isPure = Bool.true := by
  have _ := realCSqrt_isPure; have _ := complexNormSqMor_isPure; prove_pure

def complexAbs {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℝ_C := complexAbsMor ∘ z

theorem complexAbs_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexAbs z).isPure = Bool.true := by
  have _ := complexAbsMor_isPure; prove_pure

def complexAbsSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) :
    (complexAbs z ∘ σ) ≅ complexAbs (z ∘ σ) :=
  Protop.Proof.ass complexAbsMor z σ

theorem complexAbsSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z : Γ ⟶ ℂ}
    (hσ : σ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexAbsSubst σ z).isPure = Bool.true := by
  have _ := complexAbsMor_isPure; prove_pure

def complexAbsCong {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} (h : z₁ ≅ z₂) :
    complexAbs z₁ ≅ complexAbs z₂ :=
  Proof.compCongR complexAbsMor h

theorem complexAbsCong_isPure {Γ : Ob} {z₁ z₂ : Γ ⟶ ℂ} {h : z₁ ≅ z₂}
    (hh : h.isPure = Bool.true) : (complexAbsCong h).isPure = Bool.true := by
  have _ := complexAbsMor_isPure; prove_pure

def complexAbsDef_cong {Γ : Ob} (z : Γ ⟶ ℂ) :
    complexAbs z ≅ realCSqrtT (complexNormSq z) :=
  Protop.Proof.ass realCSqrt complexNormSqMor z

theorem complexAbsDef_cong_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexAbsDef_cong z).isPure = Bool.true := by
  have _ := realCSqrt_isPure; have _ := complexNormSqMor_isPure; prove_pure

def complexNormSqNonneg {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (realCZeroT ≤c complexNormSq z) :=
  let a := complexRe z; let b := complexIm z
  let eqZ : (realCZeroT +c realCZeroT) ≅ realCZeroT :=
    realCPoly1 a (.add .zero .zero) .zero rfl
  predCong (realCLeCong eqZ (Protop.Proof.sym (complexNormSqDef_cong z)))
    (realCAddLeMono (rCSqNonneg θ a) (rCSqNonneg θ b))

theorem complexNormSqNonneg_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexNormSqNonneg θ z).isPure = Bool.true := by
  have _ := hθ; have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := realCLeOp_isPure
  prove_pure

def complexAbsNonneg {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (realCZeroT ≤c complexAbs z) :=
  predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym (complexAbsDef_cong z)))
    (realCSqrtNonneg θ (complexNormSq z))

theorem complexAbsNonneg_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexAbsNonneg θ z).isPure = Bool.true := by
  have _ := hθ; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure; have _ := realCOb_isPure
  prove_pure

def complexAbsSq {Γ : Ob} {θ : Pred Γ} (z : Γ ⟶ ℂ) :
    θ ⊢ₜ ((complexAbs z *c complexAbs z) =ₜ complexNormSq z) :=
  predCong
    (eqCongTerm (Protop.Proof.sym (binCong realCMul (complexAbsDef_cong z) (complexAbsDef_cong z)))
      (Protop.Proof.refl _))
    (rCSqrtSq (complexNormSqNonneg θ z))

theorem complexAbsSq_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexAbsSq (θ := θ) z).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := realCMul_isPure; have _ := realCOb_isPure
  prove_pure

def complexMulConj {Γ : Ob} (z : Γ ⟶ ℂ) :
    (z *ℂ complexConjT z) ≅ complexOfReal (complexNormSq z) := Protop.Proof.delayFalse (fun () =>
  let a := complexRe z; let b := complexIm z
  let hRe1 := complexReMul z (complexConjT z) ⟫
    binCong realCAdd (binCong realCMul (Protop.Proof.refl a) (complexReConj z))
      (Proof.compCongR realCNeg (binCong realCMul (Protop.Proof.refl b) (complexImConj z)))
  let hRe2 := realCPoly2 a b (.sub (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.neg (.atom 1))))
    (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl
  let hRe3 := complexReOfReal (complexNormSq z) ⟫ complexNormSqDef_cong z
  let hIm := complexImMul z (complexConjT z) ⟫
    binCong realCAdd (binCong realCMul (Protop.Proof.refl a) (complexImConj z))
      (binCong realCMul (Protop.Proof.refl b) (complexReConj z)) ⟫
    realCPoly2 a b (.add (.mul (.atom 0) (.neg (.atom 1))) (.mul (.atom 1) (.atom 0))) .zero rfl ⟫
    Protop.Proof.sym (complexImOfReal (complexNormSq z))
  complexProofOfReImMid hRe1 hRe2 hRe3 hIm)
  (by exact complexProofOfReImMid_extEq rfl)

theorem complexMulConj_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexMulConj z).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hOR, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, hC⟩ := complexOps_isPure
  have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure
  dsimp only [complexMulConj, complexProofOfReImMid]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexNormSqZero {Γ : Ob} : complexNormSq (complexZeroT (Γ := Γ)) ≅ realCZeroT :=
  complexNormSqDef_cong complexZeroT ⟫
  binCong realCAdd (binCong realCMul complexReZero complexReZero) (binCong realCMul complexImZero complexImZero) ⟫
  realCPoly1 (realCZeroT (Γ := Γ)) (.add (.mul .zero .zero) (.mul .zero .zero)) .zero rfl

def complexNormSqOne {Γ : Ob} : complexNormSq (complexOneT (Γ := Γ)) ≅ realCOneT :=
  complexNormSqDef_cong complexOneT ⟫
  binCong realCAdd (binCong realCMul complexReOne complexReOne) (binCong realCMul complexImOne complexImOne) ⟫
  realCPoly1 (realCOneT (Γ := Γ)) (.add (.mul .one .one) (.mul .zero .zero)) .one rfl

def complexNormSqI {Γ : Ob} : complexNormSq (complexIT (Γ := Γ)) ≅ realCOneT :=
  complexNormSqDef_cong complexIT ⟫
  binCong realCAdd (binCong realCMul complexReI complexReI) (binCong realCMul complexImI complexImI) ⟫
  realCPoly1 (realCOneT (Γ := Γ)) (.add (.mul .zero .zero) (.mul .one .one)) .one rfl

def complexNormSqNeg {Γ : Ob} (z : Γ ⟶ ℂ) : complexNormSq (complexNegT z) ≅ complexNormSq z :=
  let a := complexRe z; let b := complexIm z
  complexNormSqDef_cong (complexNegT z) ⟫
  binCong realCAdd (binCong realCMul (complexReNeg z) (complexReNeg z)) (binCong realCMul (complexImNeg z) (complexImNeg z)) ⟫
  realCPoly2 a b (.add (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.neg (.atom 1)) (.neg (.atom 1))))
    (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫
  Protop.Proof.sym (complexNormSqDef_cong z)

def complexNormSqConj {Γ : Ob} (z : Γ ⟶ ℂ) : complexNormSq (complexConjT z) ≅ complexNormSq z :=
  let a := complexRe z; let b := complexIm z
  complexNormSqDef_cong (complexConjT z) ⟫
  binCong realCAdd (binCong realCMul (complexReConj z) (complexReConj z)) (binCong realCMul (complexImConj z) (complexImConj z)) ⟫
  realCPoly2 a b (.add (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 1)) (.neg (.atom 1))))
    (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫
  Protop.Proof.sym (complexNormSqDef_cong z)

def complexNormSqOfReal {Γ : Ob} (x : Γ ⟶ ℝ_C) : complexNormSq (complexOfReal x) ≅ (x *c x) :=
  complexNormSqDef_cong (complexOfReal x) ⟫
  binCong realCAdd (binCong realCMul (complexReOfReal x) (complexReOfReal x)) (binCong realCMul (complexImOfReal x) (complexImOfReal x)) ⟫
  realCPoly1 x (.add (.mul (.atom 0) (.atom 0)) (.mul .zero .zero)) (.mul (.atom 0) (.atom 0)) rfl

def complexNormSqScaleReal {Γ : Ob} (c : Γ ⟶ ℝ_C) (z : Γ ⟶ ℂ) :
    complexNormSq (complexScaleRealT c z) ≅ ((c *c c) *c complexNormSq z) :=
  let a := complexRe z; let b := complexIm z
  complexNormSqDef_cong (complexScaleRealT c z) ⟫
  binCong realCAdd (binCong realCMul (complexReScaleReal c z) (complexReScaleReal c z))
    (binCong realCMul (complexImScaleReal c z) (complexImScaleReal c z)) ⟫
  realCPoly3 c a b
    (.add (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 0) (.atom 2))))
    (.mul (.mul (.atom 0) (.atom 0)) (.add (.mul (.atom 1) (.atom 1)) (.mul (.atom 2) (.atom 2)))) rfl ⟫
  binCong realCMul (Protop.Proof.refl _) (Protop.Proof.sym (complexNormSqDef_cong z))

def complexNormSqMul {Γ : Ob} (z w : Γ ⟶ ℂ) :
    complexNormSq (z *ℂ w) ≅ (complexNormSq z *c complexNormSq w) := Protop.Proof.delayFalse (fun () =>
  let a₁ := complexRe z; let b₁ := complexIm z; let a₂ := complexRe w; let b₂ := complexIm w
  let p1 := complexNormSqDef_cong (z *ℂ w) ⟫
    binCong realCAdd (binCong realCMul (complexReMul z w) (complexReMul z w))
      (binCong realCMul (complexImMul z w) (complexImMul z w))
  let p2 := realCPoly4 a₁ b₁ a₂ b₂
    (.add (.mul (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
                (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))))
          (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))
                (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))))
    (.mul (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
          (.add (.mul (.atom 2) (.atom 2)) (.mul (.atom 3) (.atom 3)))) rfl
  let p3 := Protop.Proof.sym (binCong realCMul (complexNormSqDef_cong z) (complexNormSqDef_cong w))
  transMid p1 p2 p3)
  (by exact transMid_extEq rfl rfl)

theorem complexNormSqLaws_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true →
      (complexNormSqZero (Γ := Γ)).isPure = Bool.true ∧
      (complexNormSqOne (Γ := Γ)).isPure = Bool.true ∧
      (complexNormSqI (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, z.isPure = Bool.true →
      (complexNormSqNeg z).isPure = Bool.true ∧ (complexNormSqConj z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C}, x.isPure = Bool.true →
      (complexNormSqOfReal x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}, c.isPure = Bool.true → z.isPure = Bool.true →
      (complexNormSqScaleReal c z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z w : Γ ⟶ ℂ}, z.isPure = Bool.true → w.isPure = Bool.true →
      (complexNormSqMul z w).isPure = Bool.true) := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hOR, hZ, hO, hI, hS⟩ := complexConstEmbed_isPure
  have ⟨hN, hA, hM, hC⟩ := complexOps_isPure
  have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ; exact ⟨by prove_pure, by prove_pure, by prove_pure⟩
  · intro Γ z hz; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ x hx; prove_pure
  · intro Γ c z hc hz; prove_pure
  · intro Γ z w hz hw; dsimp only [complexNormSqMul, transMid]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

theorem complexNormSqZero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexNormSqZero (Γ := Γ)).isPure = Bool.true :=
  (complexNormSqLaws_isPure.1 hΓ).1

theorem complexNormSqOne_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexNormSqOne (Γ := Γ)).isPure = Bool.true :=
  (complexNormSqLaws_isPure.1 hΓ).2.1

theorem complexNormSqI_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexNormSqI (Γ := Γ)).isPure = Bool.true :=
  (complexNormSqLaws_isPure.1 hΓ).2.2

theorem complexNormSqNeg_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexNormSqNeg z).isPure = Bool.true :=
  (complexNormSqLaws_isPure.2.1 hz).1

theorem complexNormSqConj_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexNormSqConj z).isPure = Bool.true :=
  (complexNormSqLaws_isPure.2.1 hz).2

theorem complexNormSqOfReal_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (complexNormSqOfReal x).isPure = Bool.true :=
  complexNormSqLaws_isPure.2.2.1 hx

theorem complexNormSqScaleReal_isPure {Γ : Ob} {c : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}
    (hc : c.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexNormSqScaleReal c z).isPure = Bool.true :=
  complexNormSqLaws_isPure.2.2.2.1 hc hz

theorem complexNormSqMul_isPure {Γ : Ob} {z w : Γ ⟶ ℂ}
    (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexNormSqMul z w).isPure = Bool.true :=
  complexNormSqLaws_isPure.2.2.2.2 hz hw

def complexAbsZero {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (complexAbs complexZeroT =ₜ realCZeroT) :=
  let h0 : θ ⊢ₜ (realCSqrtT realCZeroT =ₜ realCZeroT) := rCSqrtZeroOfNonpos (realCLeRefl θ realCZeroT)
  eqTrans (entailsOfValid θ (eqOfProof (complexAbsDef_cong complexZeroT ⟫ Proof.compCongR realCSqrt complexNormSqZero))) h0

def complexAbsOne {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (complexAbs complexOneT =ₜ realCOneT) :=
  let h1 : θ ⊢ₜ (realCOneT =ₜ realCSqrtT (complexNormSq complexOneT)) :=
    rCSqrtUnique (realCLeOfLt (realCZeroLtOne θ))
      (entailsOfValid θ (eqOfProof (realCPoly1 (realCOneT (Γ := Γ)) (.mul .one .one) .one rfl ⟫ Protop.Proof.sym complexNormSqOne)))
  eqTrans (entailsOfValid θ (eqOfProof (complexAbsDef_cong complexOneT))) (eqSymm h1)

def complexAbsI {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (complexAbs complexIT =ₜ realCOneT) :=
  let h1 : θ ⊢ₜ (realCOneT =ₜ realCSqrtT (complexNormSq complexIT)) :=
    rCSqrtUnique (realCLeOfLt (realCZeroLtOne θ))
      (entailsOfValid θ (eqOfProof (realCPoly1 (realCOneT (Γ := Γ)) (.mul .one .one) .one rfl ⟫ Protop.Proof.sym complexNormSqI)))
  eqTrans (entailsOfValid θ (eqOfProof (complexAbsDef_cong complexIT))) (eqSymm h1)

def complexAbsNeg {Γ : Ob} (z : Γ ⟶ ℂ) : complexAbs (complexNegT z) ≅ complexAbs z :=
  complexAbsDef_cong (complexNegT z) ⟫ Proof.compCongR realCSqrt (complexNormSqNeg z) ⟫ Protop.Proof.sym (complexAbsDef_cong z)

def complexAbsConj {Γ : Ob} (z : Γ ⟶ ℂ) : complexAbs (complexConjT z) ≅ complexAbs z :=
  complexAbsDef_cong (complexConjT z) ⟫ Proof.compCongR realCSqrt (complexNormSqConj z) ⟫ Protop.Proof.sym (complexAbsDef_cong z)

def complexAbsOfRealNonneg {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) :
    θ ⊢ₜ (complexAbs (complexOfReal x) =ₜ x) :=
  let hUq : θ ⊢ₜ (x =ₜ realCSqrtT (complexNormSq (complexOfReal x))) :=
    rCSqrtUnique hx (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexNormSqOfReal x))))
  eqTrans (entailsOfValid θ (eqOfProof (complexAbsDef_cong (complexOfReal x)))) (eqSymm hUq)

def complexAbsMul {Γ : Ob} (θ : Pred Γ) (z w : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexAbs (z *ℂ w) =ₜ (complexAbs z *c complexAbs w)) :=
  let hEq : θ ⊢ₜ (realCSqrtT (complexNormSq z *c complexNormSq w) =ₜ (realCSqrtT (complexNormSq z) *c realCSqrtT (complexNormSq w))) :=
    rCSqrtMul (complexNormSqNonneg θ z) (complexNormSqNonneg θ w)
  eqTrans
    (entailsOfValid θ (eqOfProof (complexAbsDef_cong (z *ℂ w) ⟫ Proof.compCongR realCSqrt (complexNormSqMul z w))))
    (eqTrans hEq (entailsOfValid θ (eqOfProof (Protop.Proof.sym (binCong realCMul (complexAbsDef_cong z) (complexAbsDef_cong w))))))

def complexAbsPow {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (complexAbs (complexPow z n) =ₜ realCPow (complexAbs z) n) :=
  let z1 : (Γ ×ₜ Ob.nat) ⟶ ℂ := z ∘ Mor.fst
  let φ : Pred (Γ ×ₜ Ob.nat) := complexAbs (complexPow z1 Mor.snd) =ₜ realCPow (complexAbs z1) Mor.snd
  let hz : θ ⊢ₜ (φ ∘ Mor.pair Mor.id natZeroT) :=
    let σ := Mor.pair Mor.id (natZeroT (Γ := Γ))
    let hz1 : (z1 ∘ σ) ≅ z := Protop.Proof.ass z Mor.fst σ ⟫ Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId z
    let pL := complexAbsSubst σ (complexPow z1 Mor.snd) ⟫
      complexAbsCong (complexPowSubst σ z1 Mor.snd ⟫ complexPowCong hz1 (Protop.Proof.pair2 _ _) ⟫ complexPowZero z)
    let pR := realCPowSubst σ (complexAbs z1) Mor.snd ⟫
      realCPowCong (complexAbsSubst σ z1 ⟫ complexAbsCong hz1) (Protop.Proof.pair2 _ _) ⟫
      realCPowZero (complexAbs z)
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) (complexAbsOne θ)
  let hs : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ (Mor.id (X := Γ) ×ₘ Mor.suc)) :=
    let σ := Mor.id (X := Γ) ×ₘ Mor.suc
    let ctxθ : Pred (Γ ×ₜ Ob.nat) := (θ ∘ Mor.fst) ∧ₜ φ
    let hz1 : (z1 ∘ σ) ≅ z1 := Protop.Proof.ass z Mor.fst σ ⟫ Proof.compCongR z (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
    let hn := Proof.sndProdMap (Mor.id (X := Γ)) Mor.suc
    let pL := complexAbsSubst σ (complexPow z1 Mor.snd) ⟫
      complexAbsCong (complexPowSubst σ z1 Mor.snd ⟫ complexPowCong hz1 hn ⟫ complexPowSuc z1 Mor.snd)
    let pR := realCPowSubst σ (complexAbs z1) Mor.snd ⟫
      realCPowCong (complexAbsSubst σ z1 ⟫ complexAbsCong hz1) hn ⟫
      realCPowSuc (complexAbs z1) Mor.snd
    let hMul := eqTrans (complexAbsMul ctxθ z1 (complexPow z1 Mor.snd))
      (eqBinCong realCMul (eqReflEntails ctxθ (complexAbs z1)) (andElim2 _ φ))
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (eqSubstMap σ _ _ ⟫ eqCongTerm pL pR)) hMul
  let σA := Mor.pair Mor.id n
  let hzA : (z1 ∘ σA) ≅ z := Protop.Proof.ass z Mor.fst σA ⟫ Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId z
  let eqA := eqSubstMap σA _ _ ⟫
    eqCongTerm (complexAbsSubst σA (complexPow z1 Mor.snd) ⟫ complexAbsCong (complexPowSubst σA z1 Mor.snd ⟫ complexPowCong hzA (Protop.Proof.pair2 _ _)))
      (realCPowSubst σA (complexAbs z1) Mor.snd ⟫ realCPowCong (complexAbsSubst σA z1 ⟫ complexAbsCong hzA) (Protop.Proof.pair2 _ _))
  entailsCong (Protop.Proof.refl θ) eqA (natIndAt φ hz hs n)

theorem complexAbsZero_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (complexAbsZero θ).isPure = Bool.true := by
  have _ := hθ; have _ := realCSqrt_isPure; have _ := realCZeroUniv_isPure; prove_pure

theorem complexAbsOne_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (complexAbsOne θ).isPure = Bool.true := by
  have _ := hθ; have _ := realCSqrt_isPure; have _ := realCOneUniv_isPure; have _ := realCMul_isPure
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  prove_pure

theorem complexAbsI_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (complexAbsI θ).isPure = Bool.true := by
  have _ := hθ; have _ := realCSqrt_isPure; have _ := realCOneUniv_isPure; have _ := realCMul_isPure
  have ⟨_, _, _, hI, _⟩ := complexConstEmbed_isPure
  prove_pure

theorem complexAbsNeg_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexAbsNeg z).isPure = Bool.true := by
  have _ := realCSqrt_isPure; have ⟨hN, _, _, _⟩ := complexOps_isPure; prove_pure

theorem complexAbsConj_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexAbsConj z).isPure = Bool.true := by
  have _ := realCSqrt_isPure; have ⟨_, _, _, hC⟩ := complexOps_isPure; prove_pure

theorem complexAbsOfRealNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT ≤c x)} (hhx : hx.isPure = Bool.true) :
    (complexAbsOfRealNonneg hx).isPure = Bool.true := by
  have _ := hhx
  have _ := entails_ant_isPure hhx
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhx))
  have ⟨hOR, _, _, _, _⟩ := complexConstEmbed_isPure
  prove_pure

theorem complexAbsMul_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexAbsMul θ z w).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := hw
  have _ := realCSqrt_isPure; have _ := realCMul_isPure; have _ := realCOb_isPure
  prove_pure

theorem complexAbsPow_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (complexAbsPow θ z n).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := hn; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCMul_isPure; have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := realCPowMor_isPure; have _ := complexPowMor_isPure
  prove_pure

theorem complexAbsLaws_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ}, θ.isPure = Bool.true →
      (complexAbsZero θ).isPure = Bool.true ∧ (complexAbsOne θ).isPure = Bool.true ∧ (complexAbsI θ).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, z.isPure = Bool.true →
      (complexAbsNeg z).isPure = Bool.true ∧ (complexAbsConj z).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)},
      hx.isPure = Bool.true → (complexAbsOfRealNonneg hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}, θ.isPure = Bool.true → z.isPure = Bool.true → w.isPure = Bool.true →
      (complexAbsMul θ z w).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {n : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → z.isPure = Bool.true → n.isPure = Bool.true →
      (complexAbsPow θ z n).isPure = Bool.true) :=
  ⟨fun hθ => ⟨complexAbsZero_isPure hθ, complexAbsOne_isPure hθ, complexAbsI_isPure hθ⟩,
   fun hz => ⟨complexAbsNeg_isPure hz, complexAbsConj_isPure hz⟩,
   fun hhx => complexAbsOfRealNonneg_isPure hhx,
   fun hθ hz hw => complexAbsMul_isPure hθ hz hw,
   fun hθ hz hn => complexAbsPow_isPure hθ hz hn⟩

-- Order & equality helpers on `ℝ_C`
private def realCLeOfEq {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (x =ₜ y)) : θ ⊢ₜ (x ≤c y) :=
  let P : Pred (Γ ×ₜ ℝ_C) := (x ∘ Mor.fst) ≤c Mor.snd
  let eqAt (t : Γ ⟶ ℝ_C) : (P ∘ Mor.pair Mor.id t) ≅ (x ≤c t) :=
    realCLeSubst _ _ _ ⟫
    realCLeCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
      (Protop.Proof.pair2 _ _)
  entailsCong (Protop.Proof.refl θ) (eqAt y)
    (eqSubstPred P h (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (eqAt x)) (realCLeRefl θ x)))

private theorem realCLeOfEq_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (x =ₜ y)} (hh : h.isPure = Bool.true) :
    (realCLeOfEq h).isPure = Bool.true := by
  have _ := hh; have _ := realCOb_isPure; have _ := realCLeOp_isPure
  have _ := entails_ant_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))
  dsimp only [realCLeOfEq]; prove_pure

private def realCLeEqR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a ≤c b)) (hbc : θ ⊢ₜ (b =ₜ c)) : θ ⊢ₜ (a ≤c c) :=
  realCLeTrans hab (realCLeOfEq hbc)

private theorem realCLeEqR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a ≤c b)} {hbc : θ ⊢ₜ (b =ₜ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (realCLeEqR hab hbc).isPure = Bool.true := by
  have _ := h1; have _ := h2; prove_pure

private def realCLeEqL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a =ₜ b)) (hbc : θ ⊢ₜ (b ≤c c)) : θ ⊢ₜ (a ≤c c) :=
  realCLeTrans (realCLeOfEq hab) hbc

private theorem realCLeEqL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a =ₜ b)} {hbc : θ ⊢ₜ (b ≤c c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (realCLeEqL hab hbc).isPure = Bool.true := by
  have _ := h1; have _ := h2; prove_pure

private def realCLtEqR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a <c b)) (hbc : θ ⊢ₜ (b =ₜ c)) : θ ⊢ₜ (a <c c) :=
  realCLtOfLtOfLe hab (realCLeOfEq hbc)

private theorem realCLtEqR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a <c b)} {hbc : θ ⊢ₜ (b =ₜ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (realCLtEqR hab hbc).isPure = Bool.true := by
  have _ := h1; have _ := h2; prove_pure

private def realCLtEqL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a =ₜ b)) (hbc : θ ⊢ₜ (b <c c)) : θ ⊢ₜ (a <c c) :=
  realCLtOfLeOfLt (realCLeOfEq hab) hbc

private theorem realCLtEqL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a =ₜ b)} {hbc : θ ⊢ₜ (b <c c)}
    (h1 : hab.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (realCLtEqL hab hbc).isPure = Bool.true := by
  have _ := h1; have _ := h2; prove_pure

-- Case-free square-root comparison bound & coordinate bounds
def realCLeOfSqLeNonneg {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hy : θ ⊢ₜ (realCZeroT ≤c y)) (hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))) :
    θ ⊢ₜ (x ≤c y) :=
  let hNeg : θ ⊢ₜ (¬ₜ (y <c x)) :=
    notIntro (realCLtIrrefl (realCLtOfLtOfLe
      (rCSqLtOfLt (entailsTrans (andElim1 _ _) hy) (andElim2 _ _))
      (entailsTrans (andElim1 _ _) hsq)))
  realCLeOfNotLt hNeg

theorem realCLeOfSqLeNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))}
    (h1 : hy.isPure = Bool.true) (h2 : hsq.isPure = Bool.true) :
    (realCLeOfSqLeNonneg hy hsq).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  prove_pure

private def realCSqLeAbsSq {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℝ_C) :
    θ ⊢ₜ ((a *c a) ≤c ((a *c a) +c (b *c b))) :=
  let hSum := realCAddLeMono (realCLeRefl θ (a *c a)) (rCSqNonneg θ b)
  predCong (realCLeCong (realCPoly1 a (.add (.mul (.atom 0) (.atom 0)) .zero) (.mul (.atom 0) (.atom 0)) rfl) (Protop.Proof.refl _)) hSum

private theorem realCSqLeAbsSq_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCSqLeAbsSq θ a b).isPure = Bool.true := by
  have _ := hθ; have _ := ha; have _ := hb
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCLeOp_isPure
  prove_pure

private def realCLeAbsOfLeNormSq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}
    (hx : θ ⊢ₜ ((x *c x) ≤c complexNormSq z)) : θ ⊢ₜ (x ≤c complexAbs z) :=
  realCLeOfSqLeNonneg (complexAbsNonneg θ z) (realCLeEqR hx (eqSymm (complexAbsSq (θ := θ) z)))

private theorem realCLeAbsOfLeNormSq_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {z : Γ ⟶ ℂ}
    {hx : θ ⊢ₜ ((x *c x) ≤c complexNormSq z)} (hhx : hx.isPure = Bool.true) :
    (realCLeAbsOfLeNormSq hx).isPure = Bool.true := by
  have _ := hhx
  have _ := entails_ant_isPure hhx
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhx))))
  have _ := Mor.comp_rhs_isPure (Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhx)))
  prove_pure

def complexReLeAbs {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexRe z ≤c complexAbs z) :=
  realCLeAbsOfLeNormSq
    (predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym (complexNormSqDef_cong z)))
      (realCSqLeAbsSq θ (complexRe z) (complexIm z)))

def complexNegReLeAbs {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (realCNegT (complexRe z) ≤c complexAbs z) :=
  let a := complexRe z
  realCLeAbsOfLeNormSq
    (predCong (realCLeCong
      (realCPoly1 a (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl)
      (Protop.Proof.sym (complexNormSqDef_cong z)))
      (realCSqLeAbsSq θ a (complexIm z)))

def complexImLeAbs {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexIm z ≤c complexAbs z) :=
  let a := complexRe z; let b := complexIm z
  realCLeAbsOfLeNormSq
    (predCong (realCLeCong (Protop.Proof.refl _)
      (realCPoly2 a b (.add (.mul (.atom 1) (.atom 1)) (.mul (.atom 0) (.atom 0)))
        (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫ Protop.Proof.sym (complexNormSqDef_cong z)))
      (realCSqLeAbsSq θ b a))

def complexNegImLeAbs {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) :
    θ ⊢ₜ (realCNegT (complexIm z) ≤c complexAbs z) :=
  let a := complexRe z; let b := complexIm z
  realCLeAbsOfLeNormSq
    (predCong (realCLeCong
      (realCPoly1 b (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl)
      (realCPoly2 a b (.add (.mul (.atom 1) (.atom 1)) (.mul (.atom 0) (.atom 0)))
        (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫ Protop.Proof.sym (complexNormSqDef_cong z)))
      (realCSqLeAbsSq θ b a))

theorem complexCoordAbsBounds_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexReLeAbs θ z).isPure = Bool.true ∧ (complexNegReLeAbs θ z).isPure = Bool.true ∧
    (complexImLeAbs θ z).isPure = Bool.true ∧ (complexNegImLeAbs θ z).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

theorem complexReLeAbs_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexReLeAbs θ z).isPure = Bool.true :=
  (complexCoordAbsBounds_isPure hθ hz).1

theorem complexNegReLeAbs_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexNegReLeAbs θ z).isPure = Bool.true :=
  (complexCoordAbsBounds_isPure hθ hz).2.1

theorem complexImLeAbs_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexImLeAbs θ z).isPure = Bool.true :=
  (complexCoordAbsBounds_isPure hθ hz).2.2.1

theorem complexNegImLeAbs_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (complexNegImLeAbs θ z).isPure = Bool.true :=
  (complexCoordAbsBounds_isPure hθ hz).2.2.2

def complexCauchySchwarz {Γ : Ob} (θ : Pred Γ) (z w : Γ ⟶ ℂ) :
    θ ⊢ₜ (((complexRe z *c complexRe w) +c (complexIm z *c complexIm w)) ≤c (complexAbs z *c complexAbs w)) :=
  let a₁ := complexRe z; let b₁ := complexIm z; let a₂ := complexRe w; let b₂ := complexIm w
  let dot := (a₁ *c a₂) +c (b₁ *c b₂)
  let cross := (a₁ *c b₂) -c (b₁ *c a₂)
  let eqLagrange : ((dot *c dot) +c (cross *c cross)) ≅ (complexNormSq z *c complexNormSq w) :=
    realCPoly4 a₁ b₁ a₂ b₂
      (.add (.mul (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
                  (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))))
            (.mul (.sub (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))
                  (.sub (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))))
      (.mul (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
            (.add (.mul (.atom 2) (.atom 2)) (.mul (.atom 3) (.atom 3)))) rfl ⟫
    Protop.Proof.sym (binCong realCMul (complexNormSqDef_cong z) (complexNormSqDef_cong w))
  let hLeNorm : θ ⊢ₜ ((dot *c dot) ≤c (complexNormSq z *c complexNormSq w)) :=
    predCong (realCLeCong (Protop.Proof.refl _) eqLagrange) (realCSqLeAbsSq θ dot cross)
  let hNormSqAbs : θ ⊢ₜ ((complexNormSq z *c complexNormSq w) =ₜ ((complexAbs z *c complexAbs w) *c (complexAbs z *c complexAbs w))) :=
    eqTrans (eqBinCong realCMul (eqSymm (complexAbsSq (θ := θ) z)) (eqSymm (complexAbsSq (θ := θ) w)))
      (entailsOfValid θ (eqOfProof (realCPoly2 (complexAbs z) (complexAbs w)
        (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl)))
  let hAbsProdNN : θ ⊢ₜ (realCZeroT ≤c (complexAbs z *c complexAbs w)) :=
    rCMulNonneg (complexAbsNonneg θ z) (complexAbsNonneg θ w)
  realCLeOfSqLeNonneg hAbsProdNN (realCLeEqR hLeNorm hNormSqAbs)

theorem complexCauchySchwarz_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexCauchySchwarz θ z w).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := hw; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  prove_pure

def complexAbsAddLe {Γ : Ob} (θ : Pred Γ) (z w : Γ ⟶ ℂ) :
    θ ⊢ₜ (complexAbs (z +ℂ w) ≤c (complexAbs z +c complexAbs w)) :=
  let a₁ := complexRe z; let b₁ := complexIm z; let a₂ := complexRe w; let b₂ := complexIm w
  let dot := (a₁ *c a₂) +c (b₁ *c b₂)
  let az := complexAbs z; let aw := complexAbs w
  let eqSumNorm : complexNormSq (z +ℂ w) ≅ ((complexNormSq z +c (dot +c dot)) +c complexNormSq w) :=
    complexNormSqDef_cong (z +ℂ w) ⟫
    binCong realCAdd (binCong realCMul (complexReAdd z w) (complexReAdd z w))
      (binCong realCMul (complexImAdd z w) (complexImAdd z w)) ⟫
    realCPoly4 a₁ b₁ a₂ b₂
      (.add (.mul (.add (.atom 0) (.atom 2)) (.add (.atom 0) (.atom 2)))
            (.mul (.add (.atom 1) (.atom 3)) (.add (.atom 1) (.atom 3))))
      (.add (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
                  (.add (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
                        (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))))
            (.add (.mul (.atom 2) (.atom 2)) (.mul (.atom 3) (.atom 3)))) rfl ⟫
    Protop.Proof.sym (binCong realCAdd (binCong realCAdd (complexNormSqDef_cong z) (Protop.Proof.refl _)) (complexNormSqDef_cong w))
  let hCS := complexCauchySchwarz θ z w
  let hBound : θ ⊢ₜ (((complexNormSq z +c (dot +c dot)) +c complexNormSq w) ≤c
      ((complexNormSq z +c ((az *c aw) +c (az *c aw))) +c complexNormSq w)) :=
    realCAddLeMono (realCAddLeMono (realCLeRefl θ (complexNormSq z)) (realCAddLeMono hCS hCS))
      (realCLeRefl θ (complexNormSq w))
  let hBoundNorm : θ ⊢ₜ (complexNormSq (z +ℂ w) ≤c ((complexNormSq z +c ((az *c aw) +c (az *c aw))) +c complexNormSq w)) :=
    predCong (realCLeCong (Protop.Proof.sym eqSumNorm) (Protop.Proof.refl _)) hBound
  let hRhsEq : θ ⊢ₜ (((complexNormSq z +c ((az *c aw) +c (az *c aw))) +c complexNormSq w) =ₜ ((az +c aw) *c (az +c aw))) :=
    eqTrans
      (eqBinCong realCAdd
        (eqBinCong realCAdd (eqSymm (complexAbsSq (θ := θ) z)) (eqReflEntails θ ((az *c aw) +c (az *c aw))))
        (eqSymm (complexAbsSq (θ := θ) w)))
      (entailsOfValid θ (eqOfProof (realCPoly2 az aw
        (.add (.add (.mul (.atom 0) (.atom 0)) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))) (.mul (.atom 1) (.atom 1)))
        (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) rfl)))
  let hSqLe : θ ⊢ₜ ((complexAbs (z +ℂ w) *c complexAbs (z +ℂ w)) ≤c ((az +c aw) *c (az +c aw))) :=
    realCLeEqL (complexAbsSq (θ := θ) (z +ℂ w)) (realCLeEqR hBoundNorm hRhsEq)
  let hSumNN : θ ⊢ₜ (realCZeroT ≤c (az +c aw)) :=
    predCong (realCLeCong (realCPoly1 az (.add .zero .zero) .zero rfl) (Protop.Proof.refl _))
      (realCAddLeMono (complexAbsNonneg θ z) (complexAbsNonneg θ w))
  rCLeOfSqLe (complexAbsNonneg θ (z +ℂ w)) hSumNN hSqLe

theorem complexAbsAddLe_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexAbsAddLe θ z w).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := hw; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  prove_pure

def complexAbsSubGe {Γ : Ob} (θ : Pred Γ) (z w : Γ ⟶ ℂ) :
    θ ⊢ₜ ((complexAbs z -c complexAbs w) ≤c complexAbs (z -ℂ w)) :=
  let eqSubAdd : ((z -ℂ w) +ℂ w) ≅ z :=
    complexPoly2 z w (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let hTri : θ ⊢ₜ (complexAbs z ≤c (complexAbs (z -ℂ w) +c complexAbs w)) :=
    predCong (realCLeCong (complexAbsCong eqSubAdd) (Protop.Proof.refl _))
      (complexAbsAddLe θ (z -ℂ w) w)
  predCong
    (realCLeCong (Protop.Proof.refl _)
      (realCPoly2 (complexAbs (z -ℂ w)) (complexAbs w) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
    (realCAddLeMono hTri (realCLeRefl θ (realCNegT (complexAbs w))))

theorem complexAbsSubGe_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexAbsSubGe θ z w).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLeOp_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  dsimp only [complexAbsSubGe]; prove_pure

-- ============================================================
-- 4. Constructive Apartness `#ℂ` & Heyting Reciprocal `complexInv`
-- ============================================================

def complexApart {Γ : Ob} (z w : Γ ⟶ ℂ) : Pred Γ :=
  (complexRe z #c complexRe w) ∨ₜ (complexIm z #c complexIm w)

scoped infix:50 " #ℂ " => complexApart

theorem complexApart_isPure {Γ : Ob} {z w : Γ ⟶ ℂ}
    (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (z #ℂ w).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure; prove_pure

def complexApartSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z w : Γ ⟶ ℂ) :
    ((z #ℂ w) ∘ σ) ≅ ((z ∘ σ) #ℂ (w ∘ σ)) :=
  orSubst σ (complexRe z #c complexRe w) (complexIm z #c complexIm w) ⟫
  orCong
    (realCApartSubst σ (complexRe z) (complexRe w) ⟫ realCApartCong (complexReSubst σ z) (complexReSubst σ w))
    (realCApartSubst σ (complexIm z) (complexIm w) ⟫ realCApartCong (complexImSubst σ z) (complexImSubst σ w))

theorem complexApartSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {z w : Γ ⟶ ℂ}
    (hσ : σ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexApartSubst σ z w).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure; prove_pure

def complexApartCong {Γ : Ob} {z₁ z₂ w₁ w₂ : Γ ⟶ ℂ}
    (hz : z₁ ≅ z₂) (hw : w₁ ≅ w₂) : (z₁ #ℂ w₁) ≅ (z₂ #ℂ w₂) :=
  orCong (realCApartCong (complexReCong hz) (complexReCong hw))
    (realCApartCong (complexImCong hz) (complexImCong hw))

theorem complexApartCong_isPure {Γ : Ob} {z₁ z₂ w₁ w₂ : Γ ⟶ ℂ}
    {hz : z₁ ≅ z₂} {hw : w₁ ≅ w₂}
    (hhz : hz.isPure = Bool.true) (hhw : hw.isPure = Bool.true) :
    (complexApartCong hz hw).isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure; prove_pure

def complexApartZeroIffNormSqPos {Γ : Ob} (z : Γ ⟶ ℂ) :
    Valid ((z #ℂ complexZeroT) ⇔ₜ (realCZeroT <c complexNormSq z)) :=
  let eqL : ((complexRe z #c realCZeroT) ∨ₜ (complexIm z #c realCZeroT)) ≅ (z #ℂ complexZeroT) :=
    orCong (realCApartCong (Protop.Proof.refl _) (Protop.Proof.sym complexReZero))
      (realCApartCong (Protop.Proof.refl _) (Protop.Proof.sym complexImZero))
  let eqR : (realCZeroT <c ((complexRe z *c complexRe z) +c (complexIm z *c complexIm z))) ≅
      (realCZeroT <c complexNormSq z) :=
    realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexNormSqDef_cong z))
  let hSum := rCSumSqPosIffApart (complexRe z) (complexIm z)
  validCong (iffCong eqL eqR) (iffIntroValid (iffValidBwd hSum (entailsRefl _)) (iffValidFwd hSum (entailsRefl _)))

theorem complexApartZeroIffNormSqPos_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexApartZeroIffNormSqPos z).isPure = Bool.true := by
  have _ := hz; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  prove_pure

def complexApartZeroIffAbsPos {Γ : Ob} (z : Γ ⟶ ℂ) :
    Valid ((z #ℂ complexZeroT) ⇔ₜ (realCZeroT <c complexAbs z)) :=
  let hFwd : (z #ℂ complexZeroT) ⊢ₜ (realCZeroT <c complexAbs z) :=
    predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexAbsDef_cong z)))
      (rCSqrtPos (iffValidFwd (complexApartZeroIffNormSqPos z) (entailsRefl (z #ℂ complexZeroT))))
  let hBwd : (realCZeroT <c complexAbs z) ⊢ₜ (z #ℂ complexZeroT) :=
    iffValidBwd (complexApartZeroIffNormSqPos z)
      (realCLtEqR (rCMulPos (entailsRefl _) (entailsRefl _)) (complexAbsSq (θ := realCZeroT <c complexAbs z) z))
  iffIntroValid hFwd hBwd

theorem complexApartZeroIffAbsPos_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexApartZeroIffAbsPos z).isPure = Bool.true := by
  have _ := hz; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCSqrt_isPure; have _ := realCMul_isPure
  prove_pure

def complexApartIrrefl {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ z)) : θ ⊢ₜ ff :=
  orElimCtx h (realCApartIrrefl (andElim2 _ _)) (realCApartIrrefl (andElim2 _ _))

theorem complexApartIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ z)} (hh : h.isPure = Bool.true) :
    (complexApartIrrefl h).isPure = Bool.true := by
  have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hh))))
  prove_pure

def complexApartSymm {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ w)) : θ ⊢ₜ (w #ℂ z) :=
  orElimCtx h
    (orIntro1Ctx (realCApartSymm (andElim2 _ _)))
    (orIntro2Ctx (realCApartSymm (andElim2 _ _)))

theorem complexApartSymm_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ w)} (hh : h.isPure = Bool.true) :
    (complexApartSymm h).isPure = Bool.true := by
  have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hh
  have hOr := entails_cons_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  prove_pure

def complexApartCotrans {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ} (u : Γ ⟶ ℂ)
    (h : θ ⊢ₜ (z #ℂ w)) : θ ⊢ₜ ((z #ℂ u) ∨ₜ (u #ℂ w)) :=
  orElimCtx h
    (orElimCtx (realCApartCotrans (complexRe u) (andElim2 _ _))
      (orIntro1Ctx (orIntro1Ctx (andElim2 _ _)))
      (orIntro2Ctx (orIntro1Ctx (andElim2 _ _))))
    (orElimCtx (realCApartCotrans (complexIm u) (andElim2 _ _))
      (orIntro1Ctx (orIntro2Ctx (andElim2 _ _)))
      (orIntro2Ctx (orIntro2Ctx (andElim2 _ _))))

theorem complexApartCotrans_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ} {u : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ w)} (hu : u.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexApartCotrans u h).isPure = Bool.true := by
  have _ := hu; have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hh
  have hOr := entails_cons_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  prove_pure

def complexApartTight {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (¬ₜ (z #ℂ w))) : θ ⊢ₜ (z =ₜ w) :=
  let hNotRe : θ ⊢ₜ (¬ₜ (complexRe z #c complexRe w)) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (orIntro1Ctx (andElim2 _ _)) ff)
  let hNotIm : θ ⊢ₜ (¬ₜ (complexIm z #c complexIm w)) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (orIntro2Ctx (andElim2 _ _)) ff)
  complexEqIntro (realCApartTight hNotRe) (realCApartTight hNotIm)

theorem complexApartTight_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (¬ₜ (z #ℂ w))} (hh : h.isPure = Bool.true) :
    (complexApartTight h).isPure = Bool.true := by
  have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hh
  have hNot := entails_cons_isPure hh
  have hOr := Mor.pair_fst_isPure (Mor.comp_rhs_isPure hNot)
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  prove_pure

private def realCApartIffSubApartZero {Γ : Ob} (a b : Γ ⟶ ℝ_C) :
    Valid ((a #c b) ⇔ₜ ((a -c b) #c realCZeroT)) :=
  let hFwd : (a #c b) ⊢ₜ ((a -c b) #c realCZeroT) :=
    orElimCtx (entailsRefl (a #c b))
      (orIntro1Ctx
        (predCong (realCLtCong (realCPoly2 a b (.add .zero (.sub (.atom 0) (.atom 1))) (.sub (.atom 0) (.atom 1)) rfl)
            (realCPoly2 a b (.add (.sub (.atom 1) (.atom 0)) (.sub (.atom 0) (.atom 1))) .zero rfl))
          (rCAddLtMonoR (iffValidFwd (rCSubPosIff a b) (andElim2 _ _)) (a -c b))))
      (orIntro2Ctx (iffValidFwd (rCSubPosIff b a) (andElim2 _ _)))
  let hBwd : ((a -c b) #c realCZeroT) ⊢ₜ (a #c b) :=
    orElimCtx (entailsRefl ((a -c b) #c realCZeroT))
      (orIntro1Ctx (iffValidBwd (rCSubPosIff a b)
        (predCong (realCLtCong (realCPoly2 a b (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 0))) .zero rfl)
            (realCPoly2 a b (.add .zero (.sub (.atom 1) (.atom 0))) (.sub (.atom 1) (.atom 0)) rfl))
          (rCAddLtMonoR (andElim2 _ _) (b -c a)))))
      (orIntro2Ctx (iffValidBwd (rCSubPosIff b a) (andElim2 _ _)))
  iffIntroValid hFwd hBwd

private theorem realCApartIffSubApartZero_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCApartIffSubApartZero a b).isPure = Bool.true := by
  have _ := ha; have _ := hb; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLtOp_isPure
  prove_pure

def complexApartIffSubApartZero {Γ : Ob} (z w : Γ ⟶ ℂ) :
    Valid ((z #ℂ w) ⇔ₜ ((z -ℂ w) #ℂ complexZeroT)) :=
  let h1 := realCApartIffSubApartZero (complexRe z) (complexRe w)
  let h2 := realCApartIffSubApartZero (complexIm z) (complexIm w)
  let eqSub : (((complexRe z -c complexRe w) #c realCZeroT) ∨ₜ ((complexIm z -c complexIm w) #c realCZeroT)) ≅
      ((z -ℂ w) #ℂ complexZeroT) :=
    orCong
      (realCApartCong (Protop.Proof.sym (complexReSub z w)) (Protop.Proof.sym complexReZero))
      (realCApartCong (Protop.Proof.sym (complexImSub z w)) (Protop.Proof.sym complexImZero))
  let hOrIff : Valid (((complexRe z #c complexRe w) ∨ₜ (complexIm z #c complexIm w)) ⇔ₜ
      (((complexRe z -c complexRe w) #c realCZeroT) ∨ₜ ((complexIm z -c complexIm w) #c realCZeroT))) :=
    iffIntroValid
      (orElimCtx (entailsRefl _)
        (orIntro1Ctx (iffValidFwd h1 (andElim2 _ _)))
        (orIntro2Ctx (iffValidFwd h2 (andElim2 _ _))))
      (orElimCtx (entailsRefl _)
        (orIntro1Ctx (iffValidBwd h1 (andElim2 _ _)))
        (orIntro2Ctx (iffValidBwd h2 (andElim2 _ _))))
  validCong (iffCong (Protop.Proof.refl _) eqSub) hOrIff

theorem complexApartIffSubApartZero_isPure {Γ : Ob} {z w : Γ ⟶ ℂ}
    (hz : z.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (complexApartIffSubApartZero z w).isPure = Bool.true := by
  have _ := hz; have _ := hw; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hN, hA, _, _⟩ := complexOps_isPure
  have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLtOp_isPure
  prove_pure

def complexMulApartZero {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (hz : θ ⊢ₜ (z #ℂ complexZeroT)) (hw : θ ⊢ₜ (w #ℂ complexZeroT)) :
    θ ⊢ₜ ((z *ℂ w) #ℂ complexZeroT) :=
  let hZPos := iffValidFwd (complexApartZeroIffNormSqPos z) hz
  let hWPos := iffValidFwd (complexApartZeroIffNormSqPos w) hw
  let hProdPos : θ ⊢ₜ (realCZeroT <c complexNormSq (z *ℂ w)) :=
    predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexNormSqMul z w)))
      (rCMulPos hZPos hWPos)
  iffValidBwd (complexApartZeroIffNormSqPos (z *ℂ w)) hProdPos

theorem complexMulApartZero_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    {hz : θ ⊢ₜ (z #ℂ complexZeroT)} {hw : θ ⊢ₜ (w #ℂ complexZeroT)}
    (hhz : hz.isPure = Bool.true) (hhw : hw.isPure = Bool.true) :
    (complexMulApartZero hz hw).isPure = Bool.true := by
  have _ := hhz; have _ := hhw; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCMul_isPure
  have _ := entails_ant_isPure hhz
  have hOrZ := entails_cons_isPure hhz
  have hOrW := entails_cons_isPure hhw
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOrZ)))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOrW)))
  prove_pure

-- Direct `CauchySeq` rational & tail helpers for fast CEK runtime realizers

private def natLeAddR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (a ≤ₙ (a +ₙ b)) :=
  natLeOfAdd a (a +ₙ b) b (eqReflEntails θ (a +ₙ b))

private theorem natLeAddR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeAddR θ a b).isPure = Bool.true := by
  prove_pure

private def natLeAddL {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (b ≤ₙ (a +ₙ b)) :=
  predCong (natLeCong (Protop.Proof.refl b) (addComm_cong b a)) (natLeAddR θ b a)

private theorem natLeAddL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeAddL θ a b).isPure = Bool.true := by
  have _ := @natLeAddR_isPure; have _ := @addComm_cong_isPure; prove_pure

private def ratAddPosC {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) : θ ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
  ratLtTrans ha (predCong (ratLtCong (ratAddZeroR_cong a) (Protop.Proof.refl _)) (ratAddLtMonoR a hb))

private theorem ratAddPosC_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratAddPosC ha hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := ratOb_isPure; have _ := ratAdd_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
  prove_pure

private def ratSqNonneg {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℚₜ) : θ ⊢ₜ (ratZeroT ≤ᵣ (a *ᵣ a)) :=
  let hPos : (θ ∧ₜ (ratZeroT ≤ᵣ a)) ⊢ₜ (ratZeroT ≤ᵣ (a *ᵣ a)) :=
    predCong (ratLeCong (ratPoly1 a (.mul .zero .zero) .zero rfl) (Protop.Proof.refl _))
      (ratMulLeMono (andElim2 _ _) (andElim2 _ _) (ratLeRefl _ ratZeroT) (andElim2 _ _))
  let hNeg : (θ ∧ₜ (a ≤ᵣ ratZeroT)) ⊢ₜ (ratZeroT ≤ᵣ (a *ᵣ a)) :=
    let θn := θ ∧ₜ (a ≤ᵣ ratZeroT)
    let hNN : θn ⊢ₜ (ratZeroT ≤ᵣ ratNegT a) :=
      predCong (ratLeCong (ratPoly1 a (.add (.atom 0) (.neg (.atom 0))) .zero rfl)
        (ratPoly1 a (.add .zero (.neg (.atom 0))) (.neg (.atom 0)) rfl))
        (ratAddLeMonoL (andElim2 _ _) (ratNegT a))
    predCong (ratLeCong (ratPoly1 a (.mul .zero .zero) .zero rfl)
      (ratPoly1 a (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl))
      (ratMulLeMono hNN hNN (ratLeRefl _ ratZeroT) hNN)
  orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT a)) hPos hNeg

private theorem ratSqNonneg_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratSqNonneg θ a).isPure = Bool.true := by
  have _ := hθ; have _ := ha; have _ := ratOb_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure; have _ := ratRingOps_isPure
  prove_pure

private def ratLeOfSqLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℚₜ}
    (hx : θ ⊢ₜ (ratZeroT ≤ᵣ x)) (hy : θ ⊢ₜ (ratZeroT ≤ᵣ y)) (hsq : θ ⊢ₜ ((x *ᵣ x) ≤ᵣ (y *ᵣ y))) :
    θ ⊢ₜ (x ≤ᵣ y) :=
  let _ := hx
  let θNot := θ ∧ₜ (¬ₜ (x ≤ᵣ y))
  let hYx : θNot ⊢ₜ (y <ᵣ x) := ratNotLeToLt (andElim2 θ (¬ₜ (x ≤ᵣ y)))
  let hy' : θNot ⊢ₜ (ratZeroT ≤ᵣ y) := entailsTrans (andElim1 _ _) hy
  let hXPos : θNot ⊢ₜ (ratZeroT <ᵣ x) := ratLtOfLeOfLt hy' hYx
  let hMul1 : θNot ⊢ₜ ((y *ᵣ y) ≤ᵣ (x *ᵣ y)) := ratMulLeMonoR (ratLeOfLt hYx) hy'
  let hMul2 : θNot ⊢ₜ ((y *ᵣ x) <ᵣ (x *ᵣ x)) := ratMulLtMonoR hYx hXPos
  let hMul2' : θNot ⊢ₜ ((x *ᵣ y) <ᵣ (x *ᵣ x)) :=
    predCong (ratLtCong (ratPoly2 y x (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl) (Protop.Proof.refl _)) hMul2
  let hYYLtXX : θNot ⊢ₜ ((y *ᵣ y) <ᵣ (x *ᵣ x)) := ratLtOfLeOfLt hMul1 hMul2'
  let hContra : θNot ⊢ₜ ff := ratLtIrrefl (ratLtOfLtOfLe hYYLtXX (entailsTrans (andElim1 _ _) hsq))
  orElimCtx (entailsOfValid θ (ratLeDecidable x y)) (andElim2 _ _) (ffElimCtx hContra (x ≤ᵣ y))

private theorem ratLeOfSqLe_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℚₜ}
    {hx : θ ⊢ₜ (ratZeroT ≤ᵣ x)} {hy : θ ⊢ₜ (ratZeroT ≤ᵣ y)} {hsq : θ ⊢ₜ ((x *ᵣ x) ≤ᵣ (y *ᵣ y))}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) (hhsq : hsq.isPure = Bool.true) :
    (ratLeOfSqLe hx hy hsq).isPure = Bool.true := by
  have _ := hhx; have _ := hhy; have _ := hhsq
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratMulLtMonoR_isPure
  prove_pure

private def ratPosFactorOfPosProdSum {Γ : Ob} {θ : Pred Γ} {u v : Γ ⟶ ℚₜ}
    (hProd : θ ⊢ₜ (ratZeroT <ᵣ (u *ᵣ v))) (hSum : θ ⊢ₜ (ratZeroT <ᵣ (u +ᵣ v))) :
    θ ⊢ₜ (ratZeroT <ᵣ u) :=
  let θu := θ ∧ₜ (u ≤ᵣ ratZeroT)
  let hu' : θu ⊢ₜ (u ≤ᵣ ratZeroT) := andElim2 θ (u ≤ᵣ ratZeroT)
  let hSumU : θu ⊢ₜ (ratZeroT <ᵣ (u +ᵣ v)) := entailsTrans (andElim1 _ _) hSum
  let hProdU : θu ⊢ₜ (ratZeroT <ᵣ (u *ᵣ v)) := entailsTrans (andElim1 _ _) hProd
  let hBranch1 : (θu ∧ₜ (v ≤ᵣ ratZeroT)) ⊢ₜ (ratZeroT <ᵣ u) :=
    let hAddLe := predCong (ratLeCong (Protop.Proof.refl _) (ratAddZeroL_cong ratZeroT))
      (ratAddLeMono (entailsTrans (andElim1 _ _) hu') (andElim2 _ _))
    ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) hSumU) hAddLe)) (ratZeroT <ᵣ u)
  let hBranch2 : (θu ∧ₜ (¬ₜ (v ≤ᵣ ratZeroT))) ⊢ₜ (ratZeroT <ᵣ u) :=
    let hvPos := ratNotLeToLt (andElim2 θu (¬ₜ (v ≤ᵣ ratZeroT)))
    let hMulLe := predCong (ratLeCong (Protop.Proof.refl _) (ratPoly1 v (.mul .zero (.atom 0)) .zero rfl))
      (ratMulLeMonoR (entailsTrans (andElim1 _ _) hu') (ratLeOfLt hvPos))
    ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) hProdU) hMulLe)) (ratZeroT <ᵣ u)
  orElimCtx (entailsOfValid θ (ratLeDecidable u ratZeroT))
    (orElimCtx (entailsOfValid θu (ratLeDecidable v ratZeroT)) hBranch1 hBranch2)
    (ratNotLeToLt (andElim2 _ _))

private theorem ratPosFactorOfPosProdSum_isPure {Γ : Ob} {θ : Pred Γ} {u v : Γ ⟶ ℚₜ}
    {hProd : θ ⊢ₜ (ratZeroT <ᵣ (u *ᵣ v))} {hSum : θ ⊢ₜ (ratZeroT <ᵣ (u +ᵣ v))}
    (hhP : hProd.isPure = Bool.true) (hhS : hSum.isPure = Bool.true) :
    (ratPosFactorOfPosProdSum hProd hSum).isPure = Bool.true := by
  have _ := hhP; have _ := hhS
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @ratMulLeMonoR_isPure
  prove_pure

private def ratThreePow2InvLt {Γ : Ob} (θ : Pred Γ) (j : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((ratPow2InvT (natSucT (natSucT j)) +ᵣ (ratPow2InvT (natSucT (natSucT j)) +ᵣ ratPow2InvT (natSucT (natSucT j)))) <ᵣ ratPow2InvT j) :=
  let k := natSucT (natSucT j)
  let e := ratPow2InvT k
  let hPos := ratPow2InvPos θ k
  let h1 : θ ⊢ₜ (e <ᵣ (e +ᵣ e)) :=
    predCong (ratLtCong (ratAddZeroR_cong e) (Protop.Proof.refl _)) (ratAddLtMonoR e hPos)
  let h2 : θ ⊢ₜ (((e +ᵣ e) +ᵣ e) <ᵣ ((e +ᵣ e) +ᵣ (e +ᵣ e))) :=
    ratAddLtMonoR (e +ᵣ e) h1
  let eqR : ((e +ᵣ e) +ᵣ (e +ᵣ e)) ≅ ratPow2InvT j :=
    binCong ratAdd (ratPow2InvHalf_cong (natSucT j)) (ratPow2InvHalf_cong (natSucT j)) ⟫
    ratPow2InvHalf_cong j
  predCong
    (ratLtCong (ratPoly1 e (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl) eqR)
    h2

private theorem ratThreePow2InvLt_isPure {Γ : Ob} {θ : Pred Γ} {j : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hj : j.isPure = Bool.true) :
    (ratThreePow2InvLt θ j).isPure = Bool.true := by
  have _ := hθ; have _ := hj
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @ratPow2InvHalf_cong_isPure
  prove_pure

private def cauchyPosLower {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    (hPos : θ ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n +ᵣ
      (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s n))
    (hLe : θ ⊢ₜ (n ≤ₙ m)) :
    θ ⊢ₜ (ratPow2InvT n <ᵣ cauchyAt s m) :=
  let e := ratPow2InvT n
  let em := ratPow2InvT m
  let eqZ := realCOfRatSeqAt_cong (ratZeroT (Γ := Γ)) n
  let hSn : θ ⊢ₜ ((e +ᵣ (e +ᵣ e)) <ᵣ cauchyAt s n) :=
    predCong (ratLtCong (binCong ratAdd eqZ (Protop.Proof.refl _) ⟫ ratAddZeroL_cong _) (Protop.Proof.refl _)) hPos
  let hMod2 := andElim2Ctx (cauchyModulusDiff θ s m n)
  let hAnti : θ ⊢ₜ ((cauchyAt s m +ᵣ (em +ᵣ e)) ≤ᵣ (cauchyAt s m +ᵣ (e +ᵣ e))) :=
    ratAddLeMonoR (cauchyAt s m) (ratAddLeMono (ratPow2InvAnti hLe) (ratLeRefl θ e))
  let hLt : θ ⊢ₜ ((e +ᵣ (e +ᵣ e)) <ᵣ (cauchyAt s m +ᵣ (e +ᵣ e))) :=
    ratLtOfLtOfLe hSn (ratLeTrans hMod2 hAnti)
  let sm := cauchyAt s m
  predCong
    (ratLtCong
      (ratPoly2 e sm (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.neg (.add (.atom 0) (.atom 0)))) (.atom 0) rfl)
      (ratPoly2 e sm (.add (.add (.atom 1) (.add (.atom 0) (.atom 0))) (.neg (.add (.atom 0) (.atom 0)))) (.atom 1) rfl))
    (ratAddLtMonoL hLt (ratNegT (e +ᵣ e)))

private theorem cauchyPosLower_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    {hPos : θ ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n +ᵣ
      (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s n)}
    {hLe : θ ⊢ₜ (n ≤ₙ m)}
    (hhPos : hPos.isPure = Bool.true) (hhLe : hLe.isPure = Bool.true) :
    (cauchyPosLower hPos hLe).isPure = Bool.true := by
  have _ := hhPos; have _ := hhLe
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := cauchySeq_isPure; have _ := realCOfRatSeqMor_isPure; have _ := @cauchyAt_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @cauchyModulusDiff_isPure; have _ := @ratPow2InvAnti_isPure
  prove_pure

private def cauchyNegUpper {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    (hNeg : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ
      cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n))
    (hLe : θ ⊢ₜ (n ≤ₙ m)) :
    θ ⊢ₜ (ratPow2InvT n <ᵣ ratNegT (cauchyAt s m)) :=
  let e := ratPow2InvT n
  let em := ratPow2InvT m
  let eqZ := realCOfRatSeqAt_cong (ratZeroT (Γ := Γ)) n
  let hSn : θ ⊢ₜ ((cauchyAt s n +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ ratZeroT) :=
    predCong (ratLtCong (Protop.Proof.refl _) eqZ) hNeg
  let hMod1 := andElim1Ctx (cauchyModulusDiff θ s m n)
  let hAnti : θ ⊢ₜ ((cauchyAt s n +ᵣ (em +ᵣ e)) ≤ᵣ (cauchyAt s n +ᵣ (e +ᵣ e))) :=
    ratAddLeMonoR (cauchyAt s n) (ratAddLeMono (ratPow2InvAnti hLe) (ratLeRefl θ e))
  let hSum1 : θ ⊢ₜ ((cauchyAt s m +ᵣ (e +ᵣ (e +ᵣ e))) ≤ᵣ ((cauchyAt s n +ᵣ (e +ᵣ e)) +ᵣ (e +ᵣ (e +ᵣ e)))) :=
    ratAddLeMonoL (ratLeTrans hMod1 hAnti) (e +ᵣ (e +ᵣ e))
  let sn := cauchyAt s n; let sm := cauchyAt s m
  let hSum2 : θ ⊢ₜ (((cauchyAt s n +ᵣ (e +ᵣ e)) +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ (e +ᵣ e)) :=
    predCong
      (ratLtCong
        (ratPoly2 sn e (.add (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) (.add (.atom 1) (.atom 1)))
          (.add (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl)
        (ratAddZeroL_cong (e +ᵣ e)))
      (ratAddLtMonoL hSn (e +ᵣ e))
  let hLt := ratLtOfLeOfLt hSum1 hSum2
  predCong
    (ratLtCong
      (ratPoly2 sm e (.add (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) (.add (.neg (.atom 0)) (.neg (.add (.atom 1) (.atom 1))))) (.atom 1) rfl)
      (ratPoly2 sm e (.add (.add (.atom 1) (.atom 1)) (.add (.neg (.atom 0)) (.neg (.add (.atom 1) (.atom 1))))) (.neg (.atom 0)) rfl))
    (ratAddLtMonoL hLt (ratNegT sm +ᵣ ratNegT (e +ᵣ e)))

private theorem cauchyNegUpper_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    {hNeg : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ
      cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n)}
    {hLe : θ ⊢ₜ (n ≤ₙ m)}
    (hhNeg : hNeg.isPure = Bool.true) (hhLe : hLe.isPure = Bool.true) :
    (cauchyNegUpper hNeg hLe).isPure = Bool.true := by
  have _ := hhNeg; have _ := hhLe
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := cauchySeq_isPure; have _ := realCOfRatSeqMor_isPure; have _ := @cauchyAt_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @cauchyModulusDiff_isPure; have _ := @ratPow2InvAnti_isPure
  prove_pure

private def cauchySqLowerOfPos {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    (hPos : θ ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n +ᵣ
      (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s n))
    (hLe : θ ⊢ₜ (n ≤ₙ m)) :
    θ ⊢ₜ (ratPow2InvT (n +ₙ n) <ᵣ cauchyAt (realCMulSeq ∘ Mor.pair s s) m) :=
  let idx := m +ₙ mulShift s s
  let hIdx : θ ⊢ₜ (n ≤ₙ idx) := natLeTrans hLe (natLeAddR θ m (mulShift s s))
  let hS := cauchyPosLower hPos hIdx
  let e := ratPow2InvT n
  let sIdx := cauchyAt s idx
  let hPosE := ratPow2InvPos θ n
  let hPosS := ratLtTrans hPosE hS
  let h1 := ratMulLtMonoR hS hPosE
  let h2 := predCong (ratLtCong (ratPoly2 e sIdx (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl) (Protop.Proof.refl _))
    (ratMulLtMonoR hS hPosS)
  predCong (ratLtCong (ratPow2InvAdd_cong n n) (Protop.Proof.sym (realCMulEval s s m))) (ratLtTrans h1 h2)

private theorem cauchySqLowerOfPos_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    {hPos : θ ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n +ᵣ
      (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s n)}
    {hLe : θ ⊢ₜ (n ≤ₙ m)}
    (hhPos : hPos.isPure = Bool.true) (hhLe : hLe.isPure = Bool.true) :
    (cauchySqLowerOfPos hPos hLe).isPure = Bool.true := by
  have _ := hhPos; have _ := hhLe
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := cauchySeq_isPure; have _ := realCMulSeq_isPure; have _ := @mulShift_isPure; have _ := @realCMulEval_isPure
  have _ := @cauchyPosLower_isPure; have _ := @natLeAddR_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  prove_pure

private def cauchySqLowerOfNeg {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    (hNeg : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ
      cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n))
    (hLe : θ ⊢ₜ (n ≤ₙ m)) :
    θ ⊢ₜ (ratPow2InvT (n +ₙ n) <ᵣ cauchyAt (realCMulSeq ∘ Mor.pair s s) m) :=
  let idx := m +ₙ mulShift s s
  let hIdx : θ ⊢ₜ (n ≤ₙ idx) := natLeTrans hLe (natLeAddR θ m (mulShift s s))
  let hS := cauchyNegUpper hNeg hIdx
  let e := ratPow2InvT n
  let sIdx := cauchyAt s idx
  let ns := ratNegT sIdx
  let hPosE := ratPow2InvPos θ n
  let hPosNS := ratLtTrans hPosE hS
  let h1 := ratMulLtMonoR hS hPosE
  let h2 := predCong (ratLtCong (ratPoly2 e ns (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl) (Protop.Proof.refl _))
    (ratMulLtMonoR hS hPosNS)
  let eqSq : (ns *ᵣ ns) ≅ (sIdx *ᵣ sIdx) :=
    ratPoly1 sIdx (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl
  predCong (ratLtCong (ratPow2InvAdd_cong n n) (eqSq ⟫ Protop.Proof.sym (realCMulEval s s m))) (ratLtTrans h1 h2)

private theorem cauchySqLowerOfNeg_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n m : Γ ⟶ Ob.nat}
    {hNeg : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ
      cauchyAt (realCOfRatSeqMor ∘ ratZeroT) n)}
    {hLe : θ ⊢ₜ (n ≤ₙ m)}
    (hhNeg : hNeg.isPure = Bool.true) (hhLe : hLe.isPure = Bool.true) :
    (cauchySqLowerOfNeg hNeg hLe).isPure = Bool.true := by
  have _ := hhNeg; have _ := hhLe
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := cauchySeq_isPure; have _ := realCMulSeq_isPure; have _ := @mulShift_isPure; have _ := @realCMulEval_isPure
  have _ := @cauchyNegUpper_isPure; have _ := @natLeAddR_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  prove_pure

private def realCSqrtTermAsApprox_loc {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    realCSqrtTerm s n ≅ ratSqrtApprox (cauchyAt s (natSucT (natSucT (n +ₙ n)))) (natSucT n) :=
  let σ := Mor.pair s n
  ratSqrtApproxSubst σ _ _ ⟫
  ratSqrtApproxCong
    (cauchyAtSubst σ Mor.fst (natSucT (natSucT (Mor.snd +ₙ Mor.snd))) ⟫
     cauchyAtCong (Protop.Proof.pair1 s n)
       (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc
           (binComp add σ Mor.snd Mor.snd ⟫ binCong add (Protop.Proof.pair2 s n) (Protop.Proof.pair2 s n)))))
    (Protop.Proof.ass Mor.suc Mor.snd σ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 s n))

private theorem realCSqrtTermAsApprox_loc_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtTermAsApprox_loc s n).isPure = Bool.true := by
  have _ := hs; have _ := hn
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := ratSqrtApproxMor_isPure; have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  prove_pure

private def cauchySqrtAtNonneg {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratZeroT ≤ᵣ cauchyAt (realCSqrtSeq ∘ s) n) :=
  let q := cauchyAt s (natSucT (natSucT (n +ₙ n)))
  predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCSqrtSeqAt_cong s n ⟫ realCSqrtTermAsApprox_loc s n)))
    (ratSqrtApproxNonneg θ q (natSucT n))

private theorem cauchySqrtAtNonneg_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchySqrtAtNonneg θ s n).isPure = Bool.true := by
  have _ := hθ; have _ := hs; have _ := hn
  have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure
  have _ := realCSqrtSeq_isPure; have _ := @realCSqrtSeqAt_cong_isPure; have _ := @realCSqrtTermAsApprox_loc_isPure
  have _ := @ratSqrtApproxNonneg_isPure; have _ := @cauchyAt_isPure
  prove_pure

private def cauchyAddPosIntro {Γ : Ob} {θ : Pred Γ} {z sum₁ : Γ ⟶ CauchySeq}
    {a b : Γ ⟶ ℚₜ} {n₂ : Γ ⟶ Ob.nat}
    (eqZ : cauchyAt z (natSucT (natSucT n₂)) ≅ ratZeroT)
    (eqSum : cauchyAt sum₁ (natSucT (natSucT n₂)) ≅ (a +ᵣ b))
    (hAct : θ ⊢ₜ (ratPow2InvT n₂ <ᵣ a)) (hOther : θ ⊢ₜ (ratZeroT ≤ᵣ b)) :
    θ ⊢ₜ (cauchyLtRel ∘ Mor.pair z sum₁) :=
  let k := natSucT (natSucT n₂)
  let hSumGt : θ ⊢ₜ (ratPow2InvT n₂ <ᵣ cauchyAt sum₁ k) :=
    predCong
      (ratLtCong (ratAddZeroR_cong (ratPow2InvT n₂)) (Protop.Proof.sym eqSum))
      (ratLtOfLtOfLe (ratAddLtMonoL hAct ratZeroT) (ratAddLeMonoR a hOther))
  let h3 := ratLtTrans (ratThreePow2InvLt θ n₂) hSumGt
  let eqAddZ := binCong ratAdd eqZ (Protop.Proof.refl _) ⟫ ratAddZeroL_cong _
  cauchyLtRelIntro k (predCong (ratLtCong (Protop.Proof.sym eqAddZ) (Protop.Proof.refl _)) h3)

private theorem cauchyAddPosIntro_isPure {Γ : Ob} {θ : Pred Γ} {z sum₁ : Γ ⟶ CauchySeq}
    {a b : Γ ⟶ ℚₜ} {n₂ : Γ ⟶ Ob.nat}
    {eqZ : cauchyAt z (natSucT (natSucT n₂)) ≅ ratZeroT}
    {eqSum : cauchyAt sum₁ (natSucT (natSucT n₂)) ≅ (a +ᵣ b)}
    {hAct : θ ⊢ₜ (ratPow2InvT n₂ <ᵣ a)} {hOther : θ ⊢ₜ (ratZeroT ≤ᵣ b)}
    (heqZ : eqZ.isPure = Bool.true) (heqSum : eqSum.isPure = Bool.true)
    (hhAct : hAct.isPure = Bool.true) (hhOther : hOther.isPure = Bool.true) :
    (cauchyAddPosIntro eqZ eqSum hAct hOther).isPure = Bool.true := by
  have _ := heqZ; have _ := heqSum; have _ := hhAct; have _ := hhOther
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure
  have _ := ratLtOp_isPure; have _ := cauchySeq_isPure; have _ := cauchyLtRel_isPure; have _ := @cauchyAt_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratThreePow2InvLt_isPure; have _ := @cauchyLtRelIntro_isPure
  prove_pure

private def cauchySumSqPosUniv :
    Valid (((Mor.fst (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ∨ₜ (Mor.snd #c realCZeroT)) ⇒ₜ
      (realCZeroT <c ((Mor.fst *c Mor.fst) +c (Mor.snd *c Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchySeq ×ₜ CauchySeq
  let sx : Γ₀ ⟶ CauchySeq := Mor.fst; let sy : Γ₀ ⟶ CauchySeq := Mor.snd
  let z₀ : Γ₀ ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
  let sqX := realCMulSeq ∘ Mor.pair sx sx
  let sqY := realCMulSeq ∘ Mor.pair sy sy
  let sumSq := realCAddSeq ∘ Mor.pair sqX sqY
  let m := realCProj ×ₘ realCProj
  let px := Proof.fstProdMap realCProj realCProj
  let py := Proof.sndProdMap realCProj realCProj
  let eqZ0 : (realCZeroT (Γ := ℝ_C ×ₜ ℝ_C) ∘ m) ≅ (realCProj ∘ z₀) :=
    realCZeroSubst m ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT
  let eqAnt : ((((Mor.fst (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ∨ₜ (Mor.snd #c realCZeroT))) ∘ m) ≅
      (((cauchyLtRel ∘ Mor.pair sx z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sx)) ∨ₜ
       ((cauchyLtRel ∘ Mor.pair sy z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sy))) :=
    orSubst m _ _ ⟫
    orCong
      (realCApartSubst m Mor.fst realCZeroT ⟫ realCApartCong px eqZ0 ⟫
       orCong (realCLtProj_cong sx z₀) (realCLtProj_cong z₀ sx))
      (realCApartSubst m Mor.snd realCZeroT ⟫ realCApartCong py eqZ0 ⟫
       orCong (realCLtProj_cong sy z₀) (realCLtProj_cong z₀ sy))
  let eqSum : (((Mor.fst (X := ℝ_C) (Y := ℝ_C) *c Mor.fst) +c (Mor.snd *c Mor.snd)) ∘ m) ≅ (realCProj ∘ sumSq) :=
    binComp realCAdd m (Mor.fst *c Mor.fst) (Mor.snd *c Mor.snd) ⟫
    binCong realCAdd
      (binComp realCMul m Mor.fst Mor.fst ⟫ binCong realCMul px px ⟫ realCMulProj_cong sx sx)
      (binComp realCMul m Mor.snd Mor.snd ⟫ binCong realCMul py py ⟫ realCMulProj_cong sy sy) ⟫
    realCAddProj_cong sqX sqY
  let eqCons : ((realCZeroT <c ((Mor.fst (X := ℝ_C) (Y := ℝ_C) *c Mor.fst) +c (Mor.snd *c Mor.snd))) ∘ m) ≅
      (cauchyLtRel ∘ Mor.pair z₀ sumSq) :=
    realCLtSubst m _ _ ⟫ realCLtCong eqZ0 eqSum ⟫ realCLtProj_cong z₀ sumSq
  let antC := ((cauchyLtRel ∘ Mor.pair sx z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sx)) ∨ₜ
              ((cauchyLtRel ∘ Mor.pair sy z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sy))
  let consC := cauchyLtRel ∘ Mor.pair z₀ sumSq
  let z1 : (Γ₀ ×ₜ Ob.nat) ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
  let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ z1 :=
    Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
  let mkX := fun {ψ : Pred (Γ₀ ×ₜ Ob.nat)} {C0 : Pred Γ₀}
      (h : ((C0 ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ (ratPow2InvT (Mor.snd +ₙ Mor.snd) <ᵣ
        cauchyAt (realCMulSeq ∘ Mor.pair (sx ∘ Mor.fst) (sx ∘ Mor.fst)) (natSucT (natSucT (natSucT (Mor.snd +ₙ Mor.snd)))))) =>
    let C := (C0 ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ψ
    let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let n₂ := n +ₙ n
    let k := natSucT (natSucT n₂); let mk := natSucT k
    let sx₁ := sx ∘ Mor.fst (Y := Ob.nat); let sy₁ := sy ∘ Mor.fst (Y := Ob.nat)
    let sqX₁ := realCMulSeq ∘ Mor.pair sx₁ sx₁
    let sqY₁ := realCMulSeq ∘ Mor.pair sy₁ sy₁
    let sum₁ := sumSq ∘ Mor.fst (Y := Ob.nat)
    let eqSum₁ : sum₁ ≅ realCAddSeq ∘ Mor.pair sqX₁ sqY₁ :=
      Protop.Proof.ass realCAddSeq (Mor.pair sqX sqY) Mor.fst ⟫
      Proof.compCongR realCAddSeq
        (Protop.Proof.pairComp sqX sqY Mor.fst ⟫
         Protop.Proof.pairCong
           (Protop.Proof.ass realCMulSeq (Mor.pair sx sx) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sx sx Mor.fst))
           (Protop.Proof.ass realCMulSeq (Mor.pair sy sy) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sy sy Mor.fst)))
    let iy := mk +ₙ mulShift sy₁ sy₁
    let hYNN : C ⊢ₜ (ratZeroT ≤ᵣ cauchyAt sqY₁ mk) :=
      predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCMulEval sy₁ sy₁ mk)))
        (ratSqNonneg C (cauchyAt sy₁ iy))
    let eqZK : cauchyAt (z₀ ∘ Mor.fst (Y := Ob.nat)) k ≅ ratZeroT :=
      cauchyAtCong eqZ1 (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k
    let eqSumK := cauchyAtCong eqSum₁ (Protop.Proof.refl k) ⟫ realCAddEval sqX₁ sqY₁ k
    let hGoal : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (z₀ ∘ Mor.fst) sum₁) := cauchyAddPosIntro eqZK eqSumK h hYNN
    entailsCong (Protop.Proof.refl C)
      (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ sumSq Mor.fst)) ⟫
       Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ sumSq) Mor.fst))
      hGoal
  let mkY := fun {ψ : Pred (Γ₀ ×ₜ Ob.nat)} {C0 : Pred Γ₀}
      (h : ((C0 ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ (ratPow2InvT (Mor.snd +ₙ Mor.snd) <ᵣ
        cauchyAt (realCMulSeq ∘ Mor.pair (sy ∘ Mor.fst) (sy ∘ Mor.fst)) (natSucT (natSucT (natSucT (Mor.snd +ₙ Mor.snd)))))) =>
    let C := (C0 ∘ Mor.fst (Y := Ob.nat)) ∧ₜ ψ
    let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let n₂ := n +ₙ n
    let k := natSucT (natSucT n₂); let mk := natSucT k
    let sx₁ := sx ∘ Mor.fst (Y := Ob.nat); let sy₁ := sy ∘ Mor.fst (Y := Ob.nat)
    let sqX₁ := realCMulSeq ∘ Mor.pair sx₁ sx₁
    let sqY₁ := realCMulSeq ∘ Mor.pair sy₁ sy₁
    let sum₁ := sumSq ∘ Mor.fst (Y := Ob.nat)
    let eqSum₁ : sum₁ ≅ realCAddSeq ∘ Mor.pair sqX₁ sqY₁ :=
      Protop.Proof.ass realCAddSeq (Mor.pair sqX sqY) Mor.fst ⟫
      Proof.compCongR realCAddSeq
        (Protop.Proof.pairComp sqX sqY Mor.fst ⟫
         Protop.Proof.pairCong
           (Protop.Proof.ass realCMulSeq (Mor.pair sx sx) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sx sx Mor.fst))
           (Protop.Proof.ass realCMulSeq (Mor.pair sy sy) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sy sy Mor.fst)))
    let ix := mk +ₙ mulShift sx₁ sx₁
    let hXNN : C ⊢ₜ (ratZeroT ≤ᵣ cauchyAt sqX₁ mk) :=
      predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCMulEval sx₁ sx₁ mk)))
        (ratSqNonneg C (cauchyAt sx₁ ix))
    let eqZK : cauchyAt (z₀ ∘ Mor.fst (Y := Ob.nat)) k ≅ ratZeroT :=
      cauchyAtCong eqZ1 (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k
    let eqSumK :=
      cauchyAtCong eqSum₁ (Protop.Proof.refl k) ⟫ realCAddEval sqX₁ sqY₁ k ⟫
      ratPoly2 (cauchyAt sqX₁ mk) (cauchyAt sqY₁ mk) (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) rfl
    let hGoal : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (z₀ ∘ Mor.fst) sum₁) := cauchyAddPosIntro eqZK eqSumK h hXNN
    entailsCong (Protop.Proof.refl C)
      (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ sumSq Mor.fst)) ⟫
       Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ sumSq) Mor.fst))
      hGoal
  let bXNeg : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair sx z₀)) ⊢ₜ consC :=
    cauchyLtRelElim (andElim2 _ _)
      (let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
       let hLtZ := predCong (ratLtCong (Protop.Proof.refl _) (cauchyAtCong eqZ1 (Protop.Proof.refl n))) (andElim2 _ _)
       mkX (cauchySqLowerOfNeg hLtZ (natLeTrans (natLeAddR _ n n) (natLeTrans (natLeSelfSuc _ _) (natLeTrans (natLeSelfSuc _ _) (natLeSelfSuc _ _))))))
  let bXPos : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair z₀ sx)) ⊢ₜ consC :=
    cauchyLtRelElim (andElim2 _ _)
      (let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
       let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
       mkX (cauchySqLowerOfPos hGtZ (natLeTrans (natLeAddR _ n n) (natLeTrans (natLeSelfSuc _ _) (natLeTrans (natLeSelfSuc _ _) (natLeSelfSuc _ _))))))
  let bYNeg : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair sy z₀)) ⊢ₜ consC :=
    cauchyLtRelElim (andElim2 _ _)
      (let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
       let hLtZ := predCong (ratLtCong (Protop.Proof.refl _) (cauchyAtCong eqZ1 (Protop.Proof.refl n))) (andElim2 _ _)
       mkY (cauchySqLowerOfNeg hLtZ (natLeTrans (natLeAddR _ n n) (natLeTrans (natLeSelfSuc _ _) (natLeTrans (natLeSelfSuc _ _) (natLeSelfSuc _ _))))))
  let bYPos : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair z₀ sy)) ⊢ₜ consC :=
    cauchyLtRelElim (andElim2 _ _)
      (let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
       let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
       mkY (cauchySqLowerOfPos hGtZ (natLeTrans (natLeAddR _ n n) (natLeTrans (natLeSelfSuc _ _) (natLeTrans (natLeSelfSuc _ _) (natLeSelfSuc _ _))))))
  let hX : (antC ∧ₜ ((cauchyLtRel ∘ Mor.pair sx z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sx))) ⊢ₜ consC :=
    orElimCtx (andElim2 _ _)
      (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) bXNeg)
      (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) bXPos)
  let hY : (antC ∧ₜ ((cauchyLtRel ∘ Mor.pair sy z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sy))) ⊢ₜ consC :=
    orElimCtx (andElim2 _ _)
      (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) bYNeg)
      (entailsTrans (andIntro (entailsTrans (andElim1 _ _) (andElim1 _ _)) (andElim2 _ _)) bYPos)
  let hBody : antC ⊢ₜ consC := orElimCtx (entailsRefl antC) hX hY
  let step := validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBody)
  quotInd2 cauchyEquiv cauchyEquiv _ step)
  (by exact quotInd2_extEq _ _ _ _)

private theorem cauchySumSqPosUniv_isPure : cauchySumSqPosUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCAddSeq_isPure
  have _ := cauchyLtRel_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := realCOb_isPure; have _ := realCLtOp_isPure; have _ := realCRingOps_isPure
  have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCApartSubst_isPure; have _ := @realCApartCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCAddProj_cong_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchySqLowerOfNeg_isPure; have _ := @cauchySqLowerOfPos_isPure
  have _ := @natLeAddR_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeTrans_isPure
  have _ := @mulShift_isPure; have _ := @realCMulEval_isPure; have _ := @ratSqNonneg_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratZeroSubst_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCAddEval_isPure; have _ := @cauchyAddPosIntro_isPure; have _ := @quotInd2_isPure
  dsimp only [cauchySumSqPosUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def isComplexUnit : Pred ℂ := (Mor.id (X := ℂ)) #ℂ complexZeroT
abbrev ComplexUnit : Ob := Comp isComplexUnit
def complexUnitInc : ComplexUnit ⟶ ℂ := compInc isComplexUnit

theorem complexUnitDefs_isPure :
    isComplexUnit.isPure = Bool.true ∧ ComplexUnit.isPure = Bool.true ∧ complexUnitInc.isPure = Bool.true := by
  have _ := complexOb_isPure; have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  refine ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def hNormApart : Valid (complexNormSq complexUnitInc #c realCZeroT) := Protop.Proof.delayFalse (fun () =>
  let u := complexUnitInc
  let p : ComplexUnit ⟶ (ℝ_C ×ₜ ℝ_C) := Mor.pair (complexRe u) (complexIm u)
  let eqAnt : (((Mor.fst (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ∨ₜ (Mor.snd #c realCZeroT)) ∘ p) ≅ (isComplexUnit ∘ u) :=
    orSubst p _ _ ⟫
    orCong
      (realCApartSubst p Mor.fst realCZeroT ⟫ realCApartCong (Protop.Proof.pair1 _ _) (realCZeroSubst p ⟫ Protop.Proof.sym complexReZero))
      (realCApartSubst p Mor.snd realCZeroT ⟫ realCApartCong (Protop.Proof.pair2 _ _) (realCZeroSubst p ⟫ Protop.Proof.sym complexImZero)) ⟫
    Protop.Proof.sym (complexApartSubst u Mor.id complexZeroT ⟫ complexApartCong (Protop.Proof.leftId u) (complexZeroSubst u))
  let eqCons : ((realCZeroT <c ((Mor.fst (X := ℝ_C) (Y := ℝ_C) *c Mor.fst) +c (Mor.snd *c Mor.snd))) ∘ p) ≅
      (realCZeroT <c complexNormSq u) :=
    realCLtSubst p _ _ ⟫
    realCLtCong (realCZeroSubst p)
      (binComp realCAdd p _ _ ⟫
       binCong realCAdd
         (binComp realCMul p Mor.fst Mor.fst ⟫ binCong realCMul (Protop.Proof.pair1 _ _) (Protop.Proof.pair1 _ _))
         (binComp realCMul p Mor.snd Mor.snd ⟫ binCong realCMul (Protop.Proof.pair2 _ _) (Protop.Proof.pair2 _ _)) ⟫
       Protop.Proof.sym (complexNormSqDef_cong u))
  let hPos : Valid (realCZeroT <c complexNormSq u) :=
    impElimValid (validCong (impSubst p _ _ ⟫ impCong eqAnt eqCons) (validSubst p cauchySumSqPosUniv))
      (compIncValid isComplexUnit)
  orIntro2Valid hPos)
  (by exact orIntro2Valid_extEq _)

private theorem hNormApart_isPure : hNormApart.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexUnitDefs_isPure; have _ := cauchySumSqPosUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := complexAlgebraLaws_isPure; have _ := @complexZeroSubst_isPure
  have _ := @complexApartSubst_isPure; have _ := @complexApartCong_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCApartSubst_isPure; have _ := @realCApartCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := complexNormSqMor_isPure; have _ := @complexNormSqDef_cong_isPure
  dsimp only [hNormApart]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private theorem complexScaleRealMor_shape : complexScaleRealMor.shape = .other := by
  dsimp only [complexScaleRealMor]
  exact pair_shape_other_of_left _ _ (by dsimp only [realCMulT]; exact Mor.comp_shape_other _ _ (by dsimp only [realCMul]; exact Mor.delayOther_shape _ _))

def complexInv : ComplexUnit ⟶ ℂ := Mor.delayOther (fun () =>
  complexScaleRealT (realCInvT (complexNormSq complexUnitInc) hNormApart) (complexConjT complexUnitInc))
  (by dsimp only [complexScaleRealT]; exact Mor.comp_shape_other _ _ complexScaleRealMor_shape)

theorem complexInv_isPure : complexInv.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexUnitDefs_isPure
  have _ := hNormApart_isPure; have _ := complexNormSqMor_isPure
  have ⟨_, _, _, hConj⟩ := complexOps_isPure
  have ⟨_, _, _, _, hSc⟩ := complexConstEmbed_isPure
  have _ := @realCInvT_isPure
  prove_pure

private def complexUnitLift {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) : Γ ⟶ ComplexUnit :=
  compLift isComplexUnit z
    (validCong (Protop.Proof.sym (complexApartSubst z Mor.id complexZeroT ⟫
      complexApartCong (Protop.Proof.leftId z) (complexZeroSubst z))) h)

private theorem complexUnitLift_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexUnitLift z h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexUnitDefs_isPure; have ⟨_, hZ, _, _, _⟩ := complexConstEmbed_isPure
  prove_pure

def complexInvT {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) : Γ ⟶ ℂ :=
  complexInv ∘ complexUnitLift z h

theorem complexInvT_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexInvT z h).isPure = Bool.true := by
  have _ := complexInv_isPure; have _ := complexUnitLift_isPure hz hh; prove_pure

def complexDivT {Γ : Ob} (w z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) : Γ ⟶ ℂ :=
  w *ℂ complexInvT z h

theorem complexDivT_isPure {Γ : Ob} {w z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hw : w.isPure = Bool.true) (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexDivT w z h).isPure = Bool.true := by
  have _ := hw; have _ := complexInvT_isPure hz hh; have ⟨_, _, hM, _⟩ := complexOps_isPure; prove_pure

def complexInvSpec : Valid ((complexUnitInc *ℂ complexInv) =ₜ complexOneT) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := ComplexUnit)
  let u := complexUnitInc
  let n := complexNormSq u
  let nInv := realCInvT n hNormApart
  let eqProd : (u *ℂ complexInv) ≅ (complexOfReal nInv *ℂ complexOfReal n) :=
    binCong complexMul (Protop.Proof.refl u) (complexScaleReal_eq_mul nInv (complexConjT u)) ⟫
    complexPoly3 u (complexOfReal nInv) (complexConjT u)
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl ⟫
    binCong complexMul (Protop.Proof.refl _) (complexMulConj u)
  let hOne : θ ⊢ₜ ((u *ℂ complexInv) =ₜ complexOneT) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (eqProd ⟫ Protop.Proof.sym (complexOfRealMul nInv n))))
      (eqTrans (eqCong complexOfRealMor (rCMulInvL θ n hNormApart))
        (entailsOfValid θ (eqOfProof (Protop.Proof.sym complexOne_eq_ofReal))))
  validOfTtEntails hOne)
  (by exact validOfEntails_extEq_of_h _ _ (eqTrans_extEq _ _))

theorem complexInvSpec_isPure : complexInvSpec.isPure = Bool.true := by
  have ⟨_, _, hUInc⟩ := complexUnitDefs_isPure
  have _ := complexInv_isPure; have _ := hNormApart_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := complexNormSqMor_isPure; have _ := @realCInvT_isPure
  have ⟨hOR, _, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, hC⟩ := complexOps_isPure
  have hNormP := complexNormSq_isPure hUInc
  have hNInvP := realCInvT_isPure hNormP hNormApart_isPure
  have ⟨_, hSc, hRA, _⟩ := complexAlgebraLaws_isPure
  have _ := hSc hNInvP (by prove_pure : (complexConjT complexUnitInc).isPure = Bool.true)
  have ⟨_, _, _, hORMul, _⟩ := hRA hNInvP hNormP
  have _ := complexMulConj_isPure hUInc
  have _ := @complexPoly3_isPure
  have _ := complexRingOps_isPure
  dsimp only [complexInvSpec]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexMulInvR {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) :
    θ ⊢ₜ ((z *ℂ complexInvT z h) =ₜ complexOneT) :=
  let u := complexUnitLift z h
  let hS := validCong
    (eqSubstMap u (complexUnitInc *ℂ complexInv) complexOneT ⟫
     eqCongTerm (binComp complexMul u complexUnitInc complexInv ⟫
       binCong complexMul (compLiftComm isComplexUnit z _) (Protop.Proof.refl (complexInv ∘ u)))
       (complexOneSubst u))
    (validSubst u complexInvSpec)
  entailsOfValid θ hS

def complexMulInvL {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) :
    θ ⊢ₜ ((complexInvT z h *ℂ z) =ₜ complexOneT) :=
  eqTrans (entailsOfValid θ (eqOfProof (rMulComm_cong complexRingOps (complexInvT z h) z))) (complexMulInvR θ z h)

def complexInvRelUnique {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℂ}
    (h1 : θ ⊢ₜ ((a *ℂ b₁) =ₜ complexOneT)) (h2 : θ ⊢ₜ ((a *ℂ b₂) =ₜ complexOneT)) :
    θ ⊢ₜ (b₁ =ₜ b₂) :=
  let hStep1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (rMulOneR_cong complexRingOps b₁))))
    (eqBinCong complexMul (eqReflEntails θ b₁) (eqSymm h2))
  let pAssoc := complexPoly3 a b₁ b₂
    (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hStep2 := eqTrans hStep1 (entailsOfValid θ (eqOfProof pAssoc))
  let hStep3 := eqTrans hStep2 (eqBinCong complexMul h1 (eqReflEntails θ b₂))
  eqTrans hStep3 (entailsOfValid θ (eqOfProof (rMulOneL_cong complexRingOps b₂)))

def complexInvUnique {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    (ha : Valid (a #ℂ complexZeroT)) (h : θ ⊢ₜ ((a *ℂ b) =ₜ complexOneT)) :
    θ ⊢ₜ (b =ₜ complexInvT a ha) :=
  complexInvRelUnique h (complexMulInvR θ a ha)

theorem complexMulInv_helpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)},
      θ.isPure = Bool.true → z.isPure = Bool.true → h.isPure = Bool.true →
      (complexMulInvR θ z h).isPure = Bool.true ∧ (complexMulInvL θ z h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ} {ha : Valid (a #ℂ complexZeroT)} {h : θ ⊢ₜ ((a *ℂ b) =ₜ complexOneT)},
      a.isPure = Bool.true → b.isPure = Bool.true → ha.isPure = Bool.true → h.isPure = Bool.true →
      (complexInvUnique ha h).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := complexUnitDefs_isPure; have _ := complexInv_isPure; have _ := complexInvSpec_isPure
  have _ := @complexUnitLift_isPure; have _ := @complexInvT_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := complexRingOps_isPure
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ z h hθ hz hh; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b ha h haP hbP hha hh
    have _ := entails_ant_isPure hh
    prove_pure

theorem complexMulInvR_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexMulInvR θ z h).isPure = Bool.true :=
  (complexMulInv_helpers_isPure.1 hθ hz hh).1

theorem complexMulInvL_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexMulInvL θ z h).isPure = Bool.true :=
  (complexMulInv_helpers_isPure.1 hθ hz hh).2

theorem complexInvUnique_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℂ}
    {ha : Valid (a #ℂ complexZeroT)} {h : θ ⊢ₜ ((a *ℂ b) =ₜ complexOneT)}
    (haP : a.isPure = Bool.true) (hbP : b.isPure = Bool.true) (hha : ha.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexInvUnique ha h).isPure = Bool.true :=
  complexMulInv_helpers_isPure.2 haP hbP hha hh

def complexMulEqZeroCancelR {Γ : Ob} {θ : Pred Γ} {u v : Γ ⟶ ℂ}
    (hv : θ ⊢ₜ (v #ℂ complexZeroT)) (huv : θ ⊢ₜ ((u *ℂ v) =ₜ complexZeroT)) :
    θ ⊢ₜ (u =ₜ complexZeroT) := Protop.Proof.delayFalse (fun () =>
  let i := compInc θ
  let u' := u ∘ i
  let v' := v ∘ i
  let hv' : Valid (v' #ℂ complexZeroT) :=
    validCong (complexApartSubst i v complexZeroT ⟫ complexApartCong (Protop.Proof.refl _) (complexZeroSubst i)) hv
  let huv' : tt (Γ := Comp θ) ⊢ₜ ((u' *ℂ v') =ₜ complexZeroT) :=
    entailsOfValid tt
      (validCong (eqSubstMap i (u *ℂ v) complexZeroT ⟫ eqCongTerm (binComp complexMul i u v) (complexZeroSubst i)) huv)
  let inv := complexInvT v' hv'
  let hU' : tt (Γ := Comp θ) ⊢ₜ (u' =ₜ complexZeroT) :=
    eqTrans
      (entailsOfValid tt (eqOfProof (complexPoly1 u' (.atom 0) (.mul (.atom 0) .one) rfl)))
      (eqTrans
        (eqBinCong complexMul (eqReflEntails tt u') (eqSymm (complexMulInvR tt v' hv')))
        (eqTrans
          (entailsOfValid tt (eqOfProof (complexPoly3 u' v' inv
            (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
            (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl)))
          (eqTrans
            (eqBinCong complexMul huv' (eqReflEntails tt inv))
            (entailsOfValid tt (eqOfProof (complexPoly1 inv (.mul .zero (.atom 0)) .zero rfl))))))
  validCong
    (Protop.Proof.sym (eqSubstMap i u complexZeroT ⟫ eqCongTerm (Protop.Proof.refl u') (complexZeroSubst i)))
    (validOfTtEntails hU'))
  (by exact validCong_extEq_of_h _ _ (validOfEntails_extEq_of_h _ _ (eqTrans_extEq _ _)))

theorem complexMulEqZeroCancelR_isPure {Γ : Ob} {θ : Pred Γ} {u v : Γ ⟶ ℂ}
    {hv : θ ⊢ₜ (v #ℂ complexZeroT)} {huv : θ ⊢ₜ ((u *ℂ v) =ₜ complexZeroT)}
    (hhv : hv.isPure = Bool.true) (hhuv : huv.isPure = Bool.true) :
    (complexMulEqZeroCancelR hv huv).isPure = Bool.true := by
  have _ := hhv; have _ := hhuv; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, hZ, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hhv
  have _ := entails_cons_isPure hhv
  have hPair := Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhuv)))
  have _ := Mor.pair_fst_isPure hPair
  have _ := Mor.pair_snd_isPure hPair
  have _ := @complexInvT_isPure; have _ := @complexMulInvR_isPure
  have _ := @complexApartSubst_isPure; have _ := @complexApartCong_isPure; have _ := @complexZeroSubst_isPure
  have _ := @complexPoly1_isPure; have _ := @complexPoly3_isPure; have _ := complexRingOps_isPure
  have _ := @eqSubstMap_isPure; have _ := @eqCongTerm_isPure; have _ := @validOfTtEntails_isPure; have _ := @compInc_isPure
  dsimp only [complexMulEqZeroCancelR]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realCInvPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) (h : Valid (x #c realCZeroT)) :
    θ ⊢ₜ (realCZeroT <c realCInvT x h) :=
  let xInv := realCInvT x h
  let hInvSqPos : θ ⊢ₜ (realCZeroT <c (xInv *c xInv)) :=
    iffValidBwd (rCSqPosIffApartZero xInv) (entailsOfValid θ (rCInvApart x h))
  let hProdPos : θ ⊢ₜ (realCZeroT <c (x *c (xInv *c xInv))) := rCMulPos hx hInvSqPos
  let hEq : θ ⊢ₜ ((x *c (xInv *c xInv)) =ₜ xInv) :=
    eqTrans (entailsOfValid θ (eqOfProof (realCPoly2 x xInv
      (.mul (.atom 0) (.mul (.atom 1) (.atom 1))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 1)) rfl)))
      (eqTrans (eqBinCong realCMul (rCMulInvR θ x h) (eqReflEntails θ xInv))
        (entailsOfValid θ (eqOfProof (realCPoly1 xInv (.mul .one (.atom 0)) (.atom 0) rfl))))
  realCLtEqR hProdPos hEq

private theorem realCInvPos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {hx : θ ⊢ₜ (realCZeroT <c x)} {h : Valid (x #c realCZeroT)}
    (hhx : hx.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realCInvPos hx h).isPure = Bool.true := by
  have _ := hhx; have _ := hh; have _ := realCOb_isPure; have _ := realCMul_isPure
  have _ := realCOneUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure hhx
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhx))
  have _ := @realCInvT_isPure
  prove_pure

def complexAbsInv {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) :
    Valid (complexAbs (complexInvT z h) =ₜ
      realCInvT (complexAbs z) (validOfTtEntails (orIntro2Ctx (iffValidFwd (complexApartZeroIffAbsPos z) (entailsOfValid tt h))))) :=
  let θ := tt (Γ := Γ)
  let hAbsPos : θ ⊢ₜ (realCZeroT <c complexAbs z) := iffValidFwd (complexApartZeroIffAbsPos z) (entailsOfValid θ h)
  let hAbsApart : Valid (complexAbs z #c realCZeroT) := validOfTtEntails (orIntro2Ctx hAbsPos)
  let hProd : θ ⊢ₜ ((complexAbs z *c complexAbs (complexInvT z h)) =ₜ realCOneT) :=
    eqTrans (eqSymm (complexAbsMul θ z (complexInvT z h)))
      (eqTrans (eqCong complexAbsMor (complexMulInvR θ z h)) (complexAbsOne θ))
  validOfTtEntails (rCInvUnique hAbsApart hProd)

def complexInvApart {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) :
    Valid (complexInvT z h #ℂ complexZeroT) :=
  let θ := tt (Γ := Γ)
  let hAbsPos : θ ⊢ₜ (realCZeroT <c complexAbs z) := iffValidFwd (complexApartZeroIffAbsPos z) (entailsOfValid θ h)
  let hInvAbsPos : θ ⊢ₜ (realCZeroT <c complexAbs (complexInvT z h)) :=
    realCLtEqR (realCInvPos hAbsPos _) (eqSymm (entailsOfValid θ (complexAbsInv z h)))
  validOfTtEntails (iffValidBwd (complexApartZeroIffAbsPos (complexInvT z h)) hInvAbsPos)

def complexInvConj {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT))
    (hConj : Valid (complexConjT z #ℂ complexZeroT)) :
    Valid (complexInvT (complexConjT z) hConj =ₜ complexConjT (complexInvT z h)) :=
  let θ := tt (Γ := Γ)
  let hProd : θ ⊢ₜ ((complexConjT z *ℂ complexConjT (complexInvT z h)) =ₜ complexOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexConjMul z (complexInvT z h)))))
      (eqTrans (eqCong complexConj (complexMulInvR θ z h)) (entailsOfValid θ (eqOfProof complexConjOne)))
  validOfTtEntails (eqSymm (complexInvUnique hConj hProd))

def complexInvNeg {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT))
    (hNeg : Valid (complexNegT z #ℂ complexZeroT)) :
    Valid (complexInvT (complexNegT z) hNeg =ₜ complexNegT (complexInvT z h)) :=
  let θ := tt (Γ := Γ)
  let hProd : θ ⊢ₜ ((complexNegT z *ℂ complexNegT (complexInvT z h)) =ₜ complexOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (complexPoly2 z (complexInvT z h)
      (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl)))
      (complexMulInvR θ z h)
  validOfTtEntails (eqSymm (complexInvUnique hNeg hProd))

def complexInvInv {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (z #ℂ complexZeroT)) :
    Valid (complexInvT (complexInvT z h) (complexInvApart z h) =ₜ z) :=
  validOfTtEntails (eqSymm (complexInvUnique (complexInvApart z h) (complexMulInvL tt z h)))

theorem complexAbsInv_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexAbsInv z h).isPure = Bool.true := by
  have _ := hz; have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCOneUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCMul_isPure; have ⟨_, _, hM, _⟩ := complexOps_isPure
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  have _ := Ob.dom_isPure_of_mor hz
  prove_pure

theorem complexInvApart_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexInvApart z h).isPure = Bool.true := by
  have _ := hz; have _ := hh; have _ := complexInvT_isPure hz hh; have _ := complexAbsInv_isPure hz hh
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := Ob.dom_isPure_of_mor hz
  prove_pure

theorem complexInvLaws_isPure :
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)},
      z.isPure = Bool.true → h.isPure = Bool.true → (complexInvApart z h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)} {hConj : Valid (complexConjT z #ℂ complexZeroT)},
      z.isPure = Bool.true → h.isPure = Bool.true → hConj.isPure = Bool.true →
      (complexInvConj z h hConj).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)} {hNeg : Valid (complexNegT z #ℂ complexZeroT)},
      z.isPure = Bool.true → h.isPure = Bool.true → hNeg.isPure = Bool.true →
      (complexInvNeg z h hNeg).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (z #ℂ complexZeroT)},
      z.isPure = Bool.true → h.isPure = Bool.true → (complexInvInv z h).isPure = Bool.true) := by
  have _ := complexOb_isPure
  have ⟨hN, _, hM, hConj⟩ := complexOps_isPure
  have ⟨_, _, hO, _, _⟩ := complexConstEmbed_isPure
  have ⟨hC, _, _, hAlg⟩ := complexAlgebraLaws_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ z h hz hh; exact complexInvApart_isPure hz hh
  · intro Γ z h hConj hz hh hhConj
    have ⟨_, _, _, _, hCM, _, _⟩ := hAlg hz (complexInvT_isPure hz hh)
    have ⟨_, _, hCOne, _⟩ := hC (Ob.dom_isPure_of_mor hz)
    prove_pure
  · intro Γ z h hNeg hz hh hhNeg; prove_pure
  · intro Γ z h hz hh
    have _ := complexInvApart_isPure hz hh
    prove_pure

-- ============================================================
-- 5. Slit Square Root & Complex Quadratic Roots
-- ============================================================

-- 5.1 Small order, half, and cancellation helpers

private theorem iffIntroValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h₁ : φ ⊢ₜ ψ) (h₂ : ψ ⊢ₜ φ) :
    (iffIntroValid h₁ h₂).extEq = false := by
  dsimp only [iffIntroValid, andIntroValid]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _))))

private def rCMulLeMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hc : θ ⊢ₜ (realCZeroT ≤c c)) (hab : θ ⊢ₜ (a ≤c b)) :
    θ ⊢ₜ ((c *c a) ≤c (c *c b)) :=
  realCMulLeMonoL hc hab

private theorem rCMulLeMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {hc : θ ⊢ₜ (realCZeroT ≤c c)} {hab : θ ⊢ₜ (a ≤c b)}
    (h1 : hc.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (rCMulLeMonoL hc hab).isPure = Bool.true :=
  (realCOrderTransfers_isPure.2.2.2.2.2.2.2.2.1 h2 h1).2

private def rCAddLtMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a <c b)) (hcd : θ ⊢ₜ (c <c d)) :
    θ ⊢ₜ ((a +c c) <c (b +c d)) :=
  realCAddLtMono hab hcd

private theorem rCAddLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a <c b)} {hcd : θ ⊢ₜ (c <c d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (rCAddLtMono hab hcd).isPure = Bool.true :=
  realCOrderTransfers_isPure.2.1 h1 h2

private theorem realCHalfAddHalf_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfAddHalf x).isPure = Bool.true :=
  realCHalfLaws_isPure.1 x hx

private theorem realCHalfPos_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT <c x)}
    (hhx : hx.isPure = Bool.true) : (realCHalfPos hx).isPure = Bool.true :=
  realCHalfLaws_isPure.2.2.1 hhx

private theorem realCHalfZero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCHalfZero (Γ := Γ)).isPure = Bool.true :=
  realCHalfLaws_isPure.2.2.2 hΓ

private theorem realCHalfDef_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfDef_cong x).isPure = Bool.true := by
  have _ := realCMul_isPure; have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure
  have _ := realCOb_isPure; have _ := Ob.dom_isPure_of_mor hx
  dsimp only [realCHalfDef_cong]; prove_pure

private def realCHalfDouble {Γ : Ob} (x : Γ ⟶ ℝ_C) : realCHalfT (x +c x) ≅ x :=
  let h := realCOfRat (ratPow2InvT (Γ := Γ) (natNumT 1))
  realCHalfDef_cong (x +c x) ⟫
  realCPoly2 h x (.mul (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
  binCong realCAdd (Protop.Proof.sym (realCHalfDef_cong x)) (Protop.Proof.sym (realCHalfDef_cong x)) ⟫
  realCHalfAddHalf x

private theorem realCHalfDouble_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCHalfDouble x).isPure = Bool.true := by
  have _ := realCHalfMor_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCOfRatMor_isPure; have _ := ratPow2Inv_isPure; have _ := realCOb_isPure
  have _ := Ob.dom_isPure_of_mor hx
  prove_pure

private def entailsSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) {θ ψ : Pred Γ} (h : θ ⊢ₜ ψ) :
    (θ ∘ σ) ⊢ₜ (ψ ∘ σ) :=
  let i := compInc (θ ∘ σ)
  let l : Comp (θ ∘ σ) ⟶ Comp θ :=
    compLift θ (σ ∘ i) (validCong (Protop.Proof.ass θ σ i) (compIncValid (θ ∘ σ)))
  validCong
    (Protop.Proof.ass ψ (compInc θ) l ⟫
     Proof.compCongR ψ (compLiftComm θ (σ ∘ i) _) ⟫
     Protop.Proof.sym (Protop.Proof.ass ψ σ i))
    (validSubst l h)

private theorem entailsSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {θ ψ : Pred Γ} {h : θ ⊢ₜ ψ}
    (hσ : σ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (entailsSubst σ h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh; have _ := entails_cons_isPure hh
  have _ := Ob.cod_isPure_of_mor hσ
  prove_pure

private def realCPosOfMulPos {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hxy : θ ⊢ₜ (realCZeroT <c (x *c y))) (hy : θ ⊢ₜ (realCZeroT <c y)) :
    θ ⊢ₜ (realCZeroT <c x) :=
  let i := compInc θ
  let hyI : Valid (realCZeroT <c (y ∘ i)) :=
    validCong (realCLtSubst i realCZeroT y ⟫ realCLtCong (realCZeroSubst i) (Protop.Proof.refl _)) hy
  let hYApart : Valid ((y ∘ i) #c realCZeroT) := validOfTtEntails (orIntro2Ctx (entailsOfValid tt hyI))
  let yInv := realCInvT (y ∘ i) hYApart
  let hYInvPos : tt ⊢ₜ (realCZeroT <c yInv) := realCInvPos (entailsOfValid tt hyI) hYApart
  let hxyI : tt ⊢ₜ (realCZeroT <c ((x ∘ i) *c (y ∘ i))) :=
    entailsOfValid tt
      (validCong (realCLtSubst i realCZeroT (x *c y) ⟫
        realCLtCong (realCZeroSubst i) (binComp realCMul i x y)) hxy)
  let hEq : tt ⊢ₜ ((((x ∘ i) *c (y ∘ i)) *c yInv) =ₜ (x ∘ i)) :=
    eqTrans
      (entailsOfValid tt (eqOfProof (realCPoly3 (x ∘ i) (y ∘ i) yInv
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl)))
      (eqTrans (eqBinCong realCMul (eqReflEntails tt (x ∘ i)) (rCMulInvR tt (y ∘ i) hYApart))
        (entailsOfValid tt (eqOfProof (realCPoly1 (x ∘ i) (.mul (.atom 0) .one) (.atom 0) rfl))))
  let hxI : tt ⊢ₜ (realCZeroT <c (x ∘ i)) := realCLtEqR (rCMulPos hxyI hYInvPos) hEq
  validCong
    (Protop.Proof.sym (realCLtSubst i realCZeroT x ⟫ realCLtCong (realCZeroSubst i) (Protop.Proof.refl (x ∘ i))))
    (validOfTtEntails hxI)

private theorem realCPosOfMulPos_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {hxy : θ ⊢ₜ (realCZeroT <c (x *c y))} {hy : θ ⊢ₜ (realCZeroT <c y)}
    (h1 : hxy.isPure = Bool.true) (h2 : hy.isPure = Bool.true) :
    (realCPosOfMulPos hxy hy).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := realCOb_isPure; have _ := realCMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := entails_ant_isPure h1
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h2))
  have hProd := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure h1))
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure hProd)
  have _ := @realCInvT_isPure
  prove_pure

-- 5.2 Slit domain `ComplexSlit` & `complexSlitIff`

def isComplexSlit : Pred ℂ :=
  realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c complexRe (Mor.id (X := ℂ)))

abbrev ComplexSlit : Ob := Comp isComplexSlit
def complexSlitInc : ComplexSlit ⟶ ℂ := compInc isComplexSlit

theorem complexSlitDefs_isPure :
    isComplexSlit.isPure = Bool.true ∧ ComplexSlit.isPure = Bool.true ∧ complexSlitInc.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure
  refine ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def isComplexSlit_subst {Γ : Ob} (z : Γ ⟶ ℂ) :
    (isComplexSlit ∘ z) ≅ (realCZeroT <c (complexAbs z +c complexRe z)) :=
  realCLtSubst z realCZeroT (complexAbs (Mor.id (X := ℂ)) +c complexRe (Mor.id (X := ℂ))) ⟫
  realCLtCong (realCZeroSubst z)
    (binComp realCAdd z (complexAbs (Mor.id (X := ℂ))) (complexRe (Mor.id (X := ℂ))) ⟫
     binCong realCAdd
       (complexAbsSubst z (Mor.id (X := ℂ)) ⟫ complexAbsCong (Protop.Proof.leftId z))
       (complexReSubst z (Mor.id (X := ℂ)) ⟫ complexReCong (Protop.Proof.leftId z)))

private theorem isComplexSlit_subst_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (isComplexSlit_subst z).isPure = Bool.true := by
  have _ := hz; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure
  prove_pure

private def complexSlitLift {Γ : Ob} (z : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z))) :
    Γ ⟶ ComplexSlit :=
  compLift isComplexSlit z (validCong (Protop.Proof.sym (isComplexSlit_subst z)) h)

private theorem complexSlitLift_isPure {Γ : Ob} {z : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitLift z h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure
  prove_pure

def complexSlitIff {Γ : Ob} (z : Γ ⟶ ℂ) :
    Valid ((realCZeroT <c (complexAbs z +c complexRe z)) ⇔ₜ
      ((realCZeroT <c complexRe z) ∨ₜ (complexIm z #c realCZeroT))) := Protop.Proof.delayFalse (fun () =>
  let a := complexRe z
  let b := complexIm z
  let r := complexAbs z
  let θf := realCZeroT <c (r +c a)
  let eqSum : (r +c a) ≅ ((a +c a) +c (r -c a)) :=
    realCPoly2 a r (.add (.atom 1) (.atom 0)) (.add (.add (.atom 0) (.atom 0)) (.sub (.atom 1) (.atom 0))) rfl
  let hSumPos : θf ⊢ₜ (realCZeroT <c ((a +c a) +c (r -c a))) :=
    predCong (realCLtCong (Protop.Proof.refl _) eqSum) (entailsRefl θf)
  let hFwd1 : (θf ∧ₜ (realCZeroT <c (a +c a))) ⊢ₜ ((realCZeroT <c a) ∨ₜ (b #c realCZeroT)) :=
    orIntro1Ctx (predCong (realCLtCong (Protop.Proof.refl _) (realCHalfDouble a))
      (realCHalfPos (andElim2 _ _)))
  let hFwd2 : (θf ∧ₜ (realCZeroT <c (r -c a))) ⊢ₜ ((realCZeroT <c a) ∨ₜ (b #c realCZeroT)) :=
    let θ₂ := θf ∧ₜ (realCZeroT <c (r -c a))
    let hMulPos : θ₂ ⊢ₜ (realCZeroT <c ((r +c a) *c (r -c a))) := rCMulPos (andElim1 _ _) (andElim2 _ _)
    let hSqDiff : θ₂ ⊢ₜ (((r +c a) *c (r -c a)) =ₜ (b *c b)) :=
      eqTrans
        (entailsOfValid θ₂ (eqOfProof (realCPoly2 r a
          (.mul (.add (.atom 0) (.atom 1)) (.sub (.atom 0) (.atom 1)))
          (.sub (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl)))
        (eqTrans (eqBinCong realCAdd (complexAbsSq (θ := θ₂) z) (eqReflEntails θ₂ (realCNegT (a *c a))))
          (eqTrans (entailsOfValid θ₂ (eqOfProof (binCong realCAdd (complexNormSqDef_cong z) (Protop.Proof.refl _))))
            (entailsOfValid θ₂ (eqOfProof (realCPoly2 a b
              (.sub (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) (.mul (.atom 0) (.atom 0)))
              (.mul (.atom 1) (.atom 1)) rfl)))))
    orIntro2Ctx (iffValidFwd (rCSqPosIffApartZero b) (realCLtEqR hMulPos hSqDiff))
  let hFwd : θf ⊢ₜ ((realCZeroT <c a) ∨ₜ (b #c realCZeroT)) :=
    orElimCtx (realCAddPosOr hSumPos) hFwd1 hFwd2
  let θb := (realCZeroT <c a) ∨ₜ (b #c realCZeroT)
  let hBwd1 : (θb ∧ₜ (realCZeroT <c a)) ⊢ₜ (realCZeroT <c (r +c a)) :=
    let θ₁ := θb ∧ₜ (realCZeroT <c a)
    let hRLt : θ₁ ⊢ₜ (r <c (r +c a)) :=
      predCong (realCLtCong (realCPoly1 r (.add (.atom 0) .zero) (.atom 0) rfl) (Protop.Proof.refl _))
        (rCAddLtMonoL r (andElim2 _ _))
    realCLtOfLeOfLt (complexAbsNonneg θ₁ z) hRLt
  let hBwd2 : (θb ∧ₜ (b #c realCZeroT)) ⊢ₜ (realCZeroT <c (r +c a)) :=
    let θ₂ := θb ∧ₜ (b #c realCZeroT)
    let hBSqPos : θ₂ ⊢ₜ (realCZeroT <c (b *c b)) := iffValidBwd (rCSqPosIffApartZero b) (andElim2 _ _)
    let hASqLtNSq : θ₂ ⊢ₜ ((a *c a) <c complexNormSq z) :=
      predCong
        (realCLtCong (realCPoly1 a (.add (.mul (.atom 0) (.atom 0)) .zero) (.mul (.atom 0) (.atom 0)) rfl)
          (Protop.Proof.sym (complexNormSqDef_cong z)))
        (rCAddLtMonoL (a *c a) hBSqPos)
    let hNSqPos : θ₂ ⊢ₜ (realCZeroT <c complexNormSq z) := realCLtOfLeOfLt (rCSqNonneg θ₂ a) hASqLtNSq
    let hRPos : θ₂ ⊢ₜ (realCZeroT <c r) :=
      predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexAbsDef_cong z))) (rCSqrtPos hNSqPos)
    let h2RPos : θ₂ ⊢ₜ (realCZeroT <c (r +c r)) :=
      realCLtTrans hRPos
        (predCong (realCLtCong (realCPoly1 r (.add (.atom 0) .zero) (.atom 0) rfl) (Protop.Proof.refl _))
          (rCAddLtMonoL r hRPos))
    let hNegALeR : θ₂ ⊢ₜ (realCNegT a ≤c r) := complexNegReLeAbs θ₂ z
    let h0LeRPlusA : θ₂ ⊢ₜ (realCZeroT ≤c (r +c a)) :=
      predCong
        (realCLeCong (realCPoly1 a (.add (.neg (.atom 0)) (.atom 0)) .zero rfl)
          (realCPoly2 r a (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl))
        (realCAddLeMono hNegALeR (realCLeRefl θ₂ a))
    let hRMinusALe2R : θ₂ ⊢ₜ ((r -c a) ≤c (r +c r)) :=
      realCAddLeMono (realCLeRefl θ₂ r) hNegALeR
    let hProdLe : θ₂ ⊢ₜ (((r +c a) *c (r -c a)) ≤c ((r +c a) *c (r +c r))) :=
      rCMulLeMonoL h0LeRPlusA hRMinusALe2R
    let hProdEqBSq : θ₂ ⊢ₜ ((b *c b) =ₜ ((r +c a) *c (r -c a))) :=
      eqSymm (eqTrans
        (entailsOfValid θ₂ (eqOfProof (realCPoly2 r a
          (.mul (.add (.atom 0) (.atom 1)) (.sub (.atom 0) (.atom 1)))
          (.sub (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl)))
        (eqTrans (eqBinCong realCAdd (complexAbsSq (θ := θ₂) z) (eqReflEntails θ₂ (realCNegT (a *c a))))
          (eqTrans (entailsOfValid θ₂ (eqOfProof (binCong realCAdd (complexNormSqDef_cong z) (Protop.Proof.refl _))))
            (entailsOfValid θ₂ (eqOfProof (realCPoly2 a b
              (.sub (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) (.mul (.atom 0) (.atom 0)))
              (.mul (.atom 1) (.atom 1)) rfl))))))
    let h0LtMul2R : θ₂ ⊢ₜ (realCZeroT <c ((r +c a) *c (r +c r))) :=
      realCLtOfLtOfLe (realCLtEqR hBSqPos hProdEqBSq) hProdLe
    realCPosOfMulPos h0LtMul2R h2RPos
  let hBwd : θb ⊢ₜ (realCZeroT <c (r +c a)) := orElimCtx (entailsRefl θb) hBwd1 hBwd2
  iffIntroValid hFwd hBwd)
  (by exact iffIntroValid_extEq _ _)

theorem complexSlitIff_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexSlitIff z).isPure = Bool.true := by
  have _ := hz; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure
  have _ := complexAbsMor_isPure
  dsimp only [complexSlitIff]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def complexNormSeq {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) : Γ ⟶ CauchySeq :=
  realCAddSeq ∘ Mor.pair (realCMulSeq ∘ Mor.pair sx sx) (realCMulSeq ∘ Mor.pair sy sy)

private def complexAbsSeq {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) : Γ ⟶ CauchySeq :=
  realCSqrtSeq ∘ complexNormSeq sx sy

private def slitSumSeq {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) : Γ ⟶ CauchySeq :=
  realCAddSeq ∘ Mor.pair (complexAbsSeq sx sy) sx

private theorem slitSeqs_isPure :
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq}, sx.isPure = Bool.true → sy.isPure = Bool.true →
      (complexNormSeq sx sy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq}, sx.isPure = Bool.true → sy.isPure = Bool.true →
      (complexAbsSeq sx sy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq}, sx.isPure = Bool.true → sy.isPure = Bool.true →
      (slitSumSeq sx sy).isPure = Bool.true) := by
  have _ := realCAddSeq_isPure; have _ := realCMulSeq_isPure; have _ := realCSqrtSeq_isPure
  refine ⟨fun _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def slitSumSeqCong {Γ : Ob} {z : Γ ⟶ ℂ} {sx sy : Γ ⟶ CauchySeq}
    (hzRe : complexRe z ≅ (realCProj ∘ sx)) (hzIm : complexIm z ≅ (realCProj ∘ sy)) :
    (complexAbs z +c (realCProj ∘ sx)) ≅ (realCProj ∘ slitSumSeq sx sy) :=
  let eqNorm : complexNormSq z ≅ (realCProj ∘ complexNormSeq sx sy) :=
    complexNormSqDef_cong z ⟫
    binCong realCAdd
      (binCong realCMul hzRe hzRe ⟫ realCMulProj_cong sx sx)
      (binCong realCMul hzIm hzIm ⟫ realCMulProj_cong sy sy) ⟫
    realCAddProj_cong (realCMulSeq ∘ Mor.pair sx sx) (realCMulSeq ∘ Mor.pair sy sy)
  let eqAbs : complexAbs z ≅ (realCProj ∘ complexAbsSeq sx sy) :=
    complexAbsDef_cong z ⟫ Proof.compCongR realCSqrt eqNorm ⟫ realCSqrtProj_cong (complexNormSeq sx sy)
  binCong realCAdd eqAbs (Protop.Proof.refl _) ⟫ realCAddProj_cong (complexAbsSeq sx sy) sx

private theorem slitSumSeqCong_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {sx sy : Γ ⟶ CauchySeq}
    {hzRe : complexRe z ≅ (realCProj ∘ sx)} {hzIm : complexIm z ≅ (realCProj ∘ sy)}
    (hRe : hzRe.isPure = Bool.true) (hIm : hzIm.isPure = Bool.true) :
    (slitSumSeqCong hzRe hzIm).isPure = Bool.true := by
  have _ := hRe; have _ := hIm; have ⟨_, _, _⟩ := slitSeqs_isPure
  have _ := realCOb_isPure; have _ := cauchySeq_isPure; have _ := realCProj_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCSqrt_isPure
  have _ := realCMulSeq_isPure; have _ := realCAddSeq_isPure; have _ := realCSqrtSeq_isPure
  have _ := complexNormSqMor_isPure; have _ := complexAbsMor_isPure
  have _ := @complexNormSqDef_cong_isPure; have _ := @complexAbsDef_cong_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCAddProj_cong_isPure; have _ := @realCSqrtProj_cong_isPure
  prove_pure

private def cauchySlitOfRealPosUniv :
    Valid ((realCZeroT <c Mor.fst (X := ℝ_C) (Y := ℝ_C)) ⇒ₜ (realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := CauchySeq ×ₜ CauchySeq
    let sx : Γ₀ ⟶ CauchySeq := Mor.fst; let sy : Γ₀ ⟶ CauchySeq := Mor.snd
    let z₀ : Γ₀ ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let m := realCProj ×ₘ realCProj
    let px := Proof.fstProdMap realCProj realCProj
    let py := Proof.sndProdMap realCProj realCProj
    let eqZ0 : (realCZeroT (Γ := ℝ_C ×ₜ ℝ_C) ∘ m) ≅ (realCProj ∘ z₀) :=
      realCZeroSubst m ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT
    let eqAnt : ((realCZeroT (Γ := ℂ) <c Mor.fst) ∘ m) ≅ (cauchyLtRel ∘ Mor.pair z₀ sx) :=
      realCLtSubst m _ _ ⟫ realCLtCong eqZ0 px ⟫ realCLtProj_cong z₀ sx
    let eqSum : ((complexAbs (Mor.id (X := ℂ)) +c Mor.fst) ∘ m) ≅ (realCProj ∘ slitSumSeq sx sy) :=
      binComp realCAdd m _ _ ⟫
      binCong realCAdd (complexAbsSubst m Mor.id ⟫ complexAbsCong (Protop.Proof.leftId m)) px ⟫
      slitSumSeqCong px py
    let eqCons : ((realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst)) ∘ m) ≅
        (cauchyLtRel ∘ Mor.pair z₀ (slitSumSeq sx sy)) :=
      realCLtSubst m _ _ ⟫ realCLtCong eqZ0 eqSum ⟫ realCLtProj_cong z₀ (slitSumSeq sx sy)
    let hBody : (cauchyLtRel ∘ Mor.pair z₀ sx) ⊢ₜ (cauchyLtRel ∘ Mor.pair z₀ (slitSumSeq sx sy)) :=
      cauchyLtRelElim (entailsRefl _)
        (let C := ((cauchyLtRel ∘ Mor.pair z₀ sx) ∘ Mor.fst) ∧ₜ
            ((cauchyAt (z₀ ∘ Mor.fst) Mor.snd +ᵣ
              (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
             cauchyAt (sx ∘ Mor.fst) Mor.snd)
         let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let k := natSucT (natSucT n); let mk := natSucT k
         let sx₁ := sx ∘ Mor.fst (Y := Ob.nat); let sy₁ := sy ∘ Mor.fst (Y := Ob.nat)
         let z₁ : (Γ₀ ×ₜ Ob.nat) ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
         let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ z₁ :=
           Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
         let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _))
           (andElim2 _ _)
         let hLeMk : C ⊢ₜ (n ≤ₙ mk) := natLeTrans (natLeSelfSuc C n) (natLeTrans (natLeSelfSuc C _) (natLeSelfSuc C _))
         let hXPos := cauchyPosLower hGtZ hLeMk
         let hAbsNN := cauchySqrtAtNonneg C (complexNormSeq sx₁ sy₁) mk
         let sum₁ := slitSumSeq sx sy ∘ Mor.fst (Y := Ob.nat)
         let eqAbs₁ : (complexAbsSeq sx sy ∘ Mor.fst (Y := Ob.nat)) ≅ complexAbsSeq sx₁ sy₁ :=
           Protop.Proof.ass realCSqrtSeq (complexNormSeq sx sy) Mor.fst ⟫
           Proof.compCongR realCSqrtSeq
             (Protop.Proof.ass realCAddSeq _ Mor.fst ⟫
              Proof.compCongR realCAddSeq
                (Protop.Proof.pairComp _ _ Mor.fst ⟫
                 Protop.Proof.pairCong
                   (Protop.Proof.ass realCMulSeq (Mor.pair sx sx) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sx sx Mor.fst))
                   (Protop.Proof.ass realCMulSeq (Mor.pair sy sy) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sy sy Mor.fst))))
         let eqSum₁ : sum₁ ≅ realCAddSeq ∘ Mor.pair (complexAbsSeq sx₁ sy₁) sx₁ :=
           Protop.Proof.ass realCAddSeq (Mor.pair (complexAbsSeq sx sy) sx) Mor.fst ⟫
           Proof.compCongR realCAddSeq (Protop.Proof.pairComp (complexAbsSeq sx sy) sx Mor.fst ⟫
             Protop.Proof.pairCong eqAbs₁ (Protop.Proof.refl _))
         let eqSumK := cauchyAtCong eqSum₁ (Protop.Proof.refl k) ⟫ realCAddEval (complexAbsSeq sx₁ sy₁) sx₁ k
         let eqZK : cauchyAt (z₀ ∘ Mor.fst (Y := Ob.nat)) k ≅ ratZeroT :=
           cauchyAtCong eqZ1 (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k
         let hGoal : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (z₀ ∘ Mor.fst) sum₁) :=
           cauchyAddPosIntro eqZK
             (eqSumK ⟫ ratPoly2 (cauchyAt (complexAbsSeq sx₁ sy₁) mk) (cauchyAt sx₁ mk) (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) rfl)
             hXPos hAbsNN
         entailsCong (Protop.Proof.refl C)
           (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ (slitSumSeq sx sy) Mor.fst)) ⟫
            Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ (slitSumSeq sx sy)) Mor.fst))
           hGoal)
    let step := validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBody)
    quotInd2 cauchyEquiv cauchyEquiv _ step)
    (by exact quotInd2_extEq _ _ _ _)

private theorem cauchySlitOfRealPosUniv_isPure : cauchySlitOfRealPosUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCAddSeq_isPure; have _ := realCSqrtSeq_isPure
  have _ := cauchyLtRel_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := complexAbsMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratRingOps_isPure
  have ⟨_, _, _⟩ := slitSeqs_isPure; have _ := @slitSumSeqCong_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyPosLower_isPure; have _ := @cauchySqrtAtNonneg_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeTrans_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratZeroSubst_isPure; have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCAddEval_isPure
  have _ := @cauchyAddPosIntro_isPure; have _ := @quotInd2_isPure
  dsimp only [cauchySlitOfRealPosUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def slitImW {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) : Γ ⟶ Ob.nat :=
  natSucT ((cauchyBound sx +ₙ cauchyBound sy) +ₙ cauchyBound sx)

private def slitImC0 {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) : Γ ⟶ Ob.nat :=
  let B := cauchyBound sx +ₙ cauchyBound sy
  let W := slitImW sx sy
  ((B +ₙ B) +ₙ natNumT 1) +ₙ ((cauchyBound sx +ₙ cauchyBound sx) +ₙ (W +ₙ (W +ₙ W)))

private def slitImK {Γ : Ob} (sx sy : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  (n +ₙ n) +ₙ expBoundFastT (slitImC0 sx sy)

private theorem slitImHelpers_isPure :
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq}, sx.isPure = Bool.true → sy.isPure = Bool.true →
      (slitImW sx sy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq}, sx.isPure = Bool.true → sy.isPure = Bool.true →
      (slitImC0 sx sy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {sx sy : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat},
      sx.isPure = Bool.true → sy.isPure = Bool.true → n.isPure = Bool.true →
      (slitImK sx sy n).isPure = Bool.true) := by
  have _ := @cauchyBound_isPure; have _ := @expBoundFastT_isPure
  refine ⟨fun _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ _ _ => by prove_pure⟩

private def ratSqLeOfAbsLe {Γ : Ob} {θ : Pred Γ} {u b : Γ ⟶ ℚₜ}
    (hAbs : θ ⊢ₜ (ratAbsT u ≤ᵣ b)) :
    θ ⊢ₜ ((u *ᵣ u) ≤ᵣ (b *ᵣ b)) :=
  let hULe : θ ⊢ₜ ((u *ᵣ u) ≤ᵣ (ratAbsT u *ᵣ ratAbsT u)) :=
    predCong (ratLeCong (Protop.Proof.refl _) (ratAbsMul_cong u u))
      (andElim1Ctx (ratAbsBound θ (u *ᵣ u)))
  let hAbsNN := ratAbsNonneg θ u
  let hBNN := ratLeTrans hAbsNN hAbs
  ratLeTrans hULe (ratMulLeMono hAbs hAbs hAbsNN hBNN)

private theorem ratSqLeOfAbsLe_isPure {Γ : Ob} {θ : Pred Γ} {u b : Γ ⟶ ℚₜ}
    {hAbs : θ ⊢ₜ (ratAbsT u ≤ᵣ b)} (hh : hAbs.isPure = Bool.true) :
    (ratSqLeOfAbsLe hAbs).isPure = Bool.true := by
  have _ := hh
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure; have _ := ratLeOp_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratAbsBound_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratMulLeMono_isPure
  prove_pure

private def ratAddLtCancelR {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((x +ᵣ y) <ᵣ (z +ᵣ y))) :
    θ ⊢ₜ (x <ᵣ z) :=
  predCong
    (ratLtCong
      (ratPoly2 x y (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl)
      (ratPoly2 z y (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl))
    (ratAddLtMonoL h (ratNegT y))

private theorem ratAddLtCancelR_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((x +ᵣ y) <ᵣ (z +ᵣ y))} (hh : h.isPure = Bool.true) :
    (ratAddLtCancelR h).isPure = Bool.true := by
  have _ := hh
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratLtOp_isPure; have _ := ratRingOps_isPure; have _ := @ratAddLtMonoL_isPure
  prove_pure

private def cauchySlitOfImStep {Γ : Ob} {θ : Pred Γ} {z sx sy sum : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (eqZ : z ≅ realCOfRatSeqMor ∘ ratZeroT)
    (eqSum : sum ≅ slitSumSeq sx sy)
    (hSqY : θ ⊢ₜ (ratPow2InvT (n +ₙ n) <ᵣ
      cauchyAt (realCMulSeq ∘ Mor.pair sy sy)
        (natSucT (natSucT (natSucT (natSucT (slitImK sx sy n) +ₙ natSucT (slitImK sx sy n))))))) :
    θ ⊢ₜ (cauchyLtRel ∘ Mor.pair z sum) :=
  let n₂ := n +ₙ n
  let Bx := cauchyBound sx; let By := cauchyBound sy
  let B := Bx +ₙ By; let W := slitImW sx sy; let C₀ := slitImC0 sx sy
  let cShift := expBoundFastT C₀
  let k := slitImK sx sy n
  let k1 := natSucT k; let p := natSucT k1
  let j := natSucT (natSucT (k1 +ₙ k1)); let j1 := natSucT j
  let ix := j1 +ₙ mulShift sx sx; let iy := j1 +ₙ mulShift sy sy
  let a := cauchyAt sx k1
  let xsq := cauchyAt sx ix; let ysq := cauchyAt sy iy
  let sqX := realCMulSeq ∘ Mor.pair sx sx; let sqY := realCMulSeq ∘ Mor.pair sy sy
  let q := cauchyAt (complexNormSeq sx sy) j
  let r := ratSqrtApprox q p
  let e := ratPow2InvT p; let ek := ratPow2InvT k
  -- (A) q = xsq^2 + ysq^2 <= (ratOfNat B)^2
  let eqQ : q ≅ ((xsq *ᵣ xsq) +ᵣ (ysq *ᵣ ysq)) :=
    realCAddEval sqX sqY j ⟫ binCong ratAdd (realCMulEval sx sx j1) (realCMulEval sy sy j1)
  let bX := ratOfNat Bx; let bY := ratOfNat By; let bB := ratOfNat B
  let hXSqLe := ratSqLeOfAbsLe (cauchyBoundSpec θ sx ix)
  let hYSqLe := ratSqLeOfAbsLe (cauchyBoundSpec θ sy iy)
  let hBXNN := ratOfNatNonneg θ Bx; let hBYNN := ratOfNatNonneg θ By
  let h2BxByNN : θ ⊢ₜ (ratZeroT ≤ᵣ ((bX *ᵣ bY) +ᵣ (bX *ᵣ bY))) :=
    let hOne := predCong (ratLeCong (ratMulZeroL_cong bY) (Protop.Proof.refl _)) (ratMulLeMonoR hBXNN hBYNN)
    predCong (ratLeCong (ratAddZeroL_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono hOne hOne)
  let hBSumLe : θ ⊢ₜ (((bX *ᵣ bX) +ᵣ (bY *ᵣ bY)) ≤ᵣ (bB *ᵣ bB)) :=
    let hAdd := ratAddLeMono (ratLeRefl θ ((bX *ᵣ bX) +ᵣ (bY *ᵣ bY))) h2BxByNN
    predCong
      (ratLeCong
        (ratAddZeroR_cong _)
        (ratPoly2 bX bY (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))))
          (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) rfl ⟫
         binCong ratMul (ratOfNatAdd_cong Bx By) (ratOfNatAdd_cong Bx By)))
      hAdd
  let hQLeBSq : θ ⊢ₜ (q ≤ᵣ (bB *ᵣ bB)) :=
    ratLeTrans (predCong (ratLeCong (Protop.Proof.sym eqQ) (Protop.Proof.refl _)) (ratAddLeMono hXSqLe hYSqLe)) hBSumLe
  let hMaxSpec := ratMaxSpec θ ratZeroT q
  let hQLeMax : θ ⊢ₜ (q ≤ᵣ ratMax ratZeroT q) := andElim2Ctx (andElim1Ctx hMaxSpec)
  let hMaxLeBSq : θ ⊢ₜ (ratMax ratZeroT q ≤ᵣ (bB *ᵣ bB)) :=
    let σMax := Mor.pair (Mor.id (X := Γ)) (bB *ᵣ bB)
    let hImp := forallElim (andElim2Ctx hMaxSpec) (bB *ᵣ bB)
    let eqZMax : ((ratZeroT (Γ := Γ) ∘ Mor.fst (Y := ℚₜ)) ∘ σMax) ≅ ratZeroT :=
      Protop.Proof.ass ratZeroT Mor.fst σMax ⟫
      Proof.compCongR ratZeroT (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId ratZeroT
    let eqQMax : ((q ∘ Mor.fst (Y := ℚₜ)) ∘ σMax) ≅ q :=
      Protop.Proof.ass q Mor.fst σMax ⟫
      Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q
    let eqAntMax : ((((ratZeroT (Γ := Γ) ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((q ∘ Mor.fst) ≤ᵣ Mor.snd)) ∘ σMax) ≅
        ((ratZeroT ≤ᵣ (bB *ᵣ bB)) ∧ₜ (q ≤ᵣ (bB *ᵣ bB))) :=
      andSubst σMax _ _ ⟫
      andCong
        (ratLeSubst σMax _ _ ⟫ ratLeCong eqZMax (Protop.Proof.pair2 _ _))
        (ratLeSubst σMax _ _ ⟫ ratLeCong eqQMax (Protop.Proof.pair2 _ _))
    let eqConsMax : (((ratMax ratZeroT q ∘ Mor.fst) ≤ᵣ Mor.snd) ∘ σMax) ≅ (ratMax ratZeroT q ≤ᵣ (bB *ᵣ bB)) :=
      ratLeSubst σMax _ _ ⟫
      ratLeCong (Protop.Proof.ass (ratMax ratZeroT q) Mor.fst σMax ⟫
        Proof.compCongR (ratMax ratZeroT q) (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId _)
        (Protop.Proof.pair2 _ _)
    impElim (predCong (impSubst σMax _ _ ⟫ impCong eqAntMax eqConsMax) hImp) (andIntro (ratSqNonneg θ bB) hQLeBSq)
  -- (B) r <= bB
  let hBounds := ratSqrtApproxBounds θ q p
  let hRNN := ratSqrtApproxNonneg θ q p
  let hRLeB : θ ⊢ₜ (r ≤ᵣ bB) :=
    ratLeOfSqLe hRNN (ratOfNatNonneg θ B) (ratLeTrans (andElim1Ctx hBounds) hMaxLeBSq)
  -- (C) xsq^2 + 2^(-n2) < q
  let hAddN2LtQ : θ ⊢ₜ (((xsq *ᵣ xsq) +ᵣ ratPow2InvT n₂) <ᵣ q) :=
    let hLt := ratAddLtMonoR (xsq *ᵣ xsq) hSqY
    predCong (ratLtCong (Protop.Proof.refl _) (Protop.Proof.sym (realCAddEval sqX sqY j ⟫ binCong ratAdd (realCMulEval sx sx j1) (Protop.Proof.refl _)))) hLt
  -- (D) q < r^2 + ek * ratOfNat ((B+B)+1)
  let c1 := (B +ₙ B) +ₙ natNumT 1
  let hKLeP : θ ⊢ₜ (k ≤ₙ p) := natLeTrans (natLeSelfSuc θ k) (natLeSelfSuc θ k1)
  let hELeEk : θ ⊢ₜ (e ≤ᵣ ek) := ratPow2InvAnti hKLeP
  let hELeOne : θ ⊢ₜ (e ≤ᵣ ratOneT) := ratPow2InvLeOne θ p
  let hTwoRELeC1 : θ ⊢ₜ (((r +ᵣ r) +ᵣ e) ≤ᵣ ratOfNat c1) :=
    let eqC1 : ((bB +ᵣ bB) +ᵣ ratOneT) ≅ ratOfNat c1 :=
      binCong ratAdd (ratOfNatAdd_cong B B) ratOne_eq_ratOfNatOne ⟫ ratOfNatAdd_cong (B +ₙ B) (natNumT 1)
    predCong (ratLeCong (Protop.Proof.refl _) eqC1) (ratAddLeMono (ratAddLeMono hRLeB hRLeB) hELeOne)
  let hRReNN : θ ⊢ₜ (ratZeroT ≤ᵣ ((r +ᵣ r) +ᵣ e)) :=
    let eqZ3 : ((ratZeroT (Γ := Γ) +ᵣ ratZeroT) +ᵣ ratZeroT) ≅ ratZeroT :=
      binCong ratAdd (ratAddZeroL_cong ratZeroT) (Protop.Proof.refl _) ⟫ ratAddZeroL_cong ratZeroT
    predCong (ratLeCong eqZ3 (Protop.Proof.refl _)) (ratAddLeMono (ratAddLeMono hRNN hRNN) (ratLeOfLt (ratPow2InvPos θ p)))
  let hErr1 : θ ⊢ₜ ((e *ᵣ ((r +ᵣ r) +ᵣ e)) ≤ᵣ (ek *ᵣ ratOfNat c1)) :=
    ratMulLeMono hELeEk hTwoRELeC1 hRReNN (ratLeOfLt (ratPow2InvPos θ k))
  let hQLtR2 : θ ⊢ₜ (q <ᵣ ((r *ᵣ r) +ᵣ (ek *ᵣ ratOfNat c1))) :=
    let hQLt := ratLtOfLeOfLt hQLeMax (andElim2Ctx hBounds)
    let hExp : θ ⊢ₜ (q <ᵣ ((r *ᵣ r) +ᵣ (e *ᵣ ((r +ᵣ r) +ᵣ e)))) :=
      predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 r e (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.add (.add (.atom 0) (.atom 0)) (.atom 1)))) rfl)) hQLt
    ratLtOfLtOfLe hExp (ratAddLeMonoR (r *ᵣ r) hErr1)
  -- (E) a^2 <= xsq^2 + ek * ratOfNat (Bx + Bx)
  let c2 := Bx +ₙ Bx
  let hK1LeJ : θ ⊢ₜ (k1 ≤ₙ j) :=
    natLeTrans (natLeAddR θ k1 k1) (natLeTrans (natLeSelfSuc θ (k1 +ₙ k1)) (natLeSelfSuc θ (natSucT (k1 +ₙ k1))))
  let hK1LeIx : θ ⊢ₜ (k1 ≤ₙ ix) := natLeTrans hK1LeJ (natLeTrans (natLeSelfSuc θ j) (natLeAddR θ j1 (mulShift sx sx)))
  let hDiffLe : θ ⊢ₜ (ratAbsT (a -ᵣ xsq) ≤ᵣ ek) :=
    ratLeTrans (cauchyModulus θ sx k1 ix)
      (predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong k))
        (ratAddLeMono (ratLeRefl θ (ratPow2InvT k1)) (ratPow2InvAnti hK1LeIx)))
  let hSumAbsLe : θ ⊢ₜ (ratAbsT (a +ᵣ xsq) ≤ᵣ ratOfNat c2) :=
    ratLeTrans (ratAbsAddLe θ a xsq)
      (predCong (ratLeCong (Protop.Proof.refl _) (ratOfNatAdd_cong Bx Bx)) (ratAddLeMono (cauchyBoundSpec θ sx k1) (cauchyBoundSpec θ sx ix)))
  let hASqLe : θ ⊢ₜ ((a *ᵣ a) ≤ᵣ ((xsq *ᵣ xsq) +ᵣ (ek *ᵣ ratOfNat c2))) :=
    let hProdAbs : θ ⊢ₜ (((a -ᵣ xsq) *ᵣ (a +ᵣ xsq)) ≤ᵣ (ek *ᵣ ratOfNat c2)) :=
      let h1 := predCong (ratLeCong (Protop.Proof.refl _) (ratAbsMul_cong (a -ᵣ xsq) (a +ᵣ xsq))) (andElim1Ctx (ratAbsBound θ ((a -ᵣ xsq) *ᵣ (a +ᵣ xsq))))
      let h2 := ratMulLeMono hDiffLe hSumAbsLe (ratAbsNonneg θ (a +ᵣ xsq)) (ratLeOfLt (ratPow2InvPos θ k))
      ratLeTrans h1 h2
    predCong
      (ratLeCong
        (ratPoly2 a xsq (.add (.mul (.atom 1) (.atom 1)) (.mul (.add (.atom 0) (.neg (.atom 1))) (.add (.atom 0) (.atom 1)))) (.mul (.atom 0) (.atom 0)) rfl)
        (Protop.Proof.refl _))
      (ratAddLeMonoR (xsq *ᵣ xsq) hProdAbs)
  -- (F) ek * ratOfNat C0 < 2^(-n2)
  let hExp : θ ⊢ₜ (natSucT C₀ ≤ₙ natPow2T cShift) := expBoundFastSpec θ C₀
  let hC0LtPow2 : θ ⊢ₜ (ratOfNat C₀ <ᵣ ratOfNat (natPow2T cShift)) := iffValidBwd (ratOfNatLtIff C₀ (natPow2T cShift)) hExp
  let hCShift : θ ⊢ₜ ((ratPow2InvT cShift *ᵣ ratOfNat C₀) <ᵣ ratOneT) :=
    let h1 := ratMulLtMonoR hC0LtPow2 (ratPow2InvPos θ cShift)
    predCong
      (ratLtCong
        (ratPoly2 (ratOfNat C₀) (ratPow2InvT cShift) (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl)
        (ratPoly2 (ratOfNat (natPow2T cShift)) (ratPow2InvT cShift) (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl ⟫ ratPow2InvMulPow2_cong cShift))
      h1
  let hErrBound : θ ⊢ₜ ((ek *ᵣ ratOfNat C₀) <ᵣ ratPow2InvT n₂) :=
    let h1 := ratMulLtMonoR hCShift (ratPow2InvPos θ n₂)
    predCong
      (ratLtCong
        (ratPoly3 (ratPow2InvT cShift) (ratOfNat C₀) (ratPow2InvT n₂)
          (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
          (.mul (.mul (.atom 2) (.atom 0)) (.atom 1)) rfl ⟫
         binCong ratMul (ratPow2InvAdd_cong n₂ cShift) (Protop.Proof.refl _))
        (ratMulOneL_cong (ratPow2InvT n₂)))
      h1
  -- (G) (ek + (ek + ek)) * ratOfNat W < (r*r) - (a*a)
  let threeEk := ek +ᵣ (ek +ᵣ ek)
  let eqC0Expand : (ek *ᵣ ratOfNat C₀) ≅ (((ek *ᵣ ratOfNat c1) +ᵣ (ek *ᵣ ratOfNat c2)) +ᵣ (threeEk *ᵣ ratOfNat W)) :=
    let eqW3 : ratOfNat (W +ₙ (W +ₙ W)) ≅ (ratOfNat W +ᵣ (ratOfNat W +ᵣ ratOfNat W)) :=
      Protop.Proof.sym (ratOfNatAdd_cong W (W +ₙ W)) ⟫ binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym (ratOfNatAdd_cong W W))
    let eqC23 : ratOfNat (c2 +ₙ (W +ₙ (W +ₙ W))) ≅ (ratOfNat c2 +ᵣ (ratOfNat W +ᵣ (ratOfNat W +ᵣ ratOfNat W))) :=
      Protop.Proof.sym (ratOfNatAdd_cong c2 (W +ₙ (W +ₙ W))) ⟫ binCong ratAdd (Protop.Proof.refl _) eqW3
    let eqAll : ratOfNat C₀ ≅ (ratOfNat c1 +ᵣ (ratOfNat c2 +ᵣ (ratOfNat W +ᵣ (ratOfNat W +ᵣ ratOfNat W)))) :=
      Protop.Proof.sym (ratOfNatAdd_cong c1 (c2 +ₙ (W +ₙ (W +ₙ W)))) ⟫ binCong ratAdd (Protop.Proof.refl _) eqC23
    Proof.compCongR ratMul (Protop.Proof.pairCong (Protop.Proof.refl ek) eqAll) ⟫
    ratPoly4 ek (ratOfNat c1) (ratOfNat c2) (ratOfNat W)
      (.mul (.atom 0) (.add (.atom 1) (.add (.atom 2) (.add (.atom 3) (.add (.atom 3) (.atom 3))))))
      (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) (.mul (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 3))) rfl
  let err1 := ek *ᵣ ratOfNat c1; let err2 := ek *ᵣ ratOfNat c2; let errW := threeEk *ᵣ ratOfNat W
  let hChain1 : θ ⊢ₜ (((a *ᵣ a) +ᵣ (err1 +ᵣ errW)) ≤ᵣ ((xsq *ᵣ xsq) +ᵣ (ek *ᵣ ratOfNat C₀))) :=
    let hAdd := ratAddLeMonoL hASqLe (err1 +ᵣ errW)
    predCong
      (ratLeCong
        (ratPoly3 (a *ᵣ a) err1 errW (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl)
        (ratPoly4 (xsq *ᵣ xsq) err2 err1 errW
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.atom 0) (.add (.add (.atom 2) (.atom 1)) (.atom 3))) rfl ⟫
         binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym eqC0Expand)))
      hAdd
  let hChain2 : θ ⊢ₜ (((xsq *ᵣ xsq) +ᵣ (ek *ᵣ ratOfNat C₀)) <ᵣ ((r *ᵣ r) +ᵣ err1)) :=
    ratLtTrans (ratAddLtMonoR (xsq *ᵣ xsq) hErrBound) (ratLtTrans hAddN2LtQ hQLtR2)
  let hChain3 : θ ⊢ₜ ((((a *ᵣ a) +ᵣ errW) +ᵣ err1) <ᵣ ((r *ᵣ r) +ᵣ err1)) :=
    predCong (ratLtCong (ratPoly3 (a *ᵣ a) err1 errW (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.add (.atom 0) (.atom 2)) (.atom 1)) rfl) (Protop.Proof.refl _))
      (ratLtOfLeOfLt hChain1 hChain2)
  let hGap : θ ⊢ₜ (errW <ᵣ ((r *ᵣ r) -ᵣ (a *ᵣ a))) :=
    predCong
      (ratLtCong
        (ratPoly2 errW (a *ᵣ a) (.add (.add (.atom 1) (.atom 0)) (.neg (.atom 1))) (.atom 0) rfl)
        (Protop.Proof.refl _))
      (ratAddLtMonoL (ratAddLtCancelR hChain3) (ratNegT (a *ᵣ a)))
  -- (H) Positivity & lower bound on r + a
  let hWPos : θ ⊢ₜ (ratZeroT <ᵣ ratOfNat W) := ratOfNatPosOfPos (natZeroLtSuc θ (B +ₙ Bx))
  let h3EkPos : θ ⊢ₜ (ratZeroT <ᵣ threeEk) := ratAddPosC (ratPow2InvPos θ k) (ratAddPosC (ratPow2InvPos θ k) (ratPow2InvPos θ k))
  let hErrWPos : θ ⊢ₜ (ratZeroT <ᵣ errW) := ratMulPos h3EkPos hWPos
  let hDiffSqPos : θ ⊢ₜ (ratZeroT <ᵣ ((r *ᵣ r) -ᵣ (a *ᵣ a))) := ratLtTrans hErrWPos hGap
  let hASqLtRSq : θ ⊢ₜ ((a *ᵣ a) <ᵣ (r *ᵣ r)) :=
    predCong (ratLtCong (ratAddZeroL_cong (a *ᵣ a)) (ratPoly2 r a (.add (.add (.mul (.atom 0) (.atom 0)) (.neg (.mul (.atom 1) (.atom 1)))) (.mul (.atom 1) (.atom 1))) (.mul (.atom 0) (.atom 0)) rfl))
      (ratAddLtMonoL hDiffSqPos (a *ᵣ a))
  let h0LtRSq : θ ⊢ₜ ((ratZeroT *ᵣ ratZeroT) <ᵣ (r *ᵣ r)) :=
    predCong (ratLtCong (Protop.Proof.sym (ratMulZeroL_cong ratZeroT)) (Protop.Proof.refl _)) (ratLtOfLeOfLt (ratSqNonneg θ a) hASqLtRSq)
  let hRPos : θ ⊢ₜ (ratZeroT <ᵣ r) := ratLtOfSqLt (ratLeRefl θ ratZeroT) hRNN h0LtRSq
  let hProdPos : θ ⊢ₜ (ratZeroT <ᵣ ((r +ᵣ a) *ᵣ (r -ᵣ a))) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 r a (.add (.mul (.atom 0) (.atom 0)) (.neg (.mul (.atom 1) (.atom 1)))) (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.neg (.atom 1)))) rfl))
      hDiffSqPos
  let hSumPos : θ ⊢ₜ (ratZeroT <ᵣ ((r +ᵣ a) +ᵣ (r -ᵣ a))) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 r a (.add (.atom 0) (.atom 0)) (.add (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.neg (.atom 1)))) rfl))
      (ratAddPosC hRPos hRPos)
  let hRmAPos : θ ⊢ₜ (ratZeroT <ᵣ (r -ᵣ a)) :=
    ratPosFactorOfPosProdSum
      (predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 (r +ᵣ a) (r -ᵣ a) (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl)) hProdPos)
      (predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 (r +ᵣ a) (r -ᵣ a) (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) rfl)) hSumPos)
  let hNegALeBx : θ ⊢ₜ (ratNegT a ≤ᵣ ratOfNat Bx) := ratLeTrans (andElim2Ctx (ratAbsBound θ a)) (cauchyBoundSpec θ sx k1)
  let hRmALeW : θ ⊢ₜ ((r -ᵣ a) ≤ᵣ ratOfNat W) :=
    let h1 := predCong (ratLeCong (Protop.Proof.refl _) (ratOfNatAdd_cong B Bx)) (ratAddLeMono hRLeB hNegALeBx)
    ratLeTrans h1 (iffValidBwd (ratOfNatLeIff (B +ₙ Bx) W) (natLeSelfSuc θ (B +ₙ Bx)))
  let θLe := θ ∧ₜ ((r +ᵣ a) ≤ᵣ threeEk)
  let hContra : θLe ⊢ₜ ff :=
    let hMul := ratMulLeMono (andElim2 _ _) (entailsTrans (andElim1 _ _) hRmALeW)
      (entailsTrans (andElim1 _ _) (ratLeOfLt hRmAPos)) (entailsTrans (andElim1 _ _) (ratLeOfLt h3EkPos))
    let hMulEq : θLe ⊢ₜ (((r *ᵣ r) -ᵣ (a *ᵣ a)) ≤ᵣ errW) :=
      predCong (ratLeCong (ratPoly2 r a (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.neg (.atom 1)))) (.add (.mul (.atom 0) (.atom 0)) (.neg (.mul (.atom 1) (.atom 1)))) rfl) (Protop.Proof.refl _)) hMul
    ratLtIrrefl (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) hGap) hMulEq)
  let h3EkLtRa : θ ⊢ₜ (threeEk <ᵣ (r +ᵣ a)) :=
    orElimCtx (entailsOfValid θ (ratLeDecidable (r +ᵣ a) threeEk))
      (ffElimCtx hContra (threeEk <ᵣ (r +ᵣ a))) (ratNotLeToLt (andElim2 _ _))
  let eqRaSum : (r +ᵣ a) ≅ cauchyAt sum k :=
    binCong ratAdd (Protop.Proof.sym (realCSqrtSeqAt_cong (complexNormSeq sx sy) k1 ⟫ realCSqrtTermAsApprox_loc (complexNormSeq sx sy) k1)) (Protop.Proof.refl _) ⟫
    Protop.Proof.sym (cauchyAtCong eqSum (Protop.Proof.refl k) ⟫ realCAddEval (complexAbsSeq sx sy) sx k)
  let eqZ0Add : (cauchyAt z k +ᵣ threeEk) ≅ threeEk :=
    binCong ratAdd (cauchyAtCong eqZ (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k) (Protop.Proof.refl _) ⟫ ratAddZeroL_cong threeEk
  cauchyLtRelIntro k (predCong (ratLtCong (Protop.Proof.sym eqZ0Add) eqRaSum) h3EkLtRa)

private theorem cauchySlitOfImStep_isPure {Γ : Ob} {θ : Pred Γ} {z sx sy sum : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    {eqZ : z ≅ realCOfRatSeqMor ∘ ratZeroT} {eqSum : sum ≅ slitSumSeq sx sy}
    {hSqY : θ ⊢ₜ (ratPow2InvT (n +ₙ n) <ᵣ
      cauchyAt (realCMulSeq ∘ Mor.pair sy sy)
        (natSucT (natSucT (natSucT (natSucT (slitImK sx sy n) +ₙ natSucT (slitImK sx sy n))))))}
    (heqZ : eqZ.isPure = Bool.true) (heqSum : eqSum.isPure = Bool.true) (hhSqY : hSqY.isPure = Bool.true) :
    (cauchySlitOfImStep eqZ eqSum hSqY).isPure = Bool.true := by
  have _ := heqZ; have _ := heqSum; have _ := hhSqY
  have _ := cauchySeq_isPure; have _ := cauchyLtRel_isPure; have _ := realCOfRatSeqMor_isPure
  have _ := realCMulSeq_isPure; have _ := realCAddSeq_isPure; have _ := realCSqrtSeq_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratNeg_isPure; have _ := ratAbs_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratRingOps_isPure
  have _ := @cauchyBound_isPure; have _ := @expBoundFastT_isPure; have _ := @mulShift_isPure
  have _ := @ratSqrtApprox_helpers_isPure; have ⟨_, _, _⟩ := slitSeqs_isPure; have ⟨_, _, _⟩ := slitImHelpers_isPure
  have _ := @cauchyAt_isPure; have _ := @cauchyAtCong_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCAddEval_isPure; have _ := @realCMulEval_isPure; have _ := @realCSqrtSeqAt_cong_isPure
  have _ := @realCSqrtTermAsApprox_loc_isPure; have _ := @ratSqNonneg_isPure; have _ := @ratSqLeOfAbsLe_isPure
  have _ := @cauchyBoundSpec_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @ratOfNatLeIff_isPure; have _ := @ratOfNatLtIff_isPure; have _ := @ratOfNatPosOfPos_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratMaxSpec_isPure; have _ := @forallElim_isPure
  have _ := @ratSqrtApproxBounds_isPure; have _ := @ratSqrtApproxNonneg_isPure; have _ := @ratLeOfSqLe_isPure; have _ := @ratLtOfSqLt_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvLeOne_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeAddR_isPure; have _ := @natLeTrans_isPure; have _ := @natZeroLtSuc_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsAddLe_isPure; have _ := @ratAbsMul_cong_isPure; have _ := @ratAbsBound_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @expBoundFastSpec_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @ratPosFactorOfPosProdSum_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

private def cauchySlitOfImApartUniv :
    Valid ((Mor.snd (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ⇒ₜ (realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := CauchySeq ×ₜ CauchySeq
    let sx : Γ₀ ⟶ CauchySeq := Mor.fst; let sy : Γ₀ ⟶ CauchySeq := Mor.snd
    let z₀ : Γ₀ ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let m := realCProj ×ₘ realCProj
    let px := Proof.fstProdMap realCProj realCProj
    let py := Proof.sndProdMap realCProj realCProj
    let eqZ0 : (realCZeroT (Γ := ℝ_C ×ₜ ℝ_C) ∘ m) ≅ (realCProj ∘ z₀) :=
      realCZeroSubst m ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT
    let antC := (cauchyLtRel ∘ Mor.pair sy z₀) ∨ₜ (cauchyLtRel ∘ Mor.pair z₀ sy)
    let eqAnt : ((Mor.snd (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ∘ m) ≅ antC :=
      realCApartSubst m Mor.snd realCZeroT ⟫ realCApartCong py eqZ0 ⟫
      orCong (realCLtProj_cong sy z₀) (realCLtProj_cong z₀ sy)
    let eqSum : ((complexAbs (Mor.id (X := ℂ)) +c Mor.fst) ∘ m) ≅ (realCProj ∘ slitSumSeq sx sy) :=
      binComp realCAdd m _ _ ⟫
      binCong realCAdd (complexAbsSubst m Mor.id ⟫ complexAbsCong (Protop.Proof.leftId m)) px ⟫
      slitSumSeqCong px py
    let consC := cauchyLtRel ∘ Mor.pair z₀ (slitSumSeq sx sy)
    let eqCons : ((realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst)) ∘ m) ≅ consC :=
      realCLtSubst m _ _ ⟫ realCLtCong eqZ0 eqSum ⟫ realCLtProj_cong z₀ (slitSumSeq sx sy)
    let mkBranch := fun (isPos : Bool) =>
      let _ := isPos; True
    let _ := mkBranch
    let bNeg : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair sy z₀)) ⊢ₜ consC :=
      cauchyLtRelElim (andElim2 _ _)
        (let C := ((antC ∧ₜ (cauchyLtRel ∘ Mor.pair sy z₀)) ∘ Mor.fst) ∧ₜ
            ((cauchyAt (sy ∘ Mor.fst) Mor.snd +ᵣ
              (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
             cauchyAt (z₀ ∘ Mor.fst) Mor.snd)
         let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let sx₁ := sx ∘ Mor.fst (Y := Ob.nat); let sy₁ := sy ∘ Mor.fst (Y := Ob.nat)
         let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ realCOfRatSeqMor ∘ ratZeroT :=
           Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
         let k1 := natSucT (slitImK sx₁ sy₁ n)
         let j1 := natSucT (natSucT (natSucT (k1 +ₙ k1)))
         let hNLeJ1 : C ⊢ₜ (n ≤ₙ j1) :=
           let k := slitImK sx₁ sy₁ n
           natLeTrans (natLeAddR C n n)
             (natLeTrans (natLeAddR C (n +ₙ n) (expBoundFastT (slitImC0 sx₁ sy₁)))
               (natLeTrans (natLeSelfSuc C k)
                 (natLeTrans (natLeAddR C k1 k1)
                   (natLeTrans (natLeSelfSuc C _) (natLeTrans (natLeSelfSuc C _) (natLeSelfSuc C _))))))
         let hLtZ := predCong (ratLtCong (Protop.Proof.refl _) (cauchyAtCong eqZ1 (Protop.Proof.refl n))) (andElim2 _ _)
         let hSq := cauchySqLowerOfNeg hLtZ hNLeJ1
         let eqSum1 : (slitSumSeq sx sy ∘ Mor.fst (Y := Ob.nat)) ≅ slitSumSeq sx₁ sy₁ :=
           Protop.Proof.ass realCAddSeq _ Mor.fst ⟫
           Proof.compCongR realCAddSeq (Protop.Proof.pairComp _ sx Mor.fst ⟫
             Protop.Proof.pairCong
               (Protop.Proof.ass realCSqrtSeq _ Mor.fst ⟫ Proof.compCongR realCSqrtSeq
                 (Protop.Proof.ass realCAddSeq _ Mor.fst ⟫ Proof.compCongR realCAddSeq
                   (Protop.Proof.pairComp _ _ Mor.fst ⟫ Protop.Proof.pairCong
                     (Protop.Proof.ass realCMulSeq (Mor.pair sx sx) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sx sx Mor.fst))
                     (Protop.Proof.ass realCMulSeq (Mor.pair sy sy) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sy sy Mor.fst)))))
               (Protop.Proof.refl _))
         let hGoal := cauchySlitOfImStep eqZ1 eqSum1 hSq
         entailsCong (Protop.Proof.refl C)
           (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ (slitSumSeq sx sy) Mor.fst)) ⟫
            Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ (slitSumSeq sx sy)) Mor.fst))
           hGoal)
    let bPos : (antC ∧ₜ (cauchyLtRel ∘ Mor.pair z₀ sy)) ⊢ₜ consC :=
      cauchyLtRelElim (andElim2 _ _)
        (let C := ((antC ∧ₜ (cauchyLtRel ∘ Mor.pair z₀ sy)) ∘ Mor.fst) ∧ₜ
            ((cauchyAt (z₀ ∘ Mor.fst) Mor.snd +ᵣ
              (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
             cauchyAt (sy ∘ Mor.fst) Mor.snd)
         let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let sx₁ := sx ∘ Mor.fst (Y := Ob.nat); let sy₁ := sy ∘ Mor.fst (Y := Ob.nat)
         let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ realCOfRatSeqMor ∘ ratZeroT :=
           Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
         let k1 := natSucT (slitImK sx₁ sy₁ n)
         let j1 := natSucT (natSucT (natSucT (k1 +ₙ k1)))
         let hNLeJ1 : C ⊢ₜ (n ≤ₙ j1) :=
           let k := slitImK sx₁ sy₁ n
           natLeTrans (natLeAddR C n n)
             (natLeTrans (natLeAddR C (n +ₙ n) (expBoundFastT (slitImC0 sx₁ sy₁)))
               (natLeTrans (natLeSelfSuc C k)
                 (natLeTrans (natLeAddR C k1 k1)
                   (natLeTrans (natLeSelfSuc C _) (natLeTrans (natLeSelfSuc C _) (natLeSelfSuc C _))))))
         let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
         let hSq := cauchySqLowerOfPos hGtZ hNLeJ1
         let eqSum1 : (slitSumSeq sx sy ∘ Mor.fst (Y := Ob.nat)) ≅ slitSumSeq sx₁ sy₁ :=
           Protop.Proof.ass realCAddSeq _ Mor.fst ⟫
           Proof.compCongR realCAddSeq (Protop.Proof.pairComp _ sx Mor.fst ⟫
             Protop.Proof.pairCong
               (Protop.Proof.ass realCSqrtSeq _ Mor.fst ⟫ Proof.compCongR realCSqrtSeq
                 (Protop.Proof.ass realCAddSeq _ Mor.fst ⟫ Proof.compCongR realCAddSeq
                   (Protop.Proof.pairComp _ _ Mor.fst ⟫ Protop.Proof.pairCong
                     (Protop.Proof.ass realCMulSeq (Mor.pair sx sx) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sx sx Mor.fst))
                     (Protop.Proof.ass realCMulSeq (Mor.pair sy sy) Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sy sy Mor.fst)))))
               (Protop.Proof.refl _))
         let hGoal := cauchySlitOfImStep eqZ1 eqSum1 hSq
         entailsCong (Protop.Proof.refl C)
           (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ (slitSumSeq sx sy) Mor.fst)) ⟫
            Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ (slitSumSeq sx sy)) Mor.fst))
           hGoal)
    let hBody : antC ⊢ₜ consC :=
      orElimCtx (entailsRefl antC)
        (entailsTrans (andIntro (andElim1 _ _) (andElim2 _ _)) bNeg)
        (entailsTrans (andIntro (andElim1 _ _) (andElim2 _ _)) bPos)
    let step := validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBody)
    quotInd2 cauchyEquiv cauchyEquiv _ step)
    (by exact quotInd2_extEq _ _ _ _)

private theorem cauchySlitOfImApartUniv_isPure : cauchySlitOfImApartUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCAddSeq_isPure; have _ := realCSqrtSeq_isPure
  have _ := cauchyLtRel_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCAdd_isPure; have _ := complexAbsMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  have ⟨_, _, _⟩ := slitSeqs_isPure; have ⟨_, _, _⟩ := slitImHelpers_isPure; have _ := @slitSumSeqCong_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCApartSubst_isPure; have _ := @realCApartCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchySqLowerOfNeg_isPure; have _ := @cauchySqLowerOfPos_isPure
  have _ := @cauchySlitOfImStep_isPure; have _ := @natLeAddR_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeTrans_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratZeroSubst_isPure; have _ := @quotInd2_isPure
  dsimp only [cauchySlitOfImApartUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitOfRealPos {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (realCZeroT <c complexRe z)) :
    Valid (realCZeroT <c (complexAbs z +c complexRe z)) := Protop.Proof.delayFalse (fun () =>
  let eqAnt : ((realCZeroT (Γ := ℂ) <c Mor.fst) ∘ z) ≅ (realCZeroT <c complexRe z) :=
    realCLtSubst z realCZeroT Mor.fst ⟫ realCLtCong (realCZeroSubst z) (Protop.Proof.refl _)
  let eqCons : ((realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst)) ∘ z) ≅
      (realCZeroT <c (complexAbs z +c complexRe z)) :=
    realCLtSubst z realCZeroT _ ⟫
    realCLtCong (realCZeroSubst z)
      (binComp realCAdd z _ _ ⟫ binCong realCAdd (complexAbsSubst z Mor.id ⟫ complexAbsCong (Protop.Proof.leftId z)) (Protop.Proof.refl _))
  impElimValid (validCong (impSubst z _ _ ⟫ impCong eqAnt eqCons) (validSubst z cauchySlitOfRealPosUniv)) h)
  (by exact impElimValid_extEq _ _)

theorem complexSlitOfRealPos_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (realCZeroT <c complexRe z)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitOfRealPos z h).isPure = Bool.true := by
  have _ := hz; have _ := hh; have _ := cauchySlitOfRealPosUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := complexAbsMor_isPure; have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  dsimp only [complexSlitOfRealPos]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitOfImApart {Γ : Ob} (z : Γ ⟶ ℂ) (h : Valid (complexIm z #c realCZeroT)) :
    Valid (realCZeroT <c (complexAbs z +c complexRe z)) := Protop.Proof.delayFalse (fun () =>
  let eqAnt : ((Mor.snd (X := ℝ_C) (Y := ℝ_C) #c realCZeroT) ∘ z) ≅ (complexIm z #c realCZeroT) :=
    realCApartSubst z Mor.snd realCZeroT ⟫ realCApartCong (Protop.Proof.refl _) (realCZeroSubst z)
  let eqCons : ((realCZeroT <c (complexAbs (Mor.id (X := ℂ)) +c Mor.fst)) ∘ z) ≅
      (realCZeroT <c (complexAbs z +c complexRe z)) :=
    realCLtSubst z realCZeroT _ ⟫
    realCLtCong (realCZeroSubst z)
      (binComp realCAdd z _ _ ⟫ binCong realCAdd (complexAbsSubst z Mor.id ⟫ complexAbsCong (Protop.Proof.leftId z)) (Protop.Proof.refl _))
  impElimValid (validCong (impSubst z _ _ ⟫ impCong eqAnt eqCons) (validSubst z cauchySlitOfImApartUniv)) h)
  (by exact impElimValid_extEq _ _)

theorem complexSlitOfImApart_isPure {Γ : Ob} {z : Γ ⟶ ℂ} {h : Valid (complexIm z #c realCZeroT)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitOfImApart z h).isPure = Bool.true := by
  have _ := hz; have _ := hh; have _ := cauchySlitOfImApartUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := @realCApartSubst_isPure; have _ := @realCApartCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := complexAbsMor_isPure; have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  dsimp only [complexSlitOfImApart]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

-- 5.3 Closed-form slit square root `complexSlitSqrt`

private abbrev complexSlitS : ComplexSlit ⟶ ℝ_C :=
  complexAbs complexSlitInc +c complexRe complexSlitInc

private abbrev complexSlitU : ComplexSlit ⟶ ℝ_C :=
  realCSqrtT (realCHalfT complexSlitS)

private abbrev complexSlitTwoU : ComplexSlit ⟶ ℝ_C :=
  realCScaleNatT (natNumT 2) complexSlitU

private def cauchyHalfSqrtDoublePosUniv :
    Valid ((realCZeroT <c Mor.id (X := ℝ_C)) ⇒ₜ
      (realCZeroT <c realCScaleNatT (natNumT 2) (realCSqrtT (realCHalfT Mor.id)))) :=
  Protop.Proof.delayFalse (fun () =>
    let s : CauchySeq ⟶ CauchySeq := Mor.id
    let z₀ : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let halfRatSeq : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratPow2InvT (natNumT 1)
    let halfSeq := realCMulSeq ∘ Mor.pair halfRatSeq s
    let sqrtHalfSeq := realCSqrtSeq ∘ halfSeq
    let scale2Seq := realCScaleNatSeq ∘ Mor.pair (natNumT 2) sqrtHalfSeq
    let eqZ0 : (realCZeroT (Γ := ℝ_C) ∘ realCProj) ≅ (realCProj ∘ z₀) :=
      realCZeroSubst realCProj ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT
    let eqAnt : ((realCZeroT (Γ := ℝ_C) <c Mor.id) ∘ realCProj) ≅ (cauchyLtRel ∘ Mor.pair z₀ s) :=
      realCLtSubst realCProj _ _ ⟫ realCLtCong eqZ0 (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj)) ⟫
      realCLtProj_cong z₀ s
    let eqHalf : realCHalfT (realCProj ∘ s) ≅ (realCProj ∘ halfSeq) :=
      realCHalfDef_cong (realCProj ∘ s) ⟫
      binCong realCMul (realCOfRatAsProj (ratPow2InvT (natNumT 1))) (Protop.Proof.refl _) ⟫
      realCMulProj_cong halfRatSeq s
    let eqSqrtHalf : realCSqrtT (realCHalfT (realCProj ∘ s)) ≅ (realCProj ∘ sqrtHalfSeq) :=
      Proof.compCongR realCSqrt eqHalf ⟫ realCSqrtProj_cong halfSeq
    let eqScale2 : (realCScaleNatT (natNumT 2) (realCSqrtT (realCHalfT Mor.id)) ∘ realCProj) ≅ (realCProj ∘ scale2Seq) :=
      binComp realCScaleNat realCProj (natNumT 2) (realCSqrtT (realCHalfT Mor.id)) ⟫
      binCong realCScaleNat (natNumSubst 2 realCProj)
        (Protop.Proof.ass realCSqrt (realCHalfT Mor.id) realCProj ⟫
         Proof.compCongR realCSqrt
           (realCHalfSubst realCProj Mor.id ⟫
            realCHalfCong (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj))) ⟫
         eqSqrtHalf) ⟫
      realCScaleNatProj_cong (natNumT 2) sqrtHalfSeq
    let eqCons : ((realCZeroT <c realCScaleNatT (natNumT 2) (realCSqrtT (realCHalfT Mor.id))) ∘ realCProj) ≅
        (cauchyLtRel ∘ Mor.pair z₀ scale2Seq) :=
      realCLtSubst realCProj _ _ ⟫ realCLtCong eqZ0 eqScale2 ⟫ realCLtProj_cong z₀ scale2Seq
    let hBody : (cauchyLtRel ∘ Mor.pair z₀ s) ⊢ₜ (cauchyLtRel ∘ Mor.pair z₀ scale2Seq) :=
      cauchyLtRelElim (entailsRefl _)
        (let C := ((cauchyLtRel ∘ Mor.pair z₀ s) ∘ Mor.fst) ∧ₜ
            ((cauchyAt (z₀ ∘ Mor.fst) Mor.snd +ᵣ
              (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
             cauchyAt (s ∘ Mor.fst) Mor.snd)
         let n : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let s₁ := s ∘ Mor.fst (Y := Ob.nat)
         let z₁ : (CauchySeq ×ₜ Ob.nat) ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
         let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ z₁ :=
           Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
         let m₀ := natSucT n
         let k := natSucT m₀
         let k1 := natSucT k
         let e2 := expBoundT (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 2)
         let k' := k +ₙ e2
         let p := natSucT k'
         let j := natSucT (natSucT (k' +ₙ k'))
         let halfRat₁ := realCOfRatSeqMor ∘ ratPow2InvT (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 1)
         let idx := j +ₙ mulShift halfRat₁ s₁
         let hNLeIdx : C ⊢ₜ (n ≤ₙ idx) :=
           natLeTrans (natLeSelfSuc C n)
             (natLeTrans (natLeSelfSuc C m₀)
               (natLeTrans (natLeAddR C k e2)
                 (natLeTrans (natLeAddR C k' k')
                   (natLeTrans (natLeSelfSuc C _) (natLeTrans (natLeSelfSuc C _) (natLeAddR C j _))))))
         let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
         let hSLower := cauchyPosLower hGtZ hNLeIdx
         let hHalfMul := ratMulLtMonoR hSLower (ratPow2InvPos C (natNumT 1))
         let eqEm0 : (ratPow2InvT n *ᵣ ratPow2InvT (natNumT 1)) ≅ ratPow2InvT m₀ :=
           ratPow2InvAdd_cong n (natNumT 1) ⟫
           ratPow2InvCong (natPoly1 n (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
         let halfSeq₁ := realCMulSeq ∘ Mor.pair halfRat₁ s₁
         let q := cauchyAt halfSeq₁ j
         let eqHalfSeq₁ : (halfSeq ∘ Mor.fst (Y := Ob.nat)) ≅ halfSeq₁ :=
           Protop.Proof.ass realCMulSeq _ Mor.fst ⟫
           Proof.compCongR realCMulSeq (Protop.Proof.pairComp halfRatSeq s Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.ass realCOfRatSeqMor _ Mor.fst ⟫
               Proof.compCongR realCOfRatSeqMor (ratPow2InvSubst Mor.fst (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 Mor.fst))) (Protop.Proof.refl _))
         let eqQMul : (cauchyAt s₁ idx *ᵣ ratPow2InvT (natNumT 1)) ≅ q :=
           ratPoly2 (cauchyAt s₁ idx) (ratPow2InvT (natNumT 1)) (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl ⟫
           binCong ratMul (Protop.Proof.sym (realCOfRatSeqAt_cong (ratPow2InvT (natNumT 1)) idx)) (Protop.Proof.refl _) ⟫
           Protop.Proof.sym (realCMulEval halfRat₁ s₁ j)
         let hEm0LtQ : C ⊢ₜ (ratPow2InvT m₀ <ᵣ q) :=
           predCong (ratLtCong eqEm0 eqQMul) hHalfMul
         let r := ratSqrtApprox q p; let e := ratPow2InvT p
         let hBounds := ratSqrtApproxBounds C q p
         let hMaxSpec := ratMaxSpec C ratZeroT q
         let hEm0SqLtRE : C ⊢ₜ ((ratPow2InvT m₀ *ᵣ ratPow2InvT m₀) <ᵣ ((r +ᵣ e) *ᵣ (r +ᵣ e))) :=
           let hLeOne := ratMulLeMonoR (ratPow2InvLeOne C m₀) (ratLeOfLt (ratPow2InvPos C m₀))
           let hEm0SqLeEm0 := predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneL_cong (ratPow2InvT m₀))) hLeOne
           ratLtOfLeOfLt hEm0SqLeEm0 (ratLtTrans (ratLtOfLtOfLe hEm0LtQ (andElim2Ctx (andElim1Ctx hMaxSpec))) (andElim2Ctx hBounds))
         let hREPos := ratAddLeMono (ratSqrtApproxNonneg C q p) (ratLeOfLt (ratPow2InvPos C p)) |> fun h =>
           predCong (ratLeCong (ratAddZeroL_cong ratZeroT) (Protop.Proof.refl _)) h
         let hEm0LtRE := ratLtOfSqLt (ratLeOfLt (ratPow2InvPos C m₀)) hREPos hEm0SqLtRE
         let em0 := ratPow2InvT m₀; let ek := ratPow2InvT k; let ek1 := ratPow2InvT k1
         let hDoubleRE : C ⊢ₜ ((em0 +ᵣ em0) <ᵣ ((r +ᵣ r) +ᵣ (e +ᵣ e))) :=
           predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 r e (.add (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.add (.add (.atom 0) (.atom 0)) (.add (.atom 1) (.atom 1))) rfl))
             (ratLtTrans (ratAddLtMonoL hEm0LtRE em0) (ratAddLtMonoR (r +ᵣ e) hEm0LtRE))
         let hOneLeE2 : C ⊢ₜ (natNumT 1 ≤ₙ e2) :=
           let C1 := C ∧ₜ (e2 ≤ₙ natZeroT)
           let hContra : C1 ⊢ₜ ff :=
             let hE2Eq0 : C1 ⊢ₜ (e2 =ₜ natZeroT) := natLeAntisym (andElim2 _ _) (natZeroLe C1 e2)
             let hPow2Eq1 : C1 ⊢ₜ (natPow2T e2 =ₜ natNumT 1) :=
               eqTrans (eqCong pow2 hE2Eq0) (entailsOfValid C1 (eqOfProof pow2Zero_cong))
             let h3LePow : C1 ⊢ₜ (natNumT 3 ≤ₙ natPow2T e2) :=
               predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 2)) (Protop.Proof.refl _)) (expBoundSpec C1 (natNumT 2))
             let h3Le1 : C1 ⊢ₜ (natNumT 3 ≤ₙ natNumT 1) :=
               eqTrans (eqBinCong monus (eqReflEntails C1 (natNumT 3)) (eqSymm hPow2Eq1)) h3LePow
             natNumLeFalse 3 1 (by decide) h3Le1
           orElimCtx (entailsOfValid C (natLeDecidable e2 natZeroT))
             (ffElimCtx hContra (natNumT 1 ≤ₙ e2))
             (predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 0)) (Protop.Proof.refl _))
               (natNotLeToLt (andElim2 _ _)))
         let hK1LeK' : C ⊢ₜ (k1 ≤ₙ k') :=
           predCong (natLeCong (natPoly1 k (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl) (Protop.Proof.refl _))
             (natAddLeMono (natLeRefl C k) hOneLeE2)
         let hK1SucLeP : C ⊢ₜ (natSucT k1 ≤ₙ p) :=
           eqTrans (entailsOfValid C (eqOfProof (monusSucSuc_cong k1 k'))) hK1LeK'
         let hELe : C ⊢ₜ (e ≤ᵣ ratPow2InvT (natSucT k1)) := ratPow2InvAnti hK1SucLeP
         let h2ELeEk1 : C ⊢ₜ ((e +ᵣ e) ≤ᵣ ek1) :=
           predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong k1)) (ratAddLeMono hELe hELe)
         let hEk1LtEk : C ⊢ₜ (ek1 <ᵣ ek) :=
           predCong (ratLtCong (ratAddZeroR_cong ek1) (ratPow2InvHalf_cong k)) (ratAddLtMonoR ek1 (ratPow2InvPos C k1))
         let h2ELtEk : C ⊢ₜ ((e +ᵣ e) <ᵣ ek) := ratLtOfLeOfLt h2ELeEk1 hEk1LtEk
         let hLhsChain : C ⊢ₜ (((ek +ᵣ (ek +ᵣ ek)) +ᵣ (e +ᵣ e)) <ᵣ (em0 +ᵣ em0)) :=
           let eqEm0Half : (ek +ᵣ ek) ≅ em0 := ratPow2InvHalf_cong m₀
           let eqFourEk : ((ek +ᵣ (ek +ᵣ ek)) +ᵣ ek) ≅ (em0 +ᵣ em0) :=
             ratPoly1 ek (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
               (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
             binCong ratAdd eqEm0Half eqEm0Half
           predCong (ratLtCong (Protop.Proof.refl _) eqFourEk) (ratAddLtMonoR (ek +ᵣ (ek +ᵣ ek)) h2ELtEk)
         let h3EkLtRR : C ⊢ₜ ((ek +ᵣ (ek +ᵣ ek)) <ᵣ (r +ᵣ r)) :=
           ratAddLtCancelR (ratLtTrans hLhsChain hDoubleRE)
         let sqrtHalf₁ := realCSqrtSeq ∘ halfSeq₁
         let eqSqrtHalf₁ : (sqrtHalfSeq ∘ Mor.fst (Y := Ob.nat)) ≅ sqrtHalf₁ :=
           Protop.Proof.ass realCSqrtSeq halfSeq Mor.fst ⟫ Proof.compCongR realCSqrtSeq eqHalfSeq₁
         let scale2₁ := realCScaleNatSeq ∘ Mor.pair (natNumT 2) sqrtHalf₁
         let eqScale2₁ : (scale2Seq ∘ Mor.fst (Y := Ob.nat)) ≅ scale2₁ :=
           Protop.Proof.ass realCScaleNatSeq _ Mor.fst ⟫
           Proof.compCongR realCScaleNatSeq (Protop.Proof.pairComp (natNumT 2) sqrtHalfSeq Mor.fst ⟫
             Protop.Proof.pairCong (natNumSubst 2 Mor.fst) eqSqrtHalf₁)
         let eq2Rat : ratOfNat (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 2) ≅ (ratOneT +ᵣ ratOneT) :=
           Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumAdd_cong 1 1)) ⟫
           Protop.Proof.sym (ratOfNatAdd_cong (natNumT 1) (natNumT 1)) ⟫
           binCong ratAdd (Protop.Proof.sym ratOne_eq_ratOfNatOne) (Protop.Proof.sym ratOne_eq_ratOfNatOne)
         let eqRRScale : (r +ᵣ r) ≅ cauchyAt (scale2Seq ∘ Mor.fst (Y := Ob.nat)) k :=
           Protop.Proof.sym (ratPoly1 r (.mul (.add .one .one) (.atom 0)) (.add (.atom 0) (.atom 0)) rfl) ⟫
           binCong ratMul (Protop.Proof.sym eq2Rat)
             (Protop.Proof.sym (realCSqrtSeqAt_cong halfSeq₁ k' ⟫ realCSqrtTermAsApprox_loc halfSeq₁ k')) ⟫
           Protop.Proof.sym (cauchyAtCong eqScale2₁ (Protop.Proof.refl k) ⟫ realCScaleNatEval (natNumT 2) sqrtHalf₁ k)
         let eqZK : (cauchyAt (z₀ ∘ Mor.fst (Y := Ob.nat)) k +ᵣ (ek +ᵣ (ek +ᵣ ek))) ≅ (ek +ᵣ (ek +ᵣ ek)) :=
           binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k) (Protop.Proof.refl _) ⟫
           ratAddZeroL_cong _
         let hGoal : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (z₀ ∘ Mor.fst) (scale2Seq ∘ Mor.fst)) :=
           cauchyLtRelIntro k (predCong (ratLtCong (Protop.Proof.sym eqZK) eqRRScale) h3EkLtRR)
         entailsCong (Protop.Proof.refl C)
           (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ scale2Seq Mor.fst)) ⟫
            Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ scale2Seq) Mor.fst))
           hGoal)
    let step := validCong (Protop.Proof.sym (impSubst realCProj _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBody)
    quotInd cauchyEquiv _ step)
  (by exact quotInd_extEq _ _ _)

private theorem cauchyHalfSqrtDoublePosUniv_isPure : cauchyHalfSqrtDoublePosUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCSqrtSeq_isPure; have _ := realCScaleNatSeq_isPure
  have _ := cauchyLtRel_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCScaleNat_isPure; have _ := realCMul_isPure; have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratRingOps_isPure; have _ := ratOfNatMor_isPure
  have _ := expBound_isPure; have _ := pow2_isPure; have _ := monus_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCHalfDef_cong_isPure
  have _ := @realCSqrtProj_cong_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCScaleNatProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyPosLower_isPure; have _ := @mulShift_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeAddR_isPure; have _ := @natLeTrans_isPure; have _ := @natLeRefl_isPure
  have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure; have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure
  have _ := @natAddLeMono_isPure; have _ := @natNumLeFalse_isPure; have _ := @natNumSuc_cong_isPure; have _ := @natNumAdd_cong_isPure; have _ := @natNumSubst_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @expBoundSpec_isPure; have _ := @monusSucSuc_cong_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvLeOne_isPure; have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvAnti_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCMulEval_isPure; have _ := @realCScaleNatEval_isPure
  have _ := @realCSqrtSeqAt_cong_isPure; have _ := @realCSqrtTermAsApprox_loc_isPure
  have _ := @ratSqrtApproxBounds_isPure; have _ := @ratSqrtApproxNonneg_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratLtOfSqLt_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @natPoly1_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratZeroSubst_isPure; have _ := @quotInd_isPure
  have _ := @ratOfNatAdd_cong_isPure; have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratAddLeMono_isPure
  dsimp only [cauchyHalfSqrtDoublePosUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def hTwoUApart : Valid (complexSlitTwoU #c realCZeroT) := Protop.Proof.delayFalse (fun () =>
  let eqAnt : ((realCZeroT (Γ := ℝ_C) <c Mor.id) ∘ complexSlitS) ≅ (isComplexSlit ∘ complexSlitInc) :=
    realCLtSubst complexSlitS _ _ ⟫
    realCLtCong (realCZeroSubst complexSlitS) (Protop.Proof.leftId complexSlitS) ⟫
    Protop.Proof.sym (isComplexSlit_subst complexSlitInc)
  let eqU : (realCSqrtT (realCHalfT (Mor.id (X := ℝ_C))) ∘ complexSlitS) ≅ complexSlitU :=
    Protop.Proof.ass realCSqrt (realCHalfT (Mor.id (X := ℝ_C))) complexSlitS ⟫
    Proof.compCongR realCSqrt (realCHalfSubst complexSlitS Mor.id ⟫ realCHalfCong (Protop.Proof.leftId complexSlitS))
  let eqCons : ((realCZeroT <c realCScaleNatT (natNumT 2) (realCSqrtT (realCHalfT Mor.id))) ∘ complexSlitS) ≅
      (realCZeroT <c complexSlitTwoU) :=
    realCLtSubst complexSlitS _ _ ⟫
    realCLtCong (realCZeroSubst complexSlitS)
      (binComp realCScaleNat complexSlitS _ _ ⟫ binCong realCScaleNat (natNumSubst 2 complexSlitS) eqU)
  let h2UPos : Valid (realCZeroT <c complexSlitTwoU) :=
    impElimValid (validCong (impSubst complexSlitS _ _ ⟫ impCong eqAnt eqCons) (validSubst complexSlitS cauchyHalfSqrtDoublePosUniv))
      (compIncValid isComplexSlit)
  orIntro2Valid h2UPos)
  (by exact orIntro2Valid_extEq _)

private theorem hTwoUApart_isPure : hTwoUApart.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := cauchyHalfSqrtDoublePosUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := @isComplexSlit_subst_isPure
  have _ := realCAdd_isPure; have _ := realCScaleNat_isPure; have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure
  have _ := complexAbsMor_isPure
  dsimp only [hTwoUApart]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private theorem complexSlitU_shape : complexSlitU.shape = .other := by
  dsimp only [complexSlitU, realCSqrtT]
  exact Mor.comp_shape_other _ _ (by dsimp only [realCSqrt]; exact Mor.delayOther_shape _ _)

def complexSlitSqrt : ComplexSlit ⟶ ℂ := Mor.delayOther (fun () =>
  complexMk complexSlitU (complexIm complexSlitInc *c realCInvT complexSlitTwoU hTwoUApart))
  (by dsimp only [complexMk]; exact pair_shape_other_of_left _ _ complexSlitU_shape)

theorem complexSlitSqrt_isPure : complexSlitSqrt.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := hTwoUApart_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCScaleNat_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure; have _ := complexAbsMor_isPure
  have _ := @realCInvT_isPure
  prove_pure

def complexSlitSqrtT {Γ : Ob} (z : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z))) : Γ ⟶ ℂ :=
  complexSlitSqrt ∘ complexSlitLift z h

theorem complexSlitSqrtT_isPure {Γ : Ob} {z : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitSqrtT z h).isPure = Bool.true := by
  have _ := complexSlitSqrt_isPure; have _ := complexSlitLift_isPure hz hh; prove_pure

def complexSlitSqrtRe {Γ : Ob} (z : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z))) :
    complexRe (complexSlitSqrtT z h) ≅ realCSqrtT (realCHalfT (complexAbs z +c complexRe z)) :=
  let u := complexSlitLift z h
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexSlitSqrt u) ⟫
  Proof.compCongL (complexReMk complexSlitU _) u ⟫
  Protop.Proof.ass realCSqrt (realCHalfT complexSlitS) u ⟫
  Proof.compCongR realCSqrt
    (realCHalfSubst u complexSlitS ⟫
     realCHalfCong
       (binComp realCAdd u (complexAbs complexSlitInc) (complexRe complexSlitInc) ⟫
        binCong realCAdd
          (complexAbsSubst u complexSlitInc ⟫ complexAbsCong (compLiftComm isComplexSlit z _))
          (complexReSubst u complexSlitInc ⟫ complexReCong (compLiftComm isComplexSlit z _))))

theorem complexSlitSqrtRe_isPure {Γ : Ob} {z : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitSqrtRe z h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure; have _ := hTwoUApart_isPure
  have _ := @complexSlitLift_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCScaleNat_isPure; have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure
  have _ := complexAbsMor_isPure; have _ := @realCInvT_isPure
  prove_pure

private def cauchyHalfSqrtPosUniv :
    Valid ((realCZeroT <c Mor.id (X := ℝ_C)) ⇒ₜ (realCZeroT <c realCSqrtT (realCHalfT Mor.id))) :=
  Protop.Proof.delayFalse (fun () =>
    let s : CauchySeq ⟶ CauchySeq := Mor.id
    let z₀ : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let halfRatSeq : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratPow2InvT (natNumT 1)
    let halfSeq := realCMulSeq ∘ Mor.pair halfRatSeq s
    let sqrtHalfSeq := realCSqrtSeq ∘ halfSeq
    let eqZ0 : (realCZeroT (Γ := ℝ_C) ∘ realCProj) ≅ (realCProj ∘ z₀) :=
      realCZeroSubst realCProj ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT
    let eqAnt : ((realCZeroT (Γ := ℝ_C) <c Mor.id) ∘ realCProj) ≅ (cauchyLtRel ∘ Mor.pair z₀ s) :=
      realCLtSubst realCProj _ _ ⟫ realCLtCong eqZ0 (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj)) ⟫
      realCLtProj_cong z₀ s
    let eqHalf : realCHalfT (realCProj ∘ s) ≅ (realCProj ∘ halfSeq) :=
      realCHalfDef_cong (realCProj ∘ s) ⟫
      binCong realCMul (realCOfRatAsProj (ratPow2InvT (natNumT 1))) (Protop.Proof.refl _) ⟫
      realCMulProj_cong halfRatSeq s
    let eqSqrtHalf : realCSqrtT (realCHalfT (realCProj ∘ s)) ≅ (realCProj ∘ sqrtHalfSeq) :=
      Proof.compCongR realCSqrt eqHalf ⟫ realCSqrtProj_cong halfSeq
    let eqCons : ((realCZeroT <c realCSqrtT (realCHalfT Mor.id)) ∘ realCProj) ≅ (cauchyLtRel ∘ Mor.pair z₀ sqrtHalfSeq) :=
      realCLtSubst realCProj _ _ ⟫
      realCLtCong eqZ0
        (Protop.Proof.ass realCSqrt (realCHalfT Mor.id) realCProj ⟫
         Proof.compCongR realCSqrt
           (realCHalfSubst realCProj Mor.id ⟫
            realCHalfCong (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj))) ⟫
         eqSqrtHalf) ⟫
      realCLtProj_cong z₀ sqrtHalfSeq
    let hBody : (cauchyLtRel ∘ Mor.pair z₀ s) ⊢ₜ (cauchyLtRel ∘ Mor.pair z₀ sqrtHalfSeq) :=
      cauchyLtRelElim (entailsRefl _)
        (let C := ((cauchyLtRel ∘ Mor.pair z₀ s) ∘ Mor.fst) ∧ₜ
            ((cauchyAt (z₀ ∘ Mor.fst) Mor.snd +ᵣ
              (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
             cauchyAt (s ∘ Mor.fst) Mor.snd)
         let n : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let s₁ := s ∘ Mor.fst (Y := Ob.nat)
         let z₁ : (CauchySeq ×ₜ Ob.nat) ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
         let eqZ1 : (z₀ ∘ Mor.fst (Y := Ob.nat)) ≅ z₁ :=
           Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫ Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)
         let m₀ := natSucT n; let m₁ := natSucT m₀; let k := natSucT m₁; let p := natSucT k
         let j := natSucT (natSucT (k +ₙ k))
         let halfRat₁ := realCOfRatSeqMor ∘ ratPow2InvT (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 1)
         let idx := j +ₙ mulShift halfRat₁ s₁
         let hNLeIdx : C ⊢ₜ (n ≤ₙ idx) :=
           natLeTrans (natLeSelfSuc C n)
             (natLeTrans (natLeSelfSuc C m₀)
               (natLeTrans (natLeSelfSuc C m₁)
                 (natLeTrans (natLeAddR C k k)
                   (natLeTrans (natLeSelfSuc C _) (natLeTrans (natLeSelfSuc C _) (natLeAddR C j _))))))
         let hGtZ := predCong (ratLtCong (binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl n)) (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
         let hSLower := cauchyPosLower hGtZ hNLeIdx
         let hHalfMul := ratMulLtMonoR hSLower (ratPow2InvPos C (natNumT 1))
         let eqEm0 : (ratPow2InvT n *ᵣ ratPow2InvT (natNumT 1)) ≅ ratPow2InvT m₀ :=
           ratPow2InvAdd_cong n (natNumT 1) ⟫
           ratPow2InvCong (natPoly1 n (.add (.atom 0) (.num 1)) (.suc (.atom 0)) rfl)
         let halfSeq₁ := realCMulSeq ∘ Mor.pair halfRat₁ s₁
         let q := cauchyAt halfSeq₁ j
         let eqHalfSeq₁ : (halfSeq ∘ Mor.fst (Y := Ob.nat)) ≅ halfSeq₁ :=
           Protop.Proof.ass realCMulSeq _ Mor.fst ⟫
           Proof.compCongR realCMulSeq (Protop.Proof.pairComp halfRatSeq s Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.ass realCOfRatSeqMor _ Mor.fst ⟫
               Proof.compCongR realCOfRatSeqMor (ratPow2InvSubst Mor.fst (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 Mor.fst))) (Protop.Proof.refl _))
         let eqQMul : (cauchyAt s₁ idx *ᵣ ratPow2InvT (natNumT 1)) ≅ q :=
           ratPoly2 (cauchyAt s₁ idx) (ratPow2InvT (natNumT 1)) (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0)) rfl ⟫
           binCong ratMul (Protop.Proof.sym (realCOfRatSeqAt_cong (ratPow2InvT (natNumT 1)) idx)) (Protop.Proof.refl _) ⟫
           Protop.Proof.sym (realCMulEval halfRat₁ s₁ j)
         let hEm0LtQ : C ⊢ₜ (ratPow2InvT m₀ <ᵣ q) :=
           predCong (ratLtCong eqEm0 eqQMul) hHalfMul
         let r := ratSqrtApprox q p; let e := ratPow2InvT p
         let hBounds := ratSqrtApproxBounds C q p
         let hMaxSpec := ratMaxSpec C ratZeroT q
         let hEm0SqLtRE : C ⊢ₜ ((ratPow2InvT m₀ *ᵣ ratPow2InvT m₀) <ᵣ ((r +ᵣ e) *ᵣ (r +ᵣ e))) :=
           let hLeOne := ratMulLeMonoR (ratPow2InvLeOne C m₀) (ratLeOfLt (ratPow2InvPos C m₀))
           let hEm0SqLeEm0 := predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneL_cong (ratPow2InvT m₀))) hLeOne
           ratLtOfLeOfLt hEm0SqLeEm0 (ratLtTrans (ratLtOfLtOfLe hEm0LtQ (andElim2Ctx (andElim1Ctx hMaxSpec))) (andElim2Ctx hBounds))
         let hREPos := ratAddLeMono (ratSqrtApproxNonneg C q p) (ratLeOfLt (ratPow2InvPos C p)) |> fun h =>
           predCong (ratLeCong (ratAddZeroL_cong ratZeroT) (Protop.Proof.refl _)) h
         let hEm0LtRE := ratLtOfSqLt (ratLeOfLt (ratPow2InvPos C m₀)) hREPos hEm0SqLtRE
         let em0 := ratPow2InvT m₀; let ek := ratPow2InvT k
         let hELtEk : C ⊢ₜ (e <ᵣ ek) :=
           predCong (ratLtCong (ratAddZeroR_cong e) (ratPow2InvHalf_cong k)) (ratAddLtMonoR e (ratPow2InvPos C p))
         let eqFourEk : ((ek +ᵣ (ek +ᵣ ek)) +ᵣ ek) ≅ em0 :=
           ratPoly1 ek (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
             (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
           binCong ratAdd (ratPow2InvHalf_cong m₁) (ratPow2InvHalf_cong m₁) ⟫
           ratPow2InvHalf_cong m₀
         let h3EkLtR : C ⊢ₜ ((ek +ᵣ (ek +ᵣ ek)) <ᵣ r) :=
           ratAddLtCancelR (ratLtTrans (predCong (ratLtCong (Protop.Proof.refl _) eqFourEk) (ratAddLtMonoR (ek +ᵣ (ek +ᵣ ek)) hELtEk)) hEm0LtRE)
         let sqrtHalf₁ := realCSqrtSeq ∘ halfSeq₁
         let eqSqrtHalf₁ : (sqrtHalfSeq ∘ Mor.fst (Y := Ob.nat)) ≅ sqrtHalf₁ :=
           Protop.Proof.ass realCSqrtSeq halfSeq Mor.fst ⟫ Proof.compCongR realCSqrtSeq eqHalfSeq₁
         let eqRSqrt : r ≅ cauchyAt (sqrtHalfSeq ∘ Mor.fst (Y := Ob.nat)) k :=
           Protop.Proof.sym (cauchyAtCong eqSqrtHalf₁ (Protop.Proof.refl k) ⟫ realCSqrtSeqAt_cong halfSeq₁ k ⟫ realCSqrtTermAsApprox_loc halfSeq₁ k)
         let eqZK : (cauchyAt (z₀ ∘ Mor.fst (Y := Ob.nat)) k +ᵣ (ek +ᵣ (ek +ᵣ ek))) ≅ (ek +ᵣ (ek +ᵣ ek)) :=
           binCong ratAdd (cauchyAtCong eqZ1 (Protop.Proof.refl k) ⟫ realCOfRatSeqAt_cong ratZeroT k) (Protop.Proof.refl _) ⟫
           ratAddZeroL_cong _
         let hGoal : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (z₀ ∘ Mor.fst) (sqrtHalfSeq ∘ Mor.fst)) :=
           cauchyLtRelIntro k (predCong (ratLtCong (Protop.Proof.sym eqZK) eqRSqrt) h3EkLtR)
         entailsCong (Protop.Proof.refl C)
           (Proof.compCongR cauchyLtRel (Protop.Proof.sym (Protop.Proof.pairComp z₀ sqrtHalfSeq Mor.fst)) ⟫
            Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair z₀ sqrtHalfSeq) Mor.fst))
           hGoal)
    let step := validCong (Protop.Proof.sym (impSubst realCProj _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBody)
    quotInd cauchyEquiv _ step)
  (by exact quotInd_extEq _ _ _)

private theorem cauchyHalfSqrtPosUniv_isPure : cauchyHalfSqrtPosUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCSqrtSeq_isPure
  have _ := cauchyLtRel_isPure; have _ := realCOb_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCMul_isPure; have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratRingOps_isPure
  have _ := @realCZeroSubst_isPure; have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCHalfDef_cong_isPure; have _ := @realCSqrtProj_cong_isPure; have _ := @realCMulProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyPosLower_isPure; have _ := @mulShift_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeAddR_isPure; have _ := @natLeTrans_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvLeOne_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCMulEval_isPure; have _ := @realCSqrtSeqAt_cong_isPure; have _ := @realCSqrtTermAsApprox_loc_isPure
  have _ := @ratSqrtApproxBounds_isPure; have _ := @ratSqrtApproxNonneg_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratLtOfSqLt_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @natPoly1_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratZeroSubst_isPure; have _ := @quotInd_isPure
  dsimp only [cauchyHalfSqrtPosUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitSqrtRePos : Valid (realCZeroT <c complexRe complexSlitSqrt) := Protop.Proof.delayFalse (fun () =>
  let eqAnt : ((realCZeroT (Γ := ℝ_C) <c Mor.id) ∘ complexSlitS) ≅ (isComplexSlit ∘ complexSlitInc) :=
    realCLtSubst complexSlitS _ _ ⟫
    realCLtCong (realCZeroSubst complexSlitS) (Protop.Proof.leftId complexSlitS) ⟫
    Protop.Proof.sym (isComplexSlit_subst complexSlitInc)
  let eqU : (realCSqrtT (realCHalfT (Mor.id (X := ℝ_C))) ∘ complexSlitS) ≅ complexSlitU :=
    Protop.Proof.ass realCSqrt (realCHalfT (Mor.id (X := ℝ_C))) complexSlitS ⟫
    Proof.compCongR realCSqrt (realCHalfSubst complexSlitS Mor.id ⟫ realCHalfCong (Protop.Proof.leftId complexSlitS))
  let eqCons : ((realCZeroT <c realCSqrtT (realCHalfT (Mor.id (X := ℝ_C)))) ∘ complexSlitS) ≅
      (realCZeroT <c complexRe complexSlitSqrt) :=
    realCLtSubst complexSlitS _ _ ⟫
    realCLtCong (realCZeroSubst complexSlitS) (eqU ⟫ Protop.Proof.sym (complexReMk complexSlitU _))
  impElimValid (validCong (impSubst complexSlitS _ _ ⟫ impCong eqAnt eqCons) (validSubst complexSlitS cauchyHalfSqrtPosUniv))
    (compIncValid isComplexSlit))
  (by exact impElimValid_extEq _ _)

theorem complexSlitSqrtRePos_isPure : complexSlitSqrtRePos.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := cauchyHalfSqrtPosUniv_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := @isComplexSlit_subst_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCScaleNat_isPure
  have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure; have _ := complexAbsMor_isPure
  have _ := hTwoUApart_isPure; have _ := @realCInvT_isPure
  dsimp only [complexSlitSqrtRePos]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitSqrtSpec : Valid ((complexSlitSqrt *ℂ complexSlitSqrt) =ₜ complexSlitInc) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := ComplexSlit)
  let z := complexSlitInc
  let a := complexRe z
  let b := complexIm z
  let r := complexAbs z
  let s := complexSlitS
  let u := complexSlitU
  let d := complexSlitTwoU
  let inv := realCInvT d hTwoUApart
  let v := b *c inv
  let w := complexSlitSqrt
  let eq2Nat : realCOfNat (natNumT (Γ := ComplexSlit) 2) ≅ (realCOneT +c realCOneT) :=
    Proof.compCongR realCOfNatMor (Protop.Proof.sym (natNumAdd_cong 1 1)) ⟫
    Protop.Proof.sym (realCOfNatAdd_cong_loc (natNumT 1) (natNumT 1)) ⟫
    binCong realCAdd realCOfNatOne_cong realCOfNatOne_cong
  let eqD : d ≅ (u +c u) :=
    realCScaleNatEqMul (natNumT 2) u ⟫
    binCong realCMul eq2Nat (Protop.Proof.refl u) ⟫
    realCPoly1 u (.mul (.add .one .one) (.atom 0)) (.add (.atom 0) (.atom 0)) rfl
  let hwRe : complexRe w ≅ u := complexReMk u v
  let hwIm : complexIm w ≅ v := complexImMk u v
  let hDV : θ ⊢ₜ ((d *c v) =ₜ b) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (realCPoly3 d b inv
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl)))
      (eqTrans (eqBinCong realCMul (eqReflEntails θ b) (rCMulInvR θ d hTwoUApart))
        (entailsOfValid θ (eqOfProof (realCPoly1 b (.mul (.atom 0) .one) (.atom 0) rfl))))
  let hIm : θ ⊢ₜ (complexIm (w *ℂ w) =ₜ b) :=
    let eqUV : complexIm (w *ℂ w) ≅ (b *c (d *c inv)) :=
      complexImMul w w ⟫
      binCong realCAdd (binCong realCMul hwRe hwIm) (binCong realCMul hwIm hwRe) ⟫
      realCPoly3 u b inv
        (.add (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 2)) (.atom 0)))
        (.mul (.atom 1) (.mul (.add (.atom 0) (.atom 0)) (.atom 2))) rfl ⟫
      binCong realCMul (Protop.Proof.refl b) (binCong realCMul (Protop.Proof.sym eqD) (Protop.Proof.refl inv))
    eqTrans (entailsOfValid θ (eqOfProof eqUV))
      (eqTrans (eqBinCong realCMul (eqReflEntails θ b) (rCMulInvR θ d hTwoUApart))
        (entailsOfValid θ (eqOfProof (realCPoly1 b (.mul (.atom 0) .one) (.atom 0) rfl))))
  let hPosS : θ ⊢ₜ (realCZeroT <c s) :=
    entailsCong (Protop.Proof.refl θ) (isComplexSlit_subst z) (entailsOfValid θ (compIncValid isComplexSlit))
  let hUSq : θ ⊢ₜ ((u *c u) =ₜ realCHalfT s) := rCSqrtSq (realCLeOfLt (realCHalfPos hPosS))
  let hTwoUSq : θ ⊢ₜ (((u *c u) +c (u *c u)) =ₜ s) :=
    eqTrans (eqBinCong realCAdd hUSq hUSq) (entailsOfValid θ (eqOfProof (realCHalfAddHalf s)))
  let hDSq : θ ⊢ₜ ((d *c d) =ₜ (s +c s)) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (binCong realCMul eqD eqD ⟫ realCPoly1 u
        (.mul (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0)))
        (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))
              (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))) rfl)))
      (eqBinCong realCAdd hTwoUSq hTwoUSq)
  let hDDUu : θ ⊢ₜ (((d *c d) *c (u *c u)) =ₜ (s *c s)) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (binCong realCMul (binCong realCMul eqD eqD) (Protop.Proof.refl (u *c u)) ⟫ realCPoly1 u
        (.mul (.mul (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) (.mul (.atom 0) (.atom 0)))
        (.mul (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))
              (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))) rfl)))
      (eqBinCong realCMul hTwoUSq hTwoUSq)
  let hDDVv : θ ⊢ₜ (((d *c d) *c (v *c v)) =ₜ (b *c b)) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (realCPoly2 d v
        (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl)))
      (eqBinCong realCMul hDV hDV)
  let eqDist : ((d *c d) *c ((u *c u) -c (v *c v))) ≅ (((d *c d) *c (u *c u)) -c ((d *c d) *c (v *c v))) :=
    realCPoly3 d u v
      (.mul (.mul (.atom 0) (.atom 0)) (.sub (.mul (.atom 1) (.atom 1)) (.mul (.atom 2) (.atom 2))))
      (.sub (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
            (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 2) (.atom 2)))) rfl
  let hScaledL : θ ⊢ₜ (((d *c d) *c ((u *c u) -c (v *c v))) =ₜ ((s *c s) -c (b *c b))) :=
    eqTrans (entailsOfValid θ (eqOfProof eqDist)) (eqBinCong realCAdd hDDUu (eqCong realCNeg hDDVv))
  let hSB : θ ⊢ₜ (((s *c s) -c (b *c b)) =ₜ ((d *c d) *c a)) :=
    let eqExpand : ((s *c s) -c (b *c b)) ≅
        ((r *c r) +c ((((r *c a) +c (r *c a)) +c (a *c a)) -c (b *c b))) :=
      realCPoly3 r a b
        (.sub (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.mul (.atom 2) (.atom 2)))
        (.add (.mul (.atom 0) (.atom 0))
          (.sub (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 1) (.atom 1)))
                (.mul (.atom 2) (.atom 2)))) rfl
    let eqCancel : (((a *c a) +c (b *c b)) +c ((((r *c a) +c (r *c a)) +c (a *c a)) -c (b *c b))) ≅
        (a *c (s +c s)) :=
      realCPoly3 r a b
        (.add (.add (.mul (.atom 1) (.atom 1)) (.mul (.atom 2) (.atom 2)))
          (.sub (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 1) (.atom 1)))
                (.mul (.atom 2) (.atom 2))))
        (.mul (.atom 1) (.add (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))) rfl
    eqTrans (entailsOfValid θ (eqOfProof eqExpand))
      (eqTrans (eqBinCong realCAdd (complexAbsSq (θ := θ) z) (eqReflEntails θ _))
        (eqTrans (entailsOfValid θ (eqOfProof (binCong realCAdd (complexNormSqDef_cong z) (Protop.Proof.refl _))))
          (eqTrans (entailsOfValid θ (eqOfProof eqCancel))
            (eqTrans (eqBinCong realCMul (eqReflEntails θ a) (eqSymm hDSq))
              (entailsOfValid θ (eqOfProof (rMulComm_cong realCRingOps a (d *c d))))))))
  let hScaled : θ ⊢ₜ (((d *c d) *c ((u *c u) -c (v *c v))) =ₜ ((d *c d) *c a)) :=
    eqTrans hScaledL hSB
  let cancelSq (x : ComplexSlit ⟶ ℝ_C) : θ ⊢ₜ (((inv *c inv) *c ((d *c d) *c x)) =ₜ x) :=
    let eqGrp := realCPoly3 d inv x
      (.mul (.mul (.atom 1) (.atom 1)) (.mul (.mul (.atom 0) (.atom 0)) (.atom 2)))
      (.mul (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.atom 2)) rfl
    let hDI : θ ⊢ₜ ((d *c inv) =ₜ realCOneT) := rCMulInvR θ d hTwoUApart
    eqTrans (entailsOfValid θ (eqOfProof eqGrp))
      (eqTrans (eqBinCong realCMul (eqBinCong realCMul hDI hDI) (eqReflEntails θ x))
        (entailsOfValid θ (eqOfProof (realCPoly1 x (.mul (.mul .one .one) (.atom 0)) (.atom 0) rfl))))
  let hDiff : θ ⊢ₜ (((u *c u) -c (v *c v)) =ₜ a) :=
    eqTrans (eqSymm (cancelSq ((u *c u) -c (v *c v))))
      (eqTrans (eqBinCong realCMul (eqReflEntails θ (inv *c inv)) hScaled) (cancelSq a))
  let hRe : θ ⊢ₜ (complexRe (w *ℂ w) =ₜ a) :=
    eqTrans (entailsOfValid θ (eqOfProof (complexReMul w w ⟫ binCong realCAdd (binCong realCMul hwRe hwRe) (Proof.compCongR realCNeg (binCong realCMul hwIm hwIm))))) hDiff
  validOfTtEntails (eqTrans (complexEqIntro hRe hIm) (eqReflEntails θ z)))
  (by exact validOfEntails_extEq_of_h _ _ (eqTrans_extEq _ _))

theorem complexSlitSqrtSpec_isPure : complexSlitSqrtSpec.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure; have _ := hTwoUApart_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCScaleNat_isPure
  have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure; have _ := complexAbsMor_isPure
  have _ := realCOfNatMor_isPure; have _ := @realCOfNatAdd_cong_loc_isPure; have _ := @realCOfNatZeroOne_cong_isPure
  have _ := @realCScaleNatEqMul_isPure; have _ := @natNumAdd_cong_isPure
  have _ := @realCInvT_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  dsimp only [complexSlitSqrtSpec]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitSqrtSq {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z))) :
    θ ⊢ₜ ((complexSlitSqrtT z h *ℂ complexSlitSqrtT z h) =ₜ z) :=
  let u := complexSlitLift z h
  let hS := validCong
    (eqSubstMap u (complexSlitSqrt *ℂ complexSlitSqrt) complexSlitInc ⟫
     eqCongTerm (binComp complexMul u complexSlitSqrt complexSlitSqrt)
       (compLiftComm isComplexSlit z _))
    (validSubst u complexSlitSqrtSpec)
  entailsOfValid θ hS

theorem complexSlitSqrtSq_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitSqrtSq θ z h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure
  have _ := complexSlitSqrtSpec_isPure; have _ := @complexSlitLift_isPure
  have ⟨_, _, hM, _⟩ := complexOps_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure
  prove_pure

private def complexSlitSqrtTwoReImUniv :
    Valid (((complexRe complexSlitSqrt +c complexRe complexSlitSqrt) *c complexIm complexSlitSqrt) =ₜ
      complexIm complexSlitInc) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := ComplexSlit)
  let b := complexIm complexSlitInc
  let u := complexSlitU
  let d := complexSlitTwoU
  let inv := realCInvT d hTwoUApart
  let w := complexSlitSqrt
  let eq2Nat : realCOfNat (natNumT (Γ := ComplexSlit) 2) ≅ (realCOneT +c realCOneT) :=
    Proof.compCongR realCOfNatMor (Protop.Proof.sym (natNumAdd_cong 1 1)) ⟫
    Protop.Proof.sym (realCOfNatAdd_cong_loc (natNumT 1) (natNumT 1)) ⟫
    binCong realCAdd realCOfNatOne_cong realCOfNatOne_cong
  let eqD : d ≅ (u +c u) :=
    realCScaleNatEqMul (natNumT 2) u ⟫
    binCong realCMul eq2Nat (Protop.Proof.refl u) ⟫
    realCPoly1 u (.mul (.add .one .one) (.atom 0)) (.add (.atom 0) (.atom 0)) rfl
  let hwRe : complexRe w ≅ u := complexReMk u (b *c inv)
  let hwIm : complexIm w ≅ (b *c inv) := complexImMk u (b *c inv)
  let eqLhs : ((complexRe w +c complexRe w) *c complexIm w) ≅ (b *c (d *c inv)) :=
    binCong realCMul (binCong realCAdd hwRe hwRe ⟫ Protop.Proof.sym eqD) hwIm ⟫
    realCPoly3 d b inv (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl
  validOfTtEntails
    (eqTrans (entailsOfValid θ (eqOfProof eqLhs))
      (eqTrans (eqBinCong realCMul (eqReflEntails θ b) (rCMulInvR θ d hTwoUApart))
        (entailsOfValid θ (eqOfProof (realCPoly1 b (.mul (.atom 0) .one) (.atom 0) rfl))))))
  (by exact validOfEntails_extEq_of_h _ _ (eqTrans_extEq _ _))

private theorem complexSlitSqrtTwoReImUniv_isPure : complexSlitSqrtTwoReImUniv.isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure; have _ := hTwoUApart_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCScaleNat_isPure
  have _ := realCHalfMor_isPure; have _ := realCSqrt_isPure; have _ := complexAbsMor_isPure
  have _ := realCOfNatMor_isPure; have _ := @realCOfNatAdd_cong_loc_isPure; have _ := @realCOfNatZeroOne_cong_isPure
  have _ := @realCScaleNatEqMul_isPure; have _ := @natNumAdd_cong_isPure
  have _ := @realCInvT_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly3_isPure
  dsimp only [complexSlitSqrtTwoReImUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def complexSlitSqrtTwoReIm {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z))) :
    θ ⊢ₜ (((complexRe (complexSlitSqrtT z h) +c complexRe (complexSlitSqrtT z h)) *c
      complexIm (complexSlitSqrtT z h)) =ₜ complexIm z) :=
  let u := complexSlitLift z h
  let s := complexSlitSqrtT z h
  let eqRe : (complexRe complexSlitSqrt ∘ u) ≅ complexRe s :=
    Protop.Proof.ass Mor.fst complexSlitSqrt u
  let eqIm : (complexIm complexSlitSqrt ∘ u) ≅ complexIm s :=
    Protop.Proof.ass Mor.snd complexSlitSqrt u
  let eqP : ((((complexRe complexSlitSqrt +c complexRe complexSlitSqrt) *c complexIm complexSlitSqrt) =ₜ
      complexIm complexSlitInc) ∘ u) ≅
      (((complexRe s +c complexRe s) *c complexIm s) =ₜ complexIm z) :=
    eqSubstMap u ((complexRe complexSlitSqrt +c complexRe complexSlitSqrt) *c complexIm complexSlitSqrt)
      (complexIm complexSlitInc) ⟫
    eqCongTerm
      (binComp realCMul u (complexRe complexSlitSqrt +c complexRe complexSlitSqrt) (complexIm complexSlitSqrt) ⟫
       binCong realCMul
         (binComp realCAdd u (complexRe complexSlitSqrt) (complexRe complexSlitSqrt) ⟫ binCong realCAdd eqRe eqRe)
         eqIm)
      (Protop.Proof.ass Mor.snd complexSlitInc u ⟫ Proof.compCongR Mor.snd (compLiftComm isComplexSlit z _))
  entailsOfValid θ (validCong eqP (validSubst u complexSlitSqrtTwoReImUniv))

theorem complexSlitSqrtTwoReIm_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexSlitSqrtTwoReIm θ z h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure
  have _ := complexSlitSqrtTwoReImUniv_isPure; have _ := @complexSlitLift_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := complexAbsMor_isPure
  prove_pure

def complexSlitSqrtUnique {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    (h : Valid (realCZeroT <c (complexAbs z +c complexRe z)))
    (hRe : θ ⊢ₜ (realCZeroT <c complexRe w))
    (hSq : θ ⊢ₜ ((w *ℂ w) =ₜ z)) :
    θ ⊢ₜ (w =ₜ complexSlitSqrtT z h) :=
  let s := complexSlitSqrtT z h
  let u := complexSlitLift z h
  let hSRe : θ ⊢ₜ (realCZeroT <c complexRe s) :=
    entailsOfValid θ (validCong
      (realCLtSubst u realCZeroT (complexRe complexSlitSqrt) ⟫
       realCLtCong (realCZeroSubst u) (Protop.Proof.ass Mor.fst complexSlitSqrt u))
      (validSubst u complexSlitSqrtRePos))
  let hSumPos : θ ⊢ₜ (realCZeroT <c complexRe (w +ℂ s)) :=
    predCong
      (realCLtCong (realCPoly1 (complexRe w) (.add .zero .zero) .zero rfl) (Protop.Proof.sym (complexReAdd w s)))
      (rCAddLtMono hRe hSRe)
  let hSumApart : θ ⊢ₜ ((w +ℂ s) #ℂ complexZeroT) :=
    orIntro1Ctx (orIntro2Ctx (predCong (realCLtCong (Protop.Proof.sym complexReZero) (Protop.Proof.refl _)) hSumPos))
  let hDiffSq : θ ⊢ₜ (((w -ℂ s) *ℂ (w +ℂ s)) =ₜ complexZeroT) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (complexPoly2 w s
        (.mul (.sub (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
        (.sub (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl)))
      (eqTrans (eqBinCong complexAdd hSq (eqCong complexNeg (complexSlitSqrtSq θ z h)))
        (entailsOfValid θ (eqOfProof (complexPoly2 (w *ℂ w) z (.sub (.atom 1) (.atom 1)) .zero rfl))))
  let hSubZero : θ ⊢ₜ ((w -ℂ s) =ₜ complexZeroT) :=
    complexMulEqZeroCancelR hSumApart hDiffSq
  eqTrans (entailsOfValid θ (eqOfProof (complexPoly2 w s (.atom 0) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) rfl)))
    (eqTrans (eqBinCong complexAdd hSubZero (eqReflEntails θ s))
      (entailsOfValid θ (eqOfProof (complexPoly1 s (.add .zero (.atom 0)) (.atom 0) rfl))))

theorem complexSlitSqrtUnique_isPure {Γ : Ob} {θ : Pred Γ} {z w : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs z +c complexRe z))}
    {hRe : θ ⊢ₜ (realCZeroT <c complexRe w)} {hSq : θ ⊢ₜ ((w *ℂ w) =ₜ z)}
    (hh : h.isPure = Bool.true) (hhRe : hRe.isPure = Bool.true) (hhSq : hSq.isPure = Bool.true) :
    (complexSlitSqrtUnique h hRe hSq).isPure = Bool.true := by
  have ⟨_, _, _⟩ := complexSlitDefs_isPure; have _ := complexSlitSqrt_isPure
  have _ := complexSlitSqrtRePos_isPure; have _ := @complexSlitSqrtSq_isPure
  have _ := @complexSlitLift_isPure
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure
  have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := realCRingOps_isPure; have _ := complexAbsMor_isPure
  have _ := entails_ant_isPure hhRe
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhSq))
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhSq))
  prove_pure

-- 5.4 Global existence & approximation

def complexApartSlitOr {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ complexZeroT)) :
    θ ⊢ₜ ((realCZeroT <c (complexAbs z +c complexRe z)) ∨ₜ
      (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z)))) :=
  let a := complexRe z
  let b := complexIm z
  let hNegPos (θ' : Pred Γ) (hAlt : θ' ⊢ₜ (a <c realCZeroT)) :
      θ' ⊢ₜ (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z))) :=
    let h0NegA : θ' ⊢ₜ (realCZeroT <c realCNegT a) :=
      predCong
        (realCLtCong (realCPoly1 a (.add (.atom 0) (.neg (.atom 0))) .zero rfl)
          (realCPoly1 a (.add .zero (.neg (.atom 0))) (.neg (.atom 0)) rfl))
        (rCAddLtMonoR hAlt (realCNegT a))
    let hNegRe : θ' ⊢ₜ (realCZeroT <c complexRe (complexNegT z)) :=
      predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexReNeg z))) h0NegA
    iffValidBwd (complexSlitIff (complexNegT z)) (orIntro1Ctx hNegRe)
  let hReOr : (θ ∧ₜ (a #c complexRe complexZeroT)) ⊢ₜ
      ((realCZeroT <c (complexAbs z +c a)) ∨ₜ
       (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z)))) :=
    let θRe := θ ∧ₜ (a #c complexRe complexZeroT)
    let hACmp : θRe ⊢ₜ ((a <c realCZeroT) ∨ₜ (realCZeroT <c a)) :=
      predCong (orCong (realCLtCong (Protop.Proof.refl a) complexReZero) (realCLtCong complexReZero (Protop.Proof.refl a)))
        (andElim2 _ _)
    orElimCtx hACmp
      (orIntro2Ctx (hNegPos _ (andElim2 _ _)))
      (orIntro1Ctx (iffValidBwd (complexSlitIff z) (orIntro1Ctx (andElim2 _ _))))
  let hImOr : (θ ∧ₜ (b #c complexIm complexZeroT)) ⊢ₜ
      ((realCZeroT <c (complexAbs z +c a)) ∨ₜ
       (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z)))) :=
    let hB0 : (θ ∧ₜ (b #c complexIm complexZeroT)) ⊢ₜ (b #c realCZeroT) :=
      predCong (realCApartCong (Protop.Proof.refl b) complexImZero) (andElim2 _ _)
    orIntro1Ctx (iffValidBwd (complexSlitIff z) (orIntro2Ctx hB0))
  orElimCtx h hReOr hImOr

theorem complexApartSlitOr_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ complexZeroT)} (hh : h.isPure = Bool.true) :
    (complexApartSlitOr h).isPure = Bool.true := by
  have _ := hh; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hN, _, _, _⟩ := complexOps_isPure; have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := realCNeg_isPure; have _ := complexAbsMor_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @complexSlitIff_isPure
  have _ := entails_ant_isPure hh
  have hOr := entails_cons_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  prove_pure

private def complexSqrtPredSubst {Δ Γ : Ob} (z : Γ ⟶ ℂ) (i : Δ ⟶ Γ) (w : Δ ⟶ ℂ) :
    (((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst)) ∘ Mor.pair i w) ≅ ((w *ℂ w) =ₜ (z ∘ i)) :=
  eqSubstMap (Mor.pair i w) (Mor.snd *ℂ Mor.snd) (z ∘ Mor.fst) ⟫
  eqCongTerm
    (binComp complexMul (Mor.pair i w) Mor.snd Mor.snd ⟫ binCong complexMul (Protop.Proof.pair2 i w) (Protop.Proof.pair2 i w))
    (Protop.Proof.ass z Mor.fst (Mor.pair i w) ⟫ Proof.compCongR z (Protop.Proof.pair1 i w))

def complexSqrtExistsOfApart {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ complexZeroT)) :
    θ ⊢ₜ (existsₜ ((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst))) :=
  let φ : Pred (Γ ×ₜ ℂ) := (Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst)
  let hBr1 : (θ ∧ₜ (realCZeroT <c (complexAbs z +c complexRe z))) ⊢ₜ existsₜ φ :=
    let θ₁ := θ ∧ₜ (realCZeroT <c (complexAbs z +c complexRe z))
    let i₁ := compInc θ₁
    let eqSubst1 : ((realCZeroT <c (complexAbs z +c complexRe z)) ∘ i₁) ≅
        (realCZeroT <c (complexAbs (z ∘ i₁) +c complexRe (z ∘ i₁))) :=
      realCLtSubst i₁ _ _ ⟫ realCLtCong (realCZeroSubst i₁)
        (binComp realCAdd i₁ _ _ ⟫ binCong realCAdd (complexAbsSubst i₁ z) (complexReSubst i₁ z))
    let hSlit₁ : Valid (realCZeroT <c (complexAbs (z ∘ i₁) +c complexRe (z ∘ i₁))) :=
      validCong eqSubst1 (andElim2 _ _)
    let w₁ := complexSlitSqrtT (z ∘ i₁) hSlit₁
    let hw₁ : Valid (φ ∘ Mor.pair i₁ w₁) :=
      validCong (Protop.Proof.sym (complexSqrtPredSubst z i₁ w₁))
        (validOfTtEntails (complexSlitSqrtSq tt (z ∘ i₁) hSlit₁))
    existsIntroValidAt i₁ w₁ hw₁
  let hBr2 : (θ ∧ₜ (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z)))) ⊢ₜ existsₜ φ :=
    let θ₂ := θ ∧ₜ (realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z)))
    let i₂ := compInc θ₂
    let zNeg := complexNegT (z ∘ i₂)
    let eqSubst2 : ((realCZeroT <c (complexAbs (complexNegT z) +c complexRe (complexNegT z))) ∘ i₂) ≅
        (realCZeroT <c (complexAbs zNeg +c complexRe zNeg)) :=
      realCLtSubst i₂ _ _ ⟫ realCLtCong (realCZeroSubst i₂)
        (binComp realCAdd i₂ _ _ ⟫ binCong realCAdd
          (complexAbsSubst i₂ _ ⟫ complexAbsCong (Protop.Proof.ass complexNeg z i₂))
          (complexReSubst i₂ _ ⟫ complexReCong (Protop.Proof.ass complexNeg z i₂)))
    let hSlit₂ : Valid (realCZeroT <c (complexAbs zNeg +c complexRe zNeg)) :=
      validCong eqSubst2 (andElim2 _ _)
    let s₂ := complexSlitSqrtT zNeg hSlit₂
    let w₂ := complexIT *ℂ s₂
    let hW₂Sq : tt ⊢ₜ ((w₂ *ℂ w₂) =ₜ (z ∘ i₂)) :=
      let eq1 := complexPoly2 complexIT s₂
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl
      let hMul := eqBinCong complexMul
        (entailsOfValid (tt (Γ := Comp θ₂)) (eqOfProof complexISq))
        (complexSlitSqrtSq tt zNeg hSlit₂)
      let eq2 := complexPoly1 (z ∘ i₂) (.mul (.neg .one) (.neg (.atom 0))) (.atom 0) rfl
      eqTrans (entailsOfValid tt (eqOfProof eq1)) (eqTrans hMul (entailsOfValid tt (eqOfProof eq2)))
    let hw₂ : Valid (φ ∘ Mor.pair i₂ w₂) :=
      validCong (Protop.Proof.sym (complexSqrtPredSubst z i₂ w₂)) (validOfTtEntails hW₂Sq)
    existsIntroValidAt i₂ w₂ hw₂
  orElimCtx (complexApartSlitOr h) hBr1 hBr2

theorem complexSqrtExistsOfApart_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (z #ℂ complexZeroT)} (hh : h.isPure = Bool.true) :
    (complexSqrtExistsOfApart h).isPure = Bool.true := by
  have _ := hh; have _ := complexApartSlitOr_isPure hh
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hN, _, hM, _⟩ := complexOps_isPure
  have ⟨_, hCZ, hCO, hCI, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCAdd_isPure
  have _ := complexAbsMor_isPure; have _ := complexSlitSqrt_isPure; have _ := @complexSlitSqrtT_isPure
  have _ := @complexSlitSqrtSq_isPure; have ⟨hISq, _⟩ := complexAlgebraLaws_isPure
  have _ := @complexPoly1_isPure; have _ := @complexPoly2_isPure; have _ := complexRingOps_isPure
  have _ := entails_ant_isPure hh
  have hOr := entails_cons_isPure hh
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure hOr)))
  prove_pure

private def pairFstSnd_id (A B : Ob) :
    Mor.pair (Mor.fst (X := A) (Y := B)) Mor.snd ≅ Mor.id :=
  Protop.Proof.fibUnique
    (Protop.Proof.pair1 Mor.fst Mor.snd ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.fst))
    (Protop.Proof.pair2 Mor.fst Mor.snd ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.snd))

def complexSqrtApprox {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {ε : Γ ⟶ ℝ_C}
    (hε : θ ⊢ₜ (realCZeroT <c ε)) :
    θ ⊢ₜ (existsₜ (complexAbs ((Mor.snd *ℂ Mor.snd) -ℂ (z ∘ Mor.fst)) <c (ε ∘ Mor.fst))) :=
  let ψ : Pred (Γ ×ₜ ℂ) := complexAbs ((Mor.snd *ℂ Mor.snd) -ℂ (z ∘ Mor.fst)) <c (ε ∘ Mor.fst)
  let hBr1 : (θ ∧ₜ (realCZeroT <c complexAbs z)) ⊢ₜ existsₜ ψ :=
    let θ₁ := θ ∧ₜ (realCZeroT <c complexAbs z)
    let hEps1 : θ₁ ⊢ₜ (realCZeroT <c ε) := entailsTrans (andElim1 _ _) hε
    let hApart : θ₁ ⊢ₜ (z #ℂ complexZeroT) :=
      iffValidBwd (complexApartZeroIffAbsPos z) (andElim2 _ _)
    let hBody : ((θ₁ ∘ Mor.fst) ∧ₜ ((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst))) ⊢ₜ (existsₜ ψ ∘ Mor.fst) :=
      let θ' := (θ₁ ∘ Mor.fst) ∧ₜ ((Mor.snd *ℂ Mor.snd) =ₜ (z ∘ Mor.fst))
      let i' := compInc θ'
      let hEps' : θ' ⊢ₜ (realCZeroT <c (ε ∘ Mor.fst)) :=
        entailsTrans (andElim1 _ _)
          (entailsCong (Protop.Proof.refl _)
            (realCLtSubst Mor.fst realCZeroT ε ⟫ realCLtCong (realCZeroSubst Mor.fst) (Protop.Proof.refl _))
            (entailsSubst Mor.fst hEps1))
      let hDiff0 : θ' ⊢ₜ (((Mor.snd *ℂ Mor.snd) -ℂ (z ∘ Mor.fst)) =ₜ complexZeroT) :=
        eqTrans (eqBinCong complexAdd (andElim2 _ _) (eqReflEntails θ' _))
          (entailsOfValid θ' (eqOfProof (complexPoly1 (z ∘ Mor.fst) (.sub (.atom 0) (.atom 0)) .zero rfl)))
      let hAbs0 : θ' ⊢ₜ (complexAbs ((Mor.snd *ℂ Mor.snd) -ℂ (z ∘ Mor.fst)) =ₜ realCZeroT) :=
        eqTrans (eqCong complexAbsMor hDiff0) (complexAbsZero θ')
      let hPsi : θ' ⊢ₜ ψ := realCLtEqL hAbs0 hEps'
      let eqPair : Mor.pair (Mor.fst ∘ i') (Mor.snd ∘ i') ≅ i' :=
        Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd i') ⟫
        Proof.compCongL (pairFstSnd_id Γ ℂ) i' ⟫
        Protop.Proof.leftId i'
      let hWit : Valid (ψ ∘ Mor.pair (Mor.fst ∘ i') (Mor.snd ∘ i')) :=
        validCong (Proof.compCongR ψ (Protop.Proof.sym eqPair)) hPsi
      validCong (Protop.Proof.sym (Protop.Proof.ass (existsₜ ψ) Mor.fst i'))
        (existsIntroValidAt (Mor.fst ∘ i') (Mor.snd ∘ i') hWit)
    existsElimCtx (complexSqrtExistsOfApart hApart) hBody
  let hBr2 : (θ ∧ₜ (complexAbs z <c ε)) ⊢ₜ existsₜ ψ :=
    let θ₂ := θ ∧ₜ (complexAbs z <c ε)
    let eqZeroSub : (ψ ∘ Mor.pair Mor.id complexZeroT) ≅ (complexAbs z <c ε) :=
      let eqSq := binComp complexMul (Mor.pair (Mor.id (X := Γ)) complexZeroT) Mor.snd Mor.snd ⟫
        binCong complexMul (Protop.Proof.pair2 _ _) (Protop.Proof.pair2 _ _)
      let eqZ := Protop.Proof.ass z Mor.fst (Mor.pair Mor.id complexZeroT) ⟫
        Proof.compCongR z (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId z
      let eqE := Protop.Proof.ass ε Mor.fst (Mor.pair Mor.id complexZeroT) ⟫
        Proof.compCongR ε (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId ε
      let eqDiff := binComp complexAdd (Mor.pair Mor.id complexZeroT) (Mor.snd *ℂ Mor.snd) (complexNegT (z ∘ Mor.fst)) ⟫
        binCong complexAdd eqSq (Protop.Proof.ass complexNeg (z ∘ Mor.fst) (Mor.pair Mor.id complexZeroT) ⟫ Proof.compCongR complexNeg eqZ) ⟫
        complexPoly1 z (.sub (.mul .zero .zero) (.atom 0)) (.neg (.atom 0)) rfl
      realCLtSubst (Mor.pair Mor.id complexZeroT) _ _ ⟫
      realCLtCong (complexAbsSubst (Mor.pair Mor.id complexZeroT) _ ⟫ complexAbsCong eqDiff ⟫ complexAbsNeg z) eqE
    existsIntroCtx complexZeroT (entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqZeroSub) (andElim2 _ _))
  orElimCtx (realCLtLocated (complexAbs z) hε) hBr1 hBr2

theorem complexSqrtApprox_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {ε : Γ ⟶ ℝ_C}
    {hε : θ ⊢ₜ (realCZeroT <c ε)} (hz : z.isPure = Bool.true) (hhε : hε.isPure = Bool.true) :
    (complexSqrtApprox (z := z) hε).isPure = Bool.true := by
  have _ := hz; have _ := hhε; have _ := complexOb_isPure; have _ := realCOb_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := complexAbsMor_isPure
  have _ := @realCLtLocated_isPure; have _ := @complexApartZeroIffAbsPos_isPure
  have _ := @iffValidBwd_isPure; have _ := @complexSqrtExistsOfApart_isPure
  have _ := @existsElimCtx_isPure; have _ := @existsIntroCtx_isPure
  have _ := @complexPoly1_isPure; have _ := complexRingOps_isPure
  have _ := entails_ant_isPure hhε
  have _ := Mor.pair_snd_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhε))
  prove_pure

-- 5.5 Complex quadratic roots

def complexHalfMor : ℂ ⟶ ℂ := Mor.pair (realCHalfT Mor.fst) (realCHalfT Mor.snd)

theorem complexHalfMor_isPure : complexHalfMor.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCHalfMor_isPure; prove_pure

def complexHalfT {Γ : Ob} (z : Γ ⟶ ℂ) : Γ ⟶ ℂ := complexHalfMor ∘ z

theorem complexHalfT_isPure {Γ : Ob} {z : Γ ⟶ ℂ} (hz : z.isPure = Bool.true) :
    (complexHalfT z).isPure = Bool.true := by
  have _ := complexHalfMor_isPure; prove_pure

def complexHalfSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ ℂ) :
    (complexHalfT z ∘ σ) ≅ complexHalfT (z ∘ σ) :=
  Protop.Proof.ass complexHalfMor z σ

def complexHalfAddHalf {Γ : Ob} (z : Γ ⟶ ℂ) :
    (complexHalfT z +ℂ complexHalfT z) ≅ z :=
  let hRe1 : complexRe (complexHalfT z) ≅ realCHalfT (complexRe z) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst complexHalfMor z) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) z ⟫ realCHalfSubst z Mor.fst
  let hIm1 : complexIm (complexHalfT z) ≅ realCHalfT (complexIm z) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd complexHalfMor z) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) z ⟫ realCHalfSubst z Mor.snd
  complexProofOfReIm
    (complexReAdd (complexHalfT z) (complexHalfT z) ⟫ binCong realCAdd hRe1 hRe1 ⟫ realCHalfAddHalf (complexRe z))
    (complexImAdd (complexHalfT z) (complexHalfT z) ⟫ binCong realCAdd hIm1 hIm1 ⟫ realCHalfAddHalf (complexIm z))

def complexHalfDouble {Γ : Ob} (z : Γ ⟶ ℂ) :
    complexHalfT (z +ℂ z) ≅ z :=
  let hRe : complexRe (complexHalfT (z +ℂ z)) ≅ complexRe z :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst complexHalfMor (z +ℂ z)) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) (z +ℂ z) ⟫
    realCHalfSubst (z +ℂ z) Mor.fst ⟫ realCHalfCong (complexReAdd z z) ⟫ realCHalfDouble (complexRe z)
  let hIm : complexIm (complexHalfT (z +ℂ z)) ≅ complexIm z :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd complexHalfMor (z +ℂ z)) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) (z +ℂ z) ⟫
    realCHalfSubst (z +ℂ z) Mor.snd ⟫ realCHalfCong (complexImAdd z z) ⟫ realCHalfDouble (complexIm z)
  complexProofOfReIm hRe hIm

def complexHalfZero {Γ : Ob} :
    complexHalfT (complexZeroT (Γ := Γ)) ≅ complexZeroT :=
  let hRe : complexRe (complexHalfT (complexZeroT (Γ := Γ))) ≅ complexRe (complexZeroT (Γ := Γ)) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst complexHalfMor complexZeroT) ⟫ Proof.compCongL (Protop.Proof.pair1 _ _) complexZeroT ⟫
    realCHalfSubst complexZeroT Mor.fst ⟫ realCHalfCong complexReZero ⟫ realCHalfZero ⟫ Protop.Proof.sym complexReZero
  let hIm : complexIm (complexHalfT (complexZeroT (Γ := Γ))) ≅ complexIm (complexZeroT (Γ := Γ)) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd complexHalfMor complexZeroT) ⟫ Proof.compCongL (Protop.Proof.pair2 _ _) complexZeroT ⟫
    realCHalfSubst complexZeroT Mor.snd ⟫ realCHalfCong complexImZero ⟫ realCHalfZero ⟫ Protop.Proof.sym complexImZero
  complexProofOfReIm hRe hIm

theorem complexHalfLaws_isPure :
    (∀ {Γ : Ob} {z : Γ ⟶ ℂ}, z.isPure = Bool.true →
      (complexHalfAddHalf z).isPure = Bool.true ∧ (complexHalfDouble z).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (complexHalfZero (Γ := Γ)).isPure = Bool.true) := by
  have _ := complexHalfMor_isPure; have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := realCHalfMor_isPure; have _ := realCAdd_isPure; have ⟨_, hA, _, _⟩ := complexOps_isPure
  have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure; have _ := realCZeroUniv_isPure
  refine ⟨?_, ?_⟩
  · intro Γ z hz; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ hΓ; prove_pure

def complexQuadDisc {Γ : Ob} (b c : Γ ⟶ ℂ) : Γ ⟶ ℂ :=
  (b *ℂ b) -ℂ ((c +ℂ c) +ℂ (c +ℂ c))

theorem complexQuadDisc_isPure {Γ : Ob} {b c : Γ ⟶ ℂ}
    (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (complexQuadDisc b c).isPure = Bool.true := by
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; prove_pure

private def complexQuadOfSqrt {Γ : Ob} {θ : Pred Γ} {b c s : Γ ⟶ ℂ}
    (hs : θ ⊢ₜ ((s *ℂ s) =ₜ complexQuadDisc b c)) :
    θ ⊢ₜ ((((complexHalfT (s -ℂ b) *ℂ complexHalfT (s -ℂ b)) +ℂ (b *ℂ complexHalfT (s -ℂ b))) +ℂ c) =ₜ complexZeroT) :=
  let w := complexHalfT (s -ℂ b)
  let q := ((w *ℂ w) +ℂ (b *ℂ w)) +ℂ c
  let fourC := (c +ℂ c) +ℂ (c +ℂ c)
  let qP : RingPoly [w, b, c] :=
    .add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 0))) (.atom 2)
  let eq4Q : ((q +ℂ q) +ℂ (q +ℂ q)) ≅ ((((w +ℂ w) +ℂ b) *ℂ ((w +ℂ w) +ℂ b)) -ℂ ((b *ℂ b) -ℂ fourC)) :=
    complexPoly3 w b c
      (.add (.add qP qP) (.add qP qP))
      (.sub
        (.mul (.add (.add (.atom 0) (.atom 0)) (.atom 1)) (.add (.add (.atom 0) (.atom 0)) (.atom 1)))
        (.sub (.mul (.atom 1) (.atom 1)) (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))) rfl
  let eqLin : ((w +ℂ w) +ℂ b) ≅ s :=
    binCong complexAdd (complexHalfAddHalf (s -ℂ b)) (Protop.Proof.refl b) ⟫
    complexPoly2 s b (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let h4Q0 : θ ⊢ₜ (((q +ℂ q) +ℂ (q +ℂ q)) =ₜ complexZeroT) :=
    eqTrans (entailsOfValid θ (eqOfProof (eq4Q ⟫ binCong complexAdd (binCong complexMul eqLin eqLin) (Protop.Proof.refl _))))
      (eqTrans (eqBinCong complexAdd hs (eqReflEntails θ (complexNegT (complexQuadDisc b c))))
        (entailsOfValid θ (eqOfProof (complexPoly2 b c
          (.sub (.sub (.mul (.atom 0) (.atom 0)) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1))))
                (.sub (.mul (.atom 0) (.atom 0)) (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
          .zero rfl))))
  let h2Q0 : θ ⊢ₜ ((q +ℂ q) =ₜ complexZeroT) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexHalfDouble (q +ℂ q)))))
      (eqTrans (eqCong complexHalfMor h4Q0) (entailsOfValid θ (eqOfProof complexHalfZero)))
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexHalfDouble q))))
    (eqTrans (eqCong complexHalfMor h2Q0) (entailsOfValid θ (eqOfProof complexHalfZero)))

private theorem complexQuadOfSqrt_isPure {Γ : Ob} {θ : Pred Γ} {b c s : Γ ⟶ ℂ}
    {hs : θ ⊢ₜ ((s *ℂ s) =ₜ complexQuadDisc b c)}
    (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hhs : hs.isPure = Bool.true) :
    (complexQuadOfSqrt hs).isPure = Bool.true := by
  have _ := hb; have _ := hc; have _ := hhs
  have _ := complexHalfMor_isPure; have _ := complexOb_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hHA, hHZ⟩ := complexHalfLaws_isPure
  have _ := @complexPoly2_isPure; have _ := @complexPoly3_isPure; have _ := complexRingOps_isPure
  have _ := entails_ant_isPure hhs
  have _ := Mor.pair_fst_isPure (Mor.comp_rhs_isPure (Mor.pair_fst_isPure (Mor.comp_rhs_isPure (entails_cons_isPure hhs))))
  prove_pure

def complexQuadSlitRoot {Γ : Ob} (b c : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))) :
    Γ ⟶ ℂ :=
  complexHalfT (complexSlitSqrtT (complexQuadDisc b c) h -ℂ b)

theorem complexQuadSlitRoot_isPure {Γ : Ob} {b c : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))}
    (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexQuadSlitRoot b c h).isPure = Bool.true := by
  have _ := complexHalfMor_isPure; have ⟨hN, hA, hM, _⟩ := complexOps_isPure
  have _ := complexQuadDisc_isPure hb hc
  have _ := complexSlitSqrtT_isPure (complexQuadDisc_isPure hb hc) hh
  prove_pure

def complexQuadSlitRootSpec {Γ : Ob} (θ : Pred Γ) (b c : Γ ⟶ ℂ)
    (h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))) :
    θ ⊢ₜ ((((complexQuadSlitRoot b c h *ℂ complexQuadSlitRoot b c h) +ℂ (b *ℂ complexQuadSlitRoot b c h)) +ℂ c) =ₜ complexZeroT) :=
  complexQuadOfSqrt (complexSlitSqrtSq θ (complexQuadDisc b c) h)

theorem complexQuadSlitRootSpec_isPure {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))}
    (hθ : θ.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexQuadSlitRootSpec θ b c h).isPure = Bool.true := by
  have _ := complexSlitSqrtSq_isPure hθ (complexQuadDisc_isPure hb hc) hh
  exact complexQuadOfSqrt_isPure hb hc (complexSlitSqrtSq_isPure hθ (complexQuadDisc_isPure hb hc) hh)

def complexQuadExistsOfApart {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT)) :
    θ ⊢ₜ (existsₜ ((((Mor.snd *ℂ Mor.snd) +ℂ ((b ∘ Mor.fst) *ℂ Mor.snd)) +ℂ (c ∘ Mor.fst)) =ₜ complexZeroT)) :=
  let φ : Pred (Γ ×ₜ ℂ) := (((Mor.snd *ℂ Mor.snd) +ℂ ((b ∘ Mor.fst) *ℂ Mor.snd)) +ℂ (c ∘ Mor.fst)) =ₜ complexZeroT
  let θ' := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd *ℂ Mor.snd) =ₜ (complexQuadDisc b c ∘ Mor.fst))
  let i' := compInc θ'
  let s := Mor.snd ∘ i'
  let b' := b ∘ (Mor.fst ∘ i')
  let c' := c ∘ (Mor.fst ∘ i')
  let eqDiscSubst : (complexQuadDisc b c ∘ (Mor.fst ∘ i')) ≅ complexQuadDisc b' c' :=
    binComp complexAdd (Mor.fst ∘ i') (b *ℂ b) (complexNegT ((c +ℂ c) +ℂ (c +ℂ c))) ⟫
    binCong complexAdd (binComp complexMul (Mor.fst ∘ i') b b)
      (Protop.Proof.ass complexNeg _ (Mor.fst ∘ i') ⟫ Proof.compCongR complexNeg
        (binComp complexAdd (Mor.fst ∘ i') (c +ℂ c) (c +ℂ c) ⟫
         binCong complexAdd (binComp complexAdd (Mor.fst ∘ i') c c) (binComp complexAdd (Mor.fst ∘ i') c c)))
  let hSSq : tt ⊢ₜ ((s *ℂ s) =ₜ complexQuadDisc b' c') :=
    entailsOfValid tt
      (validCong
        (eqSubstMap i' (Mor.snd *ℂ Mor.snd) (complexQuadDisc b c ∘ Mor.fst) ⟫
         eqCongTerm (binComp complexMul i' Mor.snd Mor.snd)
           (Protop.Proof.ass (complexQuadDisc b c) Mor.fst i' ⟫ eqDiscSubst))
        (andElim2 _ _))
  let hQ' : tt ⊢ₜ ((((complexHalfT (s -ℂ b') *ℂ complexHalfT (s -ℂ b')) +ℂ (b' *ℂ complexHalfT (s -ℂ b'))) +ℂ c') =ₜ complexZeroT) :=
    complexQuadOfSqrt hSSq
  let w := complexHalfT (s -ℂ b')
  let eqWitSubst : (φ ∘ Mor.pair (Mor.fst ∘ i') w) ≅ ((((w *ℂ w) +ℂ (b' *ℂ w)) +ℂ c') =ₜ complexZeroT) :=
    let eqB : ((b ∘ Mor.fst) ∘ Mor.pair (Mor.fst ∘ i') w) ≅ b' :=
      Protop.Proof.ass b Mor.fst _ ⟫ Proof.compCongR b (Protop.Proof.pair1 _ _)
    let eqC : ((c ∘ Mor.fst) ∘ Mor.pair (Mor.fst ∘ i') w) ≅ c' :=
      Protop.Proof.ass c Mor.fst _ ⟫ Proof.compCongR c (Protop.Proof.pair1 _ _)
    let eqL := binComp complexAdd (Mor.pair (Mor.fst ∘ i') w) ((Mor.snd *ℂ Mor.snd) +ℂ ((b ∘ Mor.fst) *ℂ Mor.snd)) (c ∘ Mor.fst) ⟫
      binCong complexAdd
        (binComp complexAdd (Mor.pair (Mor.fst ∘ i') w) (Mor.snd *ℂ Mor.snd) ((b ∘ Mor.fst) *ℂ Mor.snd) ⟫
         binCong complexAdd
           (binComp complexMul (Mor.pair (Mor.fst ∘ i') w) Mor.snd Mor.snd ⟫ binCong complexMul (Protop.Proof.pair2 _ _) (Protop.Proof.pair2 _ _))
           (binComp complexMul (Mor.pair (Mor.fst ∘ i') w) (b ∘ Mor.fst) Mor.snd ⟫ binCong complexMul eqB (Protop.Proof.pair2 _ _)))
        eqC
    eqSubstMap (Mor.pair (Mor.fst ∘ i') w) _ complexZeroT ⟫ eqCongTerm eqL (complexZeroSubst _)
  let hWit : Valid (φ ∘ Mor.pair (Mor.fst ∘ i') w) :=
    validCong (Protop.Proof.sym eqWitSubst) (validOfTtEntails hQ')
  let hBody : θ' ⊢ₜ (existsₜ φ ∘ Mor.fst) :=
    validCong (Protop.Proof.sym (Protop.Proof.ass (existsₜ φ) Mor.fst i')) (existsIntroValidAt (Mor.fst ∘ i') w hWit)
  existsElimCtx (complexSqrtExistsOfApart h) hBody

theorem complexQuadExistsOfApart_isPure {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    {h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT)}
    (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (complexQuadExistsOfApart h).isPure = Bool.true := by
  have _ := hb; have _ := hc; have _ := hh
  have _ := complexSqrtExistsOfApart_isPure hh
  have _ := complexOb_isPure; have _ := realCOb_isPure
  have _ := complexHalfMor_isPure
  have ⟨hN, hA, hM, _⟩ := complexOps_isPure; have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @complexQuadOfSqrt_isPure; have _ := complexQuadDisc_isPure hb hc
  have _ := entails_ant_isPure hh
  prove_pure

end Protop.Analysis


