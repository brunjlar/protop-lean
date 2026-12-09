/-
  Protop/Analysis/RealSqrt.lean

  Pure constructive square-root and ordered-ring square infrastructure in Protop:
  1. Ordered ring lemmas on ℝ_D and ℝ_C (strict addition monotonicity,
     subtraction characterization, positive/nonnegative multiplication & monotonicity,
     nonnegativity of squares, `0 < x² ↔ x # 0`, `0 < a² + b² ↔ a # 0 ∨ b # 0`,
     monotone/anti-monotone root comparison `0 ≤ x, 0 ≤ y, x² < y² → x < y`).
  2. Rational dyadic root approximant `ratSqrtApprox` and pure Dedekind square root
     `realDSqrt : ℝ_D ⟶ ℝ_D` (square identity, positivity, uniqueness, monotonicity,
     multiplicativity).

  All definitions and proofs in this file are pure (`isPure = true`) and introduce
  zero Lean axioms. Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.RealAlgebra

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop.Internal

-- ============================================================
-- 0. Local Private Helpers (`ℚₜ`, `ℝ_D`, `ℝ_C`)
-- ============================================================

private def ratAddPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
  ratLtTrans ha (predCong (ratLtCong (ratAddZeroR_cong a) (Protop.Proof.refl _)) (ratAddLtMonoR a hb))

private theorem ratAddPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratAddPos ha hb).isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

private def ratAddLtMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    (hab : θ ⊢ₜ (a <ᵣ b)) (hcd : θ ⊢ₜ (c <ᵣ d)) :
    θ ⊢ₜ ((a +ᵣ c) <ᵣ (b +ᵣ d)) :=
  ratLtTrans (ratAddLtMonoL hab c) (ratAddLtMonoR b hcd)

private theorem ratAddLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    {hab : θ ⊢ₜ (a <ᵣ b)} {hcd : θ ⊢ₜ (c <ᵣ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (ratAddLtMono hab hcd).isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  prove_pure

private def ratMulLtMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hbc : θ ⊢ₜ (b <ᵣ c)) :
    θ ⊢ₜ ((a *ᵣ b) <ᵣ (a *ᵣ c)) :=
  predCong (ratLtCong (ratMulComm_cong b a) (ratMulComm_cong c a)) (ratMulLtMonoR hbc ha)

private theorem ratMulLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hbc : θ ⊢ₜ (b <ᵣ c)}
    (h1 : ha.isPure = Bool.true) (h2 : hbc.isPure = Bool.true) :
    (ratMulLtMonoL ha hbc).isPure = Bool.true := by
  have _ := @ratMulLtMonoR_isPure; have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := ratMul_isPure; have _ := ratLtOp_isPure
  prove_pure

private def ratLeToNotLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a ≤ᵣ b)) : θ ⊢ₜ (¬ₜ (b <ᵣ a)) :=
  notIntro (ratLtIrrefl (ratLtOfLeOfLt (entailsTrans (andElim1 _ _) h) (andElim2 _ _)))

private theorem ratLeToNotLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a ≤ᵣ b)} (hh : h.isPure = Bool.true) :
    (ratLeToNotLt h).isPure = Bool.true := by
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLeOfLt_isPure; prove_pure

private def ratSqLtOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (hab : θ ⊢ₜ (a <ᵣ b)) :
    θ ⊢ₜ ((a *ᵣ a) <ᵣ (b *ᵣ b)) :=
  let hbPos : θ ⊢ₜ (ratZeroT <ᵣ b) := ratLtOfLeOfLt ha hab
  let h1 : θ ⊢ₜ ((a *ᵣ a) ≤ᵣ (a *ᵣ b)) :=
    predCong (ratLeCong (ratMulComm_cong a a) (ratMulComm_cong b a)) (ratMulLeMonoR (ratLeOfLt hab) ha)
  let h2 : θ ⊢ₜ ((a *ᵣ b) <ᵣ (b *ᵣ b)) := ratMulLtMonoR hab hbPos
  ratLtOfLeOfLt h1 h2

private theorem ratSqLtOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {hab : θ ⊢ₜ (a <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (ratSqLtOfLt ha hab).isPure = Bool.true := by
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := ratMul_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratSqLeOfLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (hab : θ ⊢ₜ (a ≤ᵣ b)) :
    θ ⊢ₜ ((a *ᵣ a) ≤ᵣ (b *ᵣ b)) :=
  let hbNN : θ ⊢ₜ (ratZeroT ≤ᵣ b) := ratLeTrans ha hab
  let h1 : θ ⊢ₜ ((a *ᵣ a) ≤ᵣ (a *ᵣ b)) :=
    predCong (ratLeCong (ratMulComm_cong a a) (ratMulComm_cong b a)) (ratMulLeMonoR hab ha)
  let h2 : θ ⊢ₜ ((a *ᵣ b) ≤ᵣ (b *ᵣ b)) := ratMulLeMonoR hab hbNN
  ratLeTrans h1 h2

private theorem ratSqLeOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {hab : θ ⊢ₜ (a ≤ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (ratSqLeOfLe ha hab).isPure = Bool.true := by
  have _ := @ratLeTrans_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := ratMul_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratMaxZero_eq_self {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) :
    θ ⊢ₜ (ratMax ratZeroT a =ₜ a) :=
  ratLeAntisym (ratMaxLub ha (ratLeRefl θ a)) (ratMaxLeR θ ratZeroT a)

private theorem ratMaxZero_eq_self_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} (hha : ha.isPure = Bool.true) :
    (ratMaxZero_eq_self ha).isPure = Bool.true := by
  have _ := @ratLeAntisym_isPure; have _ := @ratMaxLub_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratMax_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private theorem realDZeroUniv_isPure : realDZeroUniv.isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure; prove_pure

private theorem realDOneUniv_isPure : realDOneUniv.isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; have _ := ratOneUniv_isPure; prove_pure

private def cutLEq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ}
    (hEq : θ ⊢ₜ (q₁ =ₜ q₂)) (h : θ ⊢ₜ cutL x q₁) : θ ⊢ₜ cutL x q₂ :=
  predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ x)) hEq h

private def cutUEq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ}
    (hEq : θ ⊢ₜ (r₁ =ₜ r₂)) (h : θ ⊢ₜ cutU x r₁) : θ ⊢ₜ cutU x r₂ :=
  predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ x)) hEq h

private theorem cutEqHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ} {hEq : θ ⊢ₜ (q₁ =ₜ q₂)} {h : θ ⊢ₜ cutL x q₁},
      hEq.isPure = Bool.true → h.isPure = Bool.true → (cutLEq hEq h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ} {hEq : θ ⊢ₜ (r₁ =ₜ r₂)} {h : θ ⊢ₜ cutU x r₁},
      hEq.isPure = Bool.true → h.isPure = Bool.true → (cutUEq hEq h).isPure = Bool.true) := by
  have _ := @predEqCongR_isPure; have _ := realDInc_isPure
  exact ⟨fun _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def ratSubSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    ((a -ᵣ b) ∘ σ) ≅ ((a ∘ σ) -ᵣ (b ∘ σ)) :=
  binComp ratAdd σ a (ratNegT b) ⟫ binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.ass ratNeg b σ)

private def ratHalfSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a : Γ ⟶ ℚₜ) :
    (ratHalf a ∘ σ) ≅ ratHalf (a ∘ σ) :=
  binComp ratMul σ a (ratPow2InvT (natSucT natZeroT)) ⟫
  binCong ratMul (Protop.Proof.refl _)
    (ratPow2InvSubst σ (natSucT natZeroT) ⟫
     ratPow2InvCong (Protop.Proof.ass Mor.suc natZeroT σ ⟫ Proof.compCongR Mor.suc (natZeroSubst σ)))

private theorem ratHalfSubSubst_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℚₜ},
      σ.isPure = Bool.true → a.isPure = Bool.true → b.isPure = Bool.true →
      (ratSubSubst σ a b).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℚₜ},
      σ.isPure = Bool.true → a.isPure = Bool.true →
      (ratHalfSubst σ a).isPure = Bool.true) := by
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  exact ⟨fun _ _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def realDZero_eq_ofRat {Γ : Ob} : realDZeroT (Γ := Γ) ≅ realDOfRat ratZeroT :=
  Protop.Proof.ass realDOfRatMor ratZeroUniv (Mor.bang Γ)

private def realDOne_eq_ofRat {Γ : Ob} : realDOneT (Γ := Γ) ≅ realDOfRat ratOneT :=
  Protop.Proof.ass realDOfRatMor ratOneUniv (Mor.bang Γ)

private theorem realDZeroOne_ofRat_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realDZero_eq_ofRat (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realDOne_eq_ofRat (Γ := Γ)).isPure = Bool.true) := by
  have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  exact ⟨fun _ => by prove_pure, fun _ => by prove_pure⟩

private def realCZero_eq_ofRat {Γ : Ob} : realCZeroT (Γ := Γ) ≅ realCOfRat ratZeroT :=
  Protop.Proof.ass realCOfRatMor ratZeroUniv (Mor.bang Γ)

private def realCOne_eq_ofRat {Γ : Ob} : realCOneT (Γ := Γ) ≅ realCOfRat ratOneT :=
  Protop.Proof.ass realCOfRatMor ratOneUniv (Mor.bang Γ)

private theorem realCZeroOne_ofRat_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realCZero_eq_ofRat (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realCOne_eq_ofRat (Γ := Γ)).isPure = Bool.true) := by
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  exact ⟨fun _ => by prove_pure, fun _ => by prove_pure⟩

private def realDZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realDZeroT (Γ := Γ) ∘ σ) ≅ realDZeroT :=
  Protop.Proof.ass realDZeroUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realDZeroUniv (Proof.bangComp σ)

private def realDOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realDOneT (Γ := Γ) ∘ σ) ≅ realDOneT :=
  Protop.Proof.ass realDOneUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realDOneUniv (Proof.bangComp σ)

private def realDAddSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x +d y) ∘ σ) ≅ ((x ∘ σ) +d (y ∘ σ)) :=
  binComp realDAdd σ x y

private def realDMulSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x *d y) ∘ σ) ≅ ((x ∘ σ) *d (y ∘ σ)) :=
  binComp realDMul σ x y

private def realDSubSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x -d y) ∘ σ) ≅ ((x ∘ σ) -d (y ∘ σ)) :=
  binComp realDAdd σ x (realDNegT y) ⟫
  binCong realDAdd (Protop.Proof.refl _) (Protop.Proof.ass realDNeg y σ)

private theorem realDArithSubst_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ}, σ.isPure = Bool.true →
      (realDZeroSubst σ).isPure = Bool.true ∧ (realDOneSubst σ).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_D},
      σ.isPure = Bool.true → x.isPure = Bool.true → y.isPure = Bool.true →
      (realDAddSubst σ x y).isPure = Bool.true ∧
      (realDMulSubst σ x y).isPure = Bool.true ∧
      (realDSubSubst σ x y).isPure = Bool.true) := by
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure
  have _ := realDAdd_isPure; have _ := realDMul_isPure; have _ := realDNeg_isPure
  exact ⟨fun _ => ⟨by prove_pure, by prove_pure⟩, fun _ _ _ => ⟨by prove_pure, by prove_pure, by prove_pure⟩⟩

private def liftCutL {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutL x q) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ cutL (x ∘ Mor.fst) (q ∘ Mor.fst) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x q) (entailsSubst Mor.fst h))

private def liftCutU {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutU x r) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ cutU (x ∘ Mor.fst) (r ∘ Mor.fst) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutUSubst Mor.fst x r) (entailsSubst Mor.fst h))

private def liftRatLt {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ b)) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ ((a ∘ Mor.fst) <ᵣ (b ∘ Mor.fst)) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst a b) (entailsSubst Mor.fst h))

private def liftRatLe {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a ≤ᵣ b)) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ ((a ∘ Mor.fst) ≤ᵣ (b ∘ Mor.fst)) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst a b) (entailsSubst Mor.fst h))

private def liftRealDLe {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x ≤d y)) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ ((x ∘ Mor.fst) ≤d (y ∘ Mor.fst)) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realDLeSubst Mor.fst x y) (entailsSubst Mor.fst h))

private def liftRealDLt {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d y)) : ((θ ∘ Mor.fst) ∧ₜ ψ) ⊢ₜ ((x ∘ Mor.fst) <d (y ∘ Mor.fst)) :=
  entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realDLtSubst Mor.fst x y) (entailsSubst Mor.fst h))

private theorem liftHelpers_isPure :
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ} {h : θ ⊢ₜ cutL x q},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftCutL (ψ := ψ) h).isPure = Bool.true) ∧
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ} {h : θ ⊢ₜ cutU x r},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftCutU (ψ := ψ) h).isPure = Bool.true) ∧
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {a b : Γ ⟶ ℚₜ} {h : θ ⊢ₜ (a <ᵣ b)},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftRatLt (ψ := ψ) h).isPure = Bool.true) ∧
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {a b : Γ ⟶ ℚₜ} {h : θ ⊢ₜ (a ≤ᵣ b)},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftRatLe (ψ := ψ) h).isPure = Bool.true) ∧
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x y : Γ ⟶ ℝ_D} {h : θ ⊢ₜ (x ≤d y)},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftRealDLe (ψ := ψ) h).isPure = Bool.true) ∧
    (∀ {Γ Y : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ Y)} {x y : Γ ⟶ ℝ_D} {h : θ ⊢ₜ (x <d y)},
      ψ.isPure = Bool.true → h.isPure = Bool.true → (liftRealDLt (ψ := ψ) h).isPure = Bool.true) := by
  have _ := @cutLSubst_isPure; have _ := @cutUSubst_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  have _ := realDLeOp_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure
  exact ⟨fun _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ _ => by prove_pure,
         fun _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def realDLtNegFlip {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d realDZeroT)) : θ ⊢ₜ (realDZeroT <d realDNegT x) :=
  realDLtElim h (
    let C := (θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (realDZeroT ∘ Mor.fst) Mor.snd)
    let x₁ := x ∘ Mor.fst (Y := ℚₜ); let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let hUx : C ⊢ₜ cutU x₁ q := andElim1Ctx (andElim2 _ _)
    let hLz : C ⊢ₜ cutL (realDOfRat ratZeroT) q :=
      entailsCong (Protop.Proof.refl C) (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q))
        (andElim2Ctx (andElim2 _ _))
    let hQLt0 : C ⊢ₜ (q <ᵣ ratZeroT) := entailsCong (Protop.Proof.refl C) (realDOfRatL_cong ratZeroT q) hLz
    let h0LtNegQ : C ⊢ₜ (ratZeroT <ᵣ ratNegT q) :=
      predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLtIff q ratZeroT) hQLt0)
    let hU0 : C ⊢ₜ cutU realDZeroT (ratNegT q) :=
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatU_cong ratZeroT (ratNegT q))) h0LtNegQ
    let hLxNeg : C ⊢ₜ cutL (realDNegT x₁) (ratNegT q) :=
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDNegL_cong x₁ (ratNegT q)))
        (cutUEq (entailsOfValid C (eqOfProof (ratPoly1 q (.atom 0) (.neg (.neg (.atom 0))) rfl))) hUx)
    let hLt := realDLtIntro (ratNegT q) hU0 hLxNeg
    entailsCong (Protop.Proof.refl C)
      (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (realDNegT x) ⟫
        realDLtCong (realDZeroSubst Mor.fst) (Protop.Proof.ass realDNeg x Mor.fst)))
      hLt)

private theorem realDLtNegFlip_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d realDZeroT)} (hh : h.isPure = Bool.true) :
    (realDLtNegFlip h).isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure; have _ := @realDNegL_cong_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure
  have _ := realDNeg_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

private def realCProofOfDedekind {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (h : Unit → ((cauchyToDedekind ∘ x) ≅ (cauchyToDedekind ∘ y))) : x ≅ y :=
  Protop.Proof.delayFalse
    (fun () => proofOfEq (validOfTtEntails (realCEqOfDedekind (entailsOfValid (tt (Γ := Γ)) (eqOfProof (h ()))))))
    (proofOfEq_extEq _ rfl)

private theorem realCProofOfDedekind_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    {h : Unit → ((cauchyToDedekind ∘ x) ≅ (cauchyToDedekind ∘ y))}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hh : (h ()).isPure = Bool.true) :
    (realCProofOfDedekind h).isPure = Bool.true := by
  have _ := hx; have _ := hy
  have _ := @realCEqOfDedekind_isPure; have _ := @validOfTtEntails_isPure; have _ := @proofOfEq_isPure
  have _ := realCOb_isPure; have _ := cauchyToDedekind_isPure
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

-- ============================================================
-- 1. Ordered Ring Lemmas, Squares & Positivity (`ℝ_D` and `ℝ_C`)
-- ============================================================

-- Strict addition monotonicity on ℝ_D
private def realDAddLtMonoRUniv :
    Valid (((Mor.fst ∘ Mor.fst) <d (Mor.snd ∘ Mor.fst)) ⇒ₜ
           (((Mor.fst ∘ Mor.fst) +d Mor.snd) <d ((Mor.snd ∘ Mor.fst) +d Mor.snd))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D
    let a : Γ₀ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
    let b : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let c : Γ₀ ⟶ ℝ_D := Mor.snd
    let hLT := entailsRefl (a <d b)
    let hBody : (((a <d b) ∘ Mor.fst) ∧ₜ (cutU (a ∘ Mor.fst) Mor.snd ∧ₜ cutL (b ∘ Mor.fst) Mor.snd)) ⊢ₜ
        (((a +d c) <d (b +d c)) ∘ Mor.fst) :=
      let Γ₁ := Γ₀ ×ₜ ℚₜ
      let C₁ := ((a <d b) ∘ Mor.fst) ∧ₜ (cutU (a ∘ Mor.fst) Mor.snd ∧ₜ cutL (b ∘ Mor.fst) Mor.snd)
      let a₁ := a ∘ Mor.fst (Y := ℚₜ); let b₁ := b ∘ Mor.fst (Y := ℚₜ); let c₁ := c ∘ Mor.fst (Y := ℚₜ)
      let q : Γ₁ ⟶ ℚₜ := Mor.snd
      let hExQ' := realDRoundedUFwd (andElim1Ctx (andElim2 _ _))
      let hStep1 : C₁ ⊢ₜ ((a₁ +d c₁) <d (b₁ +d c₁)) :=
        existsElimCtx hExQ' (
          let Γ₂ := Γ₁ ×ₜ ℚₜ
          let C₂ := (C₁ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (q ∘ Mor.fst)) ∧ₜ cutU (a₁ ∘ Mor.fst) Mor.snd)
          let q' : Γ₂ ⟶ ℚₜ := Mor.snd
          let a₂ := a₁ ∘ Mor.fst (Y := ℚₜ); let b₂ := b₁ ∘ Mor.fst (Y := ℚₜ); let c₂ := c₁ ∘ Mor.fst (Y := ℚₜ)
          let q₂ := q ∘ Mor.fst (Y := ℚₜ)
          let hQ'LtQ : C₂ ⊢ₜ (q' <ᵣ q₂) := andElim1Ctx (andElim2 _ _)
          let hDiffPos : C₂ ⊢ₜ (ratZeroT <ᵣ (q₂ -ᵣ q')) := iffValidFwd (ratSubPosIff q' q₂) hQ'LtQ
          let δ := ratHalf (ratHalf (q₂ -ᵣ q'))
          let hδPos : C₂ ⊢ₜ (ratZeroT <ᵣ δ) := ratHalfPos (ratHalfPos hDiffPos)
          let hExCenter := realDCenterEx C₂ c₂ δ hδPos
          let hStep2 : C₂ ⊢ₜ ((a₂ +d c₂) <d (b₂ +d c₂)) :=
            existsElimCtx hExCenter (
            let Γ₃ := Γ₂ ×ₜ ℚₜ
            let C₃ := (C₂ ∘ Mor.fst) ∧ₜ inCenter (c₂ ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)
            let mc : Γ₃ ⟶ ℚₜ := Mor.snd
            let a₃ := a₂ ∘ Mor.fst (Y := ℚₜ); let b₃ := b₂ ∘ Mor.fst (Y := ℚₜ); let c₃ := c₂ ∘ Mor.fst (Y := ℚₜ)
            let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ); let q'₃ := q' ∘ Mor.fst (Y := ℚₜ); let δ₃ := δ ∘ Mor.fst (Y := ℚₜ)
            let hInC := andElim2 (C₂ ∘ Mor.fst) (inCenter (c₂ ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst))
            let hCL : C₃ ⊢ₜ cutL c₃ (mc -ᵣ δ₃) := andElim1Ctx hInC
            let hCU : C₃ ⊢ₜ cutU c₃ (mc +ᵣ δ₃) := andElim2Ctx hInC
            let hUA3 : C₃ ⊢ₜ cutU a₃ q'₃ :=
              entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutUSubst Mor.fst a₂ q')
                (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
            let hLB3 : C₃ ⊢ₜ cutL b₃ q₃ :=
              let hLB1 : C₁ ⊢ₜ cutL b₁ q := andElim2Ctx (andElim2 _ _)
              let hLB2 : C₂ ⊢ₜ cutL b₂ q₂ := entailsTrans (andElim1 _ _)
                (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst b₁ q) (entailsSubst Mor.fst hLB1))
              entailsTrans (andElim1 _ _)
                (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst b₂ q₂) (entailsSubst Mor.fst hLB2))
            let hδPos3 : C₃ ⊢ₜ (ratZeroT <ᵣ δ₃) :=
              entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
                (ratLtSubst Mor.fst ratZeroT δ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl δ₃))
                (entailsSubst Mor.fst hδPos))
            let eqδ3 : δ₃ ≅ ratHalf (ratHalf (q₃ -ᵣ q'₃)) :=
              ratHalfSubst Mor.fst (ratHalf (q₂ -ᵣ q')) ⟫
              binCong ratMul
                (ratHalfSubst Mor.fst (q₂ -ᵣ q') ⟫
                 binCong ratMul (ratSubSubst Mor.fst q₂ q') (Protop.Proof.refl _))
                (Protop.Proof.refl _)
            let eqFour : ((δ₃ +ᵣ δ₃) +ᵣ (δ₃ +ᵣ δ₃)) ≅ (q₃ -ᵣ q'₃) :=
              binCong ratAdd (binCong ratAdd eqδ3 eqδ3) (binCong ratAdd eqδ3 eqδ3) ⟫
              binCong ratAdd (ratHalfAddSelf_cong (ratHalf (q₃ -ᵣ q'₃))) (ratHalfAddSelf_cong (ratHalf (q₃ -ᵣ q'₃))) ⟫
              ratHalfAddSelf_cong (q₃ -ᵣ q'₃)
            let lo := q'₃ +ᵣ (mc +ᵣ δ₃)
            let hi := q₃ +ᵣ (mc -ᵣ δ₃)
            let hLoLtHi : C₃ ⊢ₜ (lo <ᵣ hi) :=
              let h2δPos : C₃ ⊢ₜ (ratZeroT <ᵣ (δ₃ +ᵣ δ₃)) := ratAddPos hδPos3 hδPos3
              let pStep : (lo +ᵣ (δ₃ +ᵣ δ₃)) ≅ hi :=
                ratPoly4 q'₃ q₃ mc δ₃
                  (.add (.add (.atom 0) (.add (.atom 2) (.atom 3))) (.add (.atom 3) (.atom 3)))
                  (.add (.add (.atom 0) (.add (.add (.atom 3) (.atom 3)) (.add (.atom 3) (.atom 3)))) (.sub (.atom 2) (.atom 3))) rfl ⟫
                binCong ratAdd
                  (binCong ratAdd (Protop.Proof.refl q'₃) eqFour ⟫
                   ratPoly2 q'₃ q₃ (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl)
                  (Protop.Proof.refl (mc -ᵣ δ₃))
              predCong (ratLtCong (ratAddZeroR_cong lo) pStep) (ratAddLtMonoR lo h2δPos)
            let w := ratMid lo hi
            let hMid := ratMidSpec hLoLtHi
            let σU : Γ₃ ⟶ (Γ₃ ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.pair Mor.id (Mor.pair q'₃ (mc +ᵣ δ₃))
            let hUAdd : C₃ ⊢ₜ cutU (a₃ +d c₃) w :=
              let eqSub : ((cutU (a₃ ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutU (c₃ ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
                  (((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)) <ᵣ (w ∘ Mor.fst))) ∘ σU) ≅
                  (cutU a₃ q'₃ ∧ₜ cutU c₃ (mc +ᵣ δ₃) ∧ₜ (lo <ᵣ w)) :=
                andSubst σU _ _ ⟫ andCong
                  (cutUSubst σU _ _ ⟫ cutUCong (Protop.Proof.ass a₃ Mor.fst σU ⟫ Proof.compCongR a₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId a₃)
                    (Protop.Proof.ass Mor.fst Mor.snd σU ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _))
                  (andSubst σU _ _ ⟫ andCong
                    (cutUSubst σU _ _ ⟫ cutUCong (Protop.Proof.ass c₃ Mor.fst σU ⟫ Proof.compCongR c₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId c₃)
                      (Protop.Proof.ass Mor.snd Mor.snd σU ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _))
                    (ratLtSubst σU _ _ ⟫ ratLtCong
                      (binComp ratAdd σU _ _ ⟫ binCong ratAdd
                        (Protop.Proof.ass Mor.fst Mor.snd σU ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _)
                        (Protop.Proof.ass Mor.snd Mor.snd σU ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _))
                      (Protop.Proof.ass w Mor.fst σU ⟫ Proof.compCongR w (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId w)))
              entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (realDAddU_cong a₃ c₃ w))
                (existsIntroCtx (Mor.pair q'₃ (mc +ᵣ δ₃))
                  (entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqSub) (andIntro hUA3 (andIntro hCU (andElim1Ctx hMid)))))
            let σL : Γ₃ ⟶ (Γ₃ ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.pair Mor.id (Mor.pair q₃ (mc -ᵣ δ₃))
            let hLAdd : C₃ ⊢ₜ cutL (b₃ +d c₃) w :=
              let eqSub : ((cutL (b₃ ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (c₃ ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
                  ((w ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) ∘ σL) ≅
                  (cutL b₃ q₃ ∧ₜ cutL c₃ (mc -ᵣ δ₃) ∧ₜ (w <ᵣ hi)) :=
                andSubst σL _ _ ⟫ andCong
                  (cutLSubst σL _ _ ⟫ cutLCong (Protop.Proof.ass b₃ Mor.fst σL ⟫ Proof.compCongR b₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId b₃)
                    (Protop.Proof.ass Mor.fst Mor.snd σL ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _))
                  (andSubst σL _ _ ⟫ andCong
                    (cutLSubst σL _ _ ⟫ cutLCong (Protop.Proof.ass c₃ Mor.fst σL ⟫ Proof.compCongR c₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId c₃)
                      (Protop.Proof.ass Mor.snd Mor.snd σL ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _))
                    (ratLtSubst σL _ _ ⟫ ratLtCong
                      (Protop.Proof.ass w Mor.fst σL ⟫ Proof.compCongR w (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId w)
                      (binComp ratAdd σL _ _ ⟫ binCong ratAdd
                        (Protop.Proof.ass Mor.fst Mor.snd σL ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _)
                        (Protop.Proof.ass Mor.snd Mor.snd σL ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _))))
              entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (realDAddL_cong b₃ c₃ w))
                (existsIntroCtx (Mor.pair q₃ (mc -ᵣ δ₃))
                  (entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqSub) (andIntro hLB3 (andIntro hCL (andElim2Ctx hMid)))))
            let hLt3 : C₃ ⊢ₜ ((a₃ +d c₃) <d (b₃ +d c₃)) := realDLtIntro w hUAdd hLAdd
            entailsCong (Protop.Proof.refl C₃)
              (Protop.Proof.sym (realDLtSubst Mor.fst (a₂ +d c₂) (b₂ +d c₂) ⟫
                realDLtCong (realDAddSubst Mor.fst a₂ c₂) (realDAddSubst Mor.fst b₂ c₂)))
              hLt3);
          entailsCong (Protop.Proof.refl C₂)
            (Protop.Proof.sym (realDLtSubst Mor.fst (a₁ +d c₁) (b₁ +d c₁) ⟫
              realDLtCong (realDAddSubst Mor.fst a₁ c₁) (realDAddSubst Mor.fst b₁ c₁)))
            hStep2);
      entailsCong (Protop.Proof.refl C₁)
        (Protop.Proof.sym (realDLtSubst Mor.fst (a +d c) (b +d c) ⟫
          realDLtCong (realDAddSubst Mor.fst a c) (realDAddSubst Mor.fst b c)))
        hStep1
    impIntroValid (realDLtElim hLT hBody))
  (by dsimp only [impIntroValid]; exact impIntroValid_extEq _)

private theorem realDAddLtMonoRUniv_isPure : realDAddLtMonoRUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @ratHalfSubSubst_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := @realDRoundedUFwd_isPure; have _ := @ratSubPosIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratHalfPos_isPure; have _ := @realDCenterEx_isPure; have _ := @ratAddPos_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratMidSpec_isPure; have _ := @realDAddL_cong_isPure; have _ := @realDAddU_cong_isPure
  have _ := @realDLtIntro_isPure; have _ := @realDLtElim_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly4_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @cutLSubst_isPure; have _ := @cutUSubst_isPure
  have _ := @inCenterSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @natZeroSubst_isPure; have _ := @ratZeroSubst_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure; have _ := realDLtOp_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  dsimp only [realDAddLtMonoRUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDAddLtMonoR {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (a <d b)) (c : Γ ⟶ ℝ_D) :
    θ ⊢ₜ ((a +d c) <d (b +d c)) :=
  let σ : Γ ⟶ ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) := Mor.pair (Mor.pair a b) c
  let a₀ : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let b₀ : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let c₀ : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  let eqA : (a₀ ∘ σ) ≅ a := Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ c) ⟫ Protop.Proof.pair1 a b
  let eqB : (b₀ ∘ σ) ≅ b := Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ c) ⟫ Protop.Proof.pair2 a b
  let eqC : (c₀ ∘ σ) ≅ c := Protop.Proof.pair2 _ c
  let eqImp := impSubst σ (a₀ <d b₀) ((a₀ +d c₀) <d (b₀ +d c₀)) ⟫
    impCong (realDLtSubst σ a₀ b₀ ⟫ realDLtCong eqA eqB)
      (realDLtSubst σ (a₀ +d c₀) (b₀ +d c₀) ⟫ realDLtCong
        (realDAddSubst σ a₀ c₀ ⟫ binCong realDAdd eqA eqC)
        (realDAddSubst σ b₀ c₀ ⟫ binCong realDAdd eqB eqC))
  impElim (entailsOfValid θ (validCong eqImp (validSubst σ realDAddLtMonoRUniv))) h

theorem realDAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (a <d b)} {c : Γ ⟶ ℝ_D}
    (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (realDAddLtMonoR h c).isPure = Bool.true := by
  have _ := realDAddLtMonoRUniv_isPure
  have _ := realDOb_isPure; have _ := realDAdd_isPure; have _ := realDLtOp_isPure
  prove_pure

def realDAddLtMonoL {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℝ_D) {b c : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (b <d c)) :
    θ ⊢ₜ ((a +d b) <d (a +d c)) :=
  predCong (realDLtCong (rAddComm_cong realDRingOps b a) (rAddComm_cong realDRingOps c a)) (realDAddLtMonoR h a)

theorem realDAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (b <d c)} (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDAddLtMonoL a h).isPure = Bool.true := by
  have _ := @realDAddLtMonoR_isPure; have _ := @rAddComm_cong_isPure; have _ := realDRingOps_isPure
  have _ := @predCong_isPure; have _ := realDAdd_isPure; have _ := realDLtOp_isPure
  prove_pure

def realDAddLtMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
    (hab : θ ⊢ₜ (a <d b)) (hcd : θ ⊢ₜ (c <d d)) :
    θ ⊢ₜ ((a +d c) <d (b +d d)) :=
  realDLtTrans (realDAddLtMonoR hab c) (realDAddLtMonoL b hcd)

theorem realDAddLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
    {hab : θ ⊢ₜ (a <d b)} {hcd : θ ⊢ₜ (c <d d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (realDAddLtMono hab hcd).isPure = Bool.true := by
  have _ := @realDLtTrans_isPure; have _ := @realDAddLtMonoR_isPure; have _ := @realDAddLtMonoL_isPure
  prove_pure

-- Subtraction characterization on ℝ_D
def realDSubPosIff {Γ : Ob} (a b : Γ ⟶ ℝ_D) :
    Valid ((a <d b) ⇔ₜ (realDZeroT <d (b -d a))) :=
  let hFwd : (a <d b) ⊢ₜ (realDZeroT <d (b -d a)) :=
    predCong (realDLtCong (realDPoly1 a (.add (.atom 0) (.neg (.atom 0))) .zero rfl) (Protop.Proof.refl (b -d a)))
      (realDAddLtMonoR (entailsRefl (a <d b)) (realDNegT a))
  let hBwd : (realDZeroT <d (b -d a)) ⊢ₜ (a <d b) :=
    predCong (realDLtCong (realDPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl)
      (realDPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (realDAddLtMonoR (entailsRefl (realDZeroT <d (b -d a))) a)
  iffIntroValid hFwd hBwd

theorem realDSubPosIff_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realDSubPosIff a b).isPure = Bool.true := by
  have _ := @realDAddLtMonoR_isPure; have _ := @realDPoly1_isPure; have _ := @realDPoly2_isPure
  have _ := realDRingOps_isPure; have _ := @predCong_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure
  prove_pure

def realDSubNonnegIff {Γ : Ob} (a b : Γ ⟶ ℝ_D) :
    Valid ((a ≤d b) ⇔ₜ (realDZeroT ≤d (b -d a))) :=
  let hFwd : (a ≤d b) ⊢ₜ (realDZeroT ≤d (b -d a)) :=
    predCong (realDLeCong (realDPoly1 a (.add (.atom 0) (.neg (.atom 0))) .zero rfl) (Protop.Proof.refl (b -d a)))
      (realDAddLeMono (entailsRefl (a ≤d b)) (realDLeRefl (a ≤d b) (realDNegT a)))
  let hBwd : (realDZeroT ≤d (b -d a)) ⊢ₜ (a ≤d b) :=
    predCong (realDLeCong (realDPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl)
      (realDPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (realDAddLeMono (entailsRefl (realDZeroT ≤d (b -d a))) (realDLeRefl (realDZeroT ≤d (b -d a)) a))
  iffIntroValid hFwd hBwd

theorem realDSubNonnegIff_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realDSubNonnegIff a b).isPure = Bool.true := by
  have _ := @realDAddLeMono_isPure; have _ := @realDLeRefl_isPure
  have _ := @realDPoly1_isPure; have _ := @realDPoly2_isPure
  have _ := realDRingOps_isPure; have _ := @predCong_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDZeroUniv_isPure; have _ := realDLeOp_isPure
  prove_pure

-- Positive and nonnegative multiplication on ℝ_D
private def realDMulPosUniv :
    Valid (((realDZeroT (Γ := ℝ_D ×ₜ ℝ_D) <d Mor.fst) ∧ₜ (realDZeroT <d Mor.snd)) ⇒ₜ
           (realDZeroT <d (Mor.fst *d Mor.snd))) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst
    let y₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
    let θ₀ : Pred (ℝ_D ×ₜ ℝ_D) := (realDZeroT <d x₀) ∧ₜ (realDZeroT <d y₀)
    let hLtX : θ₀ ⊢ₜ (realDZeroT <d x₀) := andElim1 _ _
    impIntroValid (realDLtElim hLtX (
      let Γ₁ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ
      let C₁ := (θ₀ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
      let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let y₁ := y₀ ∘ Mor.fst (Y := ℚₜ); let a₁ : Γ₁ ⟶ ℚₜ := Mor.snd
      let hLtY1 : C₁ ⊢ₜ (realDZeroT <d y₁) :=
        entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (realDLtSubst Mor.fst realDZeroT y₀ ⟫ realDLtCong (realDZeroSubst Mor.fst) (Protop.Proof.refl y₁))
          (entailsSubst Mor.fst (andElim2 _ _)))
      let hStep1 : C₁ ⊢ₜ (realDZeroT <d (x₁ *d y₁)) :=
        realDLtElim hLtY1 (
          let Γ₂ := Γ₁ ×ₜ ℚₜ
          let C₂ := (C₁ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (y₁ ∘ Mor.fst) Mor.snd)
          let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let y₂ := y₁ ∘ Mor.fst (Y := ℚₜ)
          let a₂ := a₁ ∘ Mor.fst (Y := ℚₜ); let b₂ : Γ₂ ⟶ ℚₜ := Mor.snd
          let hExUX : C₂ ⊢ₜ existsₜ (cutU (x₂ ∘ Mor.fst) Mor.snd) := realDInhabitedU C₂ x₂
          let hStep2 : C₂ ⊢ₜ (realDZeroT <d (x₂ *d y₂)) :=
            existsElimCtx hExUX (
              let Γ₃ := Γ₂ ×ₜ ℚₜ
              let C₃ := (C₂ ∘ Mor.fst) ∧ₜ cutU (x₂ ∘ Mor.fst) Mor.snd
              let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ); let y₃ := y₂ ∘ Mor.fst (Y := ℚₜ)
              let a₃ := a₂ ∘ Mor.fst (Y := ℚₜ); let b₃ := b₂ ∘ Mor.fst (Y := ℚₜ); let u₃ : Γ₃ ⟶ ℚₜ := Mor.snd
              let hExUY : C₃ ⊢ₜ existsₜ (cutU (y₃ ∘ Mor.fst) Mor.snd) := realDInhabitedU C₃ y₃
              let hStep3 : C₃ ⊢ₜ (realDZeroT <d (x₃ *d y₃)) :=
                existsElimCtx hExUY (
                  let Γ₄ := Γ₃ ×ₜ ℚₜ
                  let C₄ := (C₃ ∘ Mor.fst) ∧ₜ cutU (y₃ ∘ Mor.fst) Mor.snd
                  let x₄ := x₃ ∘ Mor.fst (Y := ℚₜ); let y₄ := y₃ ∘ Mor.fst (Y := ℚₜ)
                  let a₄ := a₃ ∘ Mor.fst (Y := ℚₜ); let b₄ := b₃ ∘ Mor.fst (Y := ℚₜ)
                  let u₄ := u₃ ∘ Mor.fst (Y := ℚₜ); let v₄ : Γ₄ ⟶ ℚₜ := Mor.snd
                  let hU0a1 : C₁ ⊢ₜ (ratZeroT <ᵣ a₁) :=
                    entailsCong (Protop.Proof.refl _) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl a₁) ⟫
                      realDOfRatU_cong ratZeroT a₁) (andElim1Ctx (andElim2 _ _))
                  let hAPos : C₄ ⊢ₜ (ratZeroT <ᵣ a₄) :=
                    let h2 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT a₁ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hU0a1))
                    let h3 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT a₂ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst h2))
                    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT a₃ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst h3))
                  let hBPos2 : C₂ ⊢ₜ (ratZeroT <ᵣ b₂) :=
                    entailsCong (Protop.Proof.refl _) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl b₂) ⟫
                      realDOfRatU_cong ratZeroT b₂) (andElim1Ctx (andElim2 _ _))
                  let hBPos : C₄ ⊢ₜ (ratZeroT <ᵣ b₄) :=
                    let h3 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT b₂ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hBPos2))
                    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT b₃ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst h3))
                  let hLA4 : C₄ ⊢ₜ cutL x₄ a₄ :=
                    let h1 : C₁ ⊢ₜ cutL x₁ a₁ := andElim2Ctx (andElim2 _ _)
                    let h2 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₁ a₁) (entailsSubst Mor.fst h1))
                    let h3 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₂ a₂) (entailsSubst Mor.fst h2))
                    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₃ a₃) (entailsSubst Mor.fst h3))
                  let hLB4 : C₄ ⊢ₜ cutL y₄ b₄ :=
                    let h2 : C₂ ⊢ₜ cutL y₂ b₂ := andElim2Ctx (andElim2 _ _)
                    let h3 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst y₂ b₂) (entailsSubst Mor.fst h2))
                    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst y₃ b₃) (entailsSubst Mor.fst h3))
                  let hUX4 : C₄ ⊢ₜ cutU x₄ u₄ :=
                    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutUSubst Mor.fst x₃ u₃) (entailsSubst Mor.fst (andElim2 _ _)))
                  let hUY4 : C₄ ⊢ₜ cutU y₄ v₄ := andElim2 _ _
                  let hALtU : C₄ ⊢ₜ (a₄ <ᵣ u₄) := realDOrdered hLA4 hUX4
                  let hBLtV : C₄ ⊢ₜ (b₄ <ᵣ v₄) := realDOrdered hLB4 hUY4
                  let hANN := ratLeOfLt hAPos
                  let hBNN := ratLeOfLt hBPos
                  let hABLeAV := ratMulLeMonoL a₄ hANN (ratLeOfLt hBLtV)
                  let hABLeUB := ratMulLeMonoR (ratLeOfLt hALtU) hBNN
                  let hABLeUV := ratLeTrans hABLeAV (ratMulLeMonoR (ratLeOfLt hALtU) (ratLeOfLt (ratLtTrans hBPos hBLtV)))
                  let hCorner : C₄ ⊢ₜ ((a₄ *ᵣ b₄) ≤ᵣ ratCornerMin a₄ u₄ b₄ v₄) :=
                    ratMinGlb (ratMinGlb (ratLeRefl C₄ _) hABLeAV) (ratMinGlb hABLeUB hABLeUV)
                  let m := ratHalf (a₄ *ᵣ b₄)
                  let hABPos : C₄ ⊢ₜ (ratZeroT <ᵣ (a₄ *ᵣ b₄)) := ratMulPos hAPos hBPos
                  let hMPos : C₄ ⊢ₜ (ratZeroT <ᵣ m) := ratHalfPos hABPos
                  let hMLtCorner : C₄ ⊢ₜ (m <ᵣ ratCornerMin a₄ u₄ b₄ v₄) := ratLtOfLtOfLe (ratHalfLtSelf hABPos) hCorner
                  let hU0M : C₄ ⊢ₜ cutU realDZeroT m :=
                    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl m) ⟫ realDOfRatU_cong ratZeroT m)) hMPos
                  let hLMul : C₄ ⊢ₜ cutL (x₄ *d y₄) m := realDMulLIntro hLA4 hUX4 hLB4 hUY4 hMLtCorner
                  let hLtProd : C₄ ⊢ₜ (realDZeroT <d (x₄ *d y₄)) := realDLtIntro m hU0M hLMul
                  entailsCong (Protop.Proof.refl C₄)
                    (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (x₃ *d y₃) ⟫
                      realDLtCong (realDZeroSubst Mor.fst) (realDMulSubst Mor.fst x₃ y₃)))
                    hLtProd);
              entailsCong (Protop.Proof.refl C₃)
                (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (x₂ *d y₂) ⟫
                  realDLtCong (realDZeroSubst Mor.fst) (realDMulSubst Mor.fst x₂ y₂)))
                hStep3);
          entailsCong (Protop.Proof.refl C₂)
            (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (x₁ *d y₁) ⟫
              realDLtCong (realDZeroSubst Mor.fst) (realDMulSubst Mor.fst x₁ y₁)))
            hStep2);
      entailsCong (Protop.Proof.refl C₁)
        (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (x₀ *d y₀) ⟫
          realDLtCong (realDZeroSubst Mor.fst) (realDMulSubst Mor.fst x₀ y₀)))
        hStep1)))
  (by dsimp only [impIntroValid]; exact impIntroValid_extEq _)

private theorem realDMulPosUniv_isPure : realDMulPosUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨hZ, hA⟩ := @realDArithSubst_isPure
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDOfRatU_cong_isPure; have _ := @realDOrdered_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratMulLeMonoL_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLtTrans_isPure; have _ := @ratMinGlb_isPure
  have _ := @ratMulPos_isPure; have _ := @ratHalfPos_isPure; have _ := @ratHalfLtSelf_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @realDMulLIntro_isPure; have _ := @cutLSubst_isPure
  have _ := @cutUSubst_isPure; have _ := @predCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure
  have _ := realDMul_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := @ratMin_isPure
  dsimp only [realDMulPosUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)


def realDMulPos {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT <d x)) (hy : θ ⊢ₜ (realDZeroT <d y)) :
    θ ⊢ₜ (realDZeroT <d (x *d y)) :=
  let σ : Γ ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.pair x y
  let eqImp := impSubst σ _ _ ⟫ impCong
    (andSubst σ _ _ ⟫ andCong
      (realDLtSubst σ realDZeroT Mor.fst ⟫ realDLtCong (realDZeroSubst σ) (Protop.Proof.pair1 x y))
      (realDLtSubst σ realDZeroT Mor.snd ⟫ realDLtCong (realDZeroSubst σ) (Protop.Proof.pair2 x y)))
    (realDLtSubst σ realDZeroT (Mor.fst *d Mor.snd) ⟫
      realDLtCong (realDZeroSubst σ) (realDMulSubst σ Mor.fst Mor.snd ⟫ binCong realDMul (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y)))
  impElim (entailsOfValid θ (validCong eqImp (validSubst σ realDMulPosUniv))) (andIntro hx hy)

theorem realDMulPos_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hx : θ ⊢ₜ (realDZeroT <d x)} {hy : θ ⊢ₜ (realDZeroT <d y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) :
    (realDMulPos hx hy).isPure = Bool.true := by
  have _ := realDMulPosUniv_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDMul_isPure; have _ := realDLtOp_isPure
  prove_pure

private def realDMulNonnegUniv :
    Valid (((realDZeroT (Γ := ℝ_D ×ₜ ℝ_D) ≤d Mor.fst) ∧ₜ (realDZeroT ≤d Mor.snd)) ⇒ₜ
           (realDZeroT ≤d (Mor.fst *d Mor.snd))) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst
    let y₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
    let θ₀ : Pred (ℝ_D ×ₜ ℝ_D) := (realDZeroT ≤d x₀) ∧ₜ (realDZeroT ≤d y₀)
    impIntroValid (realDLeIntro (
      let Γ₁ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ
      let C₁ := (θ₀ ∘ Mor.fst) ∧ₜ cutL (realDZeroT ∘ Mor.fst) Mor.snd
      let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let y₁ := y₀ ∘ Mor.fst (Y := ℚₜ); let q₁ : Γ₁ ⟶ ℚₜ := Mor.snd
      let hExUX : C₁ ⊢ₜ existsₜ (cutU (x₁ ∘ Mor.fst) Mor.snd) := realDInhabitedU C₁ x₁
      let hStep1 : C₁ ⊢ₜ cutL (x₁ *d y₁) q₁ :=
        existsElimCtx hExUX (
          let Γ₂ := Γ₁ ×ₜ ℚₜ
          let C₂ := (C₁ ∘ Mor.fst) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd
          let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let y₂ := y₁ ∘ Mor.fst (Y := ℚₜ)
          let q₂ := q₁ ∘ Mor.fst (Y := ℚₜ); let u₂ : Γ₂ ⟶ ℚₜ := Mor.snd
          let hExUY : C₂ ⊢ₜ existsₜ (cutU (y₂ ∘ Mor.fst) Mor.snd) := realDInhabitedU C₂ y₂
          let hStep2 : C₂ ⊢ₜ cutL (x₂ *d y₂) q₂ :=
            existsElimCtx hExUY (
              let Γ₃ := Γ₂ ×ₜ ℚₜ
              let C₃ := (C₂ ∘ Mor.fst) ∧ₜ cutU (y₂ ∘ Mor.fst) Mor.snd
              let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ); let y₃ := y₂ ∘ Mor.fst (Y := ℚₜ)
              let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ); let u₃ := u₂ ∘ Mor.fst (Y := ℚₜ); let v₃ : Γ₃ ⟶ ℚₜ := Mor.snd
              let hQ1Neg : C₁ ⊢ₜ (q₁ <ᵣ ratZeroT) :=
                entailsCong (Protop.Proof.refl _) (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q₁) ⟫
                  realDOfRatL_cong ratZeroT q₁) (andElim2 _ _)
              let hQ2Neg : C₂ ⊢ₜ (q₂ <ᵣ ratZeroT) :=
                entailsCong (Protop.Proof.refl _) (ratLtCong (Protop.Proof.refl q₂) (ratZeroSubst Mor.fst)) (liftRatLt hQ1Neg)
              let hQ3Neg : C₃ ⊢ₜ (q₃ <ᵣ ratZeroT) :=
                entailsCong (Protop.Proof.refl _) (ratLtCong (Protop.Proof.refl q₃) (ratZeroSubst Mor.fst)) (liftRatLt hQ2Neg)
              let hLeX1 : C₁ ⊢ₜ (realDZeroT ≤d x₁) :=
                entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
                  (realDLeSubst Mor.fst realDZeroT x₀ ⟫ realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl x₁))
                  (entailsSubst Mor.fst (andElim1 _ _)))
              let hLeY1 : C₁ ⊢ₜ (realDZeroT ≤d y₁) :=
                entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
                  (realDLeSubst Mor.fst realDZeroT y₀ ⟫ realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl y₁))
                  (entailsSubst Mor.fst (andElim2 _ _)))
              let hLeX2 : C₂ ⊢ₜ (realDZeroT ≤d x₂) :=
                entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl x₂)) (liftRealDLe hLeX1)
              let hLeX3 : C₃ ⊢ₜ (realDZeroT ≤d x₃) :=
                entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl x₃)) (liftRealDLe hLeX2)
              let hLeY2 : C₂ ⊢ₜ (realDZeroT ≤d y₂) :=
                entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl y₂)) (liftRealDLe hLeY1)
              let hLeY3 : C₃ ⊢ₜ (realDZeroT ≤d y₃) :=
                entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl y₃)) (liftRealDLe hLeY2)
              let hUX3 : C₃ ⊢ₜ cutU x₃ u₃ := liftCutU (andElim2 _ _)
              let hUY3 : C₃ ⊢ₜ cutU y₃ v₃ := andElim2 _ _
              let M := ratMax ratOneT (ratMax u₃ v₃)
              let hOneLeM : C₃ ⊢ₜ (ratOneT ≤ᵣ M) := ratMaxLeL C₃ ratOneT (ratMax u₃ v₃)
              let hMPos : C₃ ⊢ₜ (ratZeroT <ᵣ M) := ratLtOfLtOfLe (ratZeroLtOne C₃) hOneLeM
              let hMNN : C₃ ⊢ₜ (ratZeroT ≤ᵣ M) := ratLeOfLt hMPos
              let hULeM : C₃ ⊢ₜ (u₃ ≤ᵣ M) := ratLeTrans (ratMaxLeL C₃ u₃ v₃) (ratMaxLeR C₃ ratOneT (ratMax u₃ v₃))
              let hVLeM : C₃ ⊢ₜ (v₃ ≤ᵣ M) := ratLeTrans (ratMaxLeR C₃ u₃ v₃) (ratMaxLeR C₃ ratOneT (ratMax u₃ v₃))
              let hUXM : C₃ ⊢ₜ cutU x₃ M := realDUpU hULeM hUX3
              let hUYM : C₃ ⊢ₜ cutU y₃ M := realDUpU hVLeM hUY3
              let m := ratNegT q₃
              let hmPos : C₃ ⊢ₜ (ratZeroT <ᵣ m) :=
                predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl m)) (iffValidFwd (ratNegLtIff q₃ ratZeroT) hQ3Neg)
              let ε := ratHalf (m *ᵣ ratInvTotalT M)
              let hEpsPos : C₃ ⊢ₜ (ratZeroT <ᵣ ε) := ratHalfPos (ratMulPos hmPos (ratInvPos hMPos))
              let hEpsNN : C₃ ⊢ₜ (ratZeroT ≤ᵣ ε) := ratLeOfLt hEpsPos
              let hNegEpsLt0 : C₃ ⊢ₜ (ratNegT ε <ᵣ ratZeroT) :=
                predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT ε) hEpsPos)
              let hLXEps : C₃ ⊢ₜ cutL x₃ (ratNegT ε) :=
                realDLeElim hLeX3 (entailsCong (Protop.Proof.refl _)
                  (Protop.Proof.sym (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT (ratNegT ε))) hNegEpsLt0)
              let hLYEps : C₃ ⊢ₜ cutL y₃ (ratNegT ε) :=
                realDLeElim hLeY3 (entailsCong (Protop.Proof.refl _)
                  (Protop.Proof.sym (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT (ratNegT ε))) hNegEpsLt0)
              let halfP := ratPow2InvT (Γ := Γ₃) (natSucT natZeroT)
              let pEpsM : (ε *ᵣ M) ≅ ((m *ᵣ halfP) *ᵣ (M *ᵣ ratInvTotalT M)) :=
                ratPoly4 m (ratInvTotalT M) halfP M
                  (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
                  (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 3) (.atom 1))) rfl
              let hEpsMEq : C₃ ⊢ₜ ((ε *ᵣ M) =ₜ ratHalf m) :=
                eqTrans (entailsOfValid C₃ (eqOfProof pEpsM))
                  (eqTrans (eqBinCong ratMul (eqReflEntails C₃ (ratHalf m)) (ratMulInvR (ratPosNeZero hMPos)))
                    (entailsOfValid C₃ (eqOfProof (ratMulOneR_cong (ratHalf m)))))
              let hHalfMLtM : C₃ ⊢ₜ (ratHalf m <ᵣ m) := ratHalfLtSelf hmPos
              let hQNegHalf : C₃ ⊢ₜ (q₃ <ᵣ ratNegT (ratHalf m)) :=
                predCong (ratLtCong (ratPoly1 q₃ (.neg (.neg (.atom 0))) (.atom 0) rfl) (Protop.Proof.refl _))
                  (iffValidFwd (ratNegLtIff (ratHalf m) m) hHalfMLtM)
              let hQLtNegEpsM : C₃ ⊢ₜ (q₃ <ᵣ ratNegT (ε *ᵣ M)) :=
                predEqCongR ratLtOp q₃ (eqSymm (eqCong ratNeg hEpsMEq)) hQNegHalf
              let hNegEpsMLt0 : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ ratZeroT) :=
                ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong)
                  (iffValidFwd (ratNegLtIff ratZeroT (ε *ᵣ M)) (ratMulPos hEpsPos hMPos)))
              let hC1 : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ (ratNegT ε *ᵣ ratNegT ε)) :=
                ratLeTrans hNegEpsMLt0 (ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _)
                  (ratPoly1 ε (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl)) (ratMulPos hEpsPos hEpsPos)))
              let hC2 : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ (ratNegT ε *ᵣ M)) :=
                entailsOfValid C₃ (eqOfProof (ratPoly2 ε M (.neg (.mul (.atom 0) (.atom 1))) (.mul (.neg (.atom 0)) (.atom 1)) rfl)) |> fun heq =>
                predEqCongR ratLeOp (ratNegT (ε *ᵣ M)) heq (ratLeRefl C₃ _)
              let hC3 : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ (M *ᵣ ratNegT ε)) :=
                entailsOfValid C₃ (eqOfProof (ratPoly2 ε M (.neg (.mul (.atom 0) (.atom 1))) (.mul (.atom 1) (.neg (.atom 0))) rfl)) |> fun heq =>
                predEqCongR ratLeOp (ratNegT (ε *ᵣ M)) heq (ratLeRefl C₃ _)
              let hC4 : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ (M *ᵣ M)) :=
                ratLeTrans hNegEpsMLt0 (ratLeOfLt (ratMulPos hMPos hMPos))
              let hCorner : C₃ ⊢ₜ (ratNegT (ε *ᵣ M) ≤ᵣ ratCornerMin (ratNegT ε) M (ratNegT ε) M) :=
                ratMinGlb (ratMinGlb hC1 hC2) (ratMinGlb hC3 hC4)
              let _ := hEpsNN; let _ := hMNN
              let hMulL : C₃ ⊢ₜ cutL (x₃ *d y₃) q₃ :=
                realDMulLIntro hLXEps hUXM hLYEps hUYM (ratLtOfLtOfLe hQLtNegEpsM hCorner)
              entailsCong (Protop.Proof.refl C₃)
                (Protop.Proof.sym (cutLSubst Mor.fst (x₂ *d y₂) q₂ ⟫ cutLCong (realDMulSubst Mor.fst x₂ y₂) (Protop.Proof.refl _)))
                hMulL)
          entailsCong (Protop.Proof.refl C₂)
            (Protop.Proof.sym (cutLSubst Mor.fst (x₁ *d y₁) q₁ ⟫ cutLCong (realDMulSubst Mor.fst x₁ y₁) (Protop.Proof.refl _)))
            hStep2)
      entailsCong (Protop.Proof.refl C₁)
        (Protop.Proof.sym (cutLCong (realDMulSubst Mor.fst x₀ y₀) (Protop.Proof.refl _)))
        hStep1)))
  (by dsimp only [impIntroValid]; exact impIntroValid_extEq _)

private theorem realDMulNonnegUniv_isPure : realDMulNonnegUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure
  have _ := @realDLeIntro_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @ratMaxSpec_isPure; have _ := @ratMaxLub_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @realDUpU_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratMulPos_isPure; have _ := @ratInvPos_isPure
  have _ := @realDLeElim_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly4_isPure
  have _ := ratRingOps_isPure; have _ := @ratMulInvR_isPure; have _ := @ratPosNeZero_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @ratHalfLtSelf_isPure; have _ := @predEqCongR_isPure
  have _ := @ratMinGlb_isPure; have _ := @realDMulLIntro_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @predCong_isPure; have _ := @ratMax_isPure; have _ := @ratMin_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure
  have _ := realDMul_isPure; have _ := realDLeOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDMulNonnegUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDMulNonneg {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hy : θ ⊢ₜ (realDZeroT ≤d y)) :
    θ ⊢ₜ (realDZeroT ≤d (x *d y)) :=
  let σ : Γ ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.pair x y
  let eqImp := impSubst σ _ _ ⟫ impCong
    (andSubst σ _ _ ⟫ andCong
      (realDLeSubst σ realDZeroT Mor.fst ⟫ realDLeCong (realDZeroSubst σ) (Protop.Proof.pair1 x y))
      (realDLeSubst σ realDZeroT Mor.snd ⟫ realDLeCong (realDZeroSubst σ) (Protop.Proof.pair2 x y)))
    (realDLeSubst σ realDZeroT (Mor.fst *d Mor.snd) ⟫
      realDLeCong (realDZeroSubst σ) (realDMulSubst σ Mor.fst Mor.snd ⟫ binCong realDMul (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y)))
  impElim (entailsOfValid θ (validCong eqImp (validSubst σ realDMulNonnegUniv))) (andIntro hx hy)

theorem realDMulNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hy : θ ⊢ₜ (realDZeroT ≤d y)}
    (h1 : hx.isPure = Bool.true) (h2 : hy.isPure = Bool.true) :
    (realDMulNonneg hx hy).isPure = Bool.true := by
  have _ := realDMulNonnegUniv_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDMul_isPure; have _ := realDLeOp_isPure
  prove_pure

def realDMulLtMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D}
    (hab : θ ⊢ₜ (a <d b)) (hc : θ ⊢ₜ (realDZeroT <d c)) :
    θ ⊢ₜ ((a *d c) <d (b *d c)) :=
  let hDiffPos := iffValidFwd (realDSubPosIff a b) hab
  let hProdPos := realDMulPos hDiffPos hc
  let hEq : ((b *d c) -d (a *d c)) ≅ ((b -d a) *d c) :=
    realDPoly3 a b c (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2)))
      (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)) rfl
  iffValidBwd (realDSubPosIff (a *d c) (b *d c))
    (predCong (realDLtCong (Protop.Proof.refl realDZeroT) (Protop.Proof.sym hEq)) hProdPos)

def realDMulLtMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D}
    (hc : θ ⊢ₜ (realDZeroT <d c)) (hab : θ ⊢ₜ (a <d b)) :
    θ ⊢ₜ ((c *d a) <d (c *d b)) :=
  predCong (realDLtCong (rMulComm_cong realDRingOps a c) (rMulComm_cong realDRingOps b c))
    (realDMulLtMonoR hab hc)

def realDMulLeMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D}
    (hab : θ ⊢ₜ (a ≤d b)) (hc : θ ⊢ₜ (realDZeroT ≤d c)) :
    θ ⊢ₜ ((a *d c) ≤d (b *d c)) :=
  let hDiffNN := iffValidFwd (realDSubNonnegIff a b) hab
  let hProdNN := realDMulNonneg hDiffNN hc
  let hEq : ((b *d c) -d (a *d c)) ≅ ((b -d a) *d c) :=
    realDPoly3 a b c (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2)))
      (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)) rfl
  iffValidBwd (realDSubNonnegIff (a *d c) (b *d c))
    (predCong (realDLeCong (Protop.Proof.refl realDZeroT) (Protop.Proof.sym hEq)) hProdNN)

def realDMulLeMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D}
    (hc : θ ⊢ₜ (realDZeroT ≤d c)) (hab : θ ⊢ₜ (a ≤d b)) :
    θ ⊢ₜ ((c *d a) ≤d (c *d b)) :=
  predCong (realDLeCong (rMulComm_cong realDRingOps a c) (rMulComm_cong realDRingOps b c))
    (realDMulLeMonoR hab hc)

def realDMulLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
    (ha : θ ⊢ₜ (realDZeroT ≤d a)) (hc : θ ⊢ₜ (realDZeroT ≤d c))
    (hab : θ ⊢ₜ (a ≤d b)) (hcd : θ ⊢ₜ (c ≤d d)) :
    θ ⊢ₜ ((a *d c) ≤d (b *d d)) :=
  let hb : θ ⊢ₜ (realDZeroT ≤d b) := realDLeTrans ha hab
  realDLeTrans (realDMulLeMonoR hab hc) (realDMulLeMonoL hb hcd)

theorem realDMulMono_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D} {hab : θ ⊢ₜ (a <d b)} {hc : θ ⊢ₜ (realDZeroT <d c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realDMulLtMonoR hab hc).isPure = Bool.true ∧
        (realDMulLtMonoL hc hab).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_D} {hab : θ ⊢ₜ (a ≤d b)} {hc : θ ⊢ₜ (realDZeroT ≤d c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realDMulLeMonoR hab hc).isPure = Bool.true ∧
        (realDMulLeMonoL hc hab).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
      {ha : θ ⊢ₜ (realDZeroT ≤d a)} {hc : θ ⊢ₜ (realDZeroT ≤d c)}
      {hab : θ ⊢ₜ (a ≤d b)} {hcd : θ ⊢ₜ (c ≤d d)},
      ha.isPure = Bool.true → hc.isPure = Bool.true → hab.isPure = Bool.true → hcd.isPure = Bool.true →
      (realDMulLeMono ha hc hab hcd).isPure = Bool.true) := by
  have _ := @realDSubPosIff_isPure; have _ := @realDSubNonnegIff_isPure
  have _ := @realDMulPos_isPure; have _ := @realDMulNonneg_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realDPoly3_isPure; have _ := @rMulComm_cong_isPure; have _ := realDRingOps_isPure
  have _ := @realDLeTrans_isPure; have _ := @predCong_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDMul_isPure
  have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ θ a b c hab hc h1 h2; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c hab hc h1 h2; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c d ha hc hab hcd h1 h2 h3 h4; prove_pure

-- Square nonnegativity & positivity on ℝ_D
private def realDSqNonnegUniv : Valid (realDZeroT (Γ := ℝ_D) ≤d (Mor.id *d Mor.id)) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : ℝ_D ⟶ ℝ_D := Mor.id
    validOfTtEntails (realDLeIntro (
      let Γ₁ := ℝ_D ×ₜ ℚₜ
      let C₁ := (tt (Γ := ℝ_D) ∘ Mor.fst) ∧ₜ cutL (realDZeroT ∘ Mor.fst) Mor.snd
      let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let q₁ : Γ₁ ⟶ ℚₜ := Mor.snd
      let hQNeg : C₁ ⊢ₜ (q₁ <ᵣ ratZeroT) :=
        entailsCong (Protop.Proof.refl _) (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q₁) ⟫
          realDOfRatL_cong ratZeroT q₁) (andElim2 _ _)
      let m := ratNegT q₁
      let hmPos : C₁ ⊢ₜ (ratZeroT <ᵣ m) :=
        predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl m)) (iffValidFwd (ratNegLtIff q₁ ratZeroT) hQNeg)
      let ε := ratHalf (ratMin ratOneT m)
      let hMinPos : C₁ ⊢ₜ (ratZeroT <ᵣ ratMin ratOneT m) := ratMinPos (ratZeroLtOne C₁) hmPos
      let hEpsPos : C₁ ⊢ₜ (ratZeroT <ᵣ ε) := ratHalfPos hMinPos
      let hEpsNN : C₁ ⊢ₜ (ratZeroT ≤ᵣ ε) := ratLeOfLt hEpsPos
      let hEpsLtM : C₁ ⊢ₜ (ε <ᵣ m) := ratLtOfLtOfLe (ratHalfLtSelf hMinPos) (ratMinLeR C₁ ratOneT m)
      let hEpsLeOne : C₁ ⊢ₜ (ε ≤ᵣ ratOneT) := ratLeOfLt (ratLtOfLtOfLe (ratHalfLtSelf hMinPos) (ratMinLeL C₁ ratOneT m))
      let hSqLeEps : C₁ ⊢ₜ ((ε *ᵣ ε) ≤ᵣ ε) :=
        predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneR_cong ε)) (ratMulLeMonoL ε hEpsNN hEpsLeOne)
      let hQLtNegSq : C₁ ⊢ₜ (q₁ <ᵣ ratNegT (ε *ᵣ ε)) :=
        predCong (ratLtCong (ratPoly1 q₁ (.neg (.neg (.atom 0))) (.atom 0) rfl) (Protop.Proof.refl _))
          (iffValidFwd (ratNegLtIff (ε *ᵣ ε) m) (ratLtOfLeOfLt hSqLeEps hEpsLtM))
      let halfE := ratHalf ε
      let hHalfEPos : C₁ ⊢ₜ (ratZeroT <ᵣ halfE) := ratHalfPos hEpsPos
      let hNegHalfELt0 : C₁ ⊢ₜ (ratNegT halfE <ᵣ ratZeroT) :=
        predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT halfE) hHalfEPos)
      let hNegEpsLtNegHalf : C₁ ⊢ₜ (ratNegT ε <ᵣ ratNegT halfE) :=
        iffValidFwd (ratNegLtIff halfE ε) (ratHalfLtSelf hEpsPos)
      let hCutL1 : C₁ ⊢ₜ cutL realDZeroT q₁ :=
        entailsCong (Protop.Proof.refl _) (cutLCong (realDZeroSubst Mor.fst) (Protop.Proof.refl q₁)) (andElim2 _ _)
      let hLoc1 := realDLocated x₁ hNegEpsLtNegHalf
      let hCut : C₁ ⊢ₜ cutL (x₁ *d x₁) q₁ :=
        orElimCtx hLoc1
          (let C₂ := C₁ ∧ₜ cutL x₁ (ratNegT ε)
           let hLoc2 := realDLocated x₁ (entailsTrans (andElim1 _ _) (ratHalfLtSelf hEpsPos))
           orElimCtx hLoc2
             (let C₃ := C₂ ∧ₜ cutL x₁ halfE
              let hPosX : C₃ ⊢ₜ (realDZeroT <d x₁) :=
                realDLtIntro halfE
                  (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatU_cong ratZeroT halfE))
                    (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hHalfEPos)))
                  (andElim2 _ _)
              let hSqNN : C₃ ⊢ₜ (realDZeroT ≤d (x₁ *d x₁)) :=
                realDMulNonneg (realDLeOfLt hPosX) (realDLeOfLt hPosX)
              realDLeElim hSqNN
                (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hCutL1)))
             (let C₃ := C₂ ∧ₜ cutU x₁ ε
              let hLX : C₃ ⊢ₜ cutL x₁ (ratNegT ε) := entailsTrans (andElim1 _ _) (andElim2 _ _)
              let hUX : C₃ ⊢ₜ cutU x₁ ε := andElim2 _ _
              let hQLt : C₃ ⊢ₜ (q₁ <ᵣ ratNegT (ε *ᵣ ε)) := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hQLtNegSq)
              let hSqNN : C₃ ⊢ₜ (ratZeroT ≤ᵣ (ε *ᵣ ε)) := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (ratLeOfLt (ratMulPos hEpsPos hEpsPos)))
              let hNegSqLeSq : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ε *ᵣ ε)) :=
                ratLeTrans (ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong)
                  (iffValidFwd (ratNegLtIff ratZeroT (ε *ᵣ ε)) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (ratMulPos hEpsPos hEpsPos))))))
                  hSqNN
              let hC1 : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ratNegT ε *ᵣ ratNegT ε)) :=
                predCong (ratLeCong (Protop.Proof.refl _) (ratPoly1 ε (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl)) hNegSqLeSq
              let hC2 : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ratNegT ε *ᵣ ε)) :=
                predEqCongR ratLeOp (ratNegT (ε *ᵣ ε)) (entailsOfValid C₃ (eqOfProof (ratPoly1 ε (.neg (.mul (.atom 0) (.atom 0))) (.mul (.neg (.atom 0)) (.atom 0)) rfl))) (ratLeRefl C₃ _)
              let hC3 : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ε *ᵣ ratNegT ε)) :=
                predEqCongR ratLeOp (ratNegT (ε *ᵣ ε)) (entailsOfValid C₃ (eqOfProof (ratPoly1 ε (.neg (.mul (.atom 0) (.atom 0))) (.mul (.atom 0) (.neg (.atom 0))) rfl))) (ratLeRefl C₃ _)
              let hC4 : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ε *ᵣ ε)) := hNegSqLeSq
              let hCorner := ratMinGlb (ratMinGlb hC1 hC2) (ratMinGlb hC3 hC4)
              realDMulLIntro hLX hUX hLX hUX (ratLtOfLtOfLe hQLt hCorner)))
          (let C₂ := C₁ ∧ₜ cutU x₁ (ratNegT halfE)
           let hXNeg : C₂ ⊢ₜ (x₁ <d realDZeroT) :=
             realDLtIntro (ratNegT halfE) (andElim2 _ _)
               (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT (ratNegT halfE)))
                 (entailsTrans (andElim1 _ _) hNegHalfELt0))
           let hNegXPos := realDLtNegFlip hXNeg
           let hSqNN : C₂ ⊢ₜ (realDZeroT ≤d (x₁ *d x₁)) :=
             predCong (realDLeCong (Protop.Proof.refl realDZeroT) (realDPoly1 x₁ (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl))
               (realDMulNonneg (realDLeOfLt hNegXPos) (realDLeOfLt hNegXPos))
           realDLeElim hSqNN (entailsTrans (andElim1 _ _) hCutL1))
      entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (cutLCong (realDMulSubst Mor.fst x₀ x₀) (Protop.Proof.refl _))) hCut)))
  (by dsimp only [validOfTtEntails, realDLeIntro]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _)))

private theorem realDSqNonnegUniv_isPure : realDSqNonnegUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := @validOfTtEntails_isPure; have _ := @realDLeIntro_isPure; have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratMinPos_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratHalfPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratHalfLtSelf_isPure
  have _ := @ratMinSpec_isPure; have _ := @ratMulLeMonoL_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure
  have _ := @realDLocated_isPure; have _ := @realDLtIntro_isPure; have _ := @realDMulNonneg_isPure
  have _ := @realDLeOfLt_isPure; have _ := @realDLeElim_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratMulPos_isPure; have _ := @predEqCongR_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratMinGlb_isPure; have _ := @realDMulLIntro_isPure; have _ := @realDLtNegFlip_isPure
  have _ := @predCong_isPure; have _ := @cutLCong_isPure; have _ := @ratMin_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure
  have _ := realDMul_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := realDLeOp_isPure; have _ := realDLtOp_isPure
  dsimp only [realDSqNonnegUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDSqNonneg {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) :
    θ ⊢ₜ (realDZeroT ≤d (x *d x)) :=
  entailsOfValid θ (validCong
    (realDLeSubst x realDZeroT (Mor.id *d Mor.id) ⟫
     realDLeCong (realDZeroSubst x) (realDMulSubst x Mor.id Mor.id ⟫ binCong realDMul (Protop.Proof.leftId x) (Protop.Proof.leftId x)))
    (validSubst x realDSqNonnegUniv))

theorem realDSqNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDSqNonneg θ x).isPure = Bool.true := by
  have _ := realDSqNonnegUniv_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDMul_isPure; have _ := realDLeOp_isPure
  prove_pure

private def realDSqPosIffApartZeroUniv :
    Valid ((realDZeroT (Γ := ℝ_D) <d (Mor.id *d Mor.id)) ⇔ₜ (Mor.id #d realDZeroT)) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : ℝ_D ⟶ ℝ_D := Mor.id
    let hBwd : (x₀ #d realDZeroT) ⊢ₜ (realDZeroT <d (x₀ *d x₀)) :=
      orElimCtx (entailsRefl (x₀ #d realDZeroT))
        (let C := (x₀ #d realDZeroT) ∧ₜ (x₀ <d realDZeroT)
         let hPosNeg := realDLtNegFlip (andElim2 (x₀ #d realDZeroT) (x₀ <d realDZeroT))
         predCong (realDLtCong (Protop.Proof.refl realDZeroT)
           (realDPoly1 x₀ (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl))
           (realDMulPos hPosNeg hPosNeg))
        (let hPos := andElim2 (x₀ #d realDZeroT) (realDZeroT <d x₀)
         realDMulPos hPos hPos)
    let hFwd : (realDZeroT <d (x₀ *d x₀)) ⊢ₜ (x₀ #d realDZeroT) :=
      realDLtElim (entailsRefl (realDZeroT <d (x₀ *d x₀))) (
        let C₁ := ((realDZeroT <d (x₀ *d x₀)) ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL ((x₀ *d x₀) ∘ Mor.fst) Mor.snd)
        let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let q : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
        let hQPos : C₁ ⊢ₜ (ratZeroT <ᵣ q) :=
          entailsCong (Protop.Proof.refl _) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q) ⟫
            realDOfRatU_cong ratZeroT q) (andElim1Ctx (andElim2 _ _))
        let hLCut : C₁ ⊢ₜ cutL (x₁ *d x₁) q :=
          entailsCong (Protop.Proof.refl _) (cutLCong (realDMulSubst Mor.fst x₀ x₀) (Protop.Proof.refl q))
            (andElim2Ctx (andElim2 _ _))
        let ε := ratHalf (ratMin ratOneT q)
        let hMinPos := ratMinPos (ratZeroLtOne C₁) hQPos
        let hEpsPos := ratHalfPos hMinPos
        let hEpsNN := ratLeOfLt hEpsPos
        let hEpsLtQ : C₁ ⊢ₜ (ε <ᵣ q) := ratLtOfLtOfLe (ratHalfLtSelf hMinPos) (ratMinLeR C₁ ratOneT q)
        let hEpsLeOne : C₁ ⊢ₜ (ε ≤ᵣ ratOneT) := ratLeOfLt (ratLtOfLtOfLe (ratHalfLtSelf hMinPos) (ratMinLeL C₁ ratOneT q))
        let hSqLtQ : C₁ ⊢ₜ ((ε *ᵣ ε) <ᵣ q) :=
          ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneR_cong ε)) (ratMulLeMonoL ε hEpsNN hEpsLeOne)) hEpsLtQ
        let halfE := ratHalf ε
        let hHalfEPos := ratHalfPos hEpsPos
        let hNegHalfELt0 : C₁ ⊢ₜ (ratNegT halfE <ᵣ ratZeroT) :=
          predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT halfE) hHalfEPos)
        let hNegEpsLtNegHalf : C₁ ⊢ₜ (ratNegT ε <ᵣ ratNegT halfE) :=
          iffValidFwd (ratNegLtIff halfE ε) (ratHalfLtSelf hEpsPos)
        let hStep := orElimCtx (realDLocated x₁ hNegEpsLtNegHalf)
          (let C₂ := C₁ ∧ₜ cutL x₁ (ratNegT ε)
           orElimCtx (realDLocated x₁ (entailsTrans (andElim1 _ _) (ratHalfLtSelf hEpsPos)))
             (let C₃ := C₂ ∧ₜ cutL x₁ halfE
              let hPosX : C₃ ⊢ₜ (realDZeroT <d x₁) :=
                realDLtIntro halfE
                  (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatU_cong ratZeroT halfE))
                    (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hHalfEPos)))
                  (andElim2 _ _)
              orIntro2Ctx hPosX)
             (let C₃ := C₂ ∧ₜ cutU x₁ ε
              let hLX : C₃ ⊢ₜ cutL x₁ (ratNegT ε) := entailsTrans (andElim1 _ _) (andElim2 _ _)
              let hUX : C₃ ⊢ₜ cutU x₁ ε := andElim2 _ _
              let hSqLtQ3 : C₃ ⊢ₜ ((ε *ᵣ ε) <ᵣ q) := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hSqLtQ)
              let hNN : C₃ ⊢ₜ (ratNegT (ε *ᵣ ε) ≤ᵣ (ε *ᵣ ε)) :=
                ratLeTrans (ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong)
                  (iffValidFwd (ratNegLtIff ratZeroT (ε *ᵣ ε)) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (ratMulPos hEpsPos hEpsPos))))))
                  (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (ratLeOfLt (ratMulPos hEpsPos hEpsPos))))
              let hC1 : C₃ ⊢ₜ ((ratNegT ε *ᵣ ratNegT ε) ≤ᵣ (ε *ᵣ ε)) :=
                predCong (ratLeCong (ratPoly1 ε (.mul (.atom 0) (.atom 0)) (.mul (.neg (.atom 0)) (.neg (.atom 0))) rfl) (Protop.Proof.refl _)) (ratLeRefl C₃ (ε *ᵣ ε))
              let hC2 : C₃ ⊢ₜ ((ratNegT ε *ᵣ ε) ≤ᵣ (ε *ᵣ ε)) :=
                predCong (ratLeCong (ratPoly1 ε (.neg (.mul (.atom 0) (.atom 0))) (.mul (.neg (.atom 0)) (.atom 0)) rfl) (Protop.Proof.refl _)) hNN
              let hC3 : C₃ ⊢ₜ ((ε *ᵣ ratNegT ε) ≤ᵣ (ε *ᵣ ε)) :=
                predCong (ratLeCong (ratPoly1 ε (.neg (.mul (.atom 0) (.atom 0))) (.mul (.atom 0) (.neg (.atom 0))) rfl) (Protop.Proof.refl _)) hNN
              let hCorner := ratMaxLub (ratMaxLub hC1 hC2) (ratMaxLub hC3 (ratLeRefl C₃ _))
              let hUCut := realDMulUIntro hLX hUX hLX hUX (ratLtOfLeOfLt hCorner hSqLtQ3)
              ffElimCtx (realDDisjoint (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hLCut)) hUCut) (x₁ #d realDZeroT)))
          (let C₂ := C₁ ∧ₜ cutU x₁ (ratNegT halfE)
           let hXNeg : C₂ ⊢ₜ (x₁ <d realDZeroT) :=
             realDLtIntro (ratNegT halfE) (andElim2 _ _)
               (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT (ratNegT halfE)))
                 (entailsTrans (andElim1 _ _) hNegHalfELt0))
           orIntro1Ctx hXNeg)
        entailsCong (Protop.Proof.refl C₁)
          (Protop.Proof.sym (realDApartSubst Mor.fst x₀ realDZeroT ⟫ realDApartCong (Protop.Proof.refl x₁) (realDZeroSubst Mor.fst)))
          hStep)
    iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

private theorem realDSqPosIffApartZeroUniv_isPure : realDSqPosIffApartZeroUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := @realDLtNegFlip_isPure; have _ := @realDMulPos_isPure
  have _ := @realDPoly1_isPure; have _ := ratRingOps_isPure; have _ := @realDLtElim_isPure
  have _ := @realDOfRatU_cong_isPure; have _ := @realDOfRatL_cong_isPure
  have _ := @ratMinPos_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratHalfPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratHalfLtSelf_isPure
  have _ := @ratMinSpec_isPure; have _ := @ratMulLeMonoL_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @rNegZero_cong_isPure; have _ := @realDLocated_isPure; have _ := @realDLtIntro_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratMulPos_isPure; have _ := @predEqCongL_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMaxLub_isPure; have _ := @realDMulUIntro_isPure
  have _ := @realDDisjoint_isPure; have _ := @realDApartSubst_isPure; have _ := @realDApartCong_isPure
  have _ := @predCong_isPure; have _ := @cutUCong_isPure; have _ := @cutLCong_isPure
  have _ := @ratMin_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure
  have _ := realDMul_isPure; have _ := realDNeg_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDSqPosIffApartZeroUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDSqPosIffApartZero {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    Valid ((realDZeroT <d (x *d x)) ⇔ₜ (x #d realDZeroT)) :=
  let eqP : (((realDZeroT (Γ := ℝ_D) <d (Mor.id *d Mor.id)) ⇔ₜ (Mor.id #d realDZeroT)) ∘ x) ≅
      ((realDZeroT <d (x *d x)) ⇔ₜ (x #d realDZeroT)) :=
    iffSubst x _ _ ⟫ iffCong
      (realDLtSubst x realDZeroT (Mor.id *d Mor.id) ⟫
        realDLtCong (realDZeroSubst x) (realDMulSubst x Mor.id Mor.id ⟫ binCong realDMul (Protop.Proof.leftId x) (Protop.Proof.leftId x)))
      (realDApartSubst x Mor.id realDZeroT ⟫ realDApartCong (Protop.Proof.leftId x) (realDZeroSubst x))
  validCong eqP (validSubst x realDSqPosIffApartZeroUniv)

theorem realDSqPosIffApartZero_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} (hx : x.isPure = Bool.true) :
    (realDSqPosIffApartZero x).isPure = Bool.true := by
  have _ := realDSqPosIffApartZeroUniv_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := @realDApartSubst_isPure; have _ := @realDApartCong_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDMul_isPure; have _ := realDLtOp_isPure
  prove_pure

def realDSumSqPosIffApart {Γ : Ob} (a b : Γ ⟶ ℝ_D) :
    Valid ((realDZeroT <d ((a *d a) +d (b *d b))) ⇔ₜ ((a #d realDZeroT) ∨ₜ (b #d realDZeroT))) :=
  let hFwd : (realDZeroT <d ((a *d a) +d (b *d b))) ⊢ₜ ((a #d realDZeroT) ∨ₜ (b #d realDZeroT)) :=
    let θ := realDZeroT <d ((a *d a) +d (b *d b))
    orElimCtx (realDLtLocated (a *d a) (entailsRefl θ))
      (orIntro1Ctx (iffValidFwd (realDSqPosIffApartZero a) (andElim2 θ (realDZeroT <d (a *d a)))))
      (let hBPos : (θ ∧ₜ ((a *d a) <d ((a *d a) +d (b *d b)))) ⊢ₜ (realDZeroT <d (b *d b)) :=
         predCong (realDLtCong (realDPoly1 (a *d a) (.add (.neg (.atom 0)) (.atom 0)) .zero rfl)
           (realDPoly2 (a *d a) (b *d b) (.add (.neg (.atom 0)) (.add (.atom 0) (.atom 1))) (.atom 1) rfl))
           (realDAddLtMonoL (realDNegT (a *d a)) (andElim2 θ ((a *d a) <d ((a *d a) +d (b *d b)))))
       orIntro2Ctx (iffValidFwd (realDSqPosIffApartZero b) hBPos))
  let hBwd : ((a #d realDZeroT) ∨ₜ (b #d realDZeroT)) ⊢ₜ (realDZeroT <d ((a *d a) +d (b *d b))) :=
    orElimCtx (entailsRefl _)
      (let C := ((a #d realDZeroT) ∨ₜ (b #d realDZeroT)) ∧ₜ (a #d realDZeroT)
       let hAPos : C ⊢ₜ (realDZeroT <d (a *d a)) := iffValidBwd (realDSqPosIffApartZero a) (andElim2 _ _)
       let hBLe : C ⊢ₜ (a *d a ≤d ((a *d a) +d (b *d b))) :=
         predCong (realDLeCong (rAddZeroR_cong realDRingOps (a *d a)) (Protop.Proof.refl _))
           (realDAddLeMono (realDLeRefl C (a *d a)) (realDSqNonneg C b))
       realDLtOfLtOfLe hAPos hBLe)
      (let C := ((a #d realDZeroT) ∨ₜ (b #d realDZeroT)) ∧ₜ (b #d realDZeroT)
       let hBPos : C ⊢ₜ (realDZeroT <d (b *d b)) := iffValidBwd (realDSqPosIffApartZero b) (andElim2 _ _)
       let hALe : C ⊢ₜ (b *d b ≤d ((a *d a) +d (b *d b))) :=
         predCong (realDLeCong (rAddZeroL_cong realDRingOps (b *d b)) (Protop.Proof.refl _))
           (realDAddLeMono (realDSqNonneg C a) (realDLeRefl C (b *d b)))
       realDLtOfLtOfLe hBPos hALe)
  iffIntroValid hFwd hBwd

theorem realDSumSqPosIffApart_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realDSumSqPosIffApart a b).isPure = Bool.true := by
  have _ := @realDLtLocated_isPure; have _ := @realDAddLtMonoL_isPure
  have _ := @realDSqPosIffApartZero_isPure; have _ := @realDSqNonneg_isPure
  have _ := @realDAddLeMono_isPure; have _ := @realDLeRefl_isPure; have _ := @realDLtOfLtOfLe_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realDPoly1_isPure; have _ := @realDPoly2_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := realDRingOps_isPure
  have _ := @predCong_isPure; have _ := realDAdd_isPure; have _ := realDMul_isPure
  have _ := realDNeg_isPure; have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  prove_pure

-- Square / Root comparison lemmas on ℝ_D
def realDSqLtOfLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hxy : θ ⊢ₜ (x <d y)) :
    θ ⊢ₜ ((x *d x) <d (y *d y)) :=
  let hyPos : θ ⊢ₜ (realDZeroT <d y) := realDLtOfLeOfLt hx hxy
  let h1 : θ ⊢ₜ ((x *d x) ≤d (x *d y)) := realDMulLeMonoL hx (realDLeOfLt hxy)
  let h2 : θ ⊢ₜ ((x *d y) <d (y *d y)) := realDMulLtMonoR hxy hyPos
  realDLtOfLeOfLt h1 h2

def realDSqLeOfLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hxy : θ ⊢ₜ (x ≤d y)) :
    θ ⊢ₜ ((x *d x) ≤d (y *d y)) :=
  realDMulLeMono hx hx hxy hxy

theorem realDSqMono_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hxy : θ ⊢ₜ (x <d y)},
      hx.isPure = Bool.true → hxy.isPure = Bool.true → (realDSqLtOfLt hx hxy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hxy : θ ⊢ₜ (x ≤d y)},
      hx.isPure = Bool.true → hxy.isPure = Bool.true → (realDSqLeOfLe hx hxy).isPure = Bool.true) := by
  have ⟨h1, h2, h3⟩ := @realDMulMono_isPure
  have _ := @realDLtOfLeOfLt_isPure; have _ := @realDLeOfLt_isPure
  exact ⟨fun _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def realDZeroLtOneUniv : Valid (realDZeroT (Γ := Ob.top) <d realDOneT) :=
  validCong
    (Protop.Proof.sym (realDLtCong realDZero_eq_ofRat realDOne_eq_ofRat))
    (validOfTtEntails (iffValidBwd (realDOfRatLtIff ratZeroT ratOneT) (ratZeroLtOne (tt (Γ := Ob.top)))))

private theorem realDZeroLtOneUniv_isPure : realDZeroLtOneUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have _ := @realDOfRatLtIff_isPure; have _ := @ratZeroLtOne_isPure; have _ := @iffValidBwd_isPure
  have _ := @validOfTtEntails_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure
  have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def realDZeroLtOne {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (realDZeroT <d realDOneT) :=
  entailsOfValid θ (validCong
    (realDLtSubst (Mor.bang Γ) realDZeroT realDOneT ⟫
     realDLtCong (Protop.Proof.ass realDZeroUniv (Mor.bang Ob.top) (Mor.bang Γ) ⟫ Proof.compCongR realDZeroUniv (Proof.bangComp _))
       (Protop.Proof.ass realDOneUniv (Mor.bang Ob.top) (Mor.bang Γ) ⟫ Proof.compCongR realDOneUniv (Proof.bangComp _)))
    (validSubst (Mor.bang Γ) realDZeroLtOneUniv))

private theorem realDZeroLtOne_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (realDZeroLtOne θ).isPure = Bool.true := by
  have _ := realDZeroLtOneUniv_isPure; have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure; have _ := realDLtOp_isPure
  prove_pure

private def realDLtOfSqLtUniv :
    Valid (((realDZeroT (Γ := ℝ_D ×ₜ ℝ_D) ≤d Mor.fst) ∧ₜ (realDZeroT ≤d Mor.snd) ∧ₜ
            ((Mor.fst *d Mor.fst) <d (Mor.snd *d Mor.snd))) ⇒ₜ
           (Mor.fst <d Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst; let y₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
    let θ₀ : Pred (ℝ_D ×ₜ ℝ_D) := (realDZeroT ≤d x₀) ∧ₜ (realDZeroT ≤d y₀) ∧ₜ ((x₀ *d x₀) <d (y₀ *d y₀))
    let U := Comp θ₀; let inc := compInc θ₀
    let x := x₀ ∘ inc; let y := y₀ ∘ inc
    let hθU : Valid (θ₀ ∘ inc) := compIncValid θ₀
    let hUEnt := entailsOfValid (tt (Γ := U)) hθU
    let eqU : (θ₀ ∘ inc) ≅ ((realDZeroT ≤d x) ∧ₜ (realDZeroT ≤d y) ∧ₜ ((x *d x) <d (y *d y))) :=
      andSubst inc _ _ ⟫ andCong
        (realDLeSubst inc realDZeroT x₀ ⟫ realDLeCong (realDZeroSubst inc) (Protop.Proof.refl x))
        (andSubst inc _ _ ⟫ andCong
          (realDLeSubst inc realDZeroT y₀ ⟫ realDLeCong (realDZeroSubst inc) (Protop.Proof.refl y))
          (realDLtSubst inc _ _ ⟫ realDLtCong (realDMulSubst inc x₀ x₀) (realDMulSubst inc y₀ y₀)))
    let hC : (tt (Γ := U)) ⊢ₜ ((realDZeroT ≤d x) ∧ₜ (realDZeroT ≤d y) ∧ₜ ((x *d x) <d (y *d y))) :=
      entailsCong (Protop.Proof.refl _) eqU hUEnt
    let hNNX := andElim1Ctx hC
    let hNNY := andElim1Ctx (andElim2Ctx hC)
    let hSqLt := andElim2Ctx (andElim2Ctx hC)
    let hYSqPos : (tt (Γ := U)) ⊢ₜ (realDZeroT <d (y *d y)) :=
      realDLtOfLeOfLt (realDSqNonneg (tt (Γ := U)) x) hSqLt
    let hYApart := iffValidFwd (realDSqPosIffApartZero y) hYSqPos
    let hYPos : (tt (Γ := U)) ⊢ₜ (realDZeroT <d y) :=
      orElimCtx hYApart
        (ffElimCtx (realDLtIrrefl (realDLtOfLeOfLt (entailsTrans (andElim1 _ _) hNNY) (andElim2 _ _))) (realDZeroT <d y))
        (andElim2 _ _)
    let s := y +d x
    let hSPos : (tt (Γ := U)) ⊢ₜ (realDZeroT <d s) :=
      realDLtOfLtOfLe hYPos
        (predCong (realDLeCong (rAddZeroR_cong realDRingOps y) (Protop.Proof.refl s)) (realDAddLeMono (realDLeRefl _ y) hNNX))
    let hSApart : Valid (s #d realDZeroT) := validOfTtEntails (orIntro2Ctx hSPos)
    let invS := realDInvT s hSApart
    let hInvPos : (tt (Γ := U)) ⊢ₜ (realDZeroT <d invS) :=
      orElimCtx (entailsOfValid (tt (Γ := U)) (realDInvApart s hSApart))
        (let C := (tt (Γ := U)) ∧ₜ (invS <d realDZeroT)
         let hNegPos := realDLtNegFlip (andElim2 _ _)
         let hSPosC := entailsTrans (andElim1 _ _) hSPos
         let hNegOnePos : C ⊢ₜ (realDZeroT <d realDNegT realDOneT) :=
           predEqCongR realDLtOp realDZeroT
             (eqTrans (entailsOfValid C (eqOfProof (realDPoly2 s invS (.mul (.atom 0) (.neg (.atom 1))) (.neg (.mul (.atom 0) (.atom 1))) rfl)))
               (eqCong realDNeg (realDMulInvR C s hSApart)))
             (realDMulPos hSPosC hNegPos)
         let hNegOneLtZero : C ⊢ₜ (realDNegT realDOneT <d realDZeroT) :=
           predCong (realDLtCong (rAddZeroL_cong realDRingOps (realDNegT realDOneT)) (rAddNegR_cong realDRingOps realDOneT))
             (realDAddLtMonoR (realDZeroLtOne C) (realDNegT realDOneT))
         ffElimCtx (realDLtIrrefl (realDLtTrans hNegOnePos hNegOneLtZero)) (realDZeroT <d invS))
        (andElim2 _ _)
    let hDiffSqPos := iffValidFwd (realDSubPosIff (x *d x) (y *d y)) hSqLt
    let hProdPos := realDMulPos hDiffSqPos hInvPos
    let pMul : (((y *d y) -d (x *d x)) *d invS) ≅ ((y -d x) *d (s *d invS)) :=
      realDPoly3 x y invS (.mul (.sub (.mul (.atom 1) (.atom 1)) (.mul (.atom 0) (.atom 0))) (.atom 2))
        (.mul (.sub (.atom 1) (.atom 0)) (.mul (.add (.atom 1) (.atom 0)) (.atom 2))) rfl
    let hEqTarget : (tt (Γ := U)) ⊢ₜ ((((y *d y) -d (x *d x)) *d invS) =ₜ (y -d x)) :=
      eqTrans (entailsOfValid (tt (Γ := U)) (eqOfProof pMul))
        (eqTrans (eqBinCong realDMul (eqReflEntails _ (y -d x)) (realDMulInvR _ s hSApart))
          (entailsOfValid (tt (Γ := U)) (eqOfProof (rMulOneR_cong realDRingOps (y -d x)))))
    let hDiffPos : (tt (Γ := U)) ⊢ₜ (realDZeroT <d (y -d x)) :=
      predEqCongR realDLtOp realDZeroT hEqTarget hProdPos
    let hLtU : θ₀ ⊢ₜ (x₀ <d y₀) :=
      validCong (Protop.Proof.sym (realDLtSubst inc x₀ y₀)) (validOfTtEntails (iffValidBwd (realDSubPosIff x y) hDiffPos))
    impIntroValid hLtU)
  (by dsimp only [impIntroValid]; exact impIntroValid_extEq _)

private theorem realDLtOfSqLtUniv_isPure : realDLtOfSqLtUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have _ := @realDZeroLtOne_isPure
  have _ := @realDSqNonneg_isPure; have _ := @realDLtOfLeOfLt_isPure; have _ := @realDLtOfLtOfLe_isPure
  have _ := @realDSqPosIffApartZero_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realDLtIrrefl_isPure; have _ := @realDLtTrans_isPure; have _ := @realDAddLeMono_isPure
  have _ := @realDLeRefl_isPure; have _ := @realDInvT_isPure; have _ := @realDInvApart_isPure
  have _ := @realDLtNegFlip_isPure; have _ := @realDMulPos_isPure; have ⟨_, _⟩ := @realDMulInv_helpers_isPure
  have _ := @realDAddLtMonoR_isPure
  have _ := @realDSubPosIff_isPure; have _ := @realDPoly2_isPure; have _ := @realDPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddNegR_cong_isPure
  have _ := @rMulOneR_cong_isPure; have _ := realDRingOps_isPure; have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := @validOfTtEntails_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDMul_isPure
  have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  dsimp only [realDLtOfSqLtUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDLtOfSqLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hy : θ ⊢ₜ (realDZeroT ≤d y))
    (hsq : θ ⊢ₜ ((x *d x) <d (y *d y))) :
    θ ⊢ₜ (x <d y) :=
  let σ : Γ ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.pair x y
  let x₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst; let y₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  let eqAnt : (((realDZeroT ≤d x₀) ∧ₜ (realDZeroT ≤d y₀) ∧ₜ ((x₀ *d x₀) <d (y₀ *d y₀))) ∘ σ) ≅
      ((realDZeroT ≤d x) ∧ₜ (realDZeroT ≤d y) ∧ₜ ((x *d x) <d (y *d y))) :=
    andSubst σ _ _ ⟫ andCong
      (realDLeSubst σ realDZeroT x₀ ⟫ realDLeCong (realDZeroSubst σ) (Protop.Proof.pair1 x y))
      (andSubst σ _ _ ⟫ andCong
        (realDLeSubst σ realDZeroT y₀ ⟫ realDLeCong (realDZeroSubst σ) (Protop.Proof.pair2 x y))
        (realDLtSubst σ _ _ ⟫ realDLtCong (realDMulSubst σ x₀ x₀ ⟫ binCong realDMul (Protop.Proof.pair1 x y) (Protop.Proof.pair1 x y))
          (realDMulSubst σ y₀ y₀ ⟫ binCong realDMul (Protop.Proof.pair2 x y) (Protop.Proof.pair2 x y))))
  let eqImp := impSubst σ _ _ ⟫ impCong eqAnt (realDLtSubst σ x₀ y₀ ⟫ realDLtCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y))
  impElim (entailsOfValid θ (validCong eqImp (validSubst σ realDLtOfSqLtUniv))) (andIntro hx (andIntro hy hsq))

def realDLeOfSqLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hy : θ ⊢ₜ (realDZeroT ≤d y))
    (hsq : θ ⊢ₜ ((x *d x) ≤d (y *d y))) :
    θ ⊢ₜ (x ≤d y) :=
  let _ := hx
  realDLeOfNotLt (notIntro (realDLtIrrefl (realDLtOfLeOfLt (entailsTrans (andElim1 _ _) hsq)
    (realDSqLtOfLt (entailsTrans (andElim1 _ _) hy) (andElim2 _ _)))))

theorem realDRootCmp_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
      {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hy : θ ⊢ₜ (realDZeroT ≤d y)} {hsq : θ ⊢ₜ ((x *d x) <d (y *d y))},
      hx.isPure = Bool.true → hy.isPure = Bool.true → hsq.isPure = Bool.true →
      (realDLtOfSqLt hx hy hsq).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
      {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hy : θ ⊢ₜ (realDZeroT ≤d y)} {hsq : θ ⊢ₜ ((x *d x) ≤d (y *d y))},
      hx.isPure = Bool.true → hy.isPure = Bool.true → hsq.isPure = Bool.true →
      (realDLeOfSqLe hx hy hsq).isPure = Bool.true) := by
  have _ := realDLtOfSqLtUniv_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have ⟨_, _⟩ := @realDSqMono_isPure; have _ := @realDLeOfNotLt_isPure
  have _ := @realDLtIrrefl_isPure; have _ := @realDLtOfLeOfLt_isPure
  have _ := realDOb_isPure; have _ := realDZeroUniv_isPure; have _ := realDMul_isPure
  have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  exact ⟨fun _ _ _ => by prove_pure, fun _ _ _ => by prove_pure⟩

-- ============================================================
-- 1B. Ordered Ring & Positivity Transfers to `ℝ_C`
-- ============================================================

def realCLeOfNotLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (¬ₜ (y <c x))) : θ ⊢ₜ (x ≤c y) :=
  let hNotD : θ ⊢ₜ (¬ₜ ((cauchyToDedekind ∘ y) <d (cauchyToDedekind ∘ x))) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (iffValidFwd (cauchyToDedekindLtIff y x) (andElim2 _ _)) ff)
  iffValidFwd (cauchyToDedekindLeIff x y) (realDLeOfNotLt hNotD)

theorem realCLeOfNotLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (¬ₜ (y <c x))} (hh : h.isPure = Bool.true) :
    (realCLeOfNotLt h).isPure = Bool.true := by
  have _ := @cauchyToDedekindLtIff_isPure; have _ := @cauchyToDedekindLeIff_isPure
  have _ := @realDLeOfNotLt_isPure; have _ := @iffValidFwd_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCLtOp_isPure; have _ := realDLtOp_isPure
  prove_pure

def realCAddLtMonoR {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (a <c b)) (c : Γ ⟶ ℝ_C) :
    θ ⊢ₜ ((a +c c) <c (b +c c)) :=
  let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := Mor.pair (Mor.pair a b) c
  let ha : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let hb : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let hc : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 _ _
  let eqPrem := realCLtSubst σ _ _ ⟫ realCLtCong ha hb
  let eqCon := realCLtSubst σ _ _ ⟫
    realCLtCong (binComp realCAdd σ _ _ ⟫ binCong realCAdd ha hc) (binComp realCAdd σ _ _ ⟫ binCong realCAdd hb hc)
  impElim (entailsCong (Protop.Proof.refl θ) (impSubst σ _ _ ⟫ impCong eqPrem eqCon)
    (entailsOfValid θ (validSubst σ realCAddLtMonoRUniv))) h

def realCAddLtMonoL {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℝ_C) {b c : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (b <c c)) :
    θ ⊢ₜ ((a +c b) <c (a +c c)) :=
  predCong (realCLtCong (rAddComm_cong realCRingOps b a) (rAddComm_cong realCRingOps c a)) (realCAddLtMonoR h a)

def realCAddLtMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a <c b)) (hcd : θ ⊢ₜ (c <c d)) :
    θ ⊢ₜ ((a +c c) <c (b +c d)) :=
  realCLtTrans (realCAddLtMonoR hab c) (realCAddLtMonoL b hcd)

def realCSubPosIff {Γ : Ob} (a b : Γ ⟶ ℝ_C) :
    Valid ((a <c b) ⇔ₜ (realCZeroT <c (b -c a))) :=
  let hFwd : (a <c b) ⊢ₜ (realCZeroT <c (b -c a)) :=
    predCong (realCLtCong (rAddNegR_cong realCRingOps a) (Protop.Proof.refl (b -c a)))
      (realCAddLtMonoR (entailsRefl (a <c b)) (realCNegT a))
  let hBwd : (realCZeroT <c (b -c a)) ⊢ₜ (a <c b) :=
    let pRHS : ((b -c a) +c a) ≅ b :=
      realCPoly2 b a (.add (.add (.atom 0) (.neg (.atom 1))) (.atom 1)) (.atom 0) rfl
    predCong (realCLtCong (rAddZeroL_cong realCRingOps a) pRHS)
      (realCAddLtMonoR (entailsRefl (realCZeroT <c (b -c a))) a)
  iffIntroValid hFwd hBwd

def realCSubNonnegIff {Γ : Ob} (a b : Γ ⟶ ℝ_C) :
    Valid ((a ≤c b) ⇔ₜ (realCZeroT ≤c (b -c a))) :=
  let hSub := cauchyToDedekindSub b a
  let hFwd : (a ≤c b) ⊢ₜ (realCZeroT ≤c (b -c a)) :=
    iffValidFwd (cauchyToDedekindLeIff realCZeroT (b -c a))
      (predCong (realDLeCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym hSub))
        (iffValidFwd (realDSubNonnegIff (cauchyToDedekind ∘ a) (cauchyToDedekind ∘ b))
          (iffValidBwd (cauchyToDedekindLeIff a b) (entailsRefl (a ≤c b)))))
  let hBwd : (realCZeroT ≤c (b -c a)) ⊢ₜ (a ≤c b) :=
    iffValidFwd (cauchyToDedekindLeIff a b)
      (iffValidBwd (realDSubNonnegIff (cauchyToDedekind ∘ a) (cauchyToDedekind ∘ b))
        (predCong (realDLeCong cauchyToDedekindZero hSub)
          (iffValidBwd (cauchyToDedekindLeIff realCZeroT (b -c a)) (entailsRefl (realCZeroT ≤c (b -c a))))))
  iffIntroValid hFwd hBwd

def realCMulPos {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) (hy : θ ⊢ₜ (realCZeroT <c y)) :
    θ ⊢ₜ (realCZeroT <c (x *c y)) :=
  iffValidFwd (cauchyToDedekindLtIff realCZeroT (x *c y))
    (predCong (realDLtCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym (cauchyToDedekindMul x y)))
      (realDMulPos
        (predCong (realDLtCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLtIff realCZeroT x) hx))
        (predCong (realDLtCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLtIff realCZeroT y) hy))))

def realCMulNonneg {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) :
    θ ⊢ₜ (realCZeroT ≤c (x *c y)) :=
  iffValidFwd (cauchyToDedekindLeIff realCZeroT (x *c y))
    (predCong (realDLeCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym (cauchyToDedekindMul x y)))
      (realDMulNonneg
        (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx))
        (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT y) hy))))

def realCMulLtMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a <c b)) (hc : θ ⊢ₜ (realCZeroT <c c)) :
    θ ⊢ₜ ((a *c c) <c (b *c c)) :=
  iffValidFwd (cauchyToDedekindLtIff (a *c c) (b *c c))
    (predCong (realDLtCong (Protop.Proof.sym (cauchyToDedekindMul a c)) (Protop.Proof.sym (cauchyToDedekindMul b c)))
      (realDMulLtMonoR (iffValidBwd (cauchyToDedekindLtIff a b) hab)
        (predCong (realDLtCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLtIff realCZeroT c) hc))))

def realCMulLtMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hc : θ ⊢ₜ (realCZeroT <c c)) (hab : θ ⊢ₜ (a <c b)) :
    θ ⊢ₜ ((c *c a) <c (c *c b)) :=
  predCong (realCLtCong (rMulComm_cong realCRingOps a c) (rMulComm_cong realCRingOps b c)) (realCMulLtMonoR hab hc)

def realCMulLeMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a ≤c b)) (hc : θ ⊢ₜ (realCZeroT ≤c c)) :
    θ ⊢ₜ ((a *c c) ≤c (b *c c)) :=
  iffValidFwd (cauchyToDedekindLeIff (a *c c) (b *c c))
    (predCong (realDLeCong (Protop.Proof.sym (cauchyToDedekindMul a c)) (Protop.Proof.sym (cauchyToDedekindMul b c)))
      (realDMulLeMonoR (iffValidBwd (cauchyToDedekindLeIff a b) hab)
        (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT c) hc))))

def realCMulLeMonoL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (hc : θ ⊢ₜ (realCZeroT ≤c c)) (hab : θ ⊢ₜ (a ≤c b)) :
    θ ⊢ₜ ((c *c a) ≤c (c *c b)) :=
  predCong (realCLeCong (rMulComm_cong realCRingOps a c) (rMulComm_cong realCRingOps b c)) (realCMulLeMonoR hab hc)

def realCMulLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (realCZeroT ≤c a)) (hc : θ ⊢ₜ (realCZeroT ≤c c))
    (hab : θ ⊢ₜ (a ≤c b)) (hcd : θ ⊢ₜ (c ≤c d)) :
    θ ⊢ₜ ((a *c c) ≤c (b *c d)) :=
  realCLeTrans (realCMulLeMonoR hab hc) (realCMulLeMonoL (realCLeTrans ha hab) hcd)

def realCSqNonneg {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) :
    θ ⊢ₜ (realCZeroT ≤c (x *c x)) :=
  iffValidFwd (cauchyToDedekindLeIff realCZeroT (x *c x))
    (predCong (realDLeCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym (cauchyToDedekindMul x x)))
      (realDSqNonneg θ (cauchyToDedekind ∘ x)))

def realCSqPosIffApartZero {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    Valid ((realCZeroT <c (x *c x)) ⇔ₜ (x #c realCZeroT)) :=
  let eqL := realDLtCong cauchyToDedekindZero (cauchyToDedekindMul x x)
  let h1 := cauchyToDedekindLtIff realCZeroT (x *c x)
  let h2 := cauchyToDedekindApartZero x
  let hFwd : (realCZeroT <c (x *c x)) ⊢ₜ (x #c realCZeroT) :=
    iffValidFwd h2 (iffValidFwd (realDSqPosIffApartZero (cauchyToDedekind ∘ x))
      (predCong eqL (iffValidBwd h1 (entailsRefl (realCZeroT <c (x *c x))))))
  let hBwd : (x #c realCZeroT) ⊢ₜ (realCZeroT <c (x *c x)) :=
    iffValidFwd h1 (predCong (Protop.Proof.sym eqL)
      (iffValidBwd (realDSqPosIffApartZero (cauchyToDedekind ∘ x)) (iffValidBwd h2 (entailsRefl (x #c realCZeroT)))))
  iffIntroValid hFwd hBwd

def realCSumSqPosIffApart {Γ : Ob} (a b : Γ ⟶ ℝ_C) :
    Valid ((realCZeroT <c ((a *c a) +c (b *c b))) ⇔ₜ ((a #c realCZeroT) ∨ₜ (b #c realCZeroT))) :=
  let eqSum := cauchyToDedekindAdd (a *c a) (b *c b) ⟫ binCong realDAdd (cauchyToDedekindMul a a) (cauchyToDedekindMul b b)
  let h1 := cauchyToDedekindLtIff realCZeroT ((a *c a) +c (b *c b))
  let hD := realDSumSqPosIffApart (cauchyToDedekind ∘ a) (cauchyToDedekind ∘ b)
  let ha0 := cauchyToDedekindApartZero a
  let hb0 := cauchyToDedekindApartZero b
  let hFwd : (realCZeroT <c ((a *c a) +c (b *c b))) ⊢ₜ ((a #c realCZeroT) ∨ₜ (b #c realCZeroT)) :=
    orElimCtx (iffValidFwd hD (predCong (realDLtCong cauchyToDedekindZero eqSum) (iffValidBwd h1 (entailsRefl _))))
      (orIntro1Ctx (iffValidFwd ha0 (andElim2 _ _)))
      (orIntro2Ctx (iffValidFwd hb0 (andElim2 _ _)))
  let hBwd : ((a #c realCZeroT) ∨ₜ (b #c realCZeroT)) ⊢ₜ (realCZeroT <c ((a *c a) +c (b *c b))) :=
    iffValidFwd h1 (predCong (realDLtCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym eqSum))
      (iffValidBwd hD (orElimCtx (entailsRefl _)
        (orIntro1Ctx (iffValidBwd ha0 (andElim2 _ _)))
        (orIntro2Ctx (iffValidBwd hb0 (andElim2 _ _))))))
  iffIntroValid hFwd hBwd

def realCSqLtOfLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hxy : θ ⊢ₜ (x <c y)) :
    θ ⊢ₜ ((x *c x) <c (y *c y)) :=
  iffValidFwd (cauchyToDedekindLtIff (x *c x) (y *c y))
    (predCong (realDLtCong (Protop.Proof.sym (cauchyToDedekindMul x x)) (Protop.Proof.sym (cauchyToDedekindMul y y)))
      (realDSqLtOfLt
        (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx))
        (iffValidBwd (cauchyToDedekindLtIff x y) hxy)))

def realCSqLeOfLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hxy : θ ⊢ₜ (x ≤c y)) :
    θ ⊢ₜ ((x *c x) ≤c (y *c y)) :=
  realCMulLeMono hx hx hxy hxy

def realCLtOfSqLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y))
    (hsq : θ ⊢ₜ ((x *c x) <c (y *c y))) :
    θ ⊢ₜ (x <c y) :=
  iffValidFwd (cauchyToDedekindLtIff x y)
    (realDLtOfSqLt
      (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx))
      (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT y) hy))
      (predCong (realDLtCong (cauchyToDedekindMul x x) (cauchyToDedekindMul y y)) (iffValidBwd (cauchyToDedekindLtIff (x *c x) (y *c y)) hsq)))

def realCLeOfSqLe {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y))
    (hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))) :
    θ ⊢ₜ (x ≤c y) :=
  iffValidFwd (cauchyToDedekindLeIff x y)
    (realDLeOfSqLe
      (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx))
      (predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT y) hy))
      (predCong (realDLeCong (cauchyToDedekindMul x x) (cauchyToDedekindMul y y)) (iffValidBwd (cauchyToDedekindLeIff (x *c x) (y *c y)) hsq)))

theorem realCOrderTransfers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoR h c).isPure = Bool.true ∧ (realCAddLtMonoL c h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hcd : θ ⊢ₜ (c <c d)},
      hab.isPure = Bool.true → hcd.isPure = Bool.true → (realCAddLtMono hab hcd).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a b : Γ ⟶ ℝ_C}, a.isPure = Bool.true → b.isPure = Bool.true →
      (realCSubPosIff a b).isPure = Bool.true ∧ (realCSubNonnegIff a b).isPure = Bool.true ∧
      (realCSumSqPosIffApart a b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C}, x.isPure = Bool.true → (realCSqPosIffApartZero x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_C), θ.isPure = Bool.true → x.isPure = Bool.true → (realCSqNonneg θ x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT <c x)} {hy : θ ⊢ₜ (realCZeroT <c y)},
      hx.isPure = Bool.true → hy.isPure = Bool.true → (realCMulPos hx hy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)},
      hx.isPure = Bool.true → hy.isPure = Bool.true → (realCMulNonneg hx hy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true →
      (realCMulLtMonoR hab hc).isPure = Bool.true ∧ (realCMulLtMonoL hc hab).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a ≤c b)} {hc : θ ⊢ₜ (realCZeroT ≤c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true →
      (realCMulLeMonoR hab hc).isPure = Bool.true ∧ (realCMulLeMonoL hc hab).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
      {ha : θ ⊢ₜ (realCZeroT ≤c a)} {hc : θ ⊢ₜ (realCZeroT ≤c c)}
      {hab : θ ⊢ₜ (a ≤c b)} {hcd : θ ⊢ₜ (c ≤c d)},
      ha.isPure = Bool.true → hc.isPure = Bool.true → hab.isPure = Bool.true → hcd.isPure = Bool.true →
      (realCMulLeMono ha hc hab hcd).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hxy : θ ⊢ₜ (x <c y)},
      hx.isPure = Bool.true → hxy.isPure = Bool.true → (realCSqLtOfLt hx hxy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hxy : θ ⊢ₜ (x ≤c y)},
      hx.isPure = Bool.true → hxy.isPure = Bool.true → (realCSqLeOfLe hx hxy).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
      {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) <c (y *c y))},
      hx.isPure = Bool.true → hy.isPure = Bool.true → hsq.isPure = Bool.true → (realCLtOfSqLt hx hy hsq).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
      {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((x *c x) ≤c (y *c y))},
      hx.isPure = Bool.true → hy.isPure = Bool.true → hsq.isPure = Bool.true → (realCLeOfSqLe hx hy hsq).isPure = Bool.true) := by
  have _ := @cauchyToDedekindLtIff_isPure; have _ := @cauchyToDedekindLeIff_isPure
  have ⟨_, _, _⟩ := cauchyToDedekindZeroOneApart_isPure; have _ := @cauchyToDedekindAdd_isPure
  have _ := @cauchyToDedekindSub_isPure; have _ := @cauchyToDedekindMul_isPure
  have _ := realCAddLtMonoRUniv_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @realCLtTrans_isPure; have _ := @realCLeTrans_isPure
  have _ := @rAddNegR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @realCPoly2_isPure
  have _ := realCNeg_isPure; have _ := realCZeroUniv_isPure; have _ := realCOb_isPure
  have _ := @impElim_isPure; have _ := @impSubst_isPure; have _ := @impCong_isPure
  have _ := @validSubst_isPure; have _ := @realDLtOp_isPure
  have _ := @realDSubNonnegIff_isPure
  have _ := @realDMulPos_isPure; have _ := @realDMulNonneg_isPure; have ⟨_, _, _⟩ := @realDMulMono_isPure
  have _ := @realDSqNonneg_isPure; have _ := @realDSqPosIffApartZero_isPure
  have _ := @realDSumSqPosIffApart_isPure; have ⟨_, _⟩ := @realDSqMono_isPure; have ⟨_, _⟩ := @realDRootCmp_isPure
  have _ := @rAddComm_cong_isPure; have _ := @rMulComm_cong_isPure; have _ := realCRingOps_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @predCong_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCMul_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realDZeroUniv_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure; have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ θ a b h c hh hc; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c d hab hcd h1 h2; prove_pure
  · intro Γ a b ha hb; exact ⟨by prove_pure, by prove_pure, by prove_pure⟩
  · intro Γ x hx; prove_pure
  · intro Γ θ x hθ hx; prove_pure
  · intro Γ θ x y hx hy h1 h2; prove_pure
  · intro Γ θ x y hx hy h1 h2; prove_pure
  · intro Γ θ a b c hab hc h1 h2; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c hab hc h1 h2; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c d ha hc hab hcd h1 h2 h3 h4; prove_pure
  · intro Γ θ x y hx hxy h1 h2; prove_pure
  · intro Γ θ x y hx hxy h1 h2; prove_pure
  · intro Γ θ x y hx hy hsq h1 h2 h3; prove_pure
  · intro Γ θ x y hx hy hsq h1 h2 h3; prove_pure

-- ============================================================
-- 2. Rational Dyadic Root Approximant & Dedekind Square Root
-- ============================================================

private def realDOfRatMul_cong {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    (realDOfRat p *d realDOfRat q) ≅ realDOfRat (p *ᵣ q) :=
  Protop.Proof.sym (binCong realDMul (cauchyToDedekindOfRat p) (cauchyToDedekindOfRat q)) ⟫
  Protop.Proof.sym (cauchyToDedekindMul (realCOfRat p) (realCOfRat q)) ⟫
  Proof.compCongR cauchyToDedekind (realCOfRatMul_cong p q) ⟫
  cauchyToDedekindOfRat (p *ᵣ q)

private theorem realDOfRatMul_cong_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDOfRatMul_cong p q).isPure = Bool.true := by
  have _ := @cauchyToDedekindOfRat_isPure; have _ := @cauchyToDedekindMul_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := cauchyToDedekind_isPure
  have _ := realDMul_isPure; have _ := realDOfRatMor_isPure; have _ := realCOfRatMor_isPure
  prove_pure

private def ratOfNatSuc_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    ratOfNat (natSucT a) ≅ (ratOfNat a +ᵣ ratOneT) :=
  Proof.compCongR ratOfNatMor (natPoly1 a (.suc (.atom 0)) (.add (.atom 0) (.num 1)) rfl) ⟫
  Protop.Proof.sym (ratOfNatAdd_cong a (natNumT 1)) ⟫
  binCong ratAdd (Protop.Proof.refl (ratOfNat a)) (Protop.Proof.sym ratOne_eq_ratOfNatOne)

private theorem ratOfNatSuc_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) : (ratOfNatSuc_cong a).isPure = Bool.true := by
  have _ := ha
  have _ := @natPoly1_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure
  have _ := ratOfNatMor_isPure; have _ := ratAdd_isPure
  have _ := ratOneUniv_isPure
  prove_pure

private def realDMkCompL {Γ Δ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (σ : Δ ⟶ Γ) (q : Δ ⟶ ℚₜ) :
    cutL (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) q ≅ (L ∘ Mor.pair σ q) :=
  memCong (Protop.Proof.refl q)
    (Proof.compCongR Mor.fst (Protop.Proof.sym (Protop.Proof.ass realDInc _ σ)) ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.fst (realDInc ∘ _) σ) ⟫
     Proof.compCongL
       (Proof.compCongR Mor.fst (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair1 _ _) σ) ⟫
  memCurry L σ q

private def realDMkCompU {Γ Δ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (σ : Δ ⟶ Γ) (r : Δ ⟶ ℚₜ) :
    cutU (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) r ≅ (U ∘ Mor.pair σ r) :=
  memCong (Protop.Proof.refl r)
    (Proof.compCongR Mor.snd (Protop.Proof.sym (Protop.Proof.ass realDInc _ σ)) ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.snd (realDInc ∘ _) σ) ⟫
     Proof.compCongL
       (Proof.compCongR Mor.snd (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair2 _ _) σ) ⟫
  memCurry U σ r

private theorem realDMkComp_isPure :
    (∀ {Γ Δ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)} {hInhL hInhU hRoundL hRoundU hOrd hLoc}
      {σ : Δ ⟶ Γ} {q : Δ ⟶ ℚₜ},
      L.isPure = Bool.true → U.isPure = Bool.true → σ.isPure = Bool.true → q.isPure = Bool.true →
      hInhL.isPure = Bool.true → hInhU.isPure = Bool.true →
      hRoundL.isPure = Bool.true → hRoundU.isPure = Bool.true →
      hOrd.isPure = Bool.true → hLoc.isPure = Bool.true →
      (realDMkCompL L U σ q (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
        (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true ∧
      (realDMkCompU L U σ q (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
        (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true) := by
  intro Γ Δ L U h1 h2 h3 h4 h5 h6 σ q hL hU hσ hq hh1 hh2 hh3 hh4 hh5 hh6
  have hMk := realDMk_isPure hL hU hh1 hh2 hh3 hh4 hh5 hh6
  dsimp only [realDMk, compLift] at hMk
  have _ := Mor.fib_p_isPure hMk
  have _ := @compLiftComm_isPure; have _ := isDedekindPred_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure
  have _ := @memCong_isPure; have _ := @memCurry_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def cutLToRealDLt {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutL x q) : θ ⊢ₜ (realDOfRat q <d x) :=
  existsElimCtx (realDRoundedLFwd h) (
    let C₁ := (θ ∘ Mor.fst) ∧ₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
    let t : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let q₁ := q ∘ Mor.fst (Y := ℚₜ); let x₁ := x ∘ Mor.fst (Y := ℚₜ)
    let hU : C₁ ⊢ₜ cutU (realDOfRat q₁) t :=
      entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (realDOfRatU_cong q₁ t)) (andElim1Ctx (andElim2 _ _))
    let hLt := realDLtIntro t hU (andElim2Ctx (andElim2 _ _))
    entailsCong (Protop.Proof.refl C₁)
      (Protop.Proof.sym (realDLtSubst Mor.fst (realDOfRat q) x ⟫
        realDLtCong (Protop.Proof.ass realDOfRatMor q Mor.fst) (Protop.Proof.refl x₁)))
      hLt)

private def realDLtToCutL {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (realDOfRat q <d x)) : θ ⊢ₜ cutL x q :=
  realDLtElim h (
    let C₁ := (θ ∘ Mor.fst) ∧ₜ (cutU (realDOfRat q ∘ Mor.fst) Mor.snd ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
    let t : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let q₁ := q ∘ Mor.fst (Y := ℚₜ)
    let hQLtT : C₁ ⊢ₜ (q₁ <ᵣ t) :=
      entailsCong (Protop.Proof.refl C₁)
        (cutUCong (Protop.Proof.ass realDOfRatMor q Mor.fst) (Protop.Proof.refl t) ⟫ realDOfRatU_cong q₁ t)
        (andElim1Ctx (andElim2 _ _))
    let hCut := realDDownL (ratLeOfLt hQLtT) (andElim2Ctx (andElim2 _ _))
    entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (cutLSubst Mor.fst x q)) hCut)

private def cutUToRealDLt {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutU x r) : θ ⊢ₜ (x <d realDOfRat r) :=
  existsElimCtx (realDRoundedUFwd h) (
    let C₁ := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
    let t : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let r₁ := r ∘ Mor.fst (Y := ℚₜ); let x₁ := x ∘ Mor.fst (Y := ℚₜ)
    let hL : C₁ ⊢ₜ cutL (realDOfRat r₁) t :=
      entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (realDOfRatL_cong r₁ t)) (andElim1Ctx (andElim2 _ _))
    let hLt := realDLtIntro t (andElim2Ctx (andElim2 _ _)) hL
    entailsCong (Protop.Proof.refl C₁)
      (Protop.Proof.sym (realDLtSubst Mor.fst x (realDOfRat r) ⟫
        realDLtCong (Protop.Proof.refl x₁) (Protop.Proof.ass realDOfRatMor r Mor.fst)))
      hLt)

private def realDLtToCutU {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (x <d realDOfRat r)) : θ ⊢ₜ cutU x r :=
  realDLtElim h (
    let C₁ := (θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (realDOfRat r ∘ Mor.fst) Mor.snd)
    let t : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let r₁ := r ∘ Mor.fst (Y := ℚₜ)
    let hTLtR : C₁ ⊢ₜ (t <ᵣ r₁) :=
      entailsCong (Protop.Proof.refl C₁)
        (cutLCong (Protop.Proof.ass realDOfRatMor r Mor.fst) (Protop.Proof.refl t) ⟫ realDOfRatL_cong r₁ t)
        (andElim2Ctx (andElim2 _ _))
    let hCut := realDUpU (ratLeOfLt hTLtR) (andElim1Ctx (andElim2 _ _))
    entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (cutUSubst Mor.fst x r)) hCut)

private theorem realDLtCutHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ} {h : θ ⊢ₜ cutL x q},
      h.isPure = Bool.true → (cutLToRealDLt h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ} {h : θ ⊢ₜ (realDOfRat q <d x)},
      h.isPure = Bool.true → (realDLtToCutL h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ} {h : θ ⊢ₜ cutU x r},
      h.isPure = Bool.true → (cutUToRealDLt h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ} {h : θ ⊢ₜ (x <d realDOfRat r)},
      h.isPure = Bool.true → (realDLtToCutU h).isPure = Bool.true) := by
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDLtIntro_isPure; have _ := @realDLtElim_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure; have _ := @ratLeOfLt_isPure
  have _ := @cutLSubst_isPure; have _ := @cutUSubst_isPure
  have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ θ x q h hh; prove_pure
  · intro Γ θ x q h hh; prove_pure
  · intro Γ θ x r h hh; prove_pure
  · intro Γ θ x r h hh; prove_pure

-- 2A. Rational dyadic square-root approximant `ratSqrtApprox`
private def ratSqrtApproxNum {Γ : Ob} (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natSqrtT (ratFloorNatT (ratMax ratZeroT q *ᵣ ratOfNat (natPow2T (k +ₙ k))))

private theorem ratSqrtApproxNum_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (hq : q.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratSqrtApproxNum q k).isPure = Bool.true := by
  have _ := isqrt_isPure; have _ := ratFloorNat_isPure; have _ := @ratMax_isPure
  have _ := ratZeroUniv_isPure; have _ := ratMul_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  prove_pure

def ratSqrtApproxMor : (ℚₜ ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratDyadic (intOfNat (ratSqrtApproxNum Mor.fst Mor.snd)) Mor.snd)
  (by dsimp only [ratDyadic, ratPair]; exact Mor.comp_shape_other _ _ (by dsimp only [ratProj]; exact Mor.delayOther_shape _ _))

theorem ratSqrtApproxMor_isPure : ratSqrtApproxMor.isPure = Bool.true := by
  have _ := @ratDyadic_isPure; have _ := intOfNatMor_isPure; have _ := @ratSqrtApproxNum_isPure
  prove_pure

def ratSqrtApprox {Γ : Ob} (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratSqrtApproxMor ∘ Mor.pair q k

def ratSqrtApproxSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) :
    (ratSqrtApprox q k ∘ σ) ≅ ratSqrtApprox (q ∘ σ) (k ∘ σ) :=
  Protop.Proof.ass ratSqrtApproxMor (Mor.pair q k) σ ⟫ Proof.compCongR ratSqrtApproxMor (Protop.Proof.pairComp q k σ)

def ratSqrtApproxCong {Γ : Ob} {q₁ q₂ : Γ ⟶ ℚₜ} {k₁ k₂ : Γ ⟶ Ob.nat}
    (hq : q₁ ≅ q₂) (hk : k₁ ≅ k₂) :
    ratSqrtApprox q₁ k₁ ≅ ratSqrtApprox q₂ k₂ :=
  Proof.compCongR ratSqrtApproxMor (Protop.Proof.pairCong hq hk)

theorem ratSqrtApprox_helpers_isPure :
    (∀ {Γ : Ob} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat},
      q.isPure = Bool.true → k.isPure = Bool.true → (ratSqrtApprox q k).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → q.isPure = Bool.true → k.isPure = Bool.true →
      (ratSqrtApproxSubst σ q k).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {q₁ q₂ : Γ ⟶ ℚₜ} {k₁ k₂ : Γ ⟶ Ob.nat} {hq : q₁ ≅ q₂} {hk : k₁ ≅ k₂},
      hq.isPure = Bool.true → hk.isPure = Bool.true → (ratSqrtApproxCong hq hk).isPure = Bool.true) := by
  have _ := ratSqrtApproxMor_isPure
  exact ⟨fun _ _ => by prove_pure, fun _ _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def ratSqrtApproxAsDyadic {Γ : Ob} (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) :
    ratSqrtApprox q k ≅ ratDyadic (intOfNat (ratSqrtApproxNum q k)) k :=
  ratDyadicSubst (Mor.pair q k) (intOfNat (ratSqrtApproxNum Mor.fst Mor.snd)) Mor.snd ⟫
  ratDyadicCong
    (Protop.Proof.ass intOfNatMor _ (Mor.pair q k) ⟫
     Proof.compCongR intOfNatMor
       (Protop.Proof.ass isqrt _ (Mor.pair q k) ⟫
        Proof.compCongR isqrt
          (Protop.Proof.ass ratFloorNat _ (Mor.pair q k) ⟫
           Proof.compCongR ratFloorNat
             (binComp ratMul (Mor.pair q k) _ _ ⟫
              binCong ratMul
                (ratMaxSubst (Mor.pair q k) ratZeroT Mor.fst ⟫ ratMaxCong (ratZeroSubst (Mor.pair q k)) (Protop.Proof.pair1 q k))
                (Protop.Proof.ass ratOfNatMor _ (Mor.pair q k) ⟫
                 Proof.compCongR ratOfNatMor
                   (Protop.Proof.ass pow2 _ (Mor.pair q k) ⟫
                    Proof.compCongR pow2
                      (binComp add (Mor.pair q k) Mor.snd Mor.snd ⟫
                       binCong add (Protop.Proof.pair2 q k) (Protop.Proof.pair2 q k))))))))
    (Protop.Proof.pair2 q k)

private theorem ratSqrtApproxAsDyadic_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (hq : q.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratSqrtApproxAsDyadic q k).isPure = Bool.true := by
  have _ := @ratDyadicSubst_isPure; have _ := @ratDyadicCong_isPure; have _ := @ratMaxSubst_isPure
  have _ := @ratMaxCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := intOfNatMor_isPure; have _ := isqrt_isPure; have _ := ratFloorNat_isPure
  have _ := ratMul_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := @ratMax_isPure
  have _ := ratZeroUniv_isPure; have _ := ratSqrtApproxMor_isPure
  prove_pure

private def ratSqrtApproxAsMul {Γ : Ob} (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) :
    ratSqrtApprox q k ≅ (ratOfNat (ratSqrtApproxNum q k) *ᵣ ratPow2InvT k) :=
  let r := ratSqrtApproxNum q k
  ratSqrtApproxAsDyadic q k ⟫
  ratDyadicMulPow2Inv_cong (intOfNat r) k ⟫
  binCong ratMul (ratOfIntPair_cong (intOfNat r) ⟫ Protop.Proof.sym (ratOfNatPair_cong r)) (Protop.Proof.refl (ratPow2InvT k))

private theorem ratSqrtApproxAsMul_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (hq : q.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratSqrtApproxAsMul q k).isPure = Bool.true := by
  have _ := @ratSqrtApproxAsDyadic_isPure; have _ := @ratDyadicMulPow2Inv_cong_isPure
  have _ := @ratOfIntPair_cong_isPure; have _ := @ratOfNatPair_cong_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := intOfNatMor_isPure; have _ := ratOfNatMor_isPure
  have _ := @ratSqrtApproxNum_isPure
  prove_pure

def ratSqrtApproxNonneg {Γ : Ob} (θ : Pred Γ) (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratZeroT ≤ᵣ ratSqrtApprox q k) :=
  let r := ratSqrtApproxNum q k
  predCong (ratLeCong (Protop.Proof.refl ratZeroT) (Protop.Proof.sym (ratSqrtApproxAsMul q k)))
    (ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong (ratPow2InvT k))))) (ratLeRefl θ ratZeroT))
      (ratMulLeMonoR (ratOfNatNonneg θ r) (ratLeOfLt (ratPow2InvPos θ k))))

theorem ratSqrtApproxNonneg_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hq : q.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratSqrtApproxNonneg θ q k).isPure = Bool.true := by
  have _ := hq; have _ := hk
  have _ := @ratSqrtApproxAsMul_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @predEqCongR_isPure; have _ := @predCong_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratSqrtApproxBoundsUniv :
    Valid (let q : (ℚₜ ×ₜ Ob.nat) ⟶ ℚₜ := Mor.fst; let k : (ℚₜ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
           let a := ratSqrtApprox q k; let e := ratPow2InvT k; let qm := ratMax ratZeroT q
           ((a *ᵣ a) ≤ᵣ qm) ∧ₜ (qm <ᵣ ((a +ᵣ e) *ᵣ (a +ᵣ e)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := ℚₜ ×ₜ Ob.nat
    let θ := tt (Γ := Γ₀)
    let q : Γ₀ ⟶ ℚₜ := Mor.fst; let k : Γ₀ ⟶ Ob.nat := Mor.snd
    let qm := ratMax ratZeroT q
    let kk := k +ₙ k
    let K := natPow2T kk
    let N := ratFloorNatT (qm *ᵣ ratOfNat K)
    let r := natSqrtT N
    let a := ratSqrtApprox q k
    let e := ratPow2InvT k
    let hQmNN : θ ⊢ₜ (ratZeroT ≤ᵣ qm) := ratMaxLeL θ ratZeroT q
    let hKPos : θ ⊢ₜ (ratZeroT <ᵣ ratOfNat K) := ratOfNatPosOfPos (pow2Pos θ kk)
    let hProdNN : θ ⊢ₜ (ratZeroT ≤ᵣ (qm *ᵣ ratOfNat K)) :=
      ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong (ratOfNat K))))) (ratLeRefl θ ratZeroT))
        (ratMulLeMonoR hQmNN (ratLeOfLt hKPos))
    let hFlr := ratFloorNatSpec hProdNN
    let hIsq := isqrtSpec θ N
    let hE2Pos : θ ⊢ₜ (ratZeroT <ᵣ (e *ᵣ e)) := ratMulPos (ratPow2InvPos θ k) (ratPow2InvPos θ k)
    let eqKE2 : (ratOfNat K *ᵣ (e *ᵣ e)) ≅ ratOneT :=
      binCong ratMul (Protop.Proof.refl (ratOfNat K)) (ratPow2InvAdd_cong k k) ⟫
      ratMulComm_cong (ratOfNat K) (ratPow2InvT kk) ⟫
      ratPow2InvMulPow2_cong kk
    let eqRHSQm : ((qm *ᵣ ratOfNat K) *ᵣ (e *ᵣ e)) ≅ qm :=
      ratPoly3 qm (ratOfNat K) (e *ᵣ e) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
      binCong ratMul (Protop.Proof.refl qm) eqKE2 ⟫ ratMulOneR_cong qm
    -- Lower bound: a * a ≤ qm
    let hR2LeN : θ ⊢ₜ ((ratOfNat r *ᵣ ratOfNat r) ≤ᵣ ratOfNat N) :=
      predCong (ratLeCong (Protop.Proof.sym (ratOfNatMul_cong r r)) (Protop.Proof.refl (ratOfNat N)))
        (iffValidBwd (ratOfNatLeIff (r *ₙ r) N) (andElim1Ctx hIsq))
    let hR2LeQmK : θ ⊢ₜ ((ratOfNat r *ᵣ ratOfNat r) ≤ᵣ (qm *ᵣ ratOfNat K)) :=
      ratLeTrans hR2LeN (andElim1Ctx hFlr)
    let eqAA : ((ratOfNat r *ᵣ ratOfNat r) *ᵣ (e *ᵣ e)) ≅ (a *ᵣ a) :=
      ratPoly2 (ratOfNat r) e (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
      Protop.Proof.sym (binCong ratMul (ratSqrtApproxAsMul q k) (ratSqrtApproxAsMul q k))
    let hLo : θ ⊢ₜ ((a *ᵣ a) ≤ᵣ qm) :=
      predCong (ratLeCong eqAA eqRHSQm) (ratMulLeMonoR hR2LeQmK (ratLeOfLt hE2Pos))
    -- Upper bound: qm < (a + e) * (a + e)
    let hSucNLe : θ ⊢ₜ (natSucT N ≤ₙ (natSucT r *ₙ natSucT r)) := andElim2Ctx hIsq
    let hQmKLtSucR2 : θ ⊢ₜ ((qm *ᵣ ratOfNat K) <ᵣ (ratOfNat (natSucT r) *ᵣ ratOfNat (natSucT r))) :=
      ratLtOfLtOfLe (andElim2Ctx hFlr)
        (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym (ratOfNatMul_cong (natSucT r) (natSucT r))))
          (iffValidBwd (ratOfNatLeIff (natSucT N) (natSucT r *ₙ natSucT r)) hSucNLe))
    let eqAE : (ratOfNat (natSucT r) *ᵣ e) ≅ (a +ᵣ e) :=
      binCong ratMul (ratOfNatSuc_cong r) (Protop.Proof.refl e) ⟫
      ratPoly2 (ratOfNat r) e (.mul (.add (.atom 0) .one) (.atom 1)) (.add (.mul (.atom 0) (.atom 1)) (.atom 1)) rfl ⟫
      binCong ratAdd (Protop.Proof.sym (ratSqrtApproxAsMul q k)) (Protop.Proof.refl e)
    let eqA2 : ((ratOfNat (natSucT r) *ᵣ ratOfNat (natSucT r)) *ᵣ (e *ᵣ e)) ≅ ((a +ᵣ e) *ᵣ (a +ᵣ e)) :=
      ratPoly2 (ratOfNat (natSucT r)) e (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
      binCong ratMul eqAE eqAE
    let hHi : θ ⊢ₜ (qm <ᵣ ((a +ᵣ e) *ᵣ (a +ᵣ e))) :=
      predCong (ratLtCong eqRHSQm eqA2) (ratMulLtMonoR hQmKLtSucR2 hE2Pos)
    validOfTtEntails (andIntro hLo hHi))
  (by dsimp only [validOfTtEntails, andIntro]; exact validOfEntails_extEq_of_h _ _ (validCong_extEq_of_h _ _ (andIntroValid_extEq _ _)))

private theorem ratSqrtApproxBoundsUniv_isPure : ratSqrtApproxBoundsUniv.isPure = Bool.true := by
  have _ := @validOfTtEntails_isPure
  have _ := @ratMaxSpec_isPure; have _ := @ratOfNatPosOfPos_isPure; have _ := @pow2Pos_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratMulLtMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratFloorNatSpec_isPure; have _ := @isqrtSpec_isPure
  have _ := @ratMulPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvMulPow2_cong_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := ratRingOps_isPure; have _ := @ratOfNatMul_cong_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @ratOfNatSuc_cong_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratSqrtApproxAsMul_isPure; have _ := @ratSqrtApproxNum_isPure; have _ := ratSqrtApproxMor_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := @ratMax_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := isqrt_isPure; have _ := ratFloorNat_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratOneUniv_isPure
  dsimp only [ratSqrtApproxBoundsUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def ratSqrtApproxBounds {Γ : Ob} (θ : Pred Γ) (q : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (((ratSqrtApprox q k *ᵣ ratSqrtApprox q k) ≤ᵣ ratMax ratZeroT q) ∧ₜ
          (ratMax ratZeroT q <ᵣ ((ratSqrtApprox q k +ᵣ ratPow2InvT k) *ᵣ (ratSqrtApprox q k +ᵣ ratPow2InvT k)))) :=
  let σ : Γ ⟶ (ℚₜ ×ₜ Ob.nat) := Mor.pair q k
  let a₀ := ratSqrtApprox (Mor.fst (X := ℚₜ) (Y := Ob.nat)) Mor.snd
  let e₀ := ratPow2InvT (Mor.snd (X := ℚₜ) (Y := Ob.nat))
  let qm₀ := ratMax ratZeroT (Mor.fst (X := ℚₜ) (Y := Ob.nat))
  let eqA : (a₀ ∘ σ) ≅ ratSqrtApprox q k :=
    ratSqrtApproxSubst σ Mor.fst Mor.snd ⟫ ratSqrtApproxCong (Protop.Proof.pair1 q k) (Protop.Proof.pair2 q k)
  let eqE : (e₀ ∘ σ) ≅ ratPow2InvT k := ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 q k)
  let eqQm : (qm₀ ∘ σ) ≅ ratMax ratZeroT q :=
    ratMaxSubst σ ratZeroT Mor.fst ⟫ ratMaxCong (ratZeroSubst σ) (Protop.Proof.pair1 q k)
  let eqSub := andSubst σ _ _ ⟫ andCong
    (ratLeSubst σ _ _ ⟫ ratLeCong (binComp ratMul σ a₀ a₀ ⟫ binCong ratMul eqA eqA) eqQm)
    (ratLtSubst σ _ _ ⟫ ratLtCong eqQm
      (binComp ratMul σ (a₀ +ᵣ e₀) (a₀ +ᵣ e₀) ⟫ binCong ratMul
        (binComp ratAdd σ a₀ e₀ ⟫ binCong ratAdd eqA eqE)
        (binComp ratAdd σ a₀ e₀ ⟫ binCong ratAdd eqA eqE)))
  entailsOfValid θ (validCong eqSub (validSubst σ ratSqrtApproxBoundsUniv))

theorem ratSqrtApproxBounds_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hq : q.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratSqrtApproxBounds θ q k).isPure = Bool.true := by
  have _ := ratSqrtApproxBoundsUniv_isPure
  have ⟨_, hSub, hCong⟩ := @ratSqrtApprox_helpers_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratMaxSubst_isPure; have _ := @ratMaxCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := @ratMax_isPure; have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratSqrtApproxMor_isPure
  prove_pure

def ratBetweenSqrt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (hab : θ ⊢ₜ (a <ᵣ b)) :
    θ ⊢ₜ existsₜ (X := ℚₜ)
      ((ratZeroT <ᵣ Mor.snd) ∧ₜ (((a ∘ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd)) ∧ₜ ((Mor.snd *ᵣ Mor.snd) <ᵣ (b ∘ Mor.fst)))) :=
  let hbPos : θ ⊢ₜ (ratZeroT <ᵣ b) := ratLtOfLeOfLt ha hab
  let M := ratOfNat (natSucT (ratFloorNatT b))
  let eqOne : ratOfNat (natSucT natZeroT) ≅ ratOneT :=
    Proof.compCongR ratOfNatMor (natPoly1 (natZeroT (Γ := Γ)) (.suc (.lit 0)) (.num 1) rfl) ⟫
    Protop.Proof.sym ratOne_eq_ratOfNatOne
  let hOneLeM : θ ⊢ₜ (ratOneT ≤ᵣ M) :=
    predCong (ratLeCong eqOne (Protop.Proof.refl M))
      (iffValidBwd (ratOfNatLeIff (natSucT natZeroT) (natSucT (ratFloorNatT b)))
        (predCong (natLeCong
          (natPoly1 (natZeroT (Γ := Γ)) (.add (.lit 0) (.suc (.lit 0))) (.suc (.lit 0)) rfl)
          (natPoly1 (ratFloorNatT b) (.add (.atom 0) (.suc (.lit 0))) (.suc (.atom 0)) rfl))
          (natAddLeMono (natZeroLe θ (ratFloorNatT b)) (natLeRefl θ (natSucT natZeroT)))))
  let hBLtM : θ ⊢ₜ (b <ᵣ M) := andElim2Ctx (ratFloorNatSpec (ratLeOfLt hbPos))
  let hMPos : θ ⊢ₜ (ratZeroT <ᵣ M) := ratLtOfLtOfLe (ratZeroLtOne θ) hOneLeM
  let D := (M +ᵣ M) +ᵣ (M +ᵣ M)
  let hDPos : θ ⊢ₜ (ratZeroT <ᵣ D) := ratAddPos (ratAddPos hMPos hMPos) (ratAddPos hMPos hMPos)
  let hDiffPos : θ ⊢ₜ (ratZeroT <ᵣ (b -ᵣ a)) := iffValidFwd (ratSubPosIff a b) hab
  let ε := (b -ᵣ a) *ᵣ ratInvTotalT D
  let hEpsPos : θ ⊢ₜ (ratZeroT <ᵣ ε) := ratMulPos hDiffPos (ratInvPos hDPos)
  let k := ratPow2InvWitnessFast ε
  let e := ratPow2InvT k
  let hELtEps : θ ⊢ₜ (e <ᵣ ε) := ratPow2InvLtFast hEpsPos
  let hELtM : θ ⊢ₜ (e ≤ᵣ M) := ratLeTrans (ratPow2InvLeOne θ k) hOneLeM
  let a₀ := ratSqrtApprox a k
  let hBds := ratSqrtApproxBounds θ a k
  let hQmEqA := ratMaxZero_eq_self ha
  let hA0SqLeA : θ ⊢ₜ ((a₀ *ᵣ a₀) ≤ᵣ a) := predEqCongR ratLeOp (a₀ *ᵣ a₀) hQmEqA (andElim1Ctx hBds)
  let r := a₀ +ᵣ e
  let hALtRSq : θ ⊢ₜ (a <ᵣ (r *ᵣ r)) := predEqCongL ratLtOp hQmEqA (r *ᵣ r) (andElim2Ctx hBds)
  let hRPos : θ ⊢ₜ (ratZeroT <ᵣ r) :=
    ratLtOfLeOfLt (ratSqrtApproxNonneg θ a k)
      (predCong (ratLtCong (ratAddZeroR_cong a₀) (Protop.Proof.refl r)) (ratAddLtMonoR a₀ (ratPow2InvPos θ k)))
  let hMLeMM : θ ⊢ₜ (M ≤ᵣ (M *ᵣ M)) :=
    predCong (ratLeCong (ratMulOneL_cong M) (Protop.Proof.refl _)) (ratMulLeMonoR hOneLeM (ratLeOfLt hMPos))
  let hA0SqLtMM : θ ⊢ₜ ((a₀ *ᵣ a₀) <ᵣ (M *ᵣ M)) :=
    ratLtOfLeOfLt hA0SqLeA (ratLtOfLtOfLe (ratLtTrans hab hBLtM) hMLeMM)
  let hA0LtM : θ ⊢ₜ (a₀ <ᵣ M) := ratLtOfSqLt (ratSqrtApproxNonneg θ a k) (ratLeOfLt hMPos) hA0SqLtMM
  let hSumLt : θ ⊢ₜ (((a₀ +ᵣ a₀) +ᵣ e) <ᵣ D) :=
    ratAddLtMono (ratAddLtMono hA0LtM hA0LtM) (ratLtOfLeOfLt hELtM (predCong (ratLtCong (ratAddZeroR_cong M) (Protop.Proof.refl _)) (ratAddLtMonoR M hMPos)))
  let hTerm1 : θ ⊢ₜ ((e *ᵣ ((a₀ +ᵣ a₀) +ᵣ e)) <ᵣ (e *ᵣ D)) := ratMulLtMonoL (ratPow2InvPos θ k) hSumLt
  let hTerm2 : θ ⊢ₜ ((e *ᵣ D) <ᵣ (ε *ᵣ D)) := ratMulLtMonoR hELtEps hDPos
  let pEpsD : (ε *ᵣ D) ≅ ((b -ᵣ a) *ᵣ (D *ᵣ ratInvTotalT D)) :=
    ratPoly3 (b -ᵣ a) (ratInvTotalT D) D (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 2) (.atom 1))) rfl
  let hEpsDEq : θ ⊢ₜ ((ε *ᵣ D) =ₜ (b -ᵣ a)) :=
    eqTrans (entailsOfValid θ (eqOfProof pEpsD))
      (eqTrans (eqBinCong ratMul (eqReflEntails θ (b -ᵣ a)) (ratMulInvR (ratPosNeZero hDPos)))
        (entailsOfValid θ (eqOfProof (ratMulOneR_cong (b -ᵣ a)))))
  let hTermLtDiff : θ ⊢ₜ ((e *ᵣ ((a₀ +ᵣ a₀) +ᵣ e)) <ᵣ (b -ᵣ a)) :=
    predEqCongR ratLtOp _ hEpsDEq (ratLtTrans hTerm1 hTerm2)
  let hRSqLtB : θ ⊢ₜ ((r *ᵣ r) <ᵣ b) :=
    let pExpand : (r *ᵣ r) ≅ ((a₀ *ᵣ a₀) +ᵣ (e *ᵣ ((a₀ +ᵣ a₀) +ᵣ e))) :=
      ratPoly2 a₀ e (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
        (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.add (.add (.atom 0) (.atom 0)) (.atom 1)))) rfl
    let pSum : (a +ᵣ (b -ᵣ a)) ≅ b := ratPoly2 a b (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl
    predCong (ratLtCong (Protop.Proof.sym pExpand) pSum)
      (ratLtOfLeOfLt (ratAddLeMono hA0SqLeA (ratLeRefl θ _)) (ratAddLtMonoR a hTermLtDiff))
  let σ : Γ ⟶ (Γ ×ₜ ℚₜ) := Mor.pair Mor.id r
  let eqSub := andSubst σ _ _ ⟫ andCong
    (ratLtSubst σ _ _ ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.pair2 Mor.id r))
    (andSubst σ _ _ ⟫ andCong
      (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.ass a Mor.fst σ ⟫ Proof.compCongR a (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId a)
        (binComp ratMul σ Mor.snd Mor.snd ⟫ binCong ratMul (Protop.Proof.pair2 _ _) (Protop.Proof.pair2 _ _)))
      (ratLtSubst σ _ _ ⟫ ratLtCong (binComp ratMul σ Mor.snd Mor.snd ⟫ binCong ratMul (Protop.Proof.pair2 _ _) (Protop.Proof.pair2 _ _))
        (Protop.Proof.ass b Mor.fst σ ⟫ Proof.compCongR b (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId b)))
  existsIntroCtx r (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro hRPos (andIntro hALtRSq hRSqLtB)))

theorem ratBetweenSqrt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {hab : θ ⊢ₜ (a <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (ratBetweenSqrt ha hab).isPure = Bool.true := by
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratOfNatPair_cong_isPure; have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @iffValidFwd_isPure; have _ := @natPoly1_isPure
  have _ := @natAddLeMono_isPure; have _ := @natZeroLe_isPure; have _ := @natLeRefl_isPure; have _ := @natLeSelfSuc_isPure
  have _ := @ratFloorNatSpec_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratAddPos_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMulPos_isPure; have _ := @ratInvPos_isPure
  have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvWitnessFast_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratSqrtApproxBounds_isPure; have _ := @ratMaxZero_eq_self_isPure
  have _ := @ratSqrtApproxNonneg_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLtOfSqLt_isPure
  have _ := @ratAddLtMono_isPure; have _ := @ratMulLtMonoL_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratMulInvR_isPure; have _ := @ratPosNeZero_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure; have _ := @ratZeroSubst_isPure
  have _ := ratOfNatMor_isPure; have _ := ratFloorNat_isPure; have _ := ratOneUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  have _ := ratProj_isPure; have _ := intOfNatMor_isPure; have _ := @ratMax_isPure
  prove_pure

-- 2B. Pure Dedekind Square Root `realDSqrt : ℝ_D ⟶ ℝ_D`
private def sqrtCutL : Pred (ℝ_D ×ₜ ℚₜ) :=
  (Mor.snd <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ Mor.snd) ∧ₜ cutL Mor.fst (Mor.snd *ᵣ Mor.snd))

private def sqrtCutU : Pred (ℝ_D ×ₜ ℚₜ) :=
  (ratZeroT <ᵣ Mor.snd) ∧ₜ cutU Mor.fst (Mor.snd *ᵣ Mor.snd)

private theorem sqrtCuts_isPure :
    sqrtCutL.isPure = Bool.true ∧ sqrtCutU.isPure = Bool.true := by
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def sqrtCutLSym {Γ : Ob} (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (sqrtCutL ∘ Mor.pair x q) ≅ ((q <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ q) ∧ₜ cutL x (q *ᵣ q))) :=
  let σ := Mor.pair x q
  orSubst σ _ _ ⟫ orCong
    (ratLtSubst σ Mor.snd ratZeroT ⟫ ratLtCong (Protop.Proof.pair2 x q) (ratZeroSubst σ))
    (andSubst σ _ _ ⟫ andCong
      (ratLeSubst σ ratZeroT Mor.snd ⟫ ratLeCong (ratZeroSubst σ) (Protop.Proof.pair2 x q))
      (cutLSubst σ Mor.fst (Mor.snd *ᵣ Mor.snd) ⟫ cutLCong (Protop.Proof.pair1 x q)
        (binComp ratMul σ Mor.snd Mor.snd ⟫ binCong ratMul (Protop.Proof.pair2 x q) (Protop.Proof.pair2 x q))))

private def sqrtCutUSym {Γ : Ob} (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (sqrtCutU ∘ Mor.pair x r) ≅ ((ratZeroT <ᵣ r) ∧ₜ cutU x (r *ᵣ r)) :=
  let σ := Mor.pair x r
  andSubst σ _ _ ⟫ andCong
    (ratLtSubst σ ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.pair2 x r))
    (cutUSubst σ Mor.fst (Mor.snd *ᵣ Mor.snd) ⟫ cutUCong (Protop.Proof.pair1 x r)
      (binComp ratMul σ Mor.snd Mor.snd ⟫ binCong ratMul (Protop.Proof.pair2 x r) (Protop.Proof.pair2 x r)))

private theorem sqrtCutSubstHelpers_isPure :
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}, x.isPure = Bool.true → q.isPure = Bool.true →
      (sqrtCutLSym x q).isPure = Bool.true ∧ (sqrtCutUSym x q).isPure = Bool.true) := by
  intro Γ x q hx hq
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratZeroSubst_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def sqrtInhL : Valid (existsₜ (X := ℚₜ) sqrtCutL) :=
  Protop.Proof.delayFalse (fun () =>
    let w := ratNegT (ratOneT (Γ := ℝ_D))
    let hLt0 : (tt (Γ := ℝ_D)) ⊢ₜ (w <ᵣ ratZeroT) :=
      predCong (ratLtCong (Protop.Proof.refl w) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT ratOneT) (ratZeroLtOne _))
    validOfTtEntails (existsIntroCtx w
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (sqrtCutLSym Mor.id w)) (orIntro1Ctx hLt0))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsIntroCtx_extEq _ _))

private def sqrtInhU : Valid (existsₜ (X := ℚₜ) sqrtCutU) :=
  Protop.Proof.delayFalse (fun () =>
    let x := Mor.id (X := ℝ_D)
    let hExU := realDInhabitedU (tt (Γ := ℝ_D)) x
    validOfTtEntails (existsElimCtx hExU (
      let C := (tt (Γ := ℝ_D) ∘ Mor.fst) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd
      let x₁ := x ∘ Mor.fst (Y := ℚₜ); let u : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
      let r := ratMax ratOneT u
      let h1LeR := ratMaxLeL C ratOneT u
      let hULeR := ratMaxLeR C ratOneT u
      let hRPos := ratLtOfLtOfLe (ratZeroLtOne C) h1LeR
      let hRLeRR := predCong (ratLeCong (ratMulOneL_cong r) (Protop.Proof.refl _)) (ratMulLeMonoR h1LeR (ratLeOfLt hRPos))
      let hURR : C ⊢ₜ cutU x₁ (r *ᵣ r) := realDUpU (ratLeTrans hULeR hRLeRR) (andElim2 _ _)
      let σW : (ℝ_D ×ₜ ℚₜ) ⟶ ((ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ) := Mor.pair Mor.id r
      let m2 : ((ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ (ℝ_D ×ₜ ℚₜ) := (Mor.fst (X := ℝ_D) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ))
      let eqSubFin : ((sqrtCutU ∘ m2) ∘ σW) ≅ (sqrtCutU ∘ Mor.pair x₁ r) :=
        Protop.Proof.ass sqrtCutU m2 σW ⟫ Proof.compCongR sqrtCutU
          (Proof.prodMapPair (Mor.fst (X := ℝ_D) (Y := ℚₜ)) (Mor.id (X := ℚₜ)) Mor.id r ⟫
           Protop.Proof.pairCong (Protop.Proof.rightId _ ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.fst)) (Protop.Proof.leftId r))
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst sqrtCutU))
        (existsIntroCtx r (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (eqSubFin ⟫ sqrtCutUSym x₁ r)) (andIntro hRPos hURR))))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def sqrtRoundL :
    Valid (forallₜ (sqrtCutL ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (sqrtCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := ℝ_D ×ₜ ℚₜ
    let x₀ : Γ₀ ⟶ ℝ_D := Mor.fst; let q₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := ((q₀ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (sqrtCutL ∘ Mor.pair (x₀ ∘ Mor.fst) Mor.snd)
    let hUnf0 : sqrtCutL ≅ ((q₀ <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ q₀) ∧ₜ cutL x₀ (q₀ *ᵣ q₀))) :=
      Protop.Proof.sym (Protop.Proof.rightId sqrtCutL) ⟫ Proof.compCongR sqrtCutL (Protop.Proof.sym Proof.pairEta) ⟫ sqrtCutLSym x₀ q₀
    let hFwd : sqrtCutL ⊢ₜ existsₜ rhsBody :=
      orElimCtx (entailsCong (Protop.Proof.refl sqrtCutL) hUnf0 (entailsRefl sqrtCutL))
        (let C := sqrtCutL ∧ₜ (q₀ <ᵣ ratZeroT)
         let hQNeg : C ⊢ₜ (q₀ <ᵣ ratZeroT) := andElim2 _ _
         let m := ratNegT q₀
         let hmPos : C ⊢ₜ (ratZeroT <ᵣ m) := predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl m)) (iffValidFwd (ratNegLtIff q₀ ratZeroT) hQNeg)
         let s := ratHalf q₀
         let eqNegHalf : ratNegT (ratHalf m) ≅ s :=
           ratPoly2 q₀ (ratPow2InvT (natSucT natZeroT)) (.neg (.mul (.neg (.atom 0)) (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl
         let hQLtS : C ⊢ₜ (q₀ <ᵣ s) :=
           predCong (ratLtCong (ratPoly1 q₀ (.neg (.neg (.atom 0))) (.atom 0) rfl) eqNegHalf)
             (iffValidFwd (ratNegLtIff (ratHalf m) m) (ratHalfLtSelf hmPos))
         let hSLt0 : C ⊢ₜ (s <ᵣ ratZeroT) :=
           predCong (ratLtCong eqNegHalf ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT (ratHalf m)) (ratHalfPos hmPos))
         let hCutS : C ⊢ₜ (sqrtCutL ∘ Mor.pair x₀ s) :=
           entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (sqrtCutLSym x₀ s)) (orIntro1Ctx hSLt0)
         let σS := Mor.pair (Mor.id (X := Γ₀)) s
         let eqSubS : (rhsBody ∘ σS) ≅ ((q₀ <ᵣ s) ∧ₜ (sqrtCutL ∘ Mor.pair x₀ s)) :=
           andSubst σS _ _ ⟫ andCong
             (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.ass q₀ Mor.fst σS ⟫ Proof.compCongR q₀ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q₀) (Protop.Proof.pair2 _ _))
             (Protop.Proof.ass sqrtCutL _ σS ⟫ Proof.compCongR sqrtCutL
               (Protop.Proof.pairComp (x₀ ∘ Mor.fst) Mor.snd σS ⟫ Protop.Proof.pairCong (Protop.Proof.ass x₀ Mor.fst σS ⟫ Proof.compCongR x₀ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x₀) (Protop.Proof.pair2 _ _)))
         existsIntroCtx s (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSubS) (andIntro hQLtS hCutS)))
        (let C := sqrtCutL ∧ₜ ((ratZeroT ≤ᵣ q₀) ∧ₜ cutL x₀ (q₀ *ᵣ q₀))
         let hQNN0 : C ⊢ₜ (ratZeroT ≤ᵣ q₀) := andElim1Ctx (andElim2 _ _)
         let hExT := realDRoundedLFwd (andElim2Ctx (andElim2 _ _))
         existsElimCtx hExT (
           let Γ₁ := Γ₀ ×ₜ ℚₜ
           let C₁ := (C ∘ Mor.fst) ∧ₜ (((q₀ *ᵣ q₀) ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
           let t : Γ₁ ⟶ ℚₜ := Mor.snd
           let q₁ := q₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
           let hQNN1 : C₁ ⊢ₜ (ratZeroT ≤ᵣ q₁) :=
             entailsCong (Protop.Proof.refl _) (ratLeCong (ratZeroSubst Mor.fst) (Protop.Proof.refl q₁)) (liftRatLe hQNN0)
           let hQ1SqNN : C₁ ⊢ₜ (ratZeroT ≤ᵣ (q₁ *ᵣ q₁)) :=
             ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid C₁ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong q₁)))) (ratLeRefl C₁ ratZeroT))
               (ratMulLeMonoR hQNN1 hQNN1)
           let hQ1SqLtT : C₁ ⊢ₜ ((q₁ *ᵣ q₁) <ᵣ t) :=
             entailsCong (Protop.Proof.refl C₁) (ratLtCong (binComp ratMul Mor.fst q₀ q₀) (Protop.Proof.refl t)) (andElim1Ctx (andElim2 _ _))
           let hExR := ratBetweenSqrt hQ1SqNN hQ1SqLtT
           let m : (Γ₁ ×ₜ ℚₜ) ⟶ (Γ₀ ×ₜ ℚₜ) := (Mor.fst (X := Γ₀) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ))
           let eqStepBack : (existsₜ rhsBody ∘ Mor.fst (Y := ℚₜ)) ≅
               existsₜ (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (sqrtCutL ∘ Mor.pair (x₁ ∘ Mor.fst) Mor.snd)) :=
             existsSubst Mor.fst rhsBody ⟫ existsCong
               (andSubst m _ _ ⟫ andCong
                 (ratLtSubst m _ _ ⟫ ratLtCong (Protop.Proof.ass q₀ Mor.fst m ⟫ Proof.compCongR q₀ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass q₀ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))
                 (Protop.Proof.ass sqrtCutL _ m ⟫ Proof.compCongR sqrtCutL (Protop.Proof.pairComp (x₀ ∘ Mor.fst) Mor.snd m ⟫
                   Protop.Proof.pairCong (Protop.Proof.ass x₀ Mor.fst m ⟫ Proof.compCongR x₀ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass x₀ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))))
           let hStep1 : C₁ ⊢ₜ existsₜ (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (sqrtCutL ∘ Mor.pair (x₁ ∘ Mor.fst) Mor.snd)) :=
             existsElimCtx hExR (
             let Γ₂ := Γ₁ ×ₜ ℚₜ
             let C₂ := (C₁ ∘ Mor.fst) ∧ₜ ((ratZeroT <ᵣ Mor.snd) ∧ₜ ((((q₁ *ᵣ q₁) ∘ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd)) ∧ₜ ((Mor.snd *ᵣ Mor.snd) <ᵣ (t ∘ Mor.fst))))
             let r : Γ₂ ⟶ ℚₜ := Mor.snd
             let q₂ := q₁ ∘ Mor.fst (Y := ℚₜ); let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let t₂ := t ∘ Mor.fst (Y := ℚₜ)
             let hRPos := andElim1Ctx (andElim2 _ _)
             let hQ2SqLtRSq : C₂ ⊢ₜ ((q₂ *ᵣ q₂) <ᵣ (r *ᵣ r)) :=
               entailsCong (Protop.Proof.refl _) (ratLtCong (binComp ratMul Mor.fst q₁ q₁) (Protop.Proof.refl _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
             let hRSqLtT2 : C₂ ⊢ₜ ((r *ᵣ r) <ᵣ t₂) := andElim2Ctx (andElim2Ctx (andElim2 _ _))
             let hQNN2 : C₂ ⊢ₜ (ratZeroT ≤ᵣ q₂) :=
               entailsCong (Protop.Proof.refl _) (ratLeCong (ratZeroSubst Mor.fst) (Protop.Proof.refl q₂)) (liftRatLe hQNN1)
             let hQ2LtR : C₂ ⊢ₜ (q₂ <ᵣ r) := ratLtOfSqLt hQNN2 (ratLeOfLt hRPos) hQ2SqLtRSq
             let hCutXT2 : C₂ ⊢ₜ cutL x₂ t₂ := liftCutL (andElim2Ctx (andElim2 _ _))
             let hCutXR2 : C₂ ⊢ₜ cutL x₂ (r *ᵣ r) := realDDownL (ratLeOfLt hRSqLtT2) hCutXT2
             let hCutR : C₂ ⊢ₜ (sqrtCutL ∘ Mor.pair x₂ r) :=
               entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (sqrtCutLSym x₂ r)) (orIntro2Ctx (andIntro (ratLeOfLt hRPos) hCutXR2))
             let hAt2 : C₂ ⊢ₜ (existsₜ (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (sqrtCutL ∘ Mor.pair (x₁ ∘ Mor.fst) Mor.snd)) ∘ Mor.fst (X := Γ₁) (Y := ℚₜ)) :=
               entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (
                 existsSubst Mor.fst _ ⟫ existsCong (andSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫ andCong
                   (ratLtSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫ ratLtCong (Protop.Proof.ass q₁ Mor.fst _ ⟫ Proof.compCongR q₁ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass q₁ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))
                   (Protop.Proof.ass sqrtCutL _ _ ⟫ Proof.compCongR sqrtCutL (Protop.Proof.pairComp (x₁ ∘ Mor.fst) Mor.snd _ ⟫
                     Protop.Proof.pairCong (Protop.Proof.ass x₁ Mor.fst _ ⟫ Proof.compCongR x₁ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass x₁ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))))))
                 (existsIntroCtx r (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (
                   andSubst (Mor.pair Mor.id r) _ _ ⟫ andCong
                     (ratLtSubst (Mor.pair Mor.id r) _ _ ⟫ ratLtCong (Protop.Proof.ass q₂ Mor.fst _ ⟫ Proof.compCongR q₂ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q₂) (Protop.Proof.pair2 _ _))
                     (Protop.Proof.ass sqrtCutL _ _ ⟫ Proof.compCongR sqrtCutL (Protop.Proof.pairComp (x₂ ∘ Mor.fst) Mor.snd _ ⟫
                       Protop.Proof.pairCong (Protop.Proof.ass x₂ Mor.fst _ ⟫ Proof.compCongR x₂ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x₂) (Protop.Proof.pair2 _ _)))))
                   (andIntro hQ2LtR hCutR)))
             hAt2)
           entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqStepBack) hStep1))
    let hBwd : existsₜ rhsBody ⊢ₜ sqrtCutL :=
      existsElimCtx (entailsRefl (existsₜ rhsBody)) (
        let Γ₁ := Γ₀ ×ₜ ℚₜ
        let C₁ := (existsₜ rhsBody ∘ Mor.fst) ∧ₜ rhsBody
        let s : Γ₁ ⟶ ℚₜ := Mor.snd
        let q₁ := q₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let hQLtS : C₁ ⊢ₜ (q₁ <ᵣ s) := andElim1Ctx (andElim2 _ _)
        let hCutS : C₁ ⊢ₜ ((s <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ s) ∧ₜ cutL x₁ (s *ᵣ s))) :=
          entailsCong (Protop.Proof.refl C₁) (sqrtCutLSym x₁ s) (andElim2Ctx (andElim2 _ _))
        let hTarget : C₁ ⊢ₜ ((q₁ <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ q₁) ∧ₜ cutL x₁ (q₁ *ᵣ q₁))) :=
          orElimCtx (entailsOfValid C₁ (ratLeDecidable ratZeroT q₁))
            (let C₂ := C₁ ∧ₜ (ratZeroT ≤ᵣ q₁)
             let hQNN := andElim2 _ _
             let hQLtS2 := entailsTrans (andElim1 _ _) hQLtS
             let hSPos := ratLtOfLeOfLt hQNN hQLtS2
             orElimCtx (entailsTrans (andElim1 _ _) hCutS)
               (ffElimCtx (ratLtIrrefl (ratLtTrans (entailsTrans (andElim1 _ _) hSPos) (andElim2 _ _))) _)
               (let C₃ := C₂ ∧ₜ ((ratZeroT ≤ᵣ s) ∧ₜ cutL x₁ (s *ᵣ s))
                let hQNN3 := entailsTrans (andElim1 _ _) hQNN
                let hQLtS3 := entailsTrans (andElim1 _ _) hQLtS2
                let hSqLt := ratSqLtOfLt hQNN3 hQLtS3
                orIntro2Ctx (andIntro hQNN3 (realDDownL (ratLeOfLt hSqLt) (andElim2Ctx (andElim2 _ _))))))
            (orIntro1Ctx (ratNotLeToLt (andElim2 _ _)))
        entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (Proof.compCongR sqrtCutL
          (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
          Protop.Proof.pairComp x₀ q₀ Mor.fst) ⟫ sqrtCutLSym x₁ q₁)) hTarget)
    forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only [iffIntroValid]; exact forallIntroValid_extEq _)

private def sqrtRoundU :
    Valid (forallₜ (sqrtCutU ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (sqrtCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := ℝ_D ×ₜ ℚₜ
    let x₀ : Γ₀ ⟶ ℝ_D := Mor.fst; let r₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := (Mor.snd <ᵣ (r₀ ∘ Mor.fst)) ∧ₜ (sqrtCutU ∘ Mor.pair (x₀ ∘ Mor.fst) Mor.snd)
    let hUnf0 : sqrtCutU ≅ ((ratZeroT <ᵣ r₀) ∧ₜ cutU x₀ (r₀ *ᵣ r₀)) :=
      Protop.Proof.sym (Protop.Proof.rightId sqrtCutU) ⟫ Proof.compCongR sqrtCutU (Protop.Proof.sym Proof.pairEta) ⟫ sqrtCutUSym x₀ r₀
    let hFwd : sqrtCutU ⊢ₜ existsₜ rhsBody :=
      let hUnf := entailsCong (Protop.Proof.refl sqrtCutU) hUnf0 (entailsRefl sqrtCutU)
      let hExT := realDRoundedUFwd (andElim2Ctx hUnf)
      existsElimCtx hExT (
        let Γ₁ := Γ₀ ×ₜ ℚₜ
        let C₁ := (sqrtCutU ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ ((r₀ *ᵣ r₀) ∘ Mor.fst)) ∧ₜ cutU (x₀ ∘ Mor.fst) Mor.snd)
        let t : Γ₁ ⟶ ℚₜ := Mor.snd
        let r₁ := r₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let m : (Γ₁ ×ₜ ℚₜ) ⟶ (Γ₀ ×ₜ ℚₜ) := (Mor.fst (X := Γ₀) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ))
        let hR1Pos : C₁ ⊢ₜ (ratZeroT <ᵣ r₁) :=
          entailsCong (Protop.Proof.refl _) (ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl r₁))
            (liftRatLt (andElim1Ctx hUnf))
        let hTLtR1Sq : C₁ ⊢ₜ (t <ᵣ (r₁ *ᵣ r₁)) :=
          entailsCong (Protop.Proof.refl C₁) (ratLtCong (Protop.Proof.refl t) (binComp ratMul Mor.fst r₀ r₀))
            (andElim1Ctx (andElim2 _ _))
        let hCutXT1 : C₁ ⊢ₜ cutU x₁ t := andElim2Ctx (andElim2 _ _)
        let hRes1 : C₁ ⊢ₜ existsₜ (((Mor.snd <ᵣ (r₁ ∘ Mor.fst)) ∧ₜ (sqrtCutU ∘ Mor.pair (x₁ ∘ Mor.fst) Mor.snd))) :=
          orElimCtx (entailsOfValid C₁ (ratLeDecidable t ratZeroT))
            (let C₂ := C₁ ∧ₜ (t ≤ᵣ ratZeroT)
             let s := ratHalf r₁
             let hR1Pos2 := entailsTrans (andElim1 _ _) hR1Pos
             let hSPos := ratHalfPos hR1Pos2
             let hSLtR1 := ratHalfLtSelf hR1Pos2
             let hSSqNN : C₂ ⊢ₜ (ratZeroT ≤ᵣ (s *ᵣ s)) := ratLeOfLt (ratMulPos hSPos hSPos)
             let hTLeSSq : C₂ ⊢ₜ (t ≤ᵣ (s *ᵣ s)) := ratLeTrans (andElim2 _ _) hSSqNN
             let hCutU : C₂ ⊢ₜ (sqrtCutU ∘ Mor.pair x₁ s) :=
               entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (sqrtCutUSym x₁ s))
                 (andIntro hSPos (realDUpU hTLeSSq (entailsTrans (andElim1 _ _) hCutXT1)))
             let σS := Mor.pair (Mor.id (X := Γ₁)) s
             let eqSubS := andSubst σS _ _ ⟫ andCong
               (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass r₁ Mor.fst σS ⟫ Proof.compCongR r₁ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r₁))
               (Protop.Proof.ass sqrtCutU _ σS ⟫ Proof.compCongR sqrtCutU (Protop.Proof.pairComp (x₁ ∘ Mor.fst) Mor.snd σS ⟫
                 Protop.Proof.pairCong (Protop.Proof.ass x₁ Mor.fst σS ⟫ Proof.compCongR x₁ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x₁) (Protop.Proof.pair2 _ _)))
             existsIntroCtx s (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqSubS) (andIntro hSLtR1 hCutU)))
            (let C₂ := C₁ ∧ₜ (¬ₜ (t ≤ᵣ ratZeroT))
             let hTPos : C₂ ⊢ₜ (ratZeroT <ᵣ t) := ratNotLeToLt (andElim2 _ _)
             let hExS := ratBetweenSqrt (ratLeOfLt hTPos) (entailsTrans (andElim1 _ _) hTLtR1Sq)
             let hStep2 : C₂ ⊢ₜ existsₜ (((Mor.snd <ᵣ (r₁ ∘ Mor.fst)) ∧ₜ (sqrtCutU ∘ Mor.pair (x₁ ∘ Mor.fst) Mor.snd))) :=
               existsElimCtx hExS (
                 let Γ₂ := Γ₁ ×ₜ ℚₜ
                 let C₃ := (C₂ ∘ Mor.fst) ∧ₜ ((ratZeroT <ᵣ Mor.snd) ∧ₜ (((t ∘ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd)) ∧ₜ ((Mor.snd *ᵣ Mor.snd) <ᵣ ((r₁ *ᵣ r₁) ∘ Mor.fst))))
                 let s : Γ₂ ⟶ ℚₜ := Mor.snd
                 let r₂ := r₁ ∘ Mor.fst (Y := ℚₜ); let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let t₂ := t ∘ Mor.fst (Y := ℚₜ)
                 let hSPos := andElim1Ctx (andElim2 _ _)
                 let hT2LtSSq := andElim1Ctx (andElim2Ctx (andElim2 _ _))
                 let hSSqLtR2Sq : C₃ ⊢ₜ ((s *ᵣ s) <ᵣ (r₂ *ᵣ r₂)) :=
                   entailsCong (Protop.Proof.refl _) (ratLtCong (Protop.Proof.refl _) (binComp ratMul Mor.fst r₁ r₁))
                     (andElim2Ctx (andElim2Ctx (andElim2 _ _)))
                 let hR2Pos : C₃ ⊢ₜ (ratZeroT <ᵣ r₂) :=
                   entailsCong (Protop.Proof.refl _) (ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl r₂))
                     (liftRatLt (entailsTrans (andElim1 _ _) hR1Pos))
                 let hSLtR2 := ratLtOfSqLt (ratLeOfLt hSPos) (ratLeOfLt hR2Pos) hSSqLtR2Sq
                 let hCutSSq := realDUpU (ratLeOfLt hT2LtSSq) (liftCutU (entailsTrans (andElim1 _ _) hCutXT1))
                 let hCutU : C₃ ⊢ₜ (sqrtCutU ∘ Mor.pair x₂ s) :=
                   entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (sqrtCutUSym x₂ s)) (andIntro hSPos hCutSSq)
                 let σS := Mor.pair (Mor.id (X := Γ₂)) s
                 let eqSubS := andSubst σS _ _ ⟫ andCong
                   (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass r₂ Mor.fst σS ⟫ Proof.compCongR r₂ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r₂))
                   (Protop.Proof.ass sqrtCutU _ σS ⟫ Proof.compCongR sqrtCutU (Protop.Proof.pairComp (x₂ ∘ Mor.fst) Mor.snd σS ⟫
                     Protop.Proof.pairCong (Protop.Proof.ass x₂ Mor.fst σS ⟫ Proof.compCongR x₂ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x₂) (Protop.Proof.pair2 _ _)))
                 let eqLift := existsSubst Mor.fst _ ⟫ existsCong
                   (andSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫ andCong
                     (ratLtSubst (Mor.fst ×ₘ Mor.id) _ _ ⟫ ratLtCong (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd) (Protop.Proof.ass r₁ Mor.fst _ ⟫ Proof.compCongR r₁ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass r₁ Mor.fst Mor.fst)))
                     (Protop.Proof.ass sqrtCutU _ _ ⟫ Proof.compCongR sqrtCutU (Protop.Proof.pairComp (x₁ ∘ Mor.fst) Mor.snd _ ⟫
                       Protop.Proof.pairCong (Protop.Proof.ass x₁ Mor.fst _ ⟫ Proof.compCongR x₁ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass x₁ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))))
                 entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqLift)
                   (existsIntroCtx s (entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqSubS) (andIntro hSLtR2 hCutU))))
             hStep2)
        let eqBack := existsSubst Mor.fst rhsBody ⟫ existsCong
          (andSubst m _ _ ⟫ andCong
            (ratLtSubst m _ _ ⟫ ratLtCong (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd) (Protop.Proof.ass r₀ Mor.fst m ⟫ Proof.compCongR r₀ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass r₀ Mor.fst Mor.fst)))
            (Protop.Proof.ass sqrtCutU _ m ⟫ Proof.compCongR sqrtCutU (Protop.Proof.pairComp (x₀ ∘ Mor.fst) Mor.snd m ⟫
              Protop.Proof.pairCong (Protop.Proof.ass x₀ Mor.fst m ⟫ Proof.compCongR x₀ (Proof.fstProdMap _ _) ⟫ Protop.Proof.sym (Protop.Proof.ass x₀ Mor.fst Mor.fst)) (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))))
        entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqBack) hRes1)
    let hBwd : existsₜ rhsBody ⊢ₜ sqrtCutU :=
      existsElimCtx (entailsRefl (existsₜ rhsBody)) (
        let C₁ := (existsₜ rhsBody ∘ Mor.fst) ∧ₜ rhsBody
        let s : (Γ₀ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
        let r₁ := r₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let hSLtR := andElim1Ctx (andElim2 _ _)
        let hCutS := entailsCong (Protop.Proof.refl C₁) (sqrtCutUSym x₁ s) (andElim2Ctx (andElim2 _ _))
        let hSPos := andElim1Ctx hCutS
        let hR1Pos := ratLtTrans hSPos hSLtR
        let hSqLt := ratSqLtOfLt (ratLeOfLt hSPos) hSLtR
        let hCutR1 := andIntro hR1Pos (realDUpU (ratLeOfLt hSqLt) (andElim2Ctx hCutS))
        entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (Proof.compCongR sqrtCutU
          (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp x₀ r₀ Mor.fst) ⟫
          sqrtCutUSym x₁ r₁)) hCutR1)
    forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only [iffIntroValid]; exact forallIntroValid_extEq _)

private def sqrtOrd :
    Valid (forallₜ (((sqrtCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ
                     (sqrtCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
                    ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)
    let x : Γ₀ ⟶ ℝ_D := Mor.fst
    let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
    let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let ant := (sqrtCutL ∘ Mor.pair x q) ∧ₜ (sqrtCutU ∘ Mor.pair x r)
    let hL := entailsCong (Protop.Proof.refl ant) (sqrtCutLSym x q) (andElim1 _ _)
    let hU := entailsCong (Protop.Proof.refl ant) (sqrtCutUSym x r) (andElim2 _ _)
    let hRPos := andElim1Ctx hU
    let hStep : ant ⊢ₜ (q <ᵣ r) :=
      orElimCtx hL
        (ratLtTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) hRPos))
        (let C := ant ∧ₜ ((ratZeroT ≤ᵣ q) ∧ₜ cutL x (q *ᵣ q))
         let hSqLt := realDOrdered (andElim2Ctx (andElim2 _ _)) (andElim2Ctx (entailsTrans (andElim1 _ _) hU))
         ratLtOfSqLt (andElim1Ctx (andElim2 _ _)) (ratLeOfLt (entailsTrans (andElim1 _ _) hRPos)) hSqLt)
    forallIntroValid (impIntroValid hStep))
  (by dsimp only [impIntroValid]; exact forallIntroValid_extEq _)

private def sqrtLoc :
    Valid (forallₜ (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
                    ((sqrtCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ
                     (sqrtCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)
    let x : Γ₀ ⟶ ℝ_D := Mor.fst
    let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
    let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let hOrd := entailsRefl (q <ᵣ r)
    let hStep : (q <ᵣ r) ⊢ₜ ((sqrtCutL ∘ Mor.pair x q) ∨ₜ (sqrtCutU ∘ Mor.pair x r)) :=
      orElimCtx (entailsOfValid (q <ᵣ r) (ratLeDecidable ratZeroT q))
        (let C := (q <ᵣ r) ∧ₜ (ratZeroT ≤ᵣ q)
         let hRPos := ratLtOfLeOfLt (andElim2 _ _) (andElim1 _ _)
         let hSqLt := ratSqLtOfLt (andElim2 _ _) (andElim1 _ _)
         orElimCtx (realDLocated x hSqLt)
           (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (sqrtCutLSym x q))
             (orIntro2Ctx (andIntro (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _)))))
           (orIntro2Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (sqrtCutUSym x r))
             (andIntro (entailsTrans (andElim1 _ _) hRPos) (andElim2 _ _)))))
        (let C := (q <ᵣ r) ∧ₜ (¬ₜ (ratZeroT ≤ᵣ q))
         orIntro1Ctx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (sqrtCutLSym x q))
           (orIntro1Ctx (ratNotLeToLt (andElim2 _ _)))))
    forallIntroValid (impIntroValid hStep))
  (by dsimp only [impIntroValid]; exact forallIntroValid_extEq _)

private theorem sqrtCutAxioms_isPure :
    sqrtInhL.isPure = Bool.true ∧ sqrtInhU.isPure = Bool.true ∧
    sqrtRoundL.isPure = Bool.true ∧ sqrtRoundU.isPure = Bool.true ∧
    sqrtOrd.isPure = Bool.true ∧ sqrtLoc.isPure = Bool.true := by
  have ⟨_, _⟩ := sqrtCuts_isPure
  have _ := @sqrtCutSubstHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratMaxSpec_isPure
  have _ := @realDInhabitedU_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @realDUpU_isPure; have _ := @realDDownL_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @predEqCongR_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfLtSelf_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure; have _ := @ratBetweenSqrt_isPure
  have _ := @ratLtOfSqLt_isPure; have _ := @ratSqLtOfLt_isPure; have _ := @ratLeDecidable_isPure
  have _ := @ratNotLeToLt_isPure; have _ := @ratLtIrrefl_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratMulPos_isPure; have _ := @realDOrdered_isPure; have _ := @realDLocated_isPure
  have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := @ratZeroSubst_isPure
  have _ := @existsIntroCtx_isPure; have _ := ratRingOps_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := @ratMax_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [sqrtInhL]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [sqrtInhU]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [sqrtRoundL]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [sqrtRoundU]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [sqrtOrd]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [sqrtLoc]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDSqrt : ℝ_D ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk sqrtCutL sqrtCutU sqrtInhL sqrtInhU sqrtRoundL sqrtRoundU sqrtOrd sqrtLoc)
  (by dsimp only [realDMk, compLift]; rfl)

def realDSqrtT {Γ : Ob} (x : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D := realDSqrt ∘ x

theorem realDSqrt_isPure : realDSqrt.isPure = Bool.true := by
  have ⟨_, _⟩ := sqrtCuts_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := sqrtCutAxioms_isPure
  have _ := @realDMk_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDSqrtT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} (hx : x.isPure = Bool.true) :
    (realDSqrtT x).isPure = Bool.true := by
  have _ := realDSqrt_isPure; prove_pure

def realDSqrtL_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    cutL (realDSqrtT x) q ≅ ((q <ᵣ ratZeroT) ∨ₜ ((ratZeroT ≤ᵣ q) ∧ₜ cutL x (q *ᵣ q))) :=
  realDMkCompL sqrtCutL sqrtCutU x q ⟫ sqrtCutLSym x q

def realDSqrtU_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    cutU (realDSqrtT x) r ≅ ((ratZeroT <ᵣ r) ∧ₜ cutU x (r *ᵣ r)) :=
  realDMkCompU sqrtCutL sqrtCutU x r ⟫ sqrtCutUSym x r

theorem realDSqrtCuts_isPure :
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}, x.isPure = Bool.true → q.isPure = Bool.true →
      (realDSqrtL_cong x q).isPure = Bool.true ∧ (realDSqrtU_cong x q).isPure = Bool.true) := by
  intro Γ x q hx hq
  have ⟨_, _⟩ := sqrtCuts_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := sqrtCutAxioms_isPure
  have _ := @realDMkComp_isPure; have _ := @sqrtCutSubstHelpers_isPure
  exact ⟨by prove_pure, by prove_pure⟩

-- Specification of `realDSqrt`
def realDSqrtNonneg {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) :
    θ ⊢ₜ (realDZeroT ≤d realDSqrtT x) :=
  realDLeIntro (
    let C := (θ ∘ Mor.fst) ∧ₜ cutL (realDZeroT ∘ Mor.fst) Mor.snd
    let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd; let x₁ := x ∘ Mor.fst (Y := ℚₜ)
    let hQNeg : C ⊢ₜ (q <ᵣ ratZeroT) :=
      entailsCong (Protop.Proof.refl C) (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q) ⟫
        realDOfRatL_cong ratZeroT q) (andElim2 _ _)
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (
      cutLCong (Protop.Proof.ass realDSqrt x Mor.fst) (Protop.Proof.refl q) ⟫ realDSqrtL_cong x₁ q))
      (orIntro1Ctx hQNeg))

theorem realDSqrtNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDSqrtNonneg θ x).isPure = Bool.true := by
  have ⟨hZ, _⟩ := @realDZeroOne_ofRat_isPure
  have _ := @realDArithSubst_isPure; have _ := @realDSqrtCuts_isPure
  have _ := @realDLeIntro_isPure; have _ := @realDOfRatL_cong_isPure
  have _ := @cutLCong_isPure; have _ := @predCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDSqrt_isPure
  have _ := realDZeroUniv_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDSqrtZeroOfNonpos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (x ≤d realDZeroT)) :
    θ ⊢ₜ (realDSqrtT x =ₜ realDZeroT) :=
  let hGe := realDSqrtNonneg θ x
  let hLe : θ ⊢ₜ (realDSqrtT x ≤d realDZeroT) :=
    realDLeIntro (
      let C := (θ ∘ Mor.fst) ∧ₜ cutL (realDSqrtT x ∘ Mor.fst) Mor.snd
      let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd; let x₁ := x ∘ Mor.fst (Y := ℚₜ)
      let hL := entailsCong (Protop.Proof.refl C)
        (cutLCong (Protop.Proof.ass realDSqrt x Mor.fst) (Protop.Proof.refl q) ⟫ realDSqrtL_cong x₁ q)
        (andElim2 _ _)
      let hQNeg : C ⊢ₜ (q <ᵣ ratZeroT) :=
        orElimCtx hL (andElim2 _ _)
          (let C₂ := C ∧ₜ ((ratZeroT ≤ᵣ q) ∧ₜ cutL x₁ (q *ᵣ q))
           let hQNN := andElim1Ctx (andElim2 _ _)
           let hSqNN : C₂ ⊢ₜ (ratZeroT ≤ᵣ (q *ᵣ q)) :=
             ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid C₂ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong q)))) (ratLeRefl C₂ ratZeroT))
               (ratMulLeMonoR hQNN hQNN)
           let hXLe0 : C₂ ⊢ₜ (x₁ ≤d realDZeroT) :=
             entailsCong (Protop.Proof.refl _) (realDLeCong (Protop.Proof.refl x₁) (realDZeroSubst Mor.fst))
               (entailsTrans (andElim1 _ _) (liftRealDLe hx))
           let hL0 : C₂ ⊢ₜ (q *ᵣ q <ᵣ ratZeroT) :=
             entailsCong (Protop.Proof.refl _) (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT _)
               (realDLeElim hXLe0 (andElim2Ctx (andElim2 _ _)))
           ffElimCtx (ratLtIrrefl (ratLtOfLeOfLt hSqNN hL0)) (q <ᵣ ratZeroT))
      entailsCong (Protop.Proof.refl C)
        (Protop.Proof.sym (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q) ⟫ realDOfRatL_cong ratZeroT q))
        hQNeg)
  realDLeAntisym hLe hGe

private def realDSqrtSqUniv :
    Valid ((realDZeroT (Γ := ℝ_D) ≤d Mor.id) ⇒ₜ ((realDSqrtT Mor.id *d realDSqrtT Mor.id) =ₜ Mor.id)) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : ℝ_D ⟶ ℝ_D := Mor.id
    let s₀ := realDSqrtT x₀
    let θ₀ : Pred ℝ_D := realDZeroT ≤d x₀
    -- 1) s₀² ≤d x₀
    let hNotXLtSS : θ₀ ⊢ₜ (¬ₜ (x₀ <d (s₀ *d s₀))) :=
      notIntro (realDLtElim (andElim2 _ _) (
        let Γ₁ := ℝ_D ×ₜ ℚₜ
        let C₁ := ((θ₀ ∧ₜ (x₀ <d (s₀ *d s₀))) ∘ Mor.fst) ∧ₜ (cutU (x₀ ∘ Mor.fst) Mor.snd ∧ₜ cutL ((s₀ *d s₀) ∘ Mor.fst) Mor.snd)
        let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let s₁ := s₀ ∘ Mor.fst (Y := ℚₜ); let q : Γ₁ ⟶ ℚₜ := Mor.snd
        let hExT := realDRoundedUFwd (andElim1Ctx (andElim2 _ _))
        existsElimCtx hExT (
          let Γ₂ := Γ₁ ×ₜ ℚₜ
          let C₂ := (C₁ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (q ∘ Mor.fst)) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd)
          let t : Γ₂ ⟶ ℚₜ := Mor.snd
          let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let s₂ := s₁ ∘ Mor.fst (Y := ℚₜ); let q₂ := q ∘ Mor.fst (Y := ℚₜ)
          let hXNN2 : C₂ ⊢ₜ (realDZeroT ≤d x₂) :=
            entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl _))
              (liftRealDLe (entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl x₁))
                (liftRealDLe (andElim1 _ _))))
          let hXLtT : C₂ ⊢ₜ (x₂ <d realDOfRat t) := cutUToRealDLt (andElim2Ctx (andElim2 _ _))
          let h0LtT : C₂ ⊢ₜ (ratZeroT <ᵣ t) :=
            iffValidFwd (realDOfRatLtIff ratZeroT t)
              (predCong (realDLtCong realDZero_eq_ofRat (Protop.Proof.refl _)) (realDLtOfLeOfLt hXNN2 hXLtT))
          let hExR := ratBetweenSqrt (ratLeOfLt h0LtT) (andElim1Ctx (andElim2 _ _))
          existsElimCtx hExR (
            let Γ₃ := Γ₂ ×ₜ ℚₜ
            let C₃ := (C₂ ∘ Mor.fst) ∧ₜ ((ratZeroT <ᵣ Mor.snd) ∧ₜ (((t ∘ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd)) ∧ₜ ((Mor.snd *ᵣ Mor.snd) <ᵣ (q₂ ∘ Mor.fst))))
            let r : Γ₃ ⟶ ℚₜ := Mor.snd
            let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ); let s₃ := s₂ ∘ Mor.fst (Y := ℚₜ); let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ)
            let hRPos := andElim1Ctx (andElim2 _ _)
            let hTLtRSq := andElim1Ctx (andElim2Ctx (andElim2 _ _))
            let hRSqLtQ3 := andElim2Ctx (andElim2Ctx (andElim2 _ _))
            let hCutXRR : C₃ ⊢ₜ cutU x₃ (r *ᵣ r) := realDUpU (ratLeOfLt hTLtRSq) (liftCutU (andElim2Ctx (andElim2 _ _)))
            let hCutSR : C₃ ⊢ₜ cutU (realDSqrtT x₃) r :=
              entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realDSqrtU_cong x₃ r)) (andIntro hRPos hCutXRR)
            let eqS₃ : realDSqrtT x₃ ≅ s₃ :=
              Protop.Proof.sym (Protop.Proof.ass realDSqrt x₂ Mor.fst) ⟫
              Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDSqrt x₁ Mor.fst)) Mor.fst ⟫
              Proof.compCongL (Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDSqrt x₀ Mor.fst)) Mor.fst) Mor.fst
            let hSLtR : C₃ ⊢ₜ (s₃ <d realDOfRat r) :=
              predCong (realDLtCong eqS₃ (Protop.Proof.refl _)) (cutUToRealDLt hCutSR)
            let hS3NN : C₃ ⊢ₜ (realDZeroT ≤d s₃) :=
              predCong (realDLeCong (Protop.Proof.refl _) eqS₃) (realDSqrtNonneg C₃ x₃)
            let hSSqLtRR : C₃ ⊢ₜ ((s₃ *d s₃) <d realDOfRat (r *ᵣ r)) :=
              predCong (realDLtCong (Protop.Proof.refl _) (realDOfRatMul_cong r r))
                (realDSqLtOfLt hS3NN hSLtR)
            let hRRLtQ3 : C₃ ⊢ₜ (realDOfRat (r *ᵣ r) <d realDOfRat q₃) :=
              iffValidBwd (realDOfRatLtIff (r *ᵣ r) q₃) hRSqLtQ3
            let hQ3LtSS : C₃ ⊢ₜ (realDOfRat q₃ <d (s₃ *d s₃)) :=
              let hCutL1 : C₁ ⊢ₜ cutL (s₁ *d s₁) q :=
                entailsCong (Protop.Proof.refl _) (cutLCong (realDMulSubst Mor.fst s₀ s₀) (Protop.Proof.refl q)) (andElim2Ctx (andElim2 _ _))
              let hQ1LtSS1 := cutLToRealDLt hCutL1
              let hQ2LtSS2 := entailsCong (Protop.Proof.refl _) (realDLtCong (Protop.Proof.ass realDOfRatMor q Mor.fst) (realDMulSubst Mor.fst s₁ s₁)) (liftRealDLt hQ1LtSS1)
              entailsCong (Protop.Proof.refl _) (realDLtCong (Protop.Proof.ass realDOfRatMor q₂ Mor.fst) (realDMulSubst Mor.fst s₂ s₂)) (liftRealDLt hQ2LtSS2)
            ffElimCtx (realDLtIrrefl (realDLtTrans hSSqLtRR (realDLtTrans hRRLtQ3 hQ3LtSS))) _))))
    let hSSLeX : θ₀ ⊢ₜ ((s₀ *d s₀) ≤d x₀) := realDLeOfNotLt hNotXLtSS
    -- 2) x₀ ≤d s₀²
    let hNotSSLtX : θ₀ ⊢ₜ (¬ₜ ((s₀ *d s₀) <d x₀)) :=
      notIntro (realDLtElim (andElim2 _ _) (
        let Γ₁ := ℝ_D ×ₜ ℚₜ
        let C₁ := ((θ₀ ∧ₜ ((s₀ *d s₀) <d x₀)) ∘ Mor.fst) ∧ₜ (cutU ((s₀ *d s₀) ∘ Mor.fst) Mor.snd ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
        let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ); let s₁ := s₀ ∘ Mor.fst (Y := ℚₜ); let q : Γ₁ ⟶ ℚₜ := Mor.snd
        let hCutUSS1 : C₁ ⊢ₜ cutU (s₁ *d s₁) q :=
          entailsCong (Protop.Proof.refl _) (cutUCong (realDMulSubst Mor.fst s₀ s₀) (Protop.Proof.refl q)) (andElim1Ctx (andElim2 _ _))
        let hQPos1 : C₁ ⊢ₜ (ratZeroT <ᵣ q) :=
          iffValidFwd (realDOfRatLtIff ratZeroT q)
            (predCong (realDLtCong realDZero_eq_ofRat (Protop.Proof.refl _)) (realDLtOfLeOfLt (realDSqNonneg C₁ s₁) (cutUToRealDLt hCutUSS1)))
        let hExT := realDRoundedLFwd (andElim2Ctx (andElim2 _ _))
        existsElimCtx hExT (
          let Γ₂ := Γ₁ ×ₜ ℚₜ
          let C₂ := (C₁ ∘ Mor.fst) ∧ₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x₁ ∘ Mor.fst) Mor.snd)
          let t : Γ₂ ⟶ ℚₜ := Mor.snd
          let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ); let s₂ := s₁ ∘ Mor.fst (Y := ℚₜ); let q₂ := q ∘ Mor.fst (Y := ℚₜ)
          let hQ2Pos : C₂ ⊢ₜ (ratZeroT <ᵣ q₂) :=
            entailsCong (Protop.Proof.refl _) (ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (liftRatLt hQPos1)
          let hExR := ratBetweenSqrt (ratLeOfLt hQ2Pos) (andElim1Ctx (andElim2 _ _))
          existsElimCtx hExR (
            let Γ₃ := Γ₂ ×ₜ ℚₜ
            let C₃ := (C₂ ∘ Mor.fst) ∧ₜ ((ratZeroT <ᵣ Mor.snd) ∧ₜ (((q₂ ∘ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd)) ∧ₜ ((Mor.snd *ᵣ Mor.snd) <ᵣ (t ∘ Mor.fst))))
            let r : Γ₃ ⟶ ℚₜ := Mor.snd
            let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ); let s₃ := s₂ ∘ Mor.fst (Y := ℚₜ); let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ)
            let hRPos := andElim1Ctx (andElim2 _ _)
            let hQ3LtRSq := andElim1Ctx (andElim2Ctx (andElim2 _ _))
            let hRSqLtT := andElim2Ctx (andElim2Ctx (andElim2 _ _))
            let hCutXRR : C₃ ⊢ₜ cutL x₃ (r *ᵣ r) := realDDownL (ratLeOfLt hRSqLtT) (liftCutL (andElim2Ctx (andElim2 _ _)))
            let hX3NN : C₃ ⊢ₜ (realDZeroT ≤d x₃) :=
              let h0 := andElim1 _ _
              let h1 := entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl _)) (liftRealDLe h0)
              let h2 := entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl _)) (liftRealDLe h1)
              entailsCong (Protop.Proof.refl _) (realDLeCong (realDZeroSubst Mor.fst) (Protop.Proof.refl _)) (liftRealDLe h2)
            let _ := hX3NN
            let hCutSR : C₃ ⊢ₜ cutL (realDSqrtT x₃) r :=
              entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realDSqrtL_cong x₃ r)) (orIntro2Ctx (andIntro (ratLeOfLt hRPos) hCutXRR))
            let eqS₃ : realDSqrtT x₃ ≅ s₃ :=
              Protop.Proof.sym (Protop.Proof.ass realDSqrt x₂ Mor.fst) ⟫
              Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDSqrt x₁ Mor.fst)) Mor.fst ⟫
              Proof.compCongL (Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDSqrt x₀ Mor.fst)) Mor.fst) Mor.fst
            let hRLtS : C₃ ⊢ₜ (realDOfRat r <d s₃) :=
              predCong (realDLtCong (Protop.Proof.refl _) eqS₃) (cutLToRealDLt hCutSR)
            let h0LtR : C₃ ⊢ₜ (realDZeroT ≤d realDOfRat r) :=
              predCong (realDLeCong (Protop.Proof.sym realDZero_eq_ofRat) (Protop.Proof.refl _))
                (iffValidBwd (realDOfRatLeIff ratZeroT r) (ratLeOfLt hRPos))
            let hRRLtSS : C₃ ⊢ₜ (realDOfRat (r *ᵣ r) <d (s₃ *d s₃)) :=
              predCong (realDLtCong (realDOfRatMul_cong r r) (Protop.Proof.refl _)) (realDSqLtOfLt h0LtR hRLtS)
            let hQ3LtRR : C₃ ⊢ₜ (realDOfRat q₃ <d realDOfRat (r *ᵣ r)) :=
              iffValidBwd (realDOfRatLtIff q₃ (r *ᵣ r)) hQ3LtRSq
            let hSSLtQ3 : C₃ ⊢ₜ ((s₃ *d s₃) <d realDOfRat q₃) :=
              let hSS1LtQ1 := cutUToRealDLt hCutUSS1
              let hSS2LtQ2 := entailsCong (Protop.Proof.refl _) (realDLtCong (realDMulSubst Mor.fst s₁ s₁) (Protop.Proof.ass realDOfRatMor q Mor.fst)) (liftRealDLt hSS1LtQ1)
              entailsCong (Protop.Proof.refl _) (realDLtCong (realDMulSubst Mor.fst s₂ s₂) (Protop.Proof.ass realDOfRatMor q₂ Mor.fst)) (liftRealDLt hSS2LtQ2)
            ffElimCtx (realDLtIrrefl (realDLtTrans hQ3LtRR (realDLtTrans hRRLtSS hSSLtQ3))) _))))
    let hXLeSS : θ₀ ⊢ₜ (x₀ ≤d (s₀ *d s₀)) := realDLeOfNotLt hNotSSLtX
    impIntroValid (realDLeAntisym hSSLeX hXLeSS))
  (by dsimp only [impIntroValid]; exact impIntroValid_extEq _)

private theorem realDSqrtSqUniv_isPure : realDSqrtSqUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realDArithSubst_isPure
  have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure
  have ⟨_, _, _, _⟩ := @realDLtCutHelpers_isPure
  have _ := @realDSqrtCuts_isPure; have _ := @realDOfRatMul_cong_isPure
  have _ := @realDLtElim_isPure; have _ := @realDRoundedUFwd_isPure; have _ := @realDRoundedLFwd_isPure
  have _ := @realDOfRatLtIff_isPure; have _ := @realDOfRatLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realDLtOfLeOfLt_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratBetweenSqrt_isPure
  have _ := @realDUpU_isPure; have _ := @realDDownL_isPure; have ⟨_, _⟩ := @realDSqMono_isPure
  have _ := @realDSqrtNonneg_isPure; have _ := @realDLeIntro_isPure
  have _ := @realDSqNonneg_isPure; have _ := @realDLtIrrefl_isPure; have _ := @realDLtTrans_isPure
  have _ := @realDLeOfNotLt_isPure; have _ := @realDLeAntisym_isPure; have _ := @predCong_isPure
  have _ := @cutLCong_isPure; have _ := @cutUCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDSqrt_isPure; have _ := realDMul_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLtOp_isPure; have _ := realDLeOp_isPure; have _ := realDZeroUniv_isPure
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDSqrtSqUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDSqrtSq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) :
    θ ⊢ₜ ((realDSqrtT x *d realDSqrtT x) =ₜ x) :=
  let eqImp := impSubst x _ _ ⟫ impCong
    (realDLeSubst x realDZeroT Mor.id ⟫ realDLeCong (realDZeroSubst x) (Protop.Proof.leftId x))
    (eqSubstMap x (realDSqrtT Mor.id *d realDSqrtT Mor.id) Mor.id ⟫
     eqCongTerm (realDMulSubst x _ _ ⟫ binCong realDMul (Protop.Proof.ass realDSqrt Mor.id x ⟫ Proof.compCongR realDSqrt (Protop.Proof.leftId x))
       (Protop.Proof.ass realDSqrt Mor.id x ⟫ Proof.compCongR realDSqrt (Protop.Proof.leftId x))) (Protop.Proof.leftId x))
  impElim (entailsOfValid θ (validCong eqImp (validSubst x realDSqrtSqUniv))) hx

def realDSqrtPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT <d x)) :
    θ ⊢ₜ (realDZeroT <d realDSqrtT x) :=
  let hSqPos : θ ⊢ₜ (realDZeroT <d (realDSqrtT x *d realDSqrtT x)) :=
    predEqCongR realDLtOp realDZeroT (eqSymm (realDSqrtSq (realDLeOfLt hx))) hx
  let hApart := iffValidFwd (realDSqPosIffApartZero (realDSqrtT x)) hSqPos
  orElimCtx hApart
    (ffElimCtx (realDLtIrrefl (realDLtOfLeOfLt (entailsTrans (andElim1 _ _) (realDSqrtNonneg θ x)) (andElim2 _ _))) _)
    (andElim2 _ _)

def realDSqrtUnique {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hy : θ ⊢ₜ (realDZeroT ≤d y)) (hsq : θ ⊢ₜ ((y *d y) =ₜ x)) :
    θ ⊢ₜ (y =ₜ realDSqrtT x) :=
  let hx : θ ⊢ₜ (realDZeroT ≤d x) := predEqCongR realDLeOp realDZeroT hsq (realDSqNonneg θ y)
  let hEqSq : θ ⊢ₜ ((y *d y) =ₜ (realDSqrtT x *d realDSqrtT x)) := eqTrans hsq (eqSymm (realDSqrtSq hx))
  let hSNN := realDSqrtNonneg θ x
  let h1 := realDLeOfSqLe hy hSNN (predEqCongR realDLeOp (y *d y) hEqSq (realDLeRefl θ (y *d y)))
  let h2 := realDLeOfSqLe hSNN hy (predEqCongR realDLeOp (realDSqrtT x *d realDSqrtT x) (eqSymm hEqSq) (realDLeRefl θ _))
  realDLeAntisym h1 h2

def realDSqrtMono {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x ≤d y)) :
    θ ⊢ₜ (realDSqrtT x ≤d realDSqrtT y) :=
  realDLeIntro (
    let C := (θ ∘ Mor.fst) ∧ₜ cutL (realDSqrtT x ∘ Mor.fst) Mor.snd
    let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let x₁ := x ∘ Mor.fst (Y := ℚₜ); let y₁ := y ∘ Mor.fst (Y := ℚₜ)
    let hUnf := entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.ass realDSqrt x Mor.fst) (Protop.Proof.refl q) ⟫ realDSqrtL_cong x₁ q) (andElim2 _ _)
    let hTarget := orElimCtx hUnf (orIntro1Ctx (andElim2 _ _))
      (orIntro2Ctx (andIntro (andElim1Ctx (andElim2 _ _)) (realDLeElim (entailsTrans (andElim1 _ _) (liftRealDLe h)) (andElim2Ctx (andElim2 _ _)))))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cutLCong (Protop.Proof.ass realDSqrt y Mor.fst) (Protop.Proof.refl q) ⟫ realDSqrtL_cong y₁ q)) hTarget)

def realDSqrtMul {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) (hy : θ ⊢ₜ (realDZeroT ≤d y)) :
    θ ⊢ₜ (realDSqrtT (x *d y) =ₜ (realDSqrtT x *d realDSqrtT y)) :=
  let sx := realDSqrtT x; let sy := realDSqrtT y
  let hNN := realDMulNonneg (realDSqrtNonneg θ x) (realDSqrtNonneg θ y)
  let hSq : θ ⊢ₜ (((sx *d sy) *d (sx *d sy)) =ₜ (x *d y)) :=
    eqTrans (entailsOfValid θ (eqOfProof (realDPoly2 sx sy
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
      (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl)))
      (eqBinCong realDMul (realDSqrtSq hx) (realDSqrtSq hy))
  eqSymm (realDSqrtUnique hNN hSq)

def realDSqrtSqSelf {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hx : θ ⊢ₜ (realDZeroT ≤d x)) :
    θ ⊢ₜ (realDSqrtT (x *d x) =ₜ x) :=
  eqSymm (realDSqrtUnique hx (eqReflEntails θ (x *d x)))

theorem realDSqrtLaws_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_D), θ.isPure = Bool.true → x.isPure = Bool.true →
      (realDSqrtNonneg θ x).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (x ≤d realDZeroT)},
      hx.isPure = Bool.true → (realDSqrtZeroOfNonpos hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (realDZeroT ≤d x)},
      hx.isPure = Bool.true → (realDSqrtSq hx).isPure = Bool.true ∧ (realDSqrtSqSelf hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (realDZeroT <d x)},
      hx.isPure = Bool.true → (realDSqrtPos hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {hy : θ ⊢ₜ (realDZeroT ≤d y)} {hsq : θ ⊢ₜ ((y *d y) =ₜ x)},
      hy.isPure = Bool.true → hsq.isPure = Bool.true → (realDSqrtUnique hy hsq).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {h : θ ⊢ₜ (x ≤d y)},
      h.isPure = Bool.true → (realDSqrtMono h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {hx : θ ⊢ₜ (realDZeroT ≤d x)} {hy : θ ⊢ₜ (realDZeroT ≤d y)},
      hx.isPure = Bool.true → hy.isPure = Bool.true → (realDSqrtMul hx hy).isPure = Bool.true) := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure; have ⟨_, _⟩ := @realDArithSubst_isPure
  have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure; have _ := @realDSqrtCuts_isPure
  have _ := realDSqrtSqUniv_isPure; have ⟨_, _⟩ := @realDRootCmp_isPure
  have _ := @realDLeIntro_isPure; have _ := @realDLeElim_isPure; have _ := @realDLeAntisym_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @ratLtIrrefl_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @realDLeOfLt_isPure; have _ := @realDLtOfLeOfLt_isPure
  have _ := @realDLtIrrefl_isPure; have _ := @realDSqPosIffApartZero_isPure; have _ := @iffValidFwd_isPure
  have _ := @realDSqNonneg_isPure; have _ := @realDLeRefl_isPure; have _ := @realDMulNonneg_isPure
  have _ := @realDPoly2_isPure; have _ := ratRingOps_isPure; have _ := realDRingOps_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure; have _ := @cutLCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDSqrt_isPure
  have _ := realDMul_isPure; have _ := realDOfRatMor_isPure; have _ := realDZeroUniv_isPure
  have _ := realDLeOp_isPure; have _ := realDLtOp_isPure
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ θ x hθ hx; prove_pure
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ θ x hx hhx; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ θ x y hy hsq h1 h2; prove_pure
  · intro Γ θ x y h hh; prove_pure
  · intro Γ θ x y hx hy h1 h2; prove_pure

-- ============================================================
-- 3. Pure Cauchy Square Root, Dedekind Correspondence & ℝ_C Transfers
-- ============================================================

-- 3A. Rational continuity helpers for `ratSqrtApprox`

private def ratMaxDiffLeOne {Γ : Ob} {θ : Pred Γ} {p q d : Γ ⟶ ℚₜ}
    (hd : θ ⊢ₜ (ratZeroT ≤ᵣ d)) (hpq : θ ⊢ₜ (p ≤ᵣ (q +ᵣ d))) :
    θ ⊢ₜ (ratMax ratZeroT p ≤ᵣ (ratMax ratZeroT q +ᵣ d)) :=
  let h0 : θ ⊢ₜ (ratZeroT ≤ᵣ (ratMax ratZeroT q +ᵣ d)) :=
    ratLeTrans
      (predCong (ratLeCong (Protop.Proof.refl ratZeroT) (Protop.Proof.sym (ratAddZeroL_cong d))) hd)
      (ratAddLeMonoL (ratMaxLeL θ ratZeroT q) d)
  let hP : θ ⊢ₜ (p ≤ᵣ (ratMax ratZeroT q +ᵣ d)) :=
    ratLeTrans hpq (ratAddLeMonoL (ratMaxLeR θ ratZeroT q) d)
  ratMaxLub h0 hP

private theorem ratMaxDiffLeOne_isPure {Γ : Ob} {θ : Pred Γ} {p q d : Γ ⟶ ℚₜ}
    {hd : θ ⊢ₜ (ratZeroT ≤ᵣ d)} {hpq : θ ⊢ₜ (p ≤ᵣ (q +ᵣ d))}
    (h1 : hd.isPure = Bool.true) (h2 : hpq.isPure = Bool.true) :
    (ratMaxDiffLeOne hd hpq).isPure = Bool.true := by
  have _ := @ratLeTrans_isPure; have _ := @ratMaxLub_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := @ratMax_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratMaxAbsDiffLe {Γ : Ob} (θ : Pred Γ) (p q : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (ratAbsT (ratMax ratZeroT p -ᵣ ratMax ratZeroT q) ≤ᵣ ratAbsT (p -ᵣ q)) :=
  let d := ratAbsT (p -ᵣ q)
  let hd : θ ⊢ₜ (ratZeroT ≤ᵣ d) := ratAbsNonneg θ (p -ᵣ q)
  let hDiff := iffValidFwd (ratAbsSubLeIff p q d) (ratLeRefl θ d)
  let h1 := ratMaxDiffLeOne hd (andElim1Ctx hDiff)
  let h2 := ratMaxDiffLeOne hd (andElim2Ctx hDiff)
  iffValidBwd (ratAbsSubLeIff (ratMax ratZeroT p) (ratMax ratZeroT q) d) (andIntro h1 h2)

private theorem ratMaxAbsDiffLe_isPure {Γ : Ob} {θ : Pred Γ} {p q : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (ratMaxAbsDiffLe θ p q).isPure = Bool.true := by
  have _ := hθ; have _ := hp; have _ := hq
  have _ := @ratAbsNonneg_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @ratLeRefl_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @ratMaxDiffLeOne_isPure
  have _ := @ratMax_isPure; have _ := ratZeroUniv_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

private def ratSqrtApproxOneSideOfLe {Γ : Ob} {θ : Pred Γ} {p q δ : Γ ⟶ ℚₜ} {k m : Γ ⟶ Ob.nat}
    (hδ : θ ⊢ₜ (ratZeroT ≤ᵣ δ)) (hle : θ ⊢ₜ (p ≤ᵣ (q +ᵣ (δ *ᵣ δ)))) :
    θ ⊢ₜ (ratSqrtApprox p k ≤ᵣ (ratSqrtApprox q m +ᵣ (δ +ᵣ ratPow2InvT m))) :=
  let a := ratSqrtApprox p k
  let b := ratSqrtApprox q m
  let em := ratPow2InvT m
  let pm := ratMax ratZeroT p
  let qm := ratMax ratZeroT q
  let hδ2NN : θ ⊢ₜ (ratZeroT ≤ᵣ (δ *ᵣ δ)) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong δ)))) (ratLeRefl θ ratZeroT))
      (ratMulLeMonoR hδ hδ)
  let hPmLe : θ ⊢ₜ (pm ≤ᵣ (qm +ᵣ (δ *ᵣ δ))) := ratMaxDiffLeOne hδ2NN hle
  let hA2LePm := andElim1Ctx (ratSqrtApproxBounds θ p k)
  let hQmLt := andElim2Ctx (ratSqrtApproxBounds θ q m)
  let hBNN := ratSqrtApproxNonneg θ q m
  let hEmNN := ratLeOfLt (ratPow2InvPos θ m)
  let hBEmNN : θ ⊢ₜ (ratZeroT ≤ᵣ (b +ᵣ em)) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono hBNN hEmNN)
  let hCrossNN : θ ⊢ₜ (ratZeroT ≤ᵣ ((b +ᵣ em) *ᵣ δ)) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong δ)))) (ratLeRefl θ ratZeroT))
      (ratMulLeMonoR hBEmNN hδ)
  let hTwoCrossNN : θ ⊢ₜ (ratZeroT ≤ᵣ (((b +ᵣ em) *ᵣ δ) +ᵣ ((b +ᵣ em) *ᵣ δ))) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono hCrossNN hCrossNN)
  let base := ((b +ᵣ em) *ᵣ (b +ᵣ em)) +ᵣ (δ *ᵣ δ)
  let rhs := b +ᵣ (δ +ᵣ em)
  let pExpand : (base +ᵣ (((b +ᵣ em) *ᵣ δ) +ᵣ ((b +ᵣ em) *ᵣ δ))) ≅ (rhs *ᵣ rhs) :=
    ratPoly3 b em δ
      (.add (.add (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.mul (.atom 2) (.atom 2)))
            (.add (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) (.mul (.add (.atom 0) (.atom 1)) (.atom 2))))
      (.mul (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 0) (.add (.atom 2) (.atom 1)))) rfl
  let hBaseLeSq : θ ⊢ₜ (base ≤ᵣ (rhs *ᵣ rhs)) :=
    predCong (ratLeCong (ratAddZeroR_cong base) pExpand)
      (ratAddLeMono (ratLeRefl θ base) hTwoCrossNN)
  let hQmDeltaLtBase : θ ⊢ₜ ((qm +ᵣ (δ *ᵣ δ)) <ᵣ base) :=
    predCong (ratLtCong (ratAddComm_cong (δ *ᵣ δ) qm) (ratAddComm_cong (δ *ᵣ δ) ((b +ᵣ em) *ᵣ (b +ᵣ em))))
      (ratAddLtMonoR (δ *ᵣ δ) hQmLt)
  let hSqLt : θ ⊢ₜ ((a *ᵣ a) <ᵣ (rhs *ᵣ rhs)) :=
    ratLtOfLeOfLt hA2LePm (ratLtOfLeOfLt hPmLe (ratLtOfLtOfLe hQmDeltaLtBase hBaseLeSq))
  let hRhsNN : θ ⊢ₜ (ratZeroT ≤ᵣ rhs) :=
    predCong (ratLeCong (Protop.Proof.refl ratZeroT) (ratPoly3 b em δ (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 2) (.atom 1))) rfl))
      (ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
        (ratAddLeMono hBEmNN hδ))
  ratLeOfLt (ratLtOfSqLt (ratSqrtApproxNonneg θ p k) hRhsNN hSqLt)

private theorem ratSqrtApproxOneSideOfLe_isPure
    {Γ : Ob} {θ : Pred Γ} {p q δ : Γ ⟶ ℚₜ} {k m : Γ ⟶ Ob.nat}
    {hδ : θ ⊢ₜ (ratZeroT ≤ᵣ δ)} {hle : θ ⊢ₜ (p ≤ᵣ (q +ᵣ (δ *ᵣ δ)))}
    (h1 : hδ.isPure = Bool.true) (h2 : hle.isPure = Bool.true)
    (hk : k.isPure = Bool.true) (hm : m.isPure = Bool.true) :
    (ratSqrtApproxOneSideOfLe (k := k) (m := m) hδ hle).isPure = Bool.true := by
  have _ := hk; have _ := hm
  have _ := @ratMaxDiffLeOne_isPure; have _ := @ratSqrtApproxBounds_isPure; have _ := @ratSqrtApproxNonneg_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfSqLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rAddComm_cong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratPow2Inv_isPure; have _ := ratSqrtApproxMor_isPure
  have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  prove_pure

-- 3B. Pure Cauchy sequence `realCSqrtSeq` & quotient lift `realCSqrt`

private theorem ratSqrtApproxMor_shape : ratSqrtApproxMor.shape = .other :=
  Mor.delayOther_shape _ _

def realCSqrtTermMor : (CauchySeq ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratSqrtApprox (cauchyAt Mor.fst (natSucT (natSucT (Mor.snd +ₙ Mor.snd)))) (natSucT Mor.snd))
  (by dsimp only [ratSqrtApprox]; exact Mor.comp_shape_other _ _ ratSqrtApproxMor_shape)

def realCSqrtTerm {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  realCSqrtTermMor ∘ Mor.pair s n

theorem realCSqrtTermMor_isPure : realCSqrtTermMor.isPure = Bool.true := by
  have ⟨hApp, _, _⟩ := @ratSqrtApprox_helpers_isPure
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure
  prove_pure

theorem realCSqrtTerm_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtTerm s n).isPure = Bool.true := by
  have _ := realCSqrtTermMor_isPure; prove_pure

private def realCSqrtTermSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    (realCSqrtTerm s n ∘ σ) ≅ realCSqrtTerm (s ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass realCSqrtTermMor (Mor.pair s n) σ ⟫ Proof.compCongR realCSqrtTermMor (Protop.Proof.pairComp s n σ)

private def realCSqrtTermCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : realCSqrtTerm s₁ n₁ ≅ realCSqrtTerm s₂ n₂ :=
  Proof.compCongR realCSqrtTermMor (Protop.Proof.pairCong hs hn)

private def realCSqrtTermAsApprox {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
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

private theorem realCSqrtTermHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → s.isPure = Bool.true → n.isPure = Bool.true →
      (realCSqrtTermSubst σ s n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} {n₁ n₂ : Γ ⟶ Ob.nat} {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂},
      hs.isPure = Bool.true → hn.isPure = Bool.true → (realCSqrtTermCong hs hn).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat},
      s.isPure = Bool.true → n.isPure = Bool.true → (realCSqrtTermAsApprox s n).isPure = Bool.true) := by
  have _ := realCSqrtTermMor_isPure; have ⟨_, hSub, hCong⟩ := @ratSqrtApprox_helpers_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  exact ⟨fun _ _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ _ => by prove_pure⟩

private def realCSqrtModSqDiff {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s (natSucT (natSucT (m +ₙ m))) -ᵣ cauchyAt s (natSucT (natSucT (n +ₙ n)))) ≤ᵣ
          ((ratPow2InvT (natSucT m) +ᵣ ratPow2InvT (natSucT n)) *ᵣ (ratPow2InvT (natSucT m) +ᵣ ratPow2InvT (natSucT n)))) :=
  let km := natSucT m; let kn := natSucT n
  let m' := natSucT (natSucT (m +ₙ m)); let n' := natSucT (natSucT (n +ₙ n))
  let em := ratPow2InvT km; let en := ratPow2InvT kn
  let eqEmSq : (em *ᵣ em) ≅ ratPow2InvT m' :=
    ratPow2InvAdd_cong km km ⟫
    ratPow2InvCong (natPoly1 m (.add (.suc (.atom 0)) (.suc (.atom 0))) (.suc (.suc (.add (.atom 0) (.atom 0)))) rfl)
  let eqEnSq : (en *ᵣ en) ≅ ratPow2InvT n' :=
    ratPow2InvAdd_cong kn kn ⟫
    ratPow2InvCong (natPoly1 n (.add (.suc (.atom 0)) (.suc (.atom 0))) (.suc (.suc (.add (.atom 0) (.atom 0)))) rfl)
  let δ := em +ᵣ en
  let hEmNN := ratLeOfLt (ratPow2InvPos θ km); let hEnNN := ratLeOfLt (ratPow2InvPos θ kn)
  let hEmEnNN : θ ⊢ₜ (ratZeroT ≤ᵣ (em *ᵣ en)) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulZeroL_cong en)))) (ratLeRefl θ ratZeroT))
      (ratMulLeMonoR hEmNN hEnNN)
  let hTwoEmEnNN : θ ⊢ₜ (ratZeroT ≤ᵣ ((em *ᵣ en) +ᵣ (em *ᵣ en))) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono hEmEnNN hEmEnNN)
  let pSumSq : (((em *ᵣ em) +ᵣ (en *ᵣ en)) +ᵣ ((em *ᵣ en) +ᵣ (em *ᵣ en))) ≅ (δ *ᵣ δ) :=
    ratPoly2 em en
      (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))))
      (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) rfl
  let hSumLeDelta2 : θ ⊢ₜ ((ratPow2InvT m' +ᵣ ratPow2InvT n') ≤ᵣ (δ *ᵣ δ)) :=
    predCong (ratLeCong (ratAddZeroR_cong ((em *ᵣ em) +ᵣ (en *ᵣ en)) ⟫ binCong ratAdd eqEmSq eqEnSq) pSumSq)
      (ratAddLeMono (ratLeRefl θ ((em *ᵣ em) +ᵣ (en *ᵣ en))) hTwoEmEnNN)
  ratLeTrans (cauchyModulus θ s m' n') hSumLeDelta2

private theorem realCSqrtModSqDiff_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {m n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtModSqDiff θ s m n).isPure = Bool.true := by
  have _ := @cauchyModulus_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @natPoly1_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratAddLeMono_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def realCSqrtModBound {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (ratSqrtApprox (cauchyAt s (natSucT (natSucT (m +ₙ m)))) (natSucT m) -ᵣ
                   ratSqrtApprox (cauchyAt s (natSucT (natSucT (n +ₙ n)))) (natSucT n)) ≤ᵣ
          (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
  let km := natSucT m; let kn := natSucT n
  let em := ratPow2InvT km; let en := ratPow2InvT kn
  let δ := em +ᵣ en
  let sm' := cauchyAt s (natSucT (natSucT (m +ₙ m))); let sn' := cauchyAt s (natSucT (natSucT (n +ₙ n)))
  let a := ratSqrtApprox sm' km; let b := ratSqrtApprox sn' kn
  let hDeltaNN : θ ⊢ₜ (ratZeroT ≤ᵣ δ) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono (ratLeOfLt (ratPow2InvPos θ km)) (ratLeOfLt (ratPow2InvPos θ kn)))
  let hLePairs := iffValidFwd (ratAbsSubLeIff sm' sn' (δ *ᵣ δ)) (realCSqrtModSqDiff θ s m n)
  let hAB := ratSqrtApproxOneSideOfLe (k := km) (m := kn) hDeltaNN (andElim1Ctx hLePairs)
  let hBA := ratSqrtApproxOneSideOfLe (k := kn) (m := km) hDeltaNN (andElim2Ctx hLePairs)
  let eqSumR1 : (δ +ᵣ en) ≅ (em +ᵣ ratPow2InvT n) :=
    ratPoly3 em en en (.add (.add (.atom 0) (.atom 1)) (.atom 1)) (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
    binCong ratAdd (Protop.Proof.refl em) (ratPow2InvHalf_cong n)
  let eqSumR2 : (δ +ᵣ em) ≅ (ratPow2InvT m +ᵣ en) :=
    ratPoly3 em en em (.add (.add (.atom 0) (.atom 1)) (.atom 0)) (.add (.add (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
    binCong ratAdd (ratPow2InvHalf_cong m) (Protop.Proof.refl en)
  let hAB' := ratLeTrans (predCong (ratLeCong (Protop.Proof.refl a) (binCong ratAdd (Protop.Proof.refl b) eqSumR1)) hAB)
    (ratAddLeMonoR b (ratAddLeMono (ratPow2InvAnti (natLeSelfSuc θ m)) (ratLeRefl θ _)))
  let hBA' := ratLeTrans (predCong (ratLeCong (Protop.Proof.refl b) (binCong ratAdd (Protop.Proof.refl a) eqSumR2)) hBA)
    (ratAddLeMonoR a (ratAddLeMono (ratLeRefl θ _) (ratPow2InvAnti (natLeSelfSuc θ n))))
  iffValidBwd (ratAbsSubLeIff a b (ratPow2InvT m +ᵣ ratPow2InvT n)) (andIntro hAB' hBA')

private theorem realCSqrtModBound_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {m n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtModBound θ s m n).isPure = Bool.true := by
  have _ := @realCSqrtModSqDiff_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @ratSqrtApproxOneSideOfLe_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure; have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratSqrtApproxMor_isPure
  prove_pure

private def realCSqrtCauchyValid : Valid (isCauchyPred ∘ Mor.curry realCSqrtTermMor) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := (CauchySeq ×ₜ Ob.nat) ×ₜ Ob.nat
    let s : Γ₀ ⟶ CauchySeq := Mor.fst ∘ Mor.fst
    let m : Γ₀ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let n : Γ₀ ⟶ Ob.nat := Mor.snd
    let eqTerm1 := realCSqrtTermAsApprox s m
    let eqTerm2 := realCSqrtTermAsApprox s n
    let hFinal := predCong
      (ratLeCong (Proof.compCongR ratAbs (binCong ratAdd (Protop.Proof.sym eqTerm1) (Proof.compCongR ratNeg (Protop.Proof.sym eqTerm2)))) (Protop.Proof.refl _))
      (realCSqrtModBound (tt (Γ := Γ₀)) s m n)
    cauchyLiftValid realCSqrtTermMor (validOfTtEntails hFinal))
  (by dsimp only [cauchyLiftValid]; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private theorem realCSqrtCauchyValid_isPure : realCSqrtCauchyValid.isPure = Bool.true := by
  have _ := @cauchyLiftValid_isPure; have _ := @validOfTtEntails_isPure
  have _ := @realCSqrtTermHelpers_isPure; have _ := @realCSqrtModBound_isPure
  have _ := @predCong_isPure; have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  have _ := realCSqrtTermMor_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratSqrtApproxMor_isPure
  dsimp only [realCSqrtCauchyValid]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCSqrtSeq : CauchySeq ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift realCSqrtTermMor realCSqrtCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

theorem realCSqrtSeq_isPure : realCSqrtSeq.isPure = Bool.true := by
  have _ := @cauchyLift_isPure; have _ := realCSqrtTermMor_isPure; have _ := realCSqrtCauchyValid_isPure
  prove_pure

def realCSqrtSeqAt_cong {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCSqrtSeq ∘ s) n ≅ realCSqrtTerm s n :=
  cauchyLiftAtComp realCSqrtTermMor realCSqrtCauchyValid s n

theorem realCSqrtSeqAt_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtSeqAt_cong s n).isPure = Bool.true := by
  have _ := hs; have _ := hn
  have _ := @cauchyLiftAtComp_isPure; have _ := realCSqrtTermMor_isPure; have _ := realCSqrtCauchyValid_isPure
  prove_pure

private def realCSqrtRaw : CauchySeq ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ realCSqrtSeq)
  (Mor.comp_shape_other _ _ (by dsimp only [realCProj]; exact Mor.delayOther_shape _ _))

private theorem realCSqrtRaw_isPure : realCSqrtRaw.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCSqrtSeq_isPure; prove_pure

private theorem realCSound_extEq {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) :
    (realCSound h).extEq = false := by
  dsimp only [realCSound]
  exact entailsCong_extEq_of_h _ _ _
    (entailsTrans_extEq_of_h2 _ _
      (entailsSubst_extEq _ _ (by dsimp only [quotSound, eqCancelMono]; exact validCong_extEq_of_h _ _ (eqOfProof_extEq _))))

private def realCSqrtRespSqDiff {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (hRel : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s (natSucT (natSucT (n +ₙ n))) -ᵣ cauchyAt t (natSucT (natSucT (n +ₙ n)))) ≤ᵣ
          (ratPow2InvT n *ᵣ ratPow2InvT n)) :=
  let kn := natSucT n; let n' := natSucT (natSucT (n +ₙ n))
  let en := ratPow2InvT kn; let en' := ratPow2InvT n'; let δ := ratPow2InvT n
  let hEqEnSq : (en *ᵣ en) ≅ en' :=
    ratPow2InvAdd_cong kn kn ⟫
    ratPow2InvCong (natPoly1 n (.add (.suc (.atom 0)) (.suc (.atom 0))) (.suc (.suc (.add (.atom 0) (.atom 0)))) rfl)
  let hEqDelta : δ ≅ (en +ᵣ en) := Protop.Proof.sym (ratPow2InvHalf_cong n)
  let hEn2NN := ratLeOfLt (ratMulPos (ratPow2InvPos θ kn) (ratPow2InvPos θ kn))
  let hTwoEn2NN : θ ⊢ₜ (ratZeroT ≤ᵣ ((en *ᵣ en) +ᵣ (en *ᵣ en))) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono hEn2NN hEn2NN)
  let p4Sq : (((en *ᵣ en) +ᵣ (en *ᵣ en)) +ᵣ ((en *ᵣ en) +ᵣ (en *ᵣ en))) ≅ (δ *ᵣ δ) :=
    ratPoly1 en (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0)))
                      (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0))))
      (.mul (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
    binCong ratMul (Protop.Proof.sym hEqDelta) (Protop.Proof.sym hEqDelta)
  let hBoundLeD2 : θ ⊢ₜ ((en' +ᵣ en') ≤ᵣ (δ *ᵣ δ)) :=
    predCong (ratLeCong (ratAddZeroR_cong ((en *ᵣ en) +ᵣ (en *ᵣ en)) ⟫ binCong ratAdd hEqEnSq hEqEnSq) p4Sq)
      (ratAddLeMono (ratLeRefl θ _) hTwoEn2NN)
  ratLeTrans (cauchyRelElim hRel n') hBoundLeD2

private theorem realCSqrtRespSqDiff_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {hRel : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)} {n : Γ ⟶ Ob.nat}
    (hh : hRel.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtRespSqDiff hRel n).isPure = Bool.true := by
  have _ := hh; have _ := hn
  have _ := @cauchyRelElim_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @natPoly1_isPure
  have _ := @ratMulPos_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddLeMono_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := cauchySeq_isPure; have _ := cauchyRel_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def realCSqrtRespBound {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (hRel : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (ratSqrtApprox (cauchyAt s (natSucT (natSucT (n +ₙ n)))) (natSucT n) -ᵣ
                   ratSqrtApprox (cauchyAt t (natSucT (natSucT (n +ₙ n)))) (natSucT n)) ≤ᵣ
          (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
  let kn := natSucT n; let n' := natSucT (natSucT (n +ₙ n))
  let sn' := cauchyAt s n'; let tn' := cauchyAt t n'
  let en := ratPow2InvT kn; let δ := ratPow2InvT n
  let a := ratSqrtApprox sn' kn; let b := ratSqrtApprox tn' kn
  let hPairs := iffValidFwd (ratAbsSubLeIff sn' tn' (δ *ᵣ δ)) (realCSqrtRespSqDiff hRel n)
  let hDeltaNN := ratLeOfLt (ratPow2InvPos θ n)
  let hAB := ratSqrtApproxOneSideOfLe (k := kn) (m := kn) hDeltaNN (andElim1Ctx hPairs)
  let hBA := ratSqrtApproxOneSideOfLe (k := kn) (m := kn) hDeltaNN (andElim2Ctx hPairs)
  let hEnLeDelta : θ ⊢ₜ (en ≤ᵣ δ) := ratPow2InvAnti (natLeSelfSuc θ n)
  let hAB' := ratLeTrans hAB (ratAddLeMonoR b (ratAddLeMono (ratLeRefl θ δ) hEnLeDelta))
  let hBA' := ratLeTrans hBA (ratAddLeMonoR a (ratAddLeMono (ratLeRefl θ δ) hEnLeDelta))
  iffValidBwd (ratAbsSubLeIff a b (δ +ᵣ δ)) (andIntro hAB' hBA')

private theorem realCSqrtRespBound_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {hRel : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)} {n : Γ ⟶ Ob.nat}
    (hh : hRel.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCSqrtRespBound hRel n).isPure = Bool.true := by
  have _ := hh; have _ := hn
  have _ := @realCSqrtRespSqDiff_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @ratSqrtApproxOneSideOfLe_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratSqrtApproxMor_isPure
  prove_pure

private def realCSqrtResp : cauchyEquiv.rel ⊢ₜ ((realCSqrtRaw ∘ Mor.fst) =ₜ (realCSqrtRaw ∘ Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := CauchySeq ×ₜ CauchySeq
    let rel₀ : Pred Γ₀ := cauchyEquiv.rel
    let s₀ : Γ₀ ⟶ CauchySeq := Mor.fst; let t₀ : Γ₀ ⟶ CauchySeq := Mor.snd
    let s₁ := s₀ ∘ Mor.fst (Y := Ob.nat); let t₁ := t₀ ∘ Mor.fst (Y := Ob.nat)
    let n : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let θ₁ := rel₀ ∘ Mor.fst (Y := Ob.nat)
    let hRel₁ : θ₁ ⊢ₜ (cauchyRel ∘ Mor.pair s₁ t₁) :=
      entailsCong (Protop.Proof.refl θ₁)
        (Proof.compCongL (Protop.Proof.sym (Proof.compCongR cauchyRel Proof.pairEta ⟫ Protop.Proof.rightId cauchyRel)) Mor.fst ⟫
         Protop.Proof.ass cauchyRel (Mor.pair s₀ t₀) Mor.fst ⟫
         Proof.compCongR cauchyRel (Protop.Proof.pairComp s₀ t₀ Mor.fst))
        (entailsRefl θ₁)
    let eqA := realCSqrtSeqAt_cong s₁ n ⟫ realCSqrtTermAsApprox s₁ n
    let eqB := realCSqrtSeqAt_cong t₁ n ⟫ realCSqrtTermAsApprox t₁ n
    let hBody := predCong
      (ratLeCong (Proof.compCongR ratAbs (binCong ratAdd (Protop.Proof.sym eqA) (Proof.compCongR ratNeg (Protop.Proof.sym eqB)))) (Protop.Proof.refl _))
      (realCSqrtRespBound hRel₁ n)
    let hRelOut := cauchyRelIntro (entailsCong (Protop.Proof.refl θ₁)
      (ratLeCong (Proof.compCongR ratAbs (binCong ratAdd
        (cauchyAtCong (Protop.Proof.sym (Protop.Proof.ass realCSqrtSeq s₀ Mor.fst)) (Protop.Proof.refl n))
        (Proof.compCongR ratNeg (cauchyAtCong (Protop.Proof.sym (Protop.Proof.ass realCSqrtSeq t₀ Mor.fst)) (Protop.Proof.refl n)))))
        (Protop.Proof.refl _)) hBody)
    entailsCong (Protop.Proof.refl rel₀)
      (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass realCProj realCSqrtSeq s₀)) (Protop.Proof.sym (Protop.Proof.ass realCProj realCSqrtSeq t₀)))
      (realCSound hRelOut))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (realCSound_extEq _))

private theorem realCSqrtResp_isPure : realCSqrtResp.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCSqrtRaw_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure
  have _ := @realCSqrtSeqAt_cong_isPure; have _ := @realCSqrtTermHelpers_isPure; have _ := @realCSqrtRespBound_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @predCong_isPure; have _ := @cauchyAtCong_isPure; have ⟨_, _, _⟩ := @ratSqrtApprox_helpers_isPure
  have _ := cauchySeq_isPure; have _ := cauchyRel_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratSqrtApproxMor_isPure
  dsimp only [realCSqrtResp]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCSqrt : ℝ_C ⟶ ℝ_C := Mor.delayOther (fun () =>
  quotLift cauchyEquiv realCSqrtRaw realCSqrtResp)
  (quotLift_shape _ _ _)

def realCSqrtT {Γ : Ob} (x : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCSqrt ∘ x

theorem realCSqrt_isPure : realCSqrt.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCSqrtRaw_isPure; have _ := realCSqrtResp_isPure
  have _ := @quotLift_isPure
  prove_pure

theorem realCSqrtT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (realCSqrtT x).isPure = Bool.true := by
  have _ := realCSqrt_isPure; prove_pure

private def realCSqrtBeta : (realCSqrt ∘ realCProj) ≅ realCSqrtRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta cauchyEquiv realCSqrtRaw realCSqrtResp)
    (quotBeta_extEq _ _ _ rfl)

private theorem realCSqrtBeta_isPure : realCSqrtBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCSqrtRaw_isPure; have _ := realCSqrtResp_isPure
  have _ := @quotBeta_isPure
  dsimp only [realCSqrtBeta]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCSqrtProj_cong {Γ : Ob} (s : Γ ⟶ CauchySeq) :
    realCSqrtT (realCProj ∘ s) ≅ (realCProj ∘ (realCSqrtSeq ∘ s)) :=
  Protop.Proof.sym (Protop.Proof.ass realCSqrt realCProj s) ⟫
  Proof.compCongL realCSqrtBeta s ⟫
  Protop.Proof.ass realCProj realCSqrtSeq s

theorem realCSqrtProj_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} (hs : s.isPure = Bool.true) :
    (realCSqrtProj_cong s).isPure = Bool.true := by
  have _ := realCSqrt_isPure; have _ := realCProj_isPure; have _ := realCSqrtBeta_isPure; have _ := realCSqrtSeq_isPure
  prove_pure

-- 3C. Nonnegativity of `realCSqrt` on `ℝ_C`

private def realCSqrtNonnegUniv : Valid (realCZeroT (Γ := ℝ_C) ≤c realCSqrtT Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let s₀ : CauchySeq ⟶ CauchySeq := Mor.id
    let zSeq : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let θ₁ := (tt (Γ := CauchySeq)) ∘ Mor.fst (Y := Ob.nat)
    let n : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let s₁ := s₀ ∘ Mor.fst (Y := Ob.nat)
    let cs₁ := realCSqrtSeq ∘ s₁
    let approx := ratSqrtApprox (cauchyAt s₁ (natSucT (natSucT (n +ₙ n)))) (natSucT n)
    let hApproxNN := ratSqrtApproxNonneg θ₁ (cauchyAt s₁ (natSucT (natSucT (n +ₙ n)))) (natSucT n)
    let hRadNN : θ₁ ⊢ₜ (ratZeroT ≤ᵣ (approx +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) :=
      ratLeTrans hApproxNN
        (predCong (ratLeCong (ratAddZeroR_cong approx) (Protop.Proof.refl _))
          (ratAddLeMonoR approx (ratLeOfLt (ratAddPos (ratPow2InvPos θ₁ n) (ratPow2InvPos θ₁ n)))))
    let eqZAt : cauchyAt (zSeq ∘ Mor.fst (Y := Ob.nat)) n ≅ ratZeroT :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫
        Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)) (Protop.Proof.refl n) ⟫
      realCOfRatSeqAt_cong ratZeroT n
    let eqCAt : approx ≅ cauchyAt ((realCSqrtSeq ∘ s₀) ∘ Mor.fst (Y := Ob.nat)) n :=
      Protop.Proof.sym (realCSqrtTermAsApprox s₁ n) ⟫
      Protop.Proof.sym (realCSqrtSeqAt_cong s₁ n) ⟫
      cauchyAtCong (Protop.Proof.sym (Protop.Proof.ass realCSqrtSeq s₀ Mor.fst)) (Protop.Proof.refl n)
    let hLeRaw : (tt (Γ := CauchySeq)) ⊢ₜ ((realCProj ∘ zSeq) ≤c (realCProj ∘ (realCSqrtSeq ∘ s₀))) :=
      entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realCLeProj_cong zSeq (realCSqrtSeq ∘ s₀)))
        (cauchyLeRelIntro (predCong (ratLeCong (Protop.Proof.sym eqZAt) (binCong ratAdd eqCAt (Protop.Proof.refl _))) hRadNN))
    let eqSubst : ((realCZeroT (Γ := ℝ_C) ≤c realCSqrtT Mor.id) ∘ realCProj) ≅
        ((realCProj ∘ zSeq) ≤c (realCProj ∘ (realCSqrtSeq ∘ s₀))) :=
      realCLeSubst realCProj _ _ ⟫ realCLeCong
        (realCZeroSubst realCProj ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT)
        (Protop.Proof.ass realCSqrt Mor.id realCProj ⟫ Proof.compCongR realCSqrt (Protop.Proof.leftId realCProj) ⟫
         realCSqrtBeta ⟫ Proof.compCongR realCProj (Protop.Proof.sym (Protop.Proof.rightId realCSqrtSeq)))
    quotInd cauchyEquiv (realCZeroT (Γ := ℝ_C) ≤c realCSqrtT Mor.id)
      (validCong (Protop.Proof.sym eqSubst) (validOfTtEntails hLeRaw)))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem realCSqrtNonnegUniv_isPure : realCSqrtNonnegUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := realCSqrtSeq_isPure
  have _ := realCSqrt_isPure; have _ := realCSqrtBeta_isPure; have _ := realCZeroUniv_isPure
  have _ := realCLeOp_isPure; have _ := realCOfRatSeqMor_isPure; have _ := ratZeroUniv_isPure
  have _ := @realCSqrtSeqAt_cong_isPure; have _ := @realCSqrtTermHelpers_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure; have _ := @ratZeroSubst_isPure
  have _ := @realCLeProj_cong_isPure; have _ := @cauchyLeRelIntro_isPure; have _ := @quotInd_isPure
  have _ := @validOfTtEntails_isPure; have _ := @ratSqrtApproxNonneg_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @cauchyAtCong_isPure
  have _ := ratSqrtApproxMor_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  dsimp only [realCSqrtNonnegUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCSqrtNonneg {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) :
    θ ⊢ₜ (realCZeroT ≤c realCSqrtT x) :=
  let eqP := realCLeSubst x realCZeroT (realCSqrtT Mor.id) ⟫
    realCLeCong (realCZeroSubst x) (Protop.Proof.ass realCSqrt Mor.id x ⟫ Proof.compCongR realCSqrt (Protop.Proof.leftId x))
  entailsOfValid θ (validCong eqP (validSubst x realCSqrtNonnegUniv))

theorem realCSqrtNonneg_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCSqrtNonneg θ x).isPure = Bool.true := by
  have _ := realCSqrtNonnegUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCZeroSubst_isPure; have _ := realCSqrt_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  prove_pure

-- 3D. Dedekind correspondence `cauchyToDedekindSqrt` & `ℝ_C` transfers

private def natLeTwoAddTwo {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natSucT (natSucT (n +ₙ n))) :=
  predCong (natLeCong
    (natPoly1 n (.add (.atom 0) (.lit 0)) (.atom 0) rfl)
    (natPoly1 n (.add (.atom 0) (.add (.atom 0) (.num 2))) (.suc (.suc (.add (.atom 0) (.atom 0)))) rfl))
    (natAddLeMono (natLeRefl θ n) (natZeroLe θ (n +ₙ natNumT 2)))

private theorem natLeTwoAddTwo_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (natLeTwoAddTwo θ n).isPure = Bool.true := by
  have _ := @natPoly1_isPure; have _ := @natAddLeMono_isPure
  have _ := @natLeRefl_isPure; have _ := @natZeroLe_isPure; have _ := @predCong_isPure
  prove_pure

private def sqrtBranch1Core {Γ : Ob} (θ : Pred Γ) {s : Γ ⟶ CauchySeq} {q u v : Γ ⟶ ℚₜ}
    (huq : θ ⊢ₜ (u <ᵣ q)) (hqv : θ ⊢ₜ ((q *ᵣ q) <ᵣ v))
    (hy : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s))) u)
    (hx : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) v) : θ ⊢ₜ ff :=
  let ε₁ := q -ᵣ u; let ε₂ := v -ᵣ (q *ᵣ q)
  let hEps1Pos : θ ⊢ₜ (ratZeroT <ᵣ ε₁) := iffValidFwd (ratSubPosIff u q) huq
  let hEps2Pos : θ ⊢ₜ (ratZeroT <ᵣ ε₂) := iffValidFwd (ratSubPosIff (q *ᵣ q) v) hqv
  let δm := ratMin (ratHalf ε₁) ε₂
  let n := ratPow2InvWitnessFast δm
  let e_n := ratPow2InvT n; let km := natSucT n; let n2 := natSucT (natSucT (n +ₙ n))
  let e_km := ratPow2InvT km; let e_n2 := ratPow2InvT n2
  let hEnLtDm : θ ⊢ₜ (e_n <ᵣ δm) := ratPow2InvLtFast (ratMinPos (ratHalfPos hEps1Pos) hEps2Pos)
  let hEnLtHalf : θ ⊢ₜ (e_n <ᵣ ratHalf ε₁) := ratLtOfLtOfLe hEnLtDm (ratMinLeL θ _ _)
  let hEnLtEps2 : θ ⊢ₜ (e_n <ᵣ ε₂) := ratLtOfLtOfLe hEnLtDm (ratMinLeR θ _ _)
  let hTwoEnLtEps1 : θ ⊢ₜ ((e_n +ᵣ e_n) <ᵣ ε₁) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratHalfAddSelf_cong ε₁)) (ratAddLtMono hEnLtHalf hEnLtHalf)
  let cs := realCSqrtSeq ∘ s
  let r_n := cauchyAt cs n; let s_n2 := cauchyAt s n2
  let eqRn : r_n ≅ ratSqrtApprox s_n2 km := realCSqrtSeqAt_cong s n ⟫ realCSqrtTermAsApprox s n
  let hLowLtU : θ ⊢ₜ ((r_n -ᵣ e_n) <ᵣ u) :=
    iffValidFwd (realCOfRatLtIff (r_n -ᵣ e_n) u)
      (realCLtOfLeOfLt (cauchyAtRadiusLower θ cs n)
        (entailsCong (Protop.Proof.refl _) (cauchyToDedekindU_cong (realCProj ∘ cs) u) hy))
  let hRnLtUE : θ ⊢ₜ (r_n <ᵣ (u +ᵣ e_n)) :=
    predCong (ratLtCong (ratPoly2 r_n e_n (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _))
      (ratAddLtMonoL hLowLtU e_n)
  let hRnPlusEkmLtQ : θ ⊢ₜ ((r_n +ᵣ e_km) <ᵣ q) :=
    ratLtTrans
      (ratLtOfLeOfLt (ratAddLeMonoR r_n (ratPow2InvAnti (natLeSelfSuc θ n))) (ratAddLtMonoL hRnLtUE e_n))
      (predCong (ratLtCong (ratPoly3 u e_n e_n (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.add (.atom 0) (.atom 1)) (.atom 1)) rfl)
        (ratPoly2 u q (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl))
        (ratAddLtMonoR u hTwoEnLtEps1))
  let hRnNN : θ ⊢ₜ (ratZeroT ≤ᵣ r_n) :=
    predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqRn)) (ratSqrtApproxNonneg θ s_n2 km)
  let hSumNN : θ ⊢ₜ (ratZeroT ≤ᵣ (r_n +ᵣ e_km)) :=
    ratLeTrans (predEqCongR ratLeOp ratZeroT (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAddZeroL_cong ratZeroT)))) (ratLeRefl θ ratZeroT))
      (ratAddLeMono hRnNN (ratLeOfLt (ratPow2InvPos θ km)))
  let hSumSqLtQ2 := ratSqLtOfLt hSumNN hRnPlusEkmLtQ
  let hBds := ratSqrtApproxBounds θ s_n2 km
  let hMaxLtQ2 : θ ⊢ₜ (ratMax ratZeroT s_n2 <ᵣ (q *ᵣ q)) :=
    ratLtTrans (predCong (ratLtCong (Protop.Proof.refl _) (binCong ratMul (binCong ratAdd (Protop.Proof.sym eqRn) (Protop.Proof.refl e_km)) (binCong ratAdd (Protop.Proof.sym eqRn) (Protop.Proof.refl e_km)))) (andElim2Ctx hBds)) hSumSqLtQ2
  let hSn2LtQ2 : θ ⊢ₜ (s_n2 <ᵣ (q *ᵣ q)) := ratLtOfLeOfLt (ratMaxLeR θ ratZeroT s_n2) hMaxLtQ2
  let hVLtUp : θ ⊢ₜ (v <ᵣ (s_n2 +ᵣ e_n2)) :=
    iffValidFwd (realCOfRatLtIff v (s_n2 +ᵣ e_n2))
      (realCLtOfLtOfLe
        (entailsCong (Protop.Proof.refl _) (cauchyToDedekindL_cong (realCProj ∘ s) v) hx)
        (cauchyAtRadiusUpper θ s n2))
  let hEn2LtEps2 : θ ⊢ₜ (e_n2 <ᵣ ε₂) := ratLtOfLeOfLt (ratPow2InvAnti (natLeTwoAddTwo θ n)) hEnLtEps2
  let hUpLtV : θ ⊢ₜ ((s_n2 +ᵣ e_n2) <ᵣ v) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 (q *ᵣ q) v (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl))
      (ratAddLtMono hSn2LtQ2 hEn2LtEps2)
  ratLtIrrefl (ratLtTrans hVLtUp hUpLtV)

private theorem sqrtBranch1Core_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {q u v : Γ ⟶ ℚₜ}
    {huq : θ ⊢ₜ (u <ᵣ q)} {hqv : θ ⊢ₜ ((q *ᵣ q) <ᵣ v)}
    {hy : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s))) u}
    {hx : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) v}
    (h1 : huq.isPure = Bool.true) (h2 : hqv.isPure = Bool.true)
    (h3 : hy.isPure = Bool.true) (h4 : hx.isPure = Bool.true) :
    (sqrtBranch1Core θ huq hqv hy hx).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := h3; have _ := h4
  have _ := @realCSqrtTermHelpers_isPure; have _ := @realCSqrtSeqAt_cong_isPure
  have _ := @cauchyToDedekindU_cong_isPure; have _ := @cauchyToDedekindL_cong_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @ratPow2InvWitnessFast_isPure; have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeTwoAddTwo_isPure
  have _ := @ratAddLtMono_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratSqLtOfLt_isPure; have _ := @ratSqrtApproxBounds_isPure; have _ := @ratSqrtApproxNonneg_isPure
  have _ := @ratMaxSpec_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := @iffValidFwd_isPure; have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratOb_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  have _ := @ratMax_isPure; have _ := ratPow2Inv_isPure; have _ := ratSqrtApproxMor_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def sqrtBranch2Core {Γ : Ob} (θ : Pred Γ) {s : Γ ⟶ CauchySeq} {r u v : Γ ⟶ ℚₜ}
    (hr : θ ⊢ₜ (ratZeroT <ᵣ r)) (hur : θ ⊢ₜ (u <ᵣ (r *ᵣ r))) (hrv : θ ⊢ₜ (r <ᵣ v))
    (hx : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) u)
    (hy : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s))) v) : θ ⊢ₜ ff :=
  let ε₁ := v -ᵣ r; let ε₂ := (r *ᵣ r) -ᵣ u
  let hEps1Pos := iffValidFwd (ratSubPosIff r v) hrv
  let hEps2Pos := iffValidFwd (ratSubPosIff u (r *ᵣ r)) hur
  let n := ratPow2InvWitnessFast (ratMin ε₁ ε₂)
  let e_n := ratPow2InvT n; let km := natSucT n; let n2 := natSucT (natSucT (n +ₙ n))
  let hEnLtDm := ratPow2InvLtFast (ratMinPos hEps1Pos hEps2Pos)
  let hEnLtEps1 := ratLtOfLtOfLe hEnLtDm (ratMinLeL θ _ _)
  let hEnLtEps2 := ratLtOfLtOfLe hEnLtDm (ratMinLeR θ _ _)
  let cs := realCSqrtSeq ∘ s
  let r_n := cauchyAt cs n; let s_n2 := cauchyAt s n2
  let eqRn : r_n ≅ ratSqrtApprox s_n2 km := realCSqrtSeqAt_cong s n ⟫ realCSqrtTermAsApprox s n
  let hVLtRnPlusEn : θ ⊢ₜ (v <ᵣ (r_n +ᵣ e_n)) :=
    iffValidFwd (realCOfRatLtIff v (r_n +ᵣ e_n))
      (realCLtOfLtOfLe
        (entailsCong (Protop.Proof.refl _) (cauchyToDedekindL_cong (realCProj ∘ cs) v) hy)
        (cauchyAtRadiusUpper θ cs n))
  let hRPlusEnLtV : θ ⊢ₜ ((r +ᵣ e_n) <ᵣ v) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 r v (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl))
      (predCong (ratLtCong (ratAddComm_cong e_n r) (ratAddComm_cong ε₁ r)) (ratAddLtMonoL hEnLtEps1 r))
  let hRLtRn : θ ⊢ₜ (r <ᵣ r_n) :=
    predCong (ratLtCong (ratPoly2 r e_n (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
      (ratPoly2 r_n e_n (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoL (ratLtTrans hRPlusEnLtV hVLtRnPlusEn) (ratNegT e_n))
  let hRnSqLeMax : θ ⊢ₜ ((r_n *ᵣ r_n) ≤ᵣ ratMax ratZeroT s_n2) :=
    predCong (ratLeCong (binCong ratMul (Protop.Proof.sym eqRn) (Protop.Proof.sym eqRn)) (Protop.Proof.refl _))
      (andElim1Ctx (ratSqrtApproxBounds θ s_n2 km))
  let hRSqLtMax : θ ⊢ₜ ((r *ᵣ r) <ᵣ ratMax ratZeroT s_n2) :=
    ratLtOfLtOfLe (ratSqLtOfLt (ratLeOfLt hr) hRLtRn) hRnSqLeMax
  let hRSqPos : θ ⊢ₜ (ratZeroT <ᵣ (r *ᵣ r)) := ratMulPos hr hr
  let hLowLtU : θ ⊢ₜ ((s_n2 -ᵣ ratPow2InvT n2) <ᵣ u) :=
    iffValidFwd (realCOfRatLtIff (s_n2 -ᵣ ratPow2InvT n2) u)
      (realCLtOfLeOfLt (cauchyAtRadiusLower θ s n2)
        (entailsCong (Protop.Proof.refl _) (cauchyToDedekindU_cong (realCProj ∘ s) u) hx))
  let hSn2LtUPlusEn2 : θ ⊢ₜ (s_n2 <ᵣ (u +ᵣ ratPow2InvT n2)) :=
    predCong (ratLtCong (ratPoly2 s_n2 (ratPow2InvT n2) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _))
      (ratAddLtMonoL hLowLtU (ratPow2InvT n2))
  let hEn2LtEps2 := ratLtOfLeOfLt (ratPow2InvAnti (natLeTwoAddTwo θ n)) hEnLtEps2
  let hSn2LtRSq : θ ⊢ₜ (s_n2 <ᵣ (r *ᵣ r)) :=
    ratLtTrans hSn2LtUPlusEn2
      (predCong (ratLtCong (Protop.Proof.refl _) (ratPoly2 u (r *ᵣ r) (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl))
        (ratAddLtMonoR u hEn2LtEps2))
  orElimCtx (entailsOfValid θ (ratLeDecidable s_n2 ratZeroT))
    (let hMaxLe0 := ratMaxLub (ratLeRefl (θ ∧ₜ (s_n2 ≤ᵣ ratZeroT)) ratZeroT) (andElim2 _ _)
     ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (ratLtTrans (entailsTrans (andElim1 _ _) hRSqPos) (entailsTrans (andElim1 _ _) hRSqLtMax)) hMaxLe0)) _)
    (let θ₂ := θ ∧ₜ (¬ₜ (s_n2 ≤ᵣ ratZeroT))
     let hQmEqS := ratMaxZero_eq_self (ratLeOfLt (ratNotLeToLt (andElim2 _ _)))
     let hRSqLtS : θ₂ ⊢ₜ ((r *ᵣ r) <ᵣ s_n2) := predEqCongR ratLtOp (r *ᵣ r) hQmEqS (entailsTrans (andElim1 _ _) hRSqLtMax)
     ffElimCtx (ratLtIrrefl (ratLtTrans hRSqLtS (entailsTrans (andElim1 _ _) hSn2LtRSq))) _)

private theorem sqrtBranch2Core_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {r u v : Γ ⟶ ℚₜ}
    {hr : θ ⊢ₜ (ratZeroT <ᵣ r)} {hur : θ ⊢ₜ (u <ᵣ (r *ᵣ r))} {hrv : θ ⊢ₜ (r <ᵣ v)}
    {hx : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) u}
    {hy : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s))) v}
    (h1 : hr.isPure = Bool.true) (h2 : hur.isPure = Bool.true) (h3 : hrv.isPure = Bool.true)
    (h4 : hx.isPure = Bool.true) (h5 : hy.isPure = Bool.true) :
    (sqrtBranch2Core θ hr hur hrv hx hy).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := h3; have _ := h4; have _ := h5
  have _ := @realCSqrtTermHelpers_isPure; have _ := @realCSqrtSeqAt_cong_isPure
  have _ := @cauchyToDedekindU_cong_isPure; have _ := @cauchyToDedekindL_cong_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure
  have _ := @ratPow2InvWitnessFast_isPure; have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvAnti_isPure
  have _ := @natLeTwoAddTwo_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratMulPos_isPure
  have _ := @ratSqLtOfLt_isPure; have _ := @ratSqrtApproxBounds_isPure
  have _ := @ratMaxSpec_isPure; have _ := @ratMaxLub_isPure; have _ := @ratMaxZero_eq_self_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @rAddComm_cong_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := @iffValidFwd_isPure; have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratOb_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  have _ := @ratMax_isPure; have _ := ratPow2Inv_isPure; have _ := ratSqrtApproxMor_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def cauchyToDedekindSqrtNotYLtS :
    (tt (Γ := CauchySeq)) ⊢ₜ (¬ₜ ((cauchyToDedekind ∘ (realCProj ∘ realCSqrtSeq)) <d realDSqrtT (cauchyToDedekind ∘ realCProj))) :=
  let x₀ : CauchySeq ⟶ ℝ_C := realCProj
  let cs₀ : CauchySeq ⟶ CauchySeq := realCSqrtSeq
  let y₀ : CauchySeq ⟶ ℝ_C := realCProj ∘ cs₀
  let xD₀ := cauchyToDedekind ∘ x₀; let yD₀ := cauchyToDedekind ∘ y₀
  notIntro (realDLtElim (andElim2 _ _) (
    let Γ₁ := CauchySeq ×ₜ ℚₜ
    let C₁ := ((tt (Γ := CauchySeq) ∧ₜ (yD₀ <d realDSqrtT xD₀)) ∘ Mor.fst) ∧ₜ
              (cutU (yD₀ ∘ Mor.fst) Mor.snd ∧ₜ cutL (realDSqrtT xD₀ ∘ Mor.fst) Mor.snd)
    let s₁ : Γ₁ ⟶ CauchySeq := Mor.fst; let cs₁ := cs₀ ∘ Mor.fst (Y := ℚₜ)
    let y₁ := y₀ ∘ Mor.fst (Y := ℚₜ); let xD₁ := xD₀ ∘ Mor.fst (Y := ℚₜ); let yD₁ := yD₀ ∘ Mor.fst (Y := ℚₜ)
    let q₁ : Γ₁ ⟶ ℚₜ := Mor.snd
    let hCutUY1 : C₁ ⊢ₜ cutU yD₁ q₁ := andElim1Ctx (andElim2 _ _)
    let hYLtQ1 : C₁ ⊢ₜ (y₁ <c realCOfRat q₁) :=
      entailsCong (Protop.Proof.refl _) (cutUCong (Protop.Proof.ass cauchyToDedekind y₀ Mor.fst) (Protop.Proof.refl q₁) ⟫ cauchyToDedekindU_cong y₁ q₁) hCutUY1
    let hCutLS1 := entailsCong (Protop.Proof.refl _) (cutLCong (Protop.Proof.ass realDSqrt xD₀ Mor.fst) (Protop.Proof.refl q₁) ⟫ realDSqrtL_cong xD₁ q₁) (andElim2Ctx (andElim2 _ _))
    orElimCtx hCutLS1
      (let C₂ := C₁ ∧ₜ (q₁ <ᵣ ratZeroT)
       let eqYToSqrt : y₁ ≅ realCSqrtT (realCProj ∘ s₁) :=
         Protop.Proof.ass realCProj cs₀ Mor.fst ⟫ Protop.Proof.sym (realCSqrtProj_cong s₁)
       let hYNN : C₂ ⊢ₜ (realCZeroT ≤c y₁) :=
         predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqYToSqrt)) (realCSqrtNonneg C₂ (realCProj ∘ s₁))
       let h0LtQ := iffValidFwd (realCOfRatLtIff ratZeroT q₁)
         (predCong (realCLtCong realCZero_eq_ofRat (Protop.Proof.refl _)) (realCLtOfLeOfLt hYNN (entailsTrans (andElim1 _ _) hYLtQ1)))
       ffElimCtx (ratLtIrrefl (ratLtTrans h0LtQ (andElim2 _ _))) (ff ∘ Mor.fst))
      (let C₂ := C₁ ∧ₜ ((ratZeroT ≤ᵣ q₁) ∧ₜ cutL xD₁ (q₁ *ᵣ q₁))
       entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (ffSubst Mor.fst))
         (existsElimCtx (realDRoundedUFwd (entailsTrans (andElim1 _ _) hCutUY1)) (
           let Γ₂ := Γ₁ ×ₜ ℚₜ
           let C₃ := (C₂ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (q₁ ∘ Mor.fst)) ∧ₜ cutU (yD₁ ∘ Mor.fst) Mor.snd)
           let u : Γ₂ ⟶ ℚₜ := Mor.snd
           let q₂ := q₁ ∘ Mor.fst (Y := ℚₜ); let xD₂ := xD₁ ∘ Mor.fst (Y := ℚₜ)
           let yD₂ := yD₁ ∘ Mor.fst (Y := ℚₜ); let cs₂ := cs₁ ∘ Mor.fst (Y := ℚₜ); let s₂ := s₁ ∘ Mor.fst (Y := ℚₜ)
           let hCutL2 : C₃ ⊢ₜ cutL xD₂ (q₂ *ᵣ q₂) :=
             entailsCong (Protop.Proof.refl _) (cutLCong (Protop.Proof.refl xD₂) (binComp ratMul Mor.fst q₁ q₁))
               (liftCutL (andElim2Ctx (andElim2 _ _)))
           entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (ffSubst Mor.fst))
             (existsElimCtx (realDRoundedLFwd hCutL2) (
           let Γ₃ := Γ₂ ×ₜ ℚₜ
           let C₄ := (C₃ ∘ Mor.fst) ∧ₜ (((q₂ *ᵣ q₂) ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (xD₂ ∘ Mor.fst) Mor.snd)
           let v : Γ₃ ⟶ ℚₜ := Mor.snd; let u₃ := u ∘ Mor.fst (Y := ℚₜ)
           let xD₃ := xD₂ ∘ Mor.fst (Y := ℚₜ); let yD₃ := yD₂ ∘ Mor.fst (Y := ℚₜ)
           let cs₃ := cs₂ ∘ Mor.fst (Y := ℚₜ); let s₃ := s₂ ∘ Mor.fst (Y := ℚₜ)
           let eqCs3 : cs₃ ≅ (realCSqrtSeq ∘ s₃) :=
             Proof.compCongL (Protop.Proof.ass realCSqrtSeq s₁ Mor.fst) Mor.fst ⟫ Protop.Proof.ass realCSqrtSeq s₂ Mor.fst
           let eqYD : yD₃ ≅ (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s₃))) :=
             Proof.compCongL (Proof.compCongL (Protop.Proof.ass cauchyToDedekind y₀ Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₀ Mor.fst)) Mor.fst) Mor.fst ⟫
             Proof.compCongL (Protop.Proof.ass cauchyToDedekind (realCProj ∘ cs₁) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₁ Mor.fst)) Mor.fst ⟫
             Protop.Proof.ass cauchyToDedekind (realCProj ∘ cs₂) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₂ Mor.fst ⟫ Proof.compCongR realCProj eqCs3)
           let eqXD : xD₃ ≅ (cauchyToDedekind ∘ (realCProj ∘ s₃)) :=
             Proof.compCongL (Proof.compCongL (Protop.Proof.ass cauchyToDedekind x₀ Mor.fst) Mor.fst ⟫
               Protop.Proof.ass cauchyToDedekind (realCProj ∘ s₁) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s₁ Mor.fst)) Mor.fst ⟫
             Protop.Proof.ass cauchyToDedekind (realCProj ∘ s₂) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s₂ Mor.fst)
           let huq := liftRatLt (andElim1Ctx (andElim2 _ _))
           let hqv := entailsCong (Protop.Proof.refl _) (ratLtCong (binComp ratMul Mor.fst q₂ q₂) (Protop.Proof.refl v)) (andElim1Ctx (andElim2 _ _))
           let hy := entailsCong (Protop.Proof.refl _) (cutUCong eqYD (Protop.Proof.refl u₃)) (liftCutU (andElim2Ctx (andElim2 _ _)))
           let hx := entailsCong (Protop.Proof.refl _) (cutLCong eqXD (Protop.Proof.refl v)) (andElim2Ctx (andElim2 _ _))
           entailsCong (Protop.Proof.refl C₄) (Protop.Proof.sym (ffSubst Mor.fst)) (sqrtBranch1Core C₄ huq hqv hy hx))))))))

private theorem cauchyToDedekindSqrtNotYLtS_isPure : cauchyToDedekindSqrtNotYLtS.isPure = Bool.true := by
  have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure; have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure
  have _ := @realDSqrtCuts_isPure; have _ := @cauchyToDedekindU_cong_isPure
  have _ := @realCSqrtProj_cong_isPure; have _ := @realCSqrtNonneg_isPure; have _ := @sqrtBranch1Core_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCLtOfLeOfLt_isPure
  have _ := @realDRoundedUFwd_isPure; have _ := @realDRoundedLFwd_isPure; have _ := @realDLtElim_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtTrans_isPure; have _ := @iffValidFwd_isPure; have _ := @ffSubst_isPure
  have _ := @predCong_isPure; have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure; have _ := realDSqrt_isPure
  have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := cauchySeq_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def cauchyToDedekindSqrtNotSLtY :
    (tt (Γ := CauchySeq)) ⊢ₜ (¬ₜ (realDSqrtT (cauchyToDedekind ∘ realCProj) <d (cauchyToDedekind ∘ (realCProj ∘ realCSqrtSeq)))) :=
  let x₀ : CauchySeq ⟶ ℝ_C := realCProj
  let cs₀ : CauchySeq ⟶ CauchySeq := realCSqrtSeq
  let y₀ : CauchySeq ⟶ ℝ_C := realCProj ∘ cs₀
  let xD₀ := cauchyToDedekind ∘ x₀; let yD₀ := cauchyToDedekind ∘ y₀
  notIntro (realDLtElim (andElim2 _ _) (
    let Γ₁ := CauchySeq ×ₜ ℚₜ
    let C₁ := ((tt (Γ := CauchySeq) ∧ₜ (realDSqrtT xD₀ <d yD₀)) ∘ Mor.fst) ∧ₜ
              (cutU (realDSqrtT xD₀ ∘ Mor.fst) Mor.snd ∧ₜ cutL (yD₀ ∘ Mor.fst) Mor.snd)
    let s₁ : Γ₁ ⟶ CauchySeq := Mor.fst; let cs₁ := cs₀ ∘ Mor.fst (Y := ℚₜ)
    let xD₁ := xD₀ ∘ Mor.fst (Y := ℚₜ); let yD₁ := yD₀ ∘ Mor.fst (Y := ℚₜ)
    let r₁ : Γ₁ ⟶ ℚₜ := Mor.snd
    let hCutUS1 := entailsCong (Protop.Proof.refl _) (cutUCong (Protop.Proof.ass realDSqrt xD₀ Mor.fst) (Protop.Proof.refl r₁) ⟫ realDSqrtU_cong xD₁ r₁) (andElim1Ctx (andElim2 _ _))
    let hRPos1 := andElim1Ctx hCutUS1
    let hCutLY1 : C₁ ⊢ₜ cutL yD₁ r₁ := andElim2Ctx (andElim2 _ _)
    entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (ffSubst Mor.fst))
      (existsElimCtx (realDRoundedUFwd (andElim2Ctx hCutUS1)) (
        let Γ₂ := Γ₁ ×ₜ ℚₜ
        let C₂ := (C₁ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ ((r₁ *ᵣ r₁) ∘ Mor.fst)) ∧ₜ cutU (xD₁ ∘ Mor.fst) Mor.snd)
        let u : Γ₂ ⟶ ℚₜ := Mor.snd; let r₂ := r₁ ∘ Mor.fst (Y := ℚₜ)
        let xD₂ := xD₁ ∘ Mor.fst (Y := ℚₜ); let yD₂ := yD₁ ∘ Mor.fst (Y := ℚₜ)
        let cs₂ := cs₁ ∘ Mor.fst (Y := ℚₜ); let s₂ := s₁ ∘ Mor.fst (Y := ℚₜ)
        entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (ffSubst Mor.fst))
          (existsElimCtx (realDRoundedLFwd (liftCutL hCutLY1)) (
        let Γ₃ := Γ₂ ×ₜ ℚₜ
        let C₃ := (C₂ ∘ Mor.fst) ∧ₜ (((r₂ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (yD₂ ∘ Mor.fst) Mor.snd)
        let v : Γ₃ ⟶ ℚₜ := Mor.snd; let u₃ := u ∘ Mor.fst (Y := ℚₜ)
        let xD₃ := xD₂ ∘ Mor.fst (Y := ℚₜ); let yD₃ := yD₂ ∘ Mor.fst (Y := ℚₜ)
        let cs₃ := cs₂ ∘ Mor.fst (Y := ℚₜ); let s₃ := s₂ ∘ Mor.fst (Y := ℚₜ)
        let eqCs3 : cs₃ ≅ (realCSqrtSeq ∘ s₃) :=
          Proof.compCongL (Protop.Proof.ass realCSqrtSeq s₁ Mor.fst) Mor.fst ⟫ Protop.Proof.ass realCSqrtSeq s₂ Mor.fst
        let eqYD : yD₃ ≅ (cauchyToDedekind ∘ (realCProj ∘ (realCSqrtSeq ∘ s₃))) :=
          Proof.compCongL (Proof.compCongL (Protop.Proof.ass cauchyToDedekind y₀ Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₀ Mor.fst)) Mor.fst) Mor.fst ⟫
          Proof.compCongL (Protop.Proof.ass cauchyToDedekind (realCProj ∘ cs₁) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₁ Mor.fst)) Mor.fst ⟫
          Protop.Proof.ass cauchyToDedekind (realCProj ∘ cs₂) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj cs₂ Mor.fst ⟫ Proof.compCongR realCProj eqCs3)
        let eqXD : xD₃ ≅ (cauchyToDedekind ∘ (realCProj ∘ s₃)) :=
          Proof.compCongL (Proof.compCongL (Protop.Proof.ass cauchyToDedekind x₀ Mor.fst) Mor.fst ⟫
            Protop.Proof.ass cauchyToDedekind (realCProj ∘ s₁) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s₁ Mor.fst)) Mor.fst ⟫
          Protop.Proof.ass cauchyToDedekind (realCProj ∘ s₂) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s₂ Mor.fst)
        let hr := entailsCong (Protop.Proof.refl _) (ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _))
          (liftRatLt (entailsCong (Protop.Proof.refl _) (ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _))
            (liftRatLt hRPos1)))
        let hur := entailsCong (Protop.Proof.refl _) (ratLtCong (Protop.Proof.refl u₃) (binComp ratMul Mor.fst r₂ r₂))
          (liftRatLt (entailsCong (Protop.Proof.refl _) (ratLtCong (Protop.Proof.refl u) (binComp ratMul Mor.fst r₁ r₁))
            (andElim1Ctx (andElim2 _ _))))
        let hrv := andElim1Ctx (andElim2 _ _)
        let hx := entailsCong (Protop.Proof.refl _) (cutUCong eqXD (Protop.Proof.refl u₃)) (liftCutU (andElim2Ctx (andElim2 _ _)))
        let hy := entailsCong (Protop.Proof.refl _) (cutLCong eqYD (Protop.Proof.refl v)) (andElim2Ctx (andElim2 _ _))
        entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (ffSubst Mor.fst)) (sqrtBranch2Core C₃ hr hur hrv hx hy)))))))

private theorem cauchyToDedekindSqrtNotSLtY_isPure : cauchyToDedekindSqrtNotSLtY.isPure = Bool.true := by
  have ⟨_, _, _, _, _, _⟩ := @liftHelpers_isPure
  have _ := @realDSqrtCuts_isPure; have _ := @sqrtBranch2Core_isPure
  have _ := @realDRoundedUFwd_isPure; have _ := @realDRoundedLFwd_isPure; have _ := @realDLtElim_isPure
  have _ := @ratZeroSubst_isPure; have _ := @ffSubst_isPure; have _ := @predCong_isPure; have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure; have _ := realDSqrt_isPure
  have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := cauchySeq_isPure
  have _ := realDLtOp_isPure; have _ := realDInc_isPure
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

private def cauchyToDedekindSqrtUniv :
    (cauchyToDedekind ∘ realCSqrt) ≅ (realDSqrt ∘ cauchyToDedekind) :=
  Protop.Proof.delayFalse (fun () =>
    let yD₀ := cauchyToDedekind ∘ (realCProj ∘ realCSqrtSeq)
    let xD₀ := cauchyToDedekind ∘ realCProj
    let hEqOnSeq := realDLeAntisym (realDLeOfNotLt cauchyToDedekindSqrtNotSLtY) (realDLeOfNotLt cauchyToDedekindSqrtNotYLtS)
    let eqSubQ : (((cauchyToDedekind ∘ realCSqrt) =ₜ (realDSqrt ∘ cauchyToDedekind)) ∘ realCProj) ≅ (yD₀ =ₜ realDSqrtT xD₀) :=
      eqSubstMap realCProj _ _ ⟫ eqCongTerm
        (Protop.Proof.ass cauchyToDedekind realCSqrt realCProj ⟫ Proof.compCongR cauchyToDedekind realCSqrtBeta)
        (Protop.Proof.ass realDSqrt cauchyToDedekind realCProj)
    proofOfEq (quotInd cauchyEquiv ((cauchyToDedekind ∘ realCSqrt) =ₜ (realDSqrt ∘ cauchyToDedekind))
      (validCong (Protop.Proof.sym eqSubQ) (validOfTtEntails hEqOnSeq))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem cauchyToDedekindSqrtUniv_isPure : cauchyToDedekindSqrtUniv.isPure = Bool.true := by
  have _ := cauchyToDedekindSqrtNotYLtS_isPure; have _ := cauchyToDedekindSqrtNotSLtY_isPure
  have _ := @realDLeOfNotLt_isPure; have _ := @realDLeAntisym_isPure
  have _ := @quotInd_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchyEquiv_isPure; have _ := cauchyToDedekind_isPure; have _ := realCSqrt_isPure
  have _ := realCSqrtBeta_isPure; have _ := realCSqrtSeq_isPure; have _ := realCProj_isPure; have _ := realDSqrt_isPure
  have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := cauchySeq_isPure
  dsimp only [cauchyToDedekindSqrtUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def cauchyToDedekindSqrt {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ realCSqrtT x) ≅ realDSqrtT (cauchyToDedekind ∘ x) :=
  Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind realCSqrt x) ⟫
  Proof.compCongL cauchyToDedekindSqrtUniv x ⟫
  Protop.Proof.ass realDSqrt cauchyToDedekind x

theorem cauchyToDedekindSqrt_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (cauchyToDedekindSqrt x).isPure = Bool.true := by
  have _ := cauchyToDedekindSqrtUniv_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCSqrt_isPure; have _ := realDSqrt_isPure; prove_pure

def realCSqrtZeroOfNonpos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (x ≤c realCZeroT)) :
    θ ⊢ₜ (realCSqrtT x =ₜ realCZeroT) :=
  let hxD : θ ⊢ₜ ((cauchyToDedekind ∘ x) ≤d realDZeroT) :=
    predCong (realDLeCong (Protop.Proof.refl _) cauchyToDedekindZero) (iffValidBwd (cauchyToDedekindLeIff x realCZeroT) hx)
  let hEqD : θ ⊢ₜ ((cauchyToDedekind ∘ realCSqrtT x) =ₜ (cauchyToDedekind ∘ realCZeroT)) :=
    eqTrans (entailsOfValid θ (eqOfProof (cauchyToDedekindSqrt x)))
      (eqTrans (realDSqrtZeroOfNonpos hxD) (entailsOfValid θ (eqOfProof (Protop.Proof.sym cauchyToDedekindZero))))
  cauchyToDedekind_mono hEqD

def realCSqrtSq {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) :
    θ ⊢ₜ ((realCSqrtT x *c realCSqrtT x) =ₜ x) :=
  let hxD : θ ⊢ₜ (realDZeroT ≤d (cauchyToDedekind ∘ x)) :=
    predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx)
  let hEqD : θ ⊢ₜ ((cauchyToDedekind ∘ (realCSqrtT x *c realCSqrtT x)) =ₜ (cauchyToDedekind ∘ x)) :=
    eqTrans (entailsOfValid θ (eqOfProof (cauchyToDedekindMul (realCSqrtT x) (realCSqrtT x) ⟫
      binCong realDMul (cauchyToDedekindSqrt x) (cauchyToDedekindSqrt x)))) (realDSqrtSq hxD)
  cauchyToDedekind_mono hEqD

def realCSqrtPos {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT <c x)) :
    θ ⊢ₜ (realCZeroT <c realCSqrtT x) :=
  let hxD : θ ⊢ₜ (realDZeroT <d (cauchyToDedekind ∘ x)) :=
    predCong (realDLtCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLtIff realCZeroT x) hx)
  iffValidFwd (cauchyToDedekindLtIff realCZeroT (realCSqrtT x))
    (predCong (realDLtCong (Protop.Proof.sym cauchyToDedekindZero) (Protop.Proof.sym (cauchyToDedekindSqrt x)))
      (realDSqrtPos hxD))

def realCSqrtUnique {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hy : θ ⊢ₜ (realCZeroT ≤c y)) (hsq : θ ⊢ₜ ((y *c y) =ₜ x)) :
    θ ⊢ₜ (y =ₜ realCSqrtT x) :=
  let hyD : θ ⊢ₜ (realDZeroT ≤d (cauchyToDedekind ∘ y)) :=
    predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT y) hy)
  let hSqD : θ ⊢ₜ (((cauchyToDedekind ∘ y) *d (cauchyToDedekind ∘ y)) =ₜ (cauchyToDedekind ∘ x)) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (cauchyToDedekindMul y y)))) (eqCong cauchyToDedekind hsq)
  cauchyToDedekind_mono (eqTrans (realDSqrtUnique hyD hSqD) (entailsOfValid θ (eqOfProof (Protop.Proof.sym (cauchyToDedekindSqrt x)))))

def realCSqrtMono {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (x ≤c y)) :
    θ ⊢ₜ (realCSqrtT x ≤c realCSqrtT y) :=
  iffValidFwd (cauchyToDedekindLeIff (realCSqrtT x) (realCSqrtT y))
    (predCong (realDLeCong (Protop.Proof.sym (cauchyToDedekindSqrt x)) (Protop.Proof.sym (cauchyToDedekindSqrt y)))
      (realDSqrtMono (iffValidBwd (cauchyToDedekindLeIff x y) h)))

def realCSqrtMul {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) (hy : θ ⊢ₜ (realCZeroT ≤c y)) :
    θ ⊢ₜ (realCSqrtT (x *c y) =ₜ (realCSqrtT x *c realCSqrtT y)) :=
  let hxD : θ ⊢ₜ (realDZeroT ≤d (cauchyToDedekind ∘ x)) :=
    predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT x) hx)
  let hyD : θ ⊢ₜ (realDZeroT ≤d (cauchyToDedekind ∘ y)) :=
    predCong (realDLeCong cauchyToDedekindZero (Protop.Proof.refl _)) (iffValidBwd (cauchyToDedekindLeIff realCZeroT y) hy)
  let hEqD : θ ⊢ₜ ((cauchyToDedekind ∘ realCSqrtT (x *c y)) =ₜ (cauchyToDedekind ∘ (realCSqrtT x *c realCSqrtT y))) :=
    eqTrans (entailsOfValid θ (eqOfProof (cauchyToDedekindSqrt (x *c y) ⟫ Proof.compCongR realDSqrt (cauchyToDedekindMul x y))))
      (eqTrans (realDSqrtMul hxD hyD)
        (entailsOfValid θ (eqOfProof (binCong realDMul (Protop.Proof.sym (cauchyToDedekindSqrt x)) (Protop.Proof.sym (cauchyToDedekindSqrt y)) ⟫
          Protop.Proof.sym (cauchyToDedekindMul (realCSqrtT x) (realCSqrtT y))))))
  cauchyToDedekind_mono hEqD

def realCSqrtSqSelf {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hx : θ ⊢ₜ (realCZeroT ≤c x)) :
    θ ⊢ₜ (realCSqrtT (x *c x) =ₜ x) :=
  eqSymm (realCSqrtUnique hx (eqReflEntails θ (x *c x)))

theorem realCSqrtLaws_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (x ≤c realCZeroT)},
      hx.isPure = Bool.true → (realCSqrtZeroOfNonpos hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)},
      hx.isPure = Bool.true → (realCSqrtSq hx).isPure = Bool.true ∧ (realCSqrtSqSelf hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT <c x)},
      hx.isPure = Bool.true → (realCSqrtPos hx).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hy : θ ⊢ₜ (realCZeroT ≤c y)} {hsq : θ ⊢ₜ ((y *c y) =ₜ x)},
      hy.isPure = Bool.true → hsq.isPure = Bool.true → (realCSqrtUnique hy hsq).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x ≤c y)},
      h.isPure = Bool.true → (realCSqrtMono h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {hx : θ ⊢ₜ (realCZeroT ≤c x)} {hy : θ ⊢ₜ (realCZeroT ≤c y)},
      hx.isPure = Bool.true → hy.isPure = Bool.true → (realCSqrtMul hx hy).isPure = Bool.true) := by
  have ⟨_, _, _, _, _, _, _⟩ := realDSqrtLaws_isPure
  have ⟨_, _, _⟩ := cauchyToDedekindZeroOneApart_isPure
  have _ := @cauchyToDedekindSqrt_isPure; have _ := @cauchyToDedekind_mono_isPure
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindLtIff_isPure; have _ := @cauchyToDedekindMul_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCSqrt_isPure; have _ := realDSqrt_isPure
  have _ := realCMul_isPure; have _ := realDMul_isPure
  have _ := realCZeroUniv_isPure; have _ := realDZeroUniv_isPure
  have _ := realCLeOp_isPure; have _ := realCLtOp_isPure; have _ := realDLeOp_isPure; have _ := realDLtOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ θ x hx hhx; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ x hx hhx; prove_pure
  · intro Γ θ x y hy hsq h1 h2; prove_pure
  · intro Γ θ x y h hh; prove_pure
  · intro Γ θ x y hx hy h1 h2; prove_pure

-- Agreement with `sqrt2C`
private def sqrt2IncEq :
    (cauchyInc ∘ sqrt2Seq) ≅ Mor.curry (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) := by
  dsimp only [sqrt2Seq, cauchyLift, cauchyInc]
  exact compLiftComm isCauchyPred (Mor.curry (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat)))) _

private theorem sqrt2IncEq_isPure : sqrt2IncEq.isPure = Bool.true := by
  dsimp only [sqrt2IncEq]
  have hS := sqrt2Seq_isPure
  dsimp only [sqrt2Seq, cauchyLift] at hS
  have _ := Mor.fib_p_isPure hS
  have _ := isCauchyPred_isPure
  have _ := @sqrt2Term_isPure
  prove_pure

private def sqrt2SeqAt0 :
    cauchyAt sqrt2Seq (natZeroT (Γ := Ob.top)) ≅ sqrt2Term (natZeroT (Γ := Ob.top)) :=
  seqAtCong (sqrt2IncEq ⟫ Protop.Proof.sym (Protop.Proof.rightId (Mor.curry (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))))))
    (Protop.Proof.refl (natZeroT (Γ := Ob.top))) ⟫
  Protop.Proof.betaExp (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) Mor.id (natZeroT (Γ := Ob.top)) ⟫
  sqrt2TermSubst (Mor.pair Mor.id (natZeroT (Γ := Ob.top))) Mor.snd ⟫
  sqrt2TermCong (Protop.Proof.pair2 Mor.id (natZeroT (Γ := Ob.top)))

private theorem sqrt2SeqAt0_isPure : sqrt2SeqAt0.isPure = Bool.true := by
  have _ := sqrt2IncEq_isPure; have _ := @seqAtCong_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure; have _ := @sqrt2Term_isPure
  have _ := sqrt2Seq_isPure
  prove_pure

def realCSqrtTwo_eq_sqrt2C :
    realCSqrtT (realCOfNat (natNumT (Γ := Ob.top) 2)) ≅ sqrt2C :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := Ob.top)
    let z := natZeroT (Γ := Ob.top)
    let e₀ := ratPow2InvT z
    let s₀ := sqrt2Term z
    let hELeS : θ ⊢ₜ (e₀ ≤ᵣ s₀) := ratLeTrans (ratPow2InvLeOne θ z) (sqrt2TermGeOne θ z)
    let hDiffNN : θ ⊢ₜ (ratZeroT ≤ᵣ (s₀ -ᵣ e₀)) :=
      predCong (ratLeCong (ratPoly1 e₀ (.sub (.atom 0) (.atom 0)) .zero rfl) (Protop.Proof.refl _))
        (ratAddLeMonoL hELeS (ratNegT e₀))
    let hRad : θ ⊢ₜ (realCOfRat (s₀ -ᵣ e₀) ≤c (realCProj ∘ sqrt2Seq)) :=
      predCong (realCLeCong (Proof.compCongR realCOfRatMor (binCong ratAdd sqrt2SeqAt0 (Protop.Proof.refl _))) (Protop.Proof.refl _))
        (cauchyAtRadiusLower θ sqrt2Seq z)
    let hSqrt2NN : θ ⊢ₜ (realCZeroT ≤c sqrt2C) :=
      realCLeTrans
        (predCong (realCLeCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
          (iffValidBwd (realCOfRatLeIff ratZeroT (s₀ -ᵣ e₀)) hDiffNN))
        (predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.refl sqrt2C)) hRad)
    proofOfEq (validOfTtEntails (eqSymm (realCSqrtUnique hSqrt2NN (entailsOfValid θ (eqOfProof sqrt2C_sq))))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

theorem realCSqrtTwo_eq_sqrt2C_isPure : realCSqrtTwo_eq_sqrt2C.isPure = Bool.true := by
  have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure
  have ⟨_, _, _, hUniq, _, _⟩ := realCSqrtLaws_isPure
  have _ := sqrt2SeqAt0_isPure; have _ := sqrt2C_sq_isPure; have _ := sqrt2C_isPure; have _ := sqrt2Seq_isPure
  have _ := @ratPow2InvLeOne_isPure; have _ := @sqrt2TermGeOne_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @cauchyAtRadiusLower_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := realCOfRatMor_isPure; have _ := realCLeOp_isPure; have _ := realCZeroUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  dsimp only [realCSqrtTwo_eq_sqrt2C]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

end Protop.Analysis


