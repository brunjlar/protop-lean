/-
  Protop/Analysis/RealAlgebra.lean

  Pure constructive real algebra, apartness-aware reciprocals, and
  modulus-reindexed Cauchy completeness in Protop (zero axioms, zero AC):
  1. Pure rational inverse identities and centered interval bracketing on ℝ_D
  2. Pure commutative ring structures CommRingOps ℝ_D / CommRingOps ℝ_C
     and ring polynomial normalizers realDPoly1..4 / realCPoly1..4
  3. Constructive apartness (#d, #c), apartness-aware reciprocals (realDInv,
     executable pure realCInv via unique extraction), and cauchyToDedekindInv
  4. Prefix-max modulus reindexing (modMonotone) and arbitrary-modulus
     completeness (realDModLim, realCModRatLim)

  All definitions and proofs in this file are pure (`isPure = true`) and
  introduce zero Lean axioms. Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.DedekindReal

namespace Protop.Analysis

open Protop.Internal

-- ============================================================
-- 1. Pure `ℚₜ` Helpers & Centered Interval Bracketing on `ℝ_D`
-- ============================================================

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
  have _ := @natLeAddR_isPure
  have _ := @addComm_cong_isPure
  prove_pure

def ratPosNeZero {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
  notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) ha)))

theorem ratPosNeZero_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hha : ha.isPure = Bool.true) :
    (ratPosNeZero ha).isPure = Bool.true := by
  have _ := @ratLtIrrefl_isPure; have _ := @predEqCongR_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def ratNegNeZero {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (a <ᵣ ratZeroT)) : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
  notIntro (ratLtIrrefl (predEqCongL ratLtOp (andElim2 _ _) ratZeroT (entailsTrans (andElim1 _ _) ha)))

theorem ratNegNeZero_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (a <ᵣ ratZeroT)} (hha : ha.isPure = Bool.true) :
    (ratNegNeZero ha).isPure = Bool.true := by
  have _ := @ratLtIrrefl_isPure; have _ := @predEqCongL_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def ratMulInvL {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) : θ ⊢ₜ ((ratInvTotalT a *ᵣ a) =ₜ ratOneT) :=
  eqTrans (entailsOfValid θ (eqOfProof (ratMulComm_cong (ratInvTotalT a) a))) (ratMulInvR ha)

theorem ratMulInvL_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} (hha : ha.isPure = Bool.true) :
    (ratMulInvL ha).isPure = Bool.true := by
  have _ := @ratMulInvR_isPure; have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratInvTotal_isPure; have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  prove_pure

def ratInvUnique {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((a *ᵣ b) =ₜ ratOneT)) : θ ⊢ₜ (b =ₜ ratInvTotalT a) :=
  let hNe : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
    notIntro
      (let C := θ ∧ₜ (a =ₜ ratZeroT)
       let hAZ := andElim2 _ _
       let hProd1 := entailsTrans (andElim1 _ _) h
       let hProd0 : C ⊢ₜ ((a *ᵣ b) =ₜ ratZeroT) :=
         eqTrans (eqBinCong ratMul hAZ (eqReflEntails C b))
           (entailsOfValid C (eqOfProof (ratMulZeroL_cong b)))
       let hOneEqZero : C ⊢ₜ (ratOneT =ₜ ratZeroT) := eqTrans (eqSymm hProd1) hProd0
       ratLtIrrefl (predEqCongR ratLtOp ratZeroT hOneEqZero (ratZeroLtOne C)))
  let hInvL := ratMulInvL hNe
  let pB : ((ratInvTotalT a *ᵣ a) *ᵣ b) ≅ (ratInvTotalT a *ᵣ (a *ᵣ b)) :=
    ratPoly3 (ratInvTotalT a) a b
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
  let h1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulOneL_cong b))))
    (eqBinCong ratMul (eqSymm hInvL) (eqReflEntails θ b))
  let h2 := eqTrans h1 (entailsOfValid θ (eqOfProof pB))
  let h3 := eqTrans h2 (eqBinCong ratMul (eqReflEntails θ (ratInvTotalT a)) h)
  eqTrans h3 (entailsOfValid θ (eqOfProof (ratMulOneR_cong (ratInvTotalT a))))

theorem ratInvUnique_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((a *ᵣ b) =ₜ ratOneT)} (hh : h.isPure = Bool.true) :
    (ratInvUnique h).isPure = Bool.true := by
  have _ := @ratMulInvL_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratLtIrrefl_isPure
  have _ := @predEqCongL_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := ratInvTotal_isPure; have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

def ratInvNeg {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) : θ ⊢ₜ (ratInvTotalT (ratNegT a) =ₜ ratNegT (ratInvTotalT a)) :=
  let pNegMul : (ratNegT a *ᵣ ratNegT (ratInvTotalT a)) ≅ (a *ᵣ ratInvTotalT a) :=
    ratPoly2 a (ratInvTotalT a) (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl
  let hProd : θ ⊢ₜ ((ratNegT a *ᵣ ratNegT (ratInvTotalT a)) =ₜ ratOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof pNegMul)) (ratMulInvR ha)
  eqSymm (ratInvUnique hProd)

theorem ratInvNeg_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} (hha : ha.isPure = Bool.true) :
    (ratInvNeg ha).isPure = Bool.true := by
  have _ := @ratInvUnique_isPure; have _ := @ratMulInvR_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := ratInvTotal_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  prove_pure

def ratInvInv {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) : θ ⊢ₜ (ratInvTotalT (ratInvTotalT a) =ₜ a) :=
  eqSymm (ratInvUnique (ratMulInvL ha))

theorem ratInvInv_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} (hha : ha.isPure = Bool.true) :
    (ratInvInv ha).isPure = Bool.true := by
  have _ := @ratInvUnique_isPure; have _ := @ratMulInvL_isPure
  have _ := ratInvTotal_isPure
  prove_pure

def ratInvAntiLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hab : θ ⊢ₜ (a <ᵣ b)) :
    θ ⊢ₜ (ratInvTotalT b <ᵣ ratInvTotalT a) :=
  let hb : θ ⊢ₜ (ratZeroT <ᵣ b) := ratLtTrans ha hab
  let ia := ratInvTotalT a
  let ib := ratInvTotalT b
  let hIaPos : θ ⊢ₜ (ratZeroT <ᵣ ia) := ratInvPos ha
  let hIbPos : θ ⊢ₜ (ratZeroT <ᵣ ib) := ratInvPos hb
  let hProdPos : θ ⊢ₜ (ratZeroT <ᵣ (ia *ᵣ ib)) := ratMulPos hIaPos hIbPos
  let hScaled := ratMulLtMonoR hab hProdPos
  let pL : (a *ᵣ (ia *ᵣ ib)) ≅ ((a *ᵣ ia) *ᵣ ib) :=
    ratPoly3 a ia ib (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let pR : (b *ᵣ (ia *ᵣ ib)) ≅ ((b *ᵣ ib) *ᵣ ia) :=
    ratPoly3 b ia ib (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let h1 := predCong (ratLtCong pL pR) hScaled
  let hInvA := ratMulInvR (ratPosNeZero ha)
  let hInvB := ratMulInvR (ratPosNeZero hb)
  let h2 := predEqCongL ratLtOp (eqBinCong ratMul hInvA (eqReflEntails θ ib)) _ h1
  let h3 := predEqCongR ratLtOp _ (eqBinCong ratMul hInvB (eqReflEntails θ ia)) h2
  predCong (ratLtCong (ratMulOneL_cong ib) (ratMulOneL_cong ia)) h3

theorem ratInvAntiLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hab : θ ⊢ₜ (a <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (ratInvAntiLt ha hab).isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @ratInvPos_isPure; have _ := @ratMulPos_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratPosNeZero_isPure; have _ := @ratMulInvR_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @validOfTtEntails_isPure
  have _ := @ratPoly3_isPure; have _ := @rMulOneL_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratInvTotal_isPure; have _ := ratMul_isPure; have _ := ratLtOp_isPure; have _ := ratOneUniv_isPure
  prove_pure

def ratInvAntiLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hab : θ ⊢ₜ (a ≤ᵣ b)) :
    θ ⊢ₜ (ratInvTotalT b ≤ᵣ ratInvTotalT a) :=
  let hb : θ ⊢ₜ (ratZeroT <ᵣ b) := ratLtOfLtOfLe ha hab
  let ia := ratInvTotalT a
  let ib := ratInvTotalT b
  let hProdNN : θ ⊢ₜ (ratZeroT ≤ᵣ (ia *ᵣ ib)) := ratLeOfLt (ratMulPos (ratInvPos ha) (ratInvPos hb))
  let hScaled := ratMulLeMonoR hab hProdNN
  let pL : (a *ᵣ (ia *ᵣ ib)) ≅ ((a *ᵣ ia) *ᵣ ib) :=
    ratPoly3 a ia ib (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let pR : (b *ᵣ (ia *ᵣ ib)) ≅ ((b *ᵣ ib) *ᵣ ia) :=
    ratPoly3 b ia ib (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let h1 := predCong (ratLeCong pL pR) hScaled
  let h2 := predEqCongL ratLeOp (eqBinCong ratMul (ratMulInvR (ratPosNeZero ha)) (eqReflEntails θ ib)) _ h1
  let h3 := predEqCongR ratLeOp _ (eqBinCong ratMul (ratMulInvR (ratPosNeZero hb)) (eqReflEntails θ ia)) h2
  predCong (ratLeCong (ratMulOneL_cong ib) (ratMulOneL_cong ia)) h3

theorem ratInvAntiLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hab : θ ⊢ₜ (a ≤ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hab.isPure = Bool.true) :
    (ratInvAntiLe ha hab).isPure = Bool.true := by
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratMulPos_isPure
  have _ := @ratInvPos_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratPosNeZero_isPure
  have _ := @ratMulInvR_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @predEqCongR_isPure; have _ := @ratPoly3_isPure; have _ := @rMulOneL_cong_isPure
  have _ := ratRingOps_isPure; have _ := ratInvTotal_isPure; have _ := ratMul_isPure
  have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure
  prove_pure

def ratInvAbs {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) :
    θ ⊢ₜ (ratAbsT (ratInvTotalT a) =ₜ ratInvTotalT (ratAbsT a)) :=
  let hAbsOne : θ ⊢ₜ (ratAbsT (ratOneT (Γ := Γ)) =ₜ ratOneT) :=
    impElim (andElim1Ctx (ratAbsSpec θ ratOneT)) (ratLeOfLt (ratZeroLtOne θ))
  let hProd : θ ⊢ₜ ((ratAbsT a *ᵣ ratAbsT (ratInvTotalT a)) =ₜ ratOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratAbsMul_cong a (ratInvTotalT a)))))
      (eqTrans (eqCong ratAbs (ratMulInvR ha)) hAbsOne)
  ratInvUnique hProd

theorem ratInvAbs_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} (hha : ha.isPure = Bool.true) :
    (ratInvAbs ha).isPure = Bool.true := by
  have _ := @ratAbsSpec_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratMulInvR_isPure; have _ := @ratInvUnique_isPure
  have _ := ratAbs_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratOneUniv_isPure
  prove_pure

def ratInvPow2Inv {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratInvTotalT (ratPow2InvT n) =ₜ ratOfNat (natPow2T n)) :=
  eqSymm (ratInvUnique (entailsOfValid θ (eqOfProof (ratPow2InvMulPow2_cong n))))

theorem ratInvPow2Inv_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratInvPow2Inv θ n).isPure = Bool.true := by
  have _ := @ratInvUnique_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := ratInvTotal_isPure
  prove_pure

def ratHalfPos {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) : θ ⊢ₜ (ratZeroT <ᵣ ratHalf a) :=
  ratMulPos ha (ratPow2InvPos θ (natSucT natZeroT))

theorem ratHalfPos_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hha : ha.isPure = Bool.true) :
    (ratHalfPos ha).isPure = Bool.true := by
  have _ := @ratMulPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  prove_pure

def ratHalfLtSelf {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) : θ ⊢ₜ (ratHalf a <ᵣ a) :=
  predCong (ratLtCong (ratAddZeroR_cong (ratHalf a)) (ratHalfAddSelf_cong a))
    (ratAddLtMonoR (ratHalf a) (ratHalfPos ha))

theorem ratHalfLtSelf_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hha : ha.isPure = Bool.true) :
    (ratHalfLtSelf ha).isPure = Bool.true := by
  have _ := @ratHalfPos_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

def ratLtMinIntro {Γ : Ob} {θ : Pred Γ} {z a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (z <ᵣ a)) (hb : θ ⊢ₜ (z <ᵣ b)) :
    θ ⊢ₜ (z <ᵣ ratMin a b) :=
  orElimCtx (entailsOfValid θ (ratLeDecidable a b))
    (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) ha) (ratMinGlb (ratLeRefl _ a) (andElim2 _ _)))
    (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) hb) (ratMinGlb (ratLeOfLt (ratNotLeToLt (andElim2 _ _))) (ratLeRefl _ b)))

theorem ratLtMinIntro_isPure {Γ : Ob} {θ : Pred Γ} {z a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (z <ᵣ a)} {hb : θ ⊢ₜ (z <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratLtMinIntro ha hb).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratMinGlb_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratMin_isPure; have _ := ratLeOp_isPure
  prove_pure

def ratMaxLtIntro {Γ : Ob} {θ : Pred Γ} {a b z : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (a <ᵣ z)) (hb : θ ⊢ₜ (b <ᵣ z)) :
    θ ⊢ₜ (ratMax a b <ᵣ z) :=
  orElimCtx (entailsOfValid θ (ratLeDecidable a b))
    (ratLtOfLeOfLt (ratMaxLub (andElim2 _ _) (ratLeRefl _ b)) (entailsTrans (andElim1 _ _) hb))
    (ratLtOfLeOfLt (ratMaxLub (ratLeRefl _ a) (ratLeOfLt (ratNotLeToLt (andElim2 _ _)))) (entailsTrans (andElim1 _ _) ha))

theorem ratMaxLtIntro_isPure {Γ : Ob} {θ : Pred Γ} {a b z : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (a <ᵣ z)} {hb : θ ⊢ₜ (b <ᵣ z)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMaxLtIntro ha hb).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratMaxLub_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratMax_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratAddSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    ((a +ᵣ b) ∘ σ) ≅ ((a ∘ σ) +ᵣ (b ∘ σ)) :=
  binComp ratAdd σ a b

private def ratSubSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    ((a -ᵣ b) ∘ σ) ≅ ((a ∘ σ) -ᵣ (b ∘ σ)) :=
  binComp ratAdd σ a (ratNegT b) ⟫ binCong ratAdd (Protop.Proof.refl (a ∘ σ)) (Protop.Proof.ass ratNeg b σ)

private theorem ratArithSubstHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℚₜ},
      σ.isPure = Bool.true → a.isPure = Bool.true → b.isPure = Bool.true →
      (ratAddSubst σ a b).isPure = Bool.true ∧ (ratSubSubst σ a b).isPure = Bool.true) := by
  intro Δ Γ σ a b hσ ha hb
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  exact ⟨by prove_pure, by prove_pure⟩

def ratMinPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ ratMin a b) :=
  ratLtMinIntro ha hb

theorem ratMinPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMinPos ha hb).isPure = Bool.true :=
  ratLtMinIntro_isPure h1 h2

-- Centered rational interval bracketing on ℝ_D
def inCenter {Γ : Ob} (x : Γ ⟶ ℝ_D) (c δ : Γ ⟶ ℚₜ) : Pred Γ :=
  cutL x (c -ᵣ δ) ∧ₜ cutU x (c +ᵣ δ)

theorem inCenter_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {c δ : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hc : c.isPure = Bool.true) (hδ : δ.isPure = Bool.true) :
    (inCenter x c δ).isPure = Bool.true := by
  have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def inCenterSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_D) (c δ : Γ ⟶ ℚₜ) :
    (inCenter x c δ ∘ σ) ≅ inCenter (x ∘ σ) (c ∘ σ) (δ ∘ σ) :=
  andSubst σ _ _ ⟫ andCong
    (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.refl (x ∘ σ))
      (binComp ratAdd σ c (ratNegT δ) ⟫ binCong ratAdd (Protop.Proof.refl (c ∘ σ)) (Protop.Proof.ass ratNeg δ σ)))
    (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.refl (x ∘ σ)) (binComp ratAdd σ c δ))

def inCenterCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {c₁ c₂ δ₁ δ₂ : Γ ⟶ ℚₜ}
    (hx : x₁ ≅ x₂) (hc : c₁ ≅ c₂) (hδ : δ₁ ≅ δ₂) :
    inCenter x₁ c₁ δ₁ ≅ inCenter x₂ c₂ δ₂ :=
  andCong
    (cutLCong hx (binCong ratAdd hc (Proof.compCongR ratNeg hδ)))
    (cutUCong hx (binCong ratAdd hc hδ))

theorem inCenterSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_D} {c δ : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hδ : δ.isPure = Bool.true) :
    (inCenterSubst σ x c δ).isPure = Bool.true := by
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

theorem inCenterCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {c₁ c₂ δ₁ δ₂ : Γ ⟶ ℚₜ}
    {hx : x₁ ≅ x₂} {hc : c₁ ≅ c₂} {hδ : δ₁ ≅ δ₂}
    (hhx : hx.isPure = Bool.true) (hhc : hc.isPure = Bool.true) (hhδ : hδ.isPure = Bool.true) :
    (inCenterCong hx hc hδ).isPure = Bool.true := by
  have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def realDCenterWiden {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {c δ₁ δ₂ : Γ ⟶ ℚₜ}
    (hIn : θ ⊢ₜ inCenter x c δ₁) (hle : θ ⊢ₜ (δ₁ ≤ᵣ δ₂)) :
    θ ⊢ₜ inCenter x c δ₂ :=
  let hNegLe : θ ⊢ₜ (ratNegT δ₂ ≤ᵣ ratNegT δ₁) := iffValidFwd (ratNegLeIff δ₁ δ₂) hle
  let hL : θ ⊢ₜ cutL x (c -ᵣ δ₂) :=
    realDDownL (ratAddLeMonoR c hNegLe) (andElim1Ctx hIn)
  let hU : θ ⊢ₜ cutU x (c +ᵣ δ₂) :=
    realDUpU (ratAddLeMonoR c hle) (andElim2Ctx hIn)
  andIntro hL hU

theorem realDCenterWiden_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {c δ₁ δ₂ : Γ ⟶ ℚₜ}
    {hIn : θ ⊢ₜ inCenter x c δ₁} {hle : θ ⊢ₜ (δ₁ ≤ᵣ δ₂)}
    (h1 : hIn.isPure = Bool.true) (h2 : hle.isPure = Bool.true) :
    (realDCenterWiden hIn hle).isPure = Bool.true := by
  have _ := @ratNegLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoR_isPure; have _ := @realDDownL_isPure; have _ := @realDUpU_isPure
  have _ := ratNeg_isPure
  prove_pure

private def realDCenterSubL {Γ : Ob} (θ : Pred Γ) (x y : Γ ⟶ ℝ_D)
    (hApprox : ((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst))) :
    ((θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ⊢ₜ cutL (y ∘ Mor.fst) Mor.snd :=
  let Γ₁ := Γ ×ₜ ℚₜ
  let C₁ : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd
  let x₁ := x ∘ Mor.fst (Y := ℚₜ)
  let y₁ := y ∘ Mor.fst (Y := ℚₜ)
  let q₁ : Γ₁ ⟶ ℚₜ := Mor.snd
  let hExQ' : C₁ ⊢ₜ existsₜ (X := ℚₜ) (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x₁ ∘ Mor.fst) Mor.snd) :=
    realDRoundedLFwd (andElim2 _ _)
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x₁ ∘ Mor.fst) Mor.snd)
  let θ₂ := θ ∘ (Mor.fst (Y := ℚₜ) ∘ Mor.fst)
  let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ)
  let y₂ := y₁ ∘ Mor.fst (Y := ℚₜ)
  let q₂ := q₁ ∘ Mor.fst (Y := ℚₜ)
  let q' : Γ₂ ⟶ ℚₜ := Mor.snd
  let ε := ratHalf (ratHalf (q' -ᵣ q₂))
  let hQLtQ' : C₂ ⊢ₜ (q₂ <ᵣ q') := andElim1Ctx (andElim2 _ _)
  let hCutXQ' : C₂ ⊢ₜ cutL x₂ q' := andElim2Ctx (andElim2 _ _)
  let hDiffPos : C₂ ⊢ₜ (ratZeroT <ᵣ (q' -ᵣ q₂)) := iffValidFwd (ratSubPosIff q₂ q') hQLtQ'
  let hEpsPos : C₂ ⊢ₜ (ratZeroT <ᵣ ε) := ratHalfPos (ratHalfPos hDiffPos)
  let σA : Γ₂ ⟶ (Γ ×ₜ ℚₜ) := Mor.pair (Mor.fst ∘ Mor.fst) ε
  let hAntA : C₂ ⊢ₜ (((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ∘ σA) :=
    let eqSubstAnt : (((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ∘ σA) ≅ (θ₂ ∧ₜ (ratZeroT <ᵣ ε)) :=
      andSubst σA _ _ ⟫ andCong
        (Protop.Proof.ass θ Mor.fst σA ⟫ Proof.compCongR θ (Protop.Proof.pair1 _ ε))
        (ratLtSubst σA ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst σA) (Protop.Proof.pair2 _ ε))
    entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqSubstAnt)
      (andIntro
        (entailsTrans (andElim1 (C₁ ∘ Mor.fst) _)
          (entailsCong (Protop.Proof.refl (C₁ ∘ Mor.fst)) (Protop.Proof.ass θ Mor.fst Mor.fst)
            (entailsSubst Mor.fst (andElim1 (θ ∘ Mor.fst) (cutL (x ∘ Mor.fst) Mor.snd)))))
        hEpsPos)
  let mA := σA ×ₘ (Mor.id (X := ℚₜ))
  let hX2A : (((x ∘ Mor.fst) ∘ Mor.fst) ∘ mA) ≅ (x₂ ∘ Mor.fst) :=
    Protop.Proof.ass (x ∘ Mor.fst) Mor.fst mA ⟫ Proof.compCongR (x ∘ Mor.fst) (Proof.fstProdMap σA Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (x ∘ Mor.fst) σA Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass x Mor.fst σA ⟫ Proof.compCongR x (Protop.Proof.pair1 _ ε)) Mor.fst ⟫
    Protop.Proof.sym (Proof.compCongL (Protop.Proof.ass x Mor.fst Mor.fst) Mor.fst)
  let hY2A : (((y ∘ Mor.fst) ∘ Mor.fst) ∘ mA) ≅ (y₂ ∘ Mor.fst) :=
    Protop.Proof.ass (y ∘ Mor.fst) Mor.fst mA ⟫ Proof.compCongR (y ∘ Mor.fst) (Proof.fstProdMap σA Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (y ∘ Mor.fst) σA Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass y Mor.fst σA ⟫ Proof.compCongR y (Protop.Proof.pair1 _ ε)) Mor.fst ⟫
    Protop.Proof.sym (Proof.compCongL (Protop.Proof.ass y Mor.fst Mor.fst) Mor.fst)
  let hEpsA : ((Mor.snd (X := Γ) (Y := ℚₜ) ∘ Mor.fst) ∘ mA) ≅ (ε ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst mA ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σA Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σA Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair2 _ ε) Mor.fst
  let hCA : (Mor.snd ∘ mA) ≅ (Mor.snd (X := Γ₂) (Y := ℚₜ)) :=
    Proof.sndProdMap σA Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqExA : (existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)) ∘ σA) ≅
      existsₜ (X := ℚₜ) (inCenter (x₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst) ∧ₜ
        inCenter (y₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst)) :=
    existsSubst σA _ ⟫ existsCong (andSubst mA _ _ ⟫ andCong
      (inCenterSubst mA _ _ _ ⟫ inCenterCong hX2A hCA hEpsA)
      (inCenterSubst mA _ _ _ ⟫ inCenterCong hY2A hCA hEpsA))
  let hExC : C₂ ⊢ₜ existsₜ (X := ℚₜ) (inCenter (x₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst) ∧ₜ
        inCenter (y₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl C₂) eqExA (entailsTrans hAntA (entailsSubst σA hApprox))
  let Γ₃ := Γ₂ ×ₜ ℚₜ
  let C₃ : Pred Γ₃ := (C₂ ∘ Mor.fst) ∧ₜ (inCenter (x₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst) ∧ₜ
      inCenter (y₂ ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst))
  let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ)
  let q'₃ := q' ∘ Mor.fst (Y := ℚₜ)
  let ε₃ := ε ∘ Mor.fst (Y := ℚₜ)
  let c : Γ₃ ⟶ ℚₜ := Mor.snd
  let hCutXQ'3 : C₃ ⊢ₜ cutL (x₂ ∘ Mor.fst) q'₃ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₂ q') (entailsSubst Mor.fst hCutXQ'))
  let hCutXU3 : C₃ ⊢ₜ cutU (x₂ ∘ Mor.fst) (c +ᵣ ε₃) := andElim2Ctx (andElim1Ctx (andElim2 _ _))
  let hQ'LtCE : C₃ ⊢ₜ (q'₃ <ᵣ (c +ᵣ ε₃)) := realDOrdered hCutXQ'3 hCutXU3
  let hDiffPos3 : C₃ ⊢ₜ (ratZeroT <ᵣ (q'₃ -ᵣ q₃)) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (ratLtSubst Mor.fst ratZeroT (q' -ᵣ q₂) ⟫ ratLtCong (ratZeroSubst Mor.fst) (ratSubSubst Mor.fst q' q₂))
      (entailsSubst Mor.fst hDiffPos))
  let eqEps3 : ε₃ ≅ ratHalf (ratHalf (q'₃ -ᵣ q₃)) :=
    binComp ratMul Mor.fst _ _ ⟫ binCong ratMul
      (binComp ratMul Mor.fst _ _ ⟫ binCong ratMul
        (ratSubSubst Mor.fst q' q₂)
        (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (Protop.Proof.ass Mor.suc natZeroT Mor.fst ⟫ Proof.compCongR Mor.suc (natZeroSubst Mor.fst))))
      (ratPow2InvSubst Mor.fst _ ⟫ ratPow2InvCong (Protop.Proof.ass Mor.suc natZeroT Mor.fst ⟫ Proof.compCongR Mor.suc (natZeroSubst Mor.fst)))
  let h4EpsLt : C₃ ⊢ₜ ((ratHalf (ratHalf (q'₃ -ᵣ q₃)) +ᵣ ratHalf (ratHalf (q'₃ -ᵣ q₃))) +ᵣ
        (ratHalf (ratHalf (q'₃ -ᵣ q₃)) +ᵣ ratHalf (ratHalf (q'₃ -ᵣ q₃))) ≤ᵣ (q'₃ -ᵣ q₃)) :=
    ratLeRefl C₃ (q'₃ -ᵣ q₃) |> predCong (ratLeCong
      (Protop.Proof.sym (binCong ratAdd (ratHalfAddSelf_cong (ratHalf (q'₃ -ᵣ q₃)))
        (ratHalfAddSelf_cong (ratHalf (q'₃ -ᵣ q₃))) ⟫ ratHalfAddSelf_cong (q'₃ -ᵣ q₃)))
      (Protop.Proof.refl (q'₃ -ᵣ q₃)))
  let h2EpsLt : C₃ ⊢ₜ ((ε₃ +ᵣ ε₃) <ᵣ (q'₃ -ᵣ q₃)) :=
    let hEps3Pos : C₃ ⊢ₜ (ratZeroT <ᵣ ε₃) :=
      predCong (ratLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqEps3)) (ratHalfPos (ratHalfPos hDiffPos3))
    let h2Pos : C₃ ⊢ₜ (ratZeroT <ᵣ (ε₃ +ᵣ ε₃)) :=
      ratLtTrans hEps3Pos (predCong (ratLtCong (ratAddZeroR_cong ε₃) (Protop.Proof.refl _)) (ratAddLtMonoR ε₃ hEps3Pos))
    let eqSum : ((ε₃ +ᵣ ε₃) +ᵣ (ε₃ +ᵣ ε₃)) ≅
        ((ratHalf (ratHalf (q'₃ -ᵣ q₃)) +ᵣ ratHalf (ratHalf (q'₃ -ᵣ q₃))) +ᵣ
         (ratHalf (ratHalf (q'₃ -ᵣ q₃)) +ᵣ ratHalf (ratHalf (q'₃ -ᵣ q₃)))) :=
      binCong ratAdd (binCong ratAdd eqEps3 eqEps3) (binCong ratAdd eqEps3 eqEps3)
    ratLtOfLtOfLe
      (predCong (ratLtCong (ratAddZeroR_cong (ε₃ +ᵣ ε₃)) eqSum) (ratAddLtMonoR (ε₃ +ᵣ ε₃) h2Pos))
      h4EpsLt
  let hQLtCE : C₃ ⊢ₜ (q₃ <ᵣ (c -ᵣ ε₃)) :=
    let hMid : C₃ ⊢ₜ (q'₃ -ᵣ q₃ <ᵣ ((c +ᵣ ε₃) -ᵣ q₃)) := ratAddLtMonoL hQ'LtCE (ratNegT q₃)
    let hStep := ratLtTrans h2EpsLt hMid
    let h3 := ratAddLtMonoL hStep (q₃ -ᵣ (ε₃ +ᵣ ε₃))
    let pL3 : ((ε₃ +ᵣ ε₃) +ᵣ (q₃ -ᵣ (ε₃ +ᵣ ε₃))) ≅ q₃ :=
      ratPoly2 q₃ ε₃ (.add (.add (.atom 1) (.atom 1)) (.sub (.atom 0) (.add (.atom 1) (.atom 1)))) (.atom 0) rfl
    let pR3 : (((c +ᵣ ε₃) -ᵣ q₃) +ᵣ (q₃ -ᵣ (ε₃ +ᵣ ε₃))) ≅ (c -ᵣ ε₃) :=
      ratPoly3 c q₃ ε₃ (.add (.sub (.add (.atom 0) (.atom 2)) (.atom 1)) (.sub (.atom 1) (.add (.atom 2) (.atom 2))))
        (.sub (.atom 0) (.atom 2)) rfl
    predCong (ratLtCong pL3 pR3) h3
  let hCutYL3 : C₃ ⊢ₜ cutL (y₂ ∘ Mor.fst) (c -ᵣ ε₃) := andElim1Ctx (andElim2Ctx (andElim2 _ _))
  let hCutYQ3 : C₃ ⊢ₜ cutL (y₂ ∘ Mor.fst) q₃ := realDDownL (ratLeOfLt hQLtCE) hCutYL3
  let hTarget2 : C₂ ⊢ₜ (cutL (y₁ ∘ Mor.fst) (q₁ ∘ Mor.fst)) :=
    existsElimCtx hExC (entailsCong (Protop.Proof.refl C₃)
      (Protop.Proof.sym (cutLSubst Mor.fst y₂ q₂)) hCutYQ3)
  existsElimCtx hExQ' (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (cutLSubst Mor.fst y₁ q₁)) hTarget2)

private theorem realDCenterSubL_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hApprox : ((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst))}
    (hh : hApprox.isPure = Bool.true) :
    (realDCenterSubL θ x y hApprox).isPure = Bool.true := by
  have _ := @realDRoundedLFwd_isPure; have _ := @ratSubPosIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratHalfPos_isPure; have _ := @realDOrdered_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratHalfAddSelf_cong_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @ratLeRefl_isPure
  have _ := @realDDownL_isPure; have _ := @ratLeOfLt_isPure
  have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @predCong_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def realDEqOfApprox {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hApprox : ((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst))) :
    θ ⊢ₜ (x =ₜ y) :=
  let mSwap : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) := Mor.id
  let hApproxYX : ((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)) :=
    existsElimCtx hApprox
      (let ant := (((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ∘ Mor.fst) ∧ₜ
        (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
         inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst))
       let hXY := andElim2 _ _
       let hYX := andIntro (andElim2Ctx hXY) (andElim1Ctx hXY)
       let σ : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ (((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) := Mor.pair Mor.id Mor.snd
       let m := (Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ))
       let hEpsM : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) :=
         Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap Mor.fst Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)
       let hCM : (Mor.snd ∘ m) ≅ (Mor.snd : (((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ) :=
         Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd
       let eqEx : (existsₜ (X := ℚₜ) (inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
            inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)) ∘ Mor.fst) ≅
           existsₜ (X := ℚₜ) (inCenter (((y ∘ Mor.fst) ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∧ₜ
            inCenter (((x ∘ Mor.fst) ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((Mor.snd ∘ Mor.fst) ∘ Mor.fst)) :=
         existsSubst Mor.fst _ ⟫ existsCong (andSubst m _ _ ⟫ andCong
           (inCenterSubst m _ _ _ ⟫ inCenterCong (Protop.Proof.ass (y ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (y ∘ Mor.fst) (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (y ∘ Mor.fst) Mor.fst Mor.fst)) hCM hEpsM)
           (inCenterSubst m _ _ _ ⟫ inCenterCong (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (x ∘ Mor.fst) (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst Mor.fst)) hCM hEpsM))
       let eqSub : ((inCenter (((y ∘ Mor.fst) ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∧ₜ
            inCenter (((x ∘ Mor.fst) ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((Mor.snd ∘ Mor.fst) ∘ Mor.fst)) ∘ σ) ≅
           (inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
            inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)) :=
         andSubst σ _ _ ⟫ andCong
           (inCenterSubst σ _ _ _ ⟫ inCenterCong
             (Protop.Proof.ass ((y ∘ Mor.fst) ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR ((y ∘ Mor.fst) ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫ Protop.Proof.rightId _)
             (Protop.Proof.pair2 Mor.id Mor.snd)
             (Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫ Protop.Proof.rightId _))
           (inCenterSubst σ _ _ _ ⟫ inCenterCong
             (Protop.Proof.ass ((x ∘ Mor.fst) ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR ((x ∘ Mor.fst) ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫ Protop.Proof.rightId _)
             (Protop.Proof.pair2 Mor.id Mor.snd)
             (Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫ Protop.Proof.rightId _))
       entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym eqEx)
         (existsIntroCtx Mor.snd (entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym eqSub) hYX)))
  let _ := mSwap
  let hXY : ((θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ⊢ₜ cutL (y ∘ Mor.fst) Mor.snd :=
    realDCenterSubL θ x y hApprox
  let hYX : ((θ ∘ Mor.fst) ∧ₜ cutL (y ∘ Mor.fst) Mor.snd) ⊢ₜ cutL (x ∘ Mor.fst) Mor.snd :=
    realDCenterSubL θ y x hApproxYX
  realDExtL (forallIntro (iffIntro hXY hYX))

theorem realDEqOfApprox_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hApprox : ((θ ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst))}
    (hh : hApprox.isPure = Bool.true) :
    (realDEqOfApprox hApprox).isPure = Bool.true := by
  have _ := @realDCenterSubL_isPure; have _ := @realDExtL_isPure
  have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def realDCenterEx {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ)
    (hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)) :
    θ ⊢ₜ existsₜ (X := ℚₜ) (inCenter (x ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)) :=
  let k := ratPow2InvWitness δ
  let hKLt : θ ⊢ₜ (ratPow2InvT k <ᵣ δ) := ratPow2InvLt hPos
  let hExB := dedekindBracketEx θ x k
  let Γ₁ := Γ ×ₜ (ℚₜ ×ₜ ℚₜ)
  let C₁ : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ bracketTarget x k
  let x₁ := x ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let δ₁ := δ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let k₁ := k ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let p : Γ₁ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : Γ₁ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let hL1 : C₁ ⊢ₜ cutL x₁ p := andElim1Ctx (andElim2 _ _)
  let hU1 : C₁ ⊢ₜ cutU x₁ r := andElim1Ctx (andElim2Ctx (andElim2 _ _))
  let hW1 : C₁ ⊢ₜ ((r -ᵣ p) ≤ᵣ ratPow2InvT k₁) :=
    andElim2Ctx (andElim2Ctx (andElim2 (θ ∘ Mor.fst) (bracketTarget x k)))
  let hKLt1 : C₁ ⊢ₜ (ratPow2InvT k₁ <ᵣ δ₁) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (ratLtSubst Mor.fst (ratPow2InvT k) δ ⟫ ratLtCong (ratPow2InvSubst Mor.fst k) (Protop.Proof.refl δ₁))
      (entailsSubst Mor.fst hKLt))
  let hWLtD : C₁ ⊢ₜ ((r -ᵣ p) <ᵣ δ₁) := ratLtOfLeOfLt hW1 hKLt1
  let hPLtR : C₁ ⊢ₜ (p <ᵣ r) := realDOrdered hL1 hU1
  let hDiffPos : C₁ ⊢ₜ (ratZeroT <ᵣ (r -ᵣ p)) := iffValidFwd (ratSubPosIff p r) hPLtR
  let hHalfLt : C₁ ⊢ₜ (ratHalf (r -ᵣ p) <ᵣ δ₁) := ratLtTrans (ratHalfLtSelf hDiffPos) hWLtD
  let c := ratHalf (p +ᵣ r)
  let w : Γ₁ ⟶ ℚₜ := ratPow2InvT (natSucT natZeroT)
  let eqOneHalf : (w +ᵣ w) ≅ ratOneT :=
    ratPow2InvHalf_cong (natZeroT (Γ := Γ₁)) ⟫ ratPow2InvZero_cong
  let eqP2 : (p *ᵣ (w +ᵣ w)) ≅ p :=
    binCong ratMul (Protop.Proof.refl p) eqOneHalf ⟫ ratMulOneR_cong p
  let eqR2 : (r *ᵣ (w +ᵣ w)) ≅ r :=
    binCong ratMul (Protop.Proof.refl r) eqOneHalf ⟫ ratMulOneR_cong r
  let eqHalfSubP : (ratHalf (r -ᵣ p) +ᵣ p) ≅ c :=
    binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym eqP2) ⟫
    ratPoly3 p r w (.add (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)) (.mul (.atom 0) (.add (.atom 2) (.atom 2))))
      (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl
  let eqHalfAddC : (ratHalf (r -ᵣ p) +ᵣ c) ≅ r :=
    binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.refl c) ⟫
    ratPoly3 p r w (.add (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)) (.mul (.add (.atom 0) (.atom 1)) (.atom 2)))
      (.mul (.atom 1) (.add (.atom 2) (.atom 2))) rfl ⟫ eqR2
  let hCLtPD : C₁ ⊢ₜ (c <ᵣ (p +ᵣ δ₁)) :=
    predCong (ratLtCong eqHalfSubP (ratAddComm_cong δ₁ p)) (ratAddLtMonoL hHalfLt p)
  let hCmDLtP : C₁ ⊢ₜ ((c -ᵣ δ₁) <ᵣ p) :=
    predCong (ratLtCong (Protop.Proof.refl (c -ᵣ δ₁)) (ratPoly2 p δ₁ (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoL hCLtPD (ratNegT δ₁))
  let hRLtCD : C₁ ⊢ₜ (r <ᵣ (c +ᵣ δ₁)) :=
    predCong (ratLtCong eqHalfAddC (ratAddComm_cong δ₁ c)) (ratAddLtMonoL hHalfLt c)
  let hInC : C₁ ⊢ₜ inCenter x₁ c δ₁ :=
    andIntro (realDDownL (ratLeOfLt hCmDLtP) hL1) (realDUpU (ratLeOfLt hRLtCD) hU1)
  let σ : Γ₁ ⟶ (Γ₁ ×ₜ ℚₜ) := Mor.pair Mor.id c
  let m := (Mor.fst (X := Γ) (Y := ℚₜ ×ₜ ℚₜ)) ×ₘ (Mor.id (X := ℚₜ))
  let eqEx : (existsₜ (X := ℚₜ) (inCenter (x ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)) ∘ Mor.fst) ≅
      existsₜ (X := ℚₜ) (inCenter (x₁ ∘ Mor.fst) Mor.snd (δ₁ ∘ Mor.fst)) :=
    existsSubst Mor.fst _ ⟫ existsCong (inCenterSubst m _ _ _ ⟫ inCenterCong
      (Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
      (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      (Protop.Proof.ass δ Mor.fst m ⟫ Proof.compCongR δ (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst)))
  let eqSub : (inCenter (x₁ ∘ Mor.fst) Mor.snd (δ₁ ∘ Mor.fst) ∘ σ) ≅ inCenter x₁ c δ₁ :=
    inCenterSubst σ _ _ _ ⟫ inCenterCong
      (Protop.Proof.ass x₁ Mor.fst σ ⟫ Proof.compCongR x₁ (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId x₁)
      (Protop.Proof.pair2 Mor.id c)
      (Protop.Proof.ass δ₁ Mor.fst σ ⟫ Proof.compCongR δ₁ (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId δ₁)
  existsElimCtx hExB (entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqEx)
    (existsIntroCtx c (entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqSub) hInC)))

theorem realDCenterEx_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    {hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)} (hx : x.isPure = Bool.true) (hh : hPos.isPure = Bool.true) :
    (realDCenterEx θ x δ hPos).isPure = Bool.true := by
  have _ := @ratPow2InvLt_isPure; have _ := @ratPow2InvWitness_isPure; have _ := @dedekindBracketEx_isPure
  have _ := @realDOrdered_isPure; have _ := @ratSubPosIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratHalfLtSelf_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvZero_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure; have _ := @ratLeOfLt_isPure
  have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @predCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure
  prove_pure

def realDCenterBound {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a₀ a δ : Γ ⟶ ℚₜ}
    (h0 : θ ⊢ₜ inCenter x a₀ ratOneT)
    (h1 : θ ⊢ₜ inCenter x a δ)
    (hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT)) :
    θ ⊢ₜ (ratAbsT a ≤ᵣ (ratAbsT a₀ +ᵣ ratOfNat (natNumT 2))) :=
  let twoQ := ratOfNat (Γ := Γ) (natNumT 2)
  let eqTwo : (ratOneT (Γ := Γ) +ᵣ ratOneT) ≅ twoQ :=
    binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
    ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫
    Proof.compCongR ratOfNatMor
      (binCong add (Protop.Proof.refl (natNumT 1)) (natNumSucc_cong 0) ⟫
       addSucR_cong (natNumT 1) (natNumT 0) ⟫
       Proof.compCongR Mor.suc (addZeroR_cong (natNumT 1)) ⟫
       Protop.Proof.sym (natNumSucc_cong 1))
  let hA0m1LtA1 : θ ⊢ₜ ((a₀ -ᵣ ratOneT) <ᵣ (a +ᵣ δ)) := realDOrdered (andElim1Ctx h0) (andElim2Ctx h1)
  let hALtA0p2 : θ ⊢ₜ ((a -ᵣ δ) <ᵣ (a₀ +ᵣ ratOneT)) := realDOrdered (andElim1Ctx h1) (andElim2Ctx h0)
  let hA1LeAp1 : θ ⊢ₜ ((a +ᵣ δ) ≤ᵣ (a +ᵣ ratOneT)) := ratAddLeMonoR a hLe
  let hAm1LeAmD : θ ⊢ₜ ((a -ᵣ ratOneT) ≤ᵣ (a -ᵣ δ)) := ratAddLeMonoR a (iffValidFwd (ratNegLeIff δ ratOneT) hLe)
  let hLo1 : θ ⊢ₜ ((a₀ -ᵣ ratOneT) <ᵣ (a +ᵣ ratOneT)) := ratLtOfLtOfLe hA0m1LtA1 hA1LeAp1
  let hHi1 : θ ⊢ₜ ((a -ᵣ ratOneT) <ᵣ (a₀ +ᵣ ratOneT)) := ratLtOfLeOfLt hAm1LeAmD hALtA0p2
  let hHi : θ ⊢ₜ (a ≤ᵣ (a₀ +ᵣ twoQ)) :=
    ratLeOfLt (predCong (ratLtCong
      (ratPoly2 a ratOneT (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
      (ratPoly2 a₀ ratOneT (.add (.add (.atom 0) (.atom 1)) (.atom 1)) (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
        binCong ratAdd (Protop.Proof.refl a₀) eqTwo))
      (ratAddLtMonoL hHi1 ratOneT))
  let hNegLt := iffValidFwd (ratNegLtIff (a₀ -ᵣ ratOneT) (a +ᵣ ratOneT)) hLo1
  let hLo : θ ⊢ₜ (ratNegT a ≤ᵣ (ratNegT a₀ +ᵣ twoQ)) :=
    ratLeOfLt (predCong (ratLtCong
      (ratPoly2 a ratOneT (.add (.neg (.add (.atom 0) (.atom 1))) (.atom 1)) (.neg (.atom 0)) rfl)
      (ratPoly2 a₀ ratOneT (.add (.neg (.sub (.atom 0) (.atom 1))) (.atom 1)) (.add (.neg (.atom 0)) (.add (.atom 1) (.atom 1))) rfl ⟫
        binCong ratAdd (Protop.Proof.refl (ratNegT a₀)) eqTwo))
      (ratAddLtMonoL hNegLt ratOneT))
  let hBndA0 := ratAbsBound θ a₀
  let hHiAbs : θ ⊢ₜ (a ≤ᵣ (ratAbsT a₀ +ᵣ twoQ)) :=
    ratLeTrans hHi (ratAddLeMonoL (andElim1Ctx hBndA0) twoQ)
  let hLoAbs : θ ⊢ₜ (ratNegT a ≤ᵣ (ratAbsT a₀ +ᵣ twoQ)) :=
    ratLeTrans hLo (ratAddLeMonoL (andElim2Ctx hBndA0) twoQ)
  iffValidBwd (ratAbsLeIff a (ratAbsT a₀ +ᵣ twoQ)) (andIntro hHiAbs hLoAbs)

theorem realDCenterBound_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a₀ a δ : Γ ⟶ ℚₜ}
    {h0 : θ ⊢ₜ inCenter x a₀ ratOneT} {h1 : θ ⊢ₜ inCenter x a δ} {hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT)}
    (hh0 : h0.isPure = Bool.true) (hh1 : h1.isPure = Bool.true) (hhLe : hLe.isPure = Bool.true) :
    (realDCenterBound h0 h1 hLe).isPure = Bool.true := by
  have _ := @realDOrdered_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratAbsBound_isPure; have _ := @ratAbsLeIff_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratOfNatAdd_cong_isPure; have _ := @natNumSuc_cong_isPure
  have _ := @predCong_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := ratOfNatMor_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratAbs_isPure; have _ := ratOneUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

def realDOfRatCenter {Γ : Ob} {θ : Pred Γ} (q δ : Γ ⟶ ℚₜ)
    (hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)) :
    θ ⊢ₜ inCenter (realDOfRat q) q δ :=
  let hNegLt0 : θ ⊢ₜ (ratNegT δ <ᵣ ratZeroT) :=
    predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT δ) hPos)
  let hSubLt : θ ⊢ₜ ((q -ᵣ δ) <ᵣ q) :=
    predCong (ratLtCong (Protop.Proof.refl _) (ratAddZeroR_cong q)) (ratAddLtMonoR q hNegLt0)
  let hLtAdd : θ ⊢ₜ (q <ᵣ (q +ᵣ δ)) :=
    predCong (ratLtCong (ratAddZeroR_cong q) (Protop.Proof.refl _)) (ratAddLtMonoR q hPos)
  let hL : θ ⊢ₜ cutL (realDOfRat q) (q -ᵣ δ) :=
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDOfRatL_cong q (q -ᵣ δ))) hSubLt
  let hU : θ ⊢ₜ cutU (realDOfRat q) (q +ᵣ δ) :=
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDOfRatU_cong q (q +ᵣ δ))) hLtAdd
  andIntro hL hU

theorem realDOfRatCenter_isPure {Γ : Ob} {θ : Pred Γ} {q δ : Γ ⟶ ℚₜ}
    {hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)} (hq : q.isPure = Bool.true) (hh : hPos.isPure = Bool.true) :
    (realDOfRatCenter q δ hPos).isPure = Bool.true := by
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @rNegZero_cong_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @predCong_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure; have _ := ratRingOps_isPure
  have _ := realDOfRatMor_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDNegCenter {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a δ : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ inCenter x a δ) :
    θ ⊢ₜ inCenter (realDNegT x) (ratNegT a) δ :=
  let pU : ratNegT (ratNegT a -ᵣ δ) ≅ (a +ᵣ δ) :=
    ratPoly2 a δ (.neg (.sub (.neg (.atom 0)) (.atom 1))) (.add (.atom 0) (.atom 1)) rfl
  let pL : ratNegT (ratNegT a +ᵣ δ) ≅ (a -ᵣ δ) :=
    ratPoly2 a δ (.neg (.add (.neg (.atom 0)) (.atom 1))) (.sub (.atom 0) (.atom 1)) rfl
  let hL : θ ⊢ₜ cutL (realDNegT x) (ratNegT a -ᵣ δ) :=
    entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realDNegL_cong x (ratNegT a -ᵣ δ) ⟫ cutUCong (Protop.Proof.refl x) pU))
      (andElim2Ctx h)
  let hU : θ ⊢ₜ cutU (realDNegT x) (ratNegT a +ᵣ δ) :=
    entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realDNegU_cong x (ratNegT a +ᵣ δ) ⟫ cutLCong (Protop.Proof.refl x) pL))
      (andElim1Ctx h)
  andIntro hL hU

theorem realDNegCenter_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a δ : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ inCenter x a δ} (hh : h.isPure = Bool.true) :
    (realDNegCenter h).isPure = Bool.true := by
  have _ := @realDNegL_cong_isPure; have _ := @realDNegU_cong_isPure
  have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := realDNeg_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def realDAddCenter {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δ₁ δ₂ : Γ ⟶ ℚₜ}
    (hx : θ ⊢ₜ inCenter x a δ₁) (hy : θ ⊢ₜ inCenter y b δ₂) :
    θ ⊢ₜ inCenter (x +d y) (a +ᵣ b) (δ₁ +ᵣ δ₂) :=
  let hExL := realDRoundedLFwd (andElim1Ctx hx)
  let CL := (θ ∘ Mor.fst) ∧ₜ ((((a -ᵣ δ₁) ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
  let xL := x ∘ Mor.fst (Y := ℚₜ); let yL := y ∘ Mor.fst (Y := ℚₜ)
  let aL := a ∘ Mor.fst (Y := ℚₜ); let bL := b ∘ Mor.fst (Y := ℚₜ)
  let d1L := δ₁ ∘ Mor.fst (Y := ℚₜ); let d2L := δ₂ ∘ Mor.fst (Y := ℚₜ)
  let uL : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let vL := bL -ᵣ d2L
  let hUL : CL ⊢ₜ cutL xL uL := andElim2Ctx (andElim2 _ _)
  let hVL : CL ⊢ₜ cutL yL vL :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (cutLSubst Mor.fst y (b -ᵣ δ₂) ⟫ cutLCong (Protop.Proof.refl yL) (ratSubSubst Mor.fst b δ₂))
      (entailsSubst Mor.fst (andElim1Ctx hy)))
  let hQLtU : CL ⊢ₜ ((aL -ᵣ d1L) <ᵣ uL) :=
    entailsCong (Protop.Proof.refl CL) (ratLtCong (ratSubSubst Mor.fst a δ₁) (Protop.Proof.refl uL))
      (andElim1Ctx (andElim2 _ _))
  let hSumLtL : CL ⊢ₜ (((aL +ᵣ bL) -ᵣ (d1L +ᵣ d2L)) <ᵣ (uL +ᵣ vL)) :=
    let pL : ((aL -ᵣ d1L) +ᵣ (bL -ᵣ d2L)) ≅ ((aL +ᵣ bL) -ᵣ (d1L +ᵣ d2L)) :=
      ratPoly4 aL bL d1L d2L (.add (.sub (.atom 0) (.atom 2)) (.sub (.atom 1) (.atom 3)))
        (.sub (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))) rfl
    predCong (ratLtCong pL (Protop.Proof.refl (uL +ᵣ vL))) (ratAddLtMonoL hQLtU vL)
  let qL := (aL +ᵣ bL) -ᵣ (d1L +ᵣ d2L)
  let bodyL := cutL (xL ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (yL ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
    ((qL ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))
  let σL := Mor.pair (Mor.id (X := Γ ×ₜ ℚₜ)) (Mor.pair uL vL)
  let eqSubL : (bodyL ∘ σL) ≅ (cutL xL uL ∧ₜ cutL yL vL ∧ₜ (qL <ᵣ (uL +ᵣ vL))) :=
    andSubst σL _ _ ⟫ andCong
      (cutLSubst σL _ _ ⟫ cutLCong (Protop.Proof.ass xL Mor.fst σL ⟫ Proof.compCongR xL (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId xL)
        (Protop.Proof.ass Mor.fst Mor.snd σL ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 uL vL))
      (andSubst σL _ _ ⟫ andCong
        (cutLSubst σL _ _ ⟫ cutLCong (Protop.Proof.ass yL Mor.fst σL ⟫ Proof.compCongR yL (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId yL)
          (Protop.Proof.ass Mor.snd Mor.snd σL ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 uL vL))
        (ratLtSubst σL _ _ ⟫ ratLtCong
          (Protop.Proof.ass qL Mor.fst σL ⟫ Proof.compCongR qL (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId qL)
          (binComp ratAdd σL _ _ ⟫ binCong ratAdd
            (Protop.Proof.ass Mor.fst Mor.snd σL ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 uL vL)
            (Protop.Proof.ass Mor.snd Mor.snd σL ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 uL vL))))
  let hSumL1 : CL ⊢ₜ (cutL (x +d y) ((a +ᵣ b) -ᵣ (δ₁ +ᵣ δ₂)) ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl CL)
      (Protop.Proof.sym (cutLSubst Mor.fst (x +d y) ((a +ᵣ b) -ᵣ (δ₁ +ᵣ δ₂)) ⟫
        cutLCong (Protop.Proof.ass realDAdd (Mor.pair x y) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp x y Mor.fst))
          (binComp ratAdd Mor.fst (a +ᵣ b) (ratNegT (δ₁ +ᵣ δ₂)) ⟫
            binCong ratAdd (binComp ratAdd Mor.fst a b) (Protop.Proof.ass ratNeg (δ₁ +ᵣ δ₂) Mor.fst ⟫ Proof.compCongR ratNeg (binComp ratAdd Mor.fst δ₁ δ₂))) ⟫
        realDAddL_cong xL yL qL))
      (existsIntroCtx (Mor.pair uL vL) (entailsCong (Protop.Proof.refl CL) (Protop.Proof.sym eqSubL)
        (andIntro hUL (andIntro hVL hSumLtL))))
  let hL : θ ⊢ₜ cutL (x +d y) ((a +ᵣ b) -ᵣ (δ₁ +ᵣ δ₂)) := existsElimCtx hExL hSumL1

  let hExU := realDRoundedUFwd (andElim2Ctx hx)
  let CU := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ ((a +ᵣ δ₁) ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
  let vU := bL +ᵣ d2L
  let hUU : CU ⊢ₜ cutU xL uL := andElim2Ctx (andElim2 _ _)
  let hVU : CU ⊢ₜ cutU yL vU :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
      (cutUSubst Mor.fst y (b +ᵣ δ₂) ⟫ cutUCong (Protop.Proof.refl yL) (binComp ratAdd Mor.fst b δ₂))
      (entailsSubst Mor.fst (andElim2Ctx hy)))
  let hULtQ : CU ⊢ₜ (uL <ᵣ (aL +ᵣ d1L)) :=
    entailsCong (Protop.Proof.refl CU) (ratLtCong (Protop.Proof.refl uL) (ratAddSubst Mor.fst a δ₁))
      (andElim1Ctx (andElim2 _ _))
  let hSumLtU : CU ⊢ₜ ((uL +ᵣ vU) <ᵣ ((aL +ᵣ bL) +ᵣ (d1L +ᵣ d2L))) :=
    let pR : ((aL +ᵣ d1L) +ᵣ (bL +ᵣ d2L)) ≅ ((aL +ᵣ bL) +ᵣ (d1L +ᵣ d2L)) :=
      ratPoly4 aL bL d1L d2L (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
        (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))) rfl
    predCong (ratLtCong (Protop.Proof.refl (uL +ᵣ vU)) pR) (ratAddLtMonoL hULtQ vU)
  let rU := (aL +ᵣ bL) +ᵣ (d1L +ᵣ d2L)
  let bodyU := cutU (xL ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutU (yL ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
    (((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)) <ᵣ (rU ∘ Mor.fst))
  let σU := Mor.pair (Mor.id (X := Γ ×ₜ ℚₜ)) (Mor.pair uL vU)
  let eqSubU : (bodyU ∘ σU) ≅ (cutU xL uL ∧ₜ cutU yL vU ∧ₜ ((uL +ᵣ vU) <ᵣ rU)) :=
    andSubst σU _ _ ⟫ andCong
      (cutUSubst σU _ _ ⟫ cutUCong (Protop.Proof.ass xL Mor.fst σU ⟫ Proof.compCongR xL (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId xL)
        (Protop.Proof.ass Mor.fst Mor.snd σU ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 uL vU))
      (andSubst σU _ _ ⟫ andCong
        (cutUSubst σU _ _ ⟫ cutUCong (Protop.Proof.ass yL Mor.fst σU ⟫ Proof.compCongR yL (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId yL)
          (Protop.Proof.ass Mor.snd Mor.snd σU ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 uL vU))
        (ratLtSubst σU _ _ ⟫ ratLtCong
          (binComp ratAdd σU _ _ ⟫ binCong ratAdd
            (Protop.Proof.ass Mor.fst Mor.snd σU ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 uL vU)
            (Protop.Proof.ass Mor.snd Mor.snd σU ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 uL vU))
          (Protop.Proof.ass rU Mor.fst σU ⟫ Proof.compCongR rU (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId rU)))
  let hSumU1 : CU ⊢ₜ (cutU (x +d y) ((a +ᵣ b) +ᵣ (δ₁ +ᵣ δ₂)) ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl CU)
      (Protop.Proof.sym (cutUSubst Mor.fst (x +d y) ((a +ᵣ b) +ᵣ (δ₁ +ᵣ δ₂)) ⟫
        cutUCong (Protop.Proof.ass realDAdd (Mor.pair x y) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp x y Mor.fst))
          (binComp ratAdd Mor.fst (a +ᵣ b) (δ₁ +ᵣ δ₂) ⟫ binCong ratAdd (binComp ratAdd Mor.fst a b) (binComp ratAdd Mor.fst δ₁ δ₂)) ⟫
        realDAddU_cong xL yL rU))
      (existsIntroCtx (Mor.pair uL vU) (entailsCong (Protop.Proof.refl CU) (Protop.Proof.sym eqSubU)
        (andIntro hUU (andIntro hVU hSumLtU))))
  let hU : θ ⊢ₜ cutU (x +d y) ((a +ᵣ b) +ᵣ (δ₁ +ᵣ δ₂)) := existsElimCtx hExU hSumU1
  andIntro hL hU

theorem realDAddCenter_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δ₁ δ₂ : Γ ⟶ ℚₜ}
    {hx : θ ⊢ₜ inCenter x a δ₁} {hy : θ ⊢ₜ inCenter y b δ₂}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) :
    (realDAddCenter hx hy).isPure = Bool.true := by
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDAddL_cong_isPure; have _ := @realDAddU_cong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @predCong_isPure; have _ := @ratPoly4_isPure
  have _ := realDAdd_isPure; have _ := realDOb_isPure; have _ := realDInc_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDMulCenter {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δa δb R : Γ ⟶ ℚₜ}
    (hDa : θ ⊢ₜ (ratZeroT <ᵣ δa)) (hDb : θ ⊢ₜ (ratZeroT <ᵣ δb))
    (hx : θ ⊢ₜ inCenter x a δa) (hy : θ ⊢ₜ inCenter y b δb)
    (hR : θ ⊢ₜ (((δa *ᵣ ratAbsT b +ᵣ ratAbsT a *ᵣ δb) +ᵣ (δa *ᵣ δb)) <ᵣ R)) :
    θ ⊢ₜ inCenter (x *d y) (a *ᵣ b) R :=
  let a1 := a -ᵣ δa; let a2 := a +ᵣ δa
  let b1 := b -ᵣ δb; let b2 := b +ᵣ δb
  let hAbsDa : θ ⊢ₜ (ratAbsT δa =ₜ δa) := impElim (andElim1Ctx (ratAbsSpec θ δa)) (ratLeOfLt hDa)
  let hAbsDb : θ ⊢ₜ (ratAbsT δb =ₜ δb) := impElim (andElim1Ctx (ratAbsSpec θ δb)) (ratLeOfLt hDb)
  let hAbsDaM : θ ⊢ₜ (ratAbsT (a1 -ᵣ a) =ₜ δa) :=
    eqTrans (entailsOfValid θ (eqOfProof (Proof.compCongR ratAbs
      (ratPoly2 a δa (.sub (.sub (.atom 0) (.atom 1)) (.atom 0)) (.neg (.atom 1)) rfl) ⟫ ratAbsNeg_cong δa))) hAbsDa
  let hAbsDaP : θ ⊢ₜ (ratAbsT (a2 -ᵣ a) =ₜ δa) :=
    eqTrans (entailsOfValid θ (eqOfProof (Proof.compCongR ratAbs
      (ratPoly2 a δa (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) (.atom 1) rfl)))) hAbsDa
  let hAbsDbM : θ ⊢ₜ (ratAbsT (b1 -ᵣ b) =ₜ δb) :=
    eqTrans (entailsOfValid θ (eqOfProof (Proof.compCongR ratAbs
      (ratPoly2 b δb (.sub (.sub (.atom 0) (.atom 1)) (.atom 0)) (.neg (.atom 1)) rfl) ⟫ ratAbsNeg_cong δb))) hAbsDb
  let hAbsDbP : θ ⊢ₜ (ratAbsT (b2 -ᵣ b) =ₜ δb) :=
    eqTrans (entailsOfValid θ (eqOfProof (Proof.compCongR ratAbs
      (ratPoly2 b δb (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) (.atom 1) rfl)))) hAbsDb
  let cornerBounds (u v : Γ ⟶ ℚₜ) (hu : θ ⊢ₜ (ratAbsT (u -ᵣ a) =ₜ δa)) (hv : θ ⊢ₜ (ratAbsT (v -ᵣ b) =ₜ δb)) :
      θ ⊢ₜ ((((a *ᵣ b) -ᵣ R) <ᵣ (u *ᵣ v)) ∧ₜ ((u *ᵣ v) <ᵣ ((a *ᵣ b) +ᵣ R))) :=
    let pDiff : ((u *ᵣ v) -ᵣ (a *ᵣ b)) ≅
        (((u -ᵣ a) *ᵣ b +ᵣ a *ᵣ (v -ᵣ b)) +ᵣ ((u -ᵣ a) *ᵣ (v -ᵣ b))) :=
      ratPoly4 u a v b (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
        (.add (.add (.mul (.sub (.atom 0) (.atom 1)) (.atom 3)) (.mul (.atom 1) (.sub (.atom 2) (.atom 3))))
          (.mul (.sub (.atom 0) (.atom 1)) (.sub (.atom 2) (.atom 3)))) rfl
    let hTri1 := ratAbsAddLe θ ((u -ᵣ a) *ᵣ b +ᵣ a *ᵣ (v -ᵣ b)) ((u -ᵣ a) *ᵣ (v -ᵣ b))
    let hTri2 := ratAddLeMonoL (ratAbsAddLe θ ((u -ᵣ a) *ᵣ b) (a *ᵣ (v -ᵣ b))) (ratAbsT ((u -ᵣ a) *ᵣ (v -ᵣ b)))
    let hTri := predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratLeTrans hTri1 hTri2)
    let eqAbsProd : ((ratAbsT ((u -ᵣ a) *ᵣ b) +ᵣ ratAbsT (a *ᵣ (v -ᵣ b))) +ᵣ ratAbsT ((u -ᵣ a) *ᵣ (v -ᵣ b))) ≅
        (((ratAbsT (u -ᵣ a) *ᵣ ratAbsT b) +ᵣ (ratAbsT a *ᵣ ratAbsT (v -ᵣ b))) +ᵣ (ratAbsT (u -ᵣ a) *ᵣ ratAbsT (v -ᵣ b))) :=
      binCong ratAdd (binCong ratAdd (ratAbsMul_cong (u -ᵣ a) b) (ratAbsMul_cong a (v -ᵣ b))) (ratAbsMul_cong (u -ᵣ a) (v -ᵣ b))
    let hAbsLtR : θ ⊢ₜ (ratAbsT ((u *ᵣ v) -ᵣ (a *ᵣ b)) <ᵣ R) :=
      ratLtOfLeOfLt
        (predEqCongR ratLeOp _
          (eqBinCong ratAdd (eqBinCong ratAdd (eqBinCong ratMul hu (eqReflEntails θ _)) (eqBinCong ratMul (eqReflEntails θ _) hv))
            (eqBinCong ratMul hu hv))
          (predCong (ratLeCong (Protop.Proof.refl _) eqAbsProd) hTri))
        hR
    let hBnd := ratAbsBound θ ((u *ᵣ v) -ᵣ (a *ᵣ b))
    let hHi1 : θ ⊢ₜ (((u *ᵣ v) -ᵣ (a *ᵣ b)) <ᵣ R) := ratLtOfLeOfLt (andElim1Ctx hBnd) hAbsLtR
    let hLo1 : θ ⊢ₜ (ratNegT ((u *ᵣ v) -ᵣ (a *ᵣ b)) <ᵣ R) := ratLtOfLeOfLt (andElim2Ctx hBnd) hAbsLtR
    let hHi : θ ⊢ₜ ((u *ᵣ v) <ᵣ ((a *ᵣ b) +ᵣ R)) :=
      predCong (ratLtCong (ratPoly3 u v (a *ᵣ b) (.add (.sub (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 2)) (.mul (.atom 0) (.atom 1)) rfl)
        (ratAddComm_cong R (a *ᵣ b))) (ratAddLtMonoL hHi1 (a *ᵣ b))
    let hLoNeg := iffValidFwd (ratNegLtIff (ratNegT ((u *ᵣ v) -ᵣ (a *ᵣ b))) R) hLo1
    let hLo : θ ⊢ₜ (((a *ᵣ b) -ᵣ R) <ᵣ (u *ᵣ v)) :=
      predCong (ratLtCong (ratAddComm_cong (ratNegT R) (a *ᵣ b))
        (ratPoly3 u v (a *ᵣ b) (.add (.neg (.neg (.sub (.mul (.atom 0) (.atom 1)) (.atom 2)))) (.atom 2)) (.mul (.atom 0) (.atom 1)) rfl))
        (ratAddLtMonoL hLoNeg (a *ᵣ b))
    andIntro hLo hHi
  let b11 := cornerBounds a1 b1 hAbsDaM hAbsDbM
  let b12 := cornerBounds a1 b2 hAbsDaM hAbsDbP
  let b21 := cornerBounds a2 b1 hAbsDaP hAbsDbM
  let b22 := cornerBounds a2 b2 hAbsDaP hAbsDbP
  let hMin : θ ⊢ₜ (((a *ᵣ b) -ᵣ R) <ᵣ ratCornerMin a1 a2 b1 b2) :=
    ratLtMinIntro (ratLtMinIntro (andElim1Ctx b11) (andElim1Ctx b12)) (ratLtMinIntro (andElim1Ctx b21) (andElim1Ctx b22))
  let hMax : θ ⊢ₜ (ratCornerMax a1 a2 b1 b2 <ᵣ ((a *ᵣ b) +ᵣ R)) :=
    ratMaxLtIntro (ratMaxLtIntro (andElim2Ctx b11) (andElim2Ctx b12)) (ratMaxLtIntro (andElim2Ctx b21) (andElim2Ctx b22))
  andIntro
    (realDMulLIntro (andElim1Ctx hx) (andElim2Ctx hx) (andElim1Ctx hy) (andElim2Ctx hy) hMin)
    (realDMulUIntro (andElim1Ctx hx) (andElim2Ctx hx) (andElim1Ctx hy) (andElim2Ctx hy) hMax)

theorem realDMulCenter_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δa δb R : Γ ⟶ ℚₜ}
    {hDa : θ ⊢ₜ (ratZeroT <ᵣ δa)} {hDb : θ ⊢ₜ (ratZeroT <ᵣ δb)}
    {hx : θ ⊢ₜ inCenter x a δa} {hy : θ ⊢ₜ inCenter y b δb}
    {hR : θ ⊢ₜ (((δa *ᵣ ratAbsT b +ᵣ ratAbsT a *ᵣ δb) +ᵣ (δa *ᵣ δb)) <ᵣ R)}
    (h1 : hDa.isPure = Bool.true) (h2 : hDb.isPure = Bool.true)
    (h3 : hx.isPure = Bool.true) (h4 : hy.isPure = Bool.true) (h5 : hR.isPure = Bool.true) :
    (realDMulCenter hDa hDb hx hy hR).isPure = Bool.true := by
  have _ := @ratAbsSpec_isPure; have _ := @ratAbsNeg_cong_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratAbsAddLe_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAbsBound_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratLtMinIntro_isPure; have _ := @ratMaxLtIntro_isPure
  have _ := @realDMulLIntro_isPure; have _ := @realDMulUIntro_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @rAddComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := @ratMin_isPure; have _ := @ratMax_isPure
  prove_pure

-- ============================================================
-- 2. Pure Commutative Ring Structures & Normalizers on `ℝ_D`, `ℝ_C`
-- ============================================================

private def ratTwoQ {Γ : Ob} : Γ ⟶ ℚₜ := ratOfNat (natNumT 2)

private theorem ratTwoQ_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratTwoQ (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOfNatMor_isPure; prove_pure

private def ratOnePlusOne_eq_two {Γ : Ob} : (ratOneT (Γ := Γ) +ᵣ ratOneT) ≅ ratTwoQ :=
  binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
  ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫
  Proof.compCongR ratOfNatMor
    (binCong add (Protop.Proof.refl (natNumT 1)) (natNumSucc_cong 0) ⟫
     addSucR_cong (natNumT 1) (natNumT 0) ⟫
     Proof.compCongR Mor.suc (addZeroR_cong (natNumT 1)) ⟫
     Protop.Proof.sym (natNumSucc_cong 1))

private def ratZeroLtTwo {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (ratZeroT <ᵣ ratTwoQ) :=
  let h01 := ratZeroLtOne θ
  let h1 : θ ⊢ₜ (ratZeroT <ᵣ (ratOneT +ᵣ ratOneT)) :=
    ratLtTrans h01 (predCong (ratLtCong (ratAddZeroR_cong ratOneT) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT h01))
  predCong (ratLtCong (Protop.Proof.refl ratZeroT) ratOnePlusOne_eq_two) h1

private theorem ratZeroLtTwo_helpers_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (ratOnePlusOne_eq_two (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ}, θ.isPure = Bool.true → (ratZeroLtTwo θ).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Γ hΓ
    have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratOfNatAdd_cong_isPure
    have _ := @natNumSucc_cong_isPure; have _ := @addSucR_cong_isPure; have _ := @addZeroR_cong_isPure
    have _ := ratOfNatMor_isPure; have _ := ratAdd_isPure; have _ := ratOneUniv_isPure
    prove_pure
  · intro Γ θ hθ
    have _ := @ratZeroLtOne_isPure; have _ := @ratLtTrans_isPure; have _ := @ratAddLtMonoR_isPure
    have _ := @rAddZeroR_cong_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
    have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratOfNatAdd_cong_isPure
    have _ := @natNumSucc_cong_isPure; have _ := @addSucR_cong_isPure; have _ := @addZeroR_cong_isPure
    have _ := ratOfNatMor_isPure; have _ := ratAdd_isPure; have _ := ratOneUniv_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
    prove_pure

private def ratOneLeTwo {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (ratOneT ≤ᵣ ratTwoQ) :=
  let h := ratAddLeMonoR (ratOneT (Γ := Γ)) (ratLeOfLt (ratZeroLtOne θ))
  predCong (ratLeCong (ratAddZeroR_cong ratOneT) ratOnePlusOne_eq_two) h

private theorem ratOneLeTwo_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (ratOneLeTwo θ).isPure = Bool.true := by
  have ⟨_, _⟩ := ratZeroLtTwo_helpers_isPure
  have _ := @ratAddLeMonoR_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratZeroLtOne_isPure
  have _ := @predCong_isPure; have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratOneUniv_isPure; have _ := ratOfNatMor_isPure; have _ := ratLeOp_isPure
  prove_pure

private def inCenterPairIntro {Δ Γ : Ob} {θ : Pred Δ}
    (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) (ε : Γ ⟶ ℚₜ) (c : Δ ⟶ ℚₜ)
    (hx : θ ⊢ₜ inCenter (x ∘ σ) c (ε ∘ σ))
    (hy : θ ⊢ₜ inCenter (y ∘ σ) c (ε ∘ σ)) :
    θ ⊢ₜ (existsₜ (X := ℚₜ) (inCenter (x ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst) ∧ₜ
      inCenter (y ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst)) ∘ σ) :=
  let m := σ ×ₘ (Mor.id (X := ℚₜ))
  let tau : Δ ⟶ (Δ ×ₜ ℚₜ) := Mor.pair Mor.id c
  let pX : ((x ∘ Mor.fst) ∘ m) ≅ ((x ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass x σ Mor.fst)
  let pY : ((y ∘ Mor.fst) ∘ m) ≅ ((y ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass y Mor.fst m ⟫ Proof.compCongR y (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass y σ Mor.fst)
  let pE : ((ε ∘ Mor.fst) ∘ m) ≅ ((ε ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass ε Mor.fst m ⟫ Proof.compCongR ε (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass ε σ Mor.fst)
  let pC : (Mor.snd ∘ m) ≅ (Mor.snd (X := Δ) (Y := ℚₜ)) :=
    Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqEx : (existsₜ (X := ℚₜ) (inCenter (x ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst) ∧ₜ
        inCenter (y ∘ Mor.fst) Mor.snd (ε ∘ Mor.fst)) ∘ σ) ≅
      existsₜ (X := ℚₜ) (inCenter ((x ∘ σ) ∘ Mor.fst) Mor.snd ((ε ∘ σ) ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ σ) ∘ Mor.fst) Mor.snd ((ε ∘ σ) ∘ Mor.fst)) :=
    existsSubst σ _ ⟫ existsCong (andSubst m _ _ ⟫ andCong
      (inCenterSubst m _ _ _ ⟫ inCenterCong pX pC pE)
      (inCenterSubst m _ _ _ ⟫ inCenterCong pY pC pE))
  let eqSub : ((inCenter ((x ∘ σ) ∘ Mor.fst) Mor.snd ((ε ∘ σ) ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ σ) ∘ Mor.fst) Mor.snd ((ε ∘ σ) ∘ Mor.fst)) ∘ tau) ≅
      (inCenter (x ∘ σ) c (ε ∘ σ) ∧ₜ inCenter (y ∘ σ) c (ε ∘ σ)) :=
    andSubst tau _ _ ⟫ andCong
      (inCenterSubst tau _ _ _ ⟫ inCenterCong
        (Protop.Proof.ass (x ∘ σ) Mor.fst tau ⟫ Proof.compCongR (x ∘ σ) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (x ∘ σ))
        (Protop.Proof.pair2 Mor.id c)
        (Protop.Proof.ass (ε ∘ σ) Mor.fst tau ⟫ Proof.compCongR (ε ∘ σ) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (ε ∘ σ)))
      (inCenterSubst tau _ _ _ ⟫ inCenterCong
        (Protop.Proof.ass (y ∘ σ) Mor.fst tau ⟫ Proof.compCongR (y ∘ σ) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (y ∘ σ))
        (Protop.Proof.pair2 Mor.id c)
        (Protop.Proof.ass (ε ∘ σ) Mor.fst tau ⟫ Proof.compCongR (ε ∘ σ) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (ε ∘ σ)))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqEx)
    (existsIntroCtx c (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro hx hy)))

private theorem inCenterPairIntro_isPure {Δ Γ : Ob} {θ : Pred Δ}
    {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_D} {ε : Γ ⟶ ℚₜ} {c : Δ ⟶ ℚₜ}
    {hx : θ ⊢ₜ inCenter (x ∘ σ) c (ε ∘ σ)} {hy : θ ⊢ₜ inCenter (y ∘ σ) c (ε ∘ σ)}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) :
    (inCenterPairIntro σ x y ε c hx hy).isPure = Bool.true := by
  have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

private def realDEqUnivOfApprox {Γ : Ob} (x y : Γ ⟶ ℝ_D)
    (h : Unit → (((tt (Γ := Γ) ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)))) :
    x ≅ y :=
  Protop.Proof.delayFalse
    (fun () => proofOfEq (validOfTtEntails (realDEqOfApprox (h ()))))
    (proofOfEq_extEq _ rfl)

private theorem realDEqUnivOfApprox_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    {h : Unit → (((tt (Γ := Γ) ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
      existsₜ (X := ℚₜ) (inCenter ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
        inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)))}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hh : (h ()).isPure = Bool.true) :
    (realDEqUnivOfApprox x y h).isPure = Bool.true := by
  have _ := hx; have _ := hy
  have _ := @realDEqOfApprox_isPure; have _ := @validOfTtEntails_isPure; have _ := @proofOfEq_isPure
  have _ := @inCenter_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realDMulCenterUniform {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δ M R : Γ ⟶ ℚₜ}
    (hDPos : θ ⊢ₜ (ratZeroT <ᵣ δ)) (hDLe1 : θ ⊢ₜ (δ ≤ᵣ ratOneT))
    (hx : θ ⊢ₜ inCenter x a δ) (hy : θ ⊢ₜ inCenter y b δ)
    (haM : θ ⊢ₜ (ratAbsT a ≤ᵣ M)) (hbM : θ ⊢ₜ (ratAbsT b ≤ᵣ M))
    (hR : θ ⊢ₜ ((δ *ᵣ ((M +ᵣ M) +ᵣ ratOneT)) <ᵣ R)) :
    θ ⊢ₜ inCenter (x *d y) (a *ᵣ b) R :=
  let hD0 := ratLeOfLt hDPos
  let hT1 : θ ⊢ₜ ((δ *ᵣ ratAbsT b) ≤ᵣ (δ *ᵣ M)) :=
    predCong (ratLeCong (ratMulComm_cong (ratAbsT b) δ) (ratMulComm_cong M δ))
      (ratMulLeMonoR hbM hD0)
  let hT2 : θ ⊢ₜ ((ratAbsT a *ᵣ δ) ≤ᵣ (M *ᵣ δ)) := ratMulLeMonoR haM hD0
  let hT3 : θ ⊢ₜ ((δ *ᵣ δ) ≤ᵣ (δ *ᵣ ratOneT)) :=
    predCong (ratLeCong (ratMulComm_cong δ δ) (ratMulComm_cong ratOneT δ))
      (ratMulLeMonoR hDLe1 hD0)
  let hSumLe : θ ⊢ₜ (((δ *ᵣ ratAbsT b +ᵣ ratAbsT a *ᵣ δ) +ᵣ (δ *ᵣ δ)) ≤ᵣ
      ((δ *ᵣ M +ᵣ M *ᵣ δ) +ᵣ (δ *ᵣ ratOneT))) :=
    ratAddLeMono (ratAddLeMono hT1 hT2) hT3
  let pMul : ((δ *ᵣ M +ᵣ M *ᵣ δ) +ᵣ (δ *ᵣ ratOneT)) ≅ (δ *ᵣ ((M +ᵣ M) +ᵣ ratOneT)) :=
    ratPoly3 δ M ratOneT
      (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 0))) (.mul (.atom 0) (.atom 2)))
      (.mul (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.atom 2))) rfl
  let hLtR : θ ⊢ₜ (((δ *ᵣ ratAbsT b +ᵣ ratAbsT a *ᵣ δ) +ᵣ (δ *ᵣ δ)) <ᵣ R) :=
    ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) pMul) hSumLe) hR
  realDMulCenter hDPos hDPos hx hy hLtR

private theorem realDMulCenterUniform_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {a b δ M R : Γ ⟶ ℚₜ}
    {hDPos : θ ⊢ₜ (ratZeroT <ᵣ δ)} {hDLe1 : θ ⊢ₜ (δ ≤ᵣ ratOneT)}
    {hx : θ ⊢ₜ inCenter x a δ} {hy : θ ⊢ₜ inCenter y b δ}
    {haM : θ ⊢ₜ (ratAbsT a ≤ᵣ M)} {hbM : θ ⊢ₜ (ratAbsT b ≤ᵣ M)}
    {hR : θ ⊢ₜ ((δ *ᵣ ((M +ᵣ M) +ᵣ ratOneT)) <ᵣ R)}
    (h1 : hDPos.isPure = Bool.true) (h2 : hDLe1.isPure = Bool.true)
    (h3 : hx.isPure = Bool.true) (h4 : hy.isPure = Bool.true)
    (h5 : haM.isPure = Bool.true) (h6 : hbM.isPure = Bool.true) (h7 : hR.isPure = Bool.true) :
    (realDMulCenterUniform hDPos hDLe1 hx hy haM hbM hR).isPure = Bool.true := by
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @realDMulCenter_isPure; have _ := @rMulComm_cong_isPure; have _ := @ratPoly3_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := ratMul_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratOneUniv_isPure
  have _ := ratLeOp_isPure
  prove_pure

private def ratScaledStepPos {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    (hU : θ ⊢ₜ (ratZeroT <ᵣ U)) (hR : θ ⊢ₜ (ratZeroT <ᵣ R)) (hS : θ ⊢ₜ (ratOneT ≤ᵣ S)) :
    let δ := ratMin U (ratHalf (R *ᵣ ratInvTotalT S))
    (θ ⊢ₜ (ratZeroT <ᵣ δ)) × (θ ⊢ₜ (δ ≤ᵣ U)) × (θ ⊢ₜ ((δ *ᵣ S) <ᵣ R)) × (θ ⊢ₜ (δ <ᵣ R)) :=
  let hSPos := ratLtOfLtOfLe (ratZeroLtOne θ) hS
  let hInvPos := ratInvPos hSPos
  let q := ratHalf (R *ᵣ ratInvTotalT S)
  let δ := ratMin U q
  let hQPos : θ ⊢ₜ (ratZeroT <ᵣ q) := ratHalfPos (ratMulPos hR hInvPos)
  let hDPos : θ ⊢ₜ (ratZeroT <ᵣ δ) := ratMinPos hU hQPos
  let hDLeU : θ ⊢ₜ (δ ≤ᵣ U) := ratMinLeL θ U q
  let hDLeQ : θ ⊢ₜ (δ ≤ᵣ q) := ratMinLeR θ U q
  let hDLtRInv : θ ⊢ₜ (δ <ᵣ (R *ᵣ ratInvTotalT S)) :=
    ratLtOfLeOfLt hDLeQ (ratHalfLtSelf (ratMulPos hR hInvPos))
  let hMulLt : θ ⊢ₜ ((δ *ᵣ S) <ᵣ R) :=
    let h1 := ratMulLtMonoR hDLtRInv hSPos
    let pR : ((R *ᵣ ratInvTotalT S) *ᵣ S) ≅ (R *ᵣ (ratInvTotalT S *ᵣ S)) :=
      ratPoly3 R (ratInvTotalT S) S
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
    let h2 := predEqCongR ratLtOp _
      (eqBinCong ratMul (eqReflEntails θ R) (ratMulInvL (ratPosNeZero hSPos)))
      (predCong (ratLtCong (Protop.Proof.refl (δ *ᵣ S)) pR) h1)
    predCong (ratLtCong (Protop.Proof.refl (δ *ᵣ S)) (ratMulOneR_cong R)) h2
  let hInv1 : θ ⊢ₜ (ratInvTotalT (ratOneT (Γ := Γ)) =ₜ ratOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (ratMulOneL_cong (ratInvTotalT ratOneT)))))
      (ratMulInvR (ratPosNeZero (ratZeroLtOne θ)))
  let hInvLe1 : θ ⊢ₜ (ratInvTotalT S ≤ᵣ ratOneT) :=
    predEqCongR ratLeOp (ratInvTotalT S) hInv1 (ratInvAntiLe (ratZeroLtOne θ) hS)
  let hInvMulLeR : θ ⊢ₜ ((R *ᵣ ratInvTotalT S) ≤ᵣ R) :=
    let h1 := ratMulLeMonoR hInvLe1 (ratLeOfLt hR)
    predCong (ratLeCong (ratMulComm_cong (ratInvTotalT S) R) (ratMulOneL_cong R)) h1
  ⟨hDPos, hDLeU, hMulLt, ratLtOfLtOfLe hDLtRInv hInvMulLeR⟩

private theorem ratScaledStepPos_isPure {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    {hU : θ ⊢ₜ (ratZeroT <ᵣ U)} {hR : θ ⊢ₜ (ratZeroT <ᵣ R)} {hS : θ ⊢ₜ (ratOneT ≤ᵣ S)}
    (h1 : hU.isPure = Bool.true) (h2 : hR.isPure = Bool.true) (h3 : hS.isPure = Bool.true) :
    let st := ratScaledStepPos hU hR hS
    st.1.isPure = Bool.true ∧ st.2.1.isPure = Bool.true ∧
    st.2.2.1.isPure = Bool.true ∧ st.2.2.2.isPure = Bool.true := by
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratInvPos_isPure; have _ := @ratMulPos_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratHalfLtSelf_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratPoly3_isPure; have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := @ratMulInvL_isPure; have _ := @ratMulInvR_isPure; have _ := @ratPosNeZero_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratInvAntiLe_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := ratRingOps_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := ratMul_isPure
  have _ := ratInvTotal_isPure; have _ := @ratMin_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  refine ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private def ratScaledStepD {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    (hU : θ ⊢ₜ (ratZeroT <ᵣ U)) (hR : θ ⊢ₜ (ratZeroT <ᵣ R)) (hS : θ ⊢ₜ (ratOneT ≤ᵣ S)) :=
  (ratScaledStepPos hU hR hS).1

private def ratScaledStepLeU {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    (hU : θ ⊢ₜ (ratZeroT <ᵣ U)) (hR : θ ⊢ₜ (ratZeroT <ᵣ R)) (hS : θ ⊢ₜ (ratOneT ≤ᵣ S)) :=
  (ratScaledStepPos hU hR hS).2.1

private def ratScaledStepMulLt {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    (hU : θ ⊢ₜ (ratZeroT <ᵣ U)) (hR : θ ⊢ₜ (ratZeroT <ᵣ R)) (hS : θ ⊢ₜ (ratOneT ≤ᵣ S)) :=
  (ratScaledStepPos hU hR hS).2.2.1

private def ratScaledStepLtR {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    (hU : θ ⊢ₜ (ratZeroT <ᵣ U)) (hR : θ ⊢ₜ (ratZeroT <ᵣ R)) (hS : θ ⊢ₜ (ratOneT ≤ᵣ S)) :=
  (ratScaledStepPos hU hR hS).2.2.2

private theorem ratScaledStepD_isPure {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    {hU : θ ⊢ₜ (ratZeroT <ᵣ U)} {hR : θ ⊢ₜ (ratZeroT <ᵣ R)} {hS : θ ⊢ₜ (ratOneT ≤ᵣ S)}
    (h1 : hU.isPure = Bool.true) (h2 : hR.isPure = Bool.true) (h3 : hS.isPure = Bool.true) :
    (ratScaledStepD hU hR hS).isPure = Bool.true :=
  (ratScaledStepPos_isPure h1 h2 h3).1

private theorem ratScaledStepLeU_isPure {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    {hU : θ ⊢ₜ (ratZeroT <ᵣ U)} {hR : θ ⊢ₜ (ratZeroT <ᵣ R)} {hS : θ ⊢ₜ (ratOneT ≤ᵣ S)}
    (h1 : hU.isPure = Bool.true) (h2 : hR.isPure = Bool.true) (h3 : hS.isPure = Bool.true) :
    (ratScaledStepLeU hU hR hS).isPure = Bool.true :=
  (ratScaledStepPos_isPure h1 h2 h3).2.1

private theorem ratScaledStepMulLt_isPure {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    {hU : θ ⊢ₜ (ratZeroT <ᵣ U)} {hR : θ ⊢ₜ (ratZeroT <ᵣ R)} {hS : θ ⊢ₜ (ratOneT ≤ᵣ S)}
    (h1 : hU.isPure = Bool.true) (h2 : hR.isPure = Bool.true) (h3 : hS.isPure = Bool.true) :
    (ratScaledStepMulLt hU hR hS).isPure = Bool.true :=
  (ratScaledStepPos_isPure h1 h2 h3).2.2.1

private theorem ratScaledStepLtR_isPure {Γ : Ob} {θ : Pred Γ} {U R S : Γ ⟶ ℚₜ}
    {hU : θ ⊢ₜ (ratZeroT <ᵣ U)} {hR : θ ⊢ₜ (ratZeroT <ᵣ R)} {hS : θ ⊢ₜ (ratOneT ≤ᵣ S)}
    (h1 : hU.isPure = Bool.true) (h2 : hR.isPure = Bool.true) (h3 : hS.isPure = Bool.true) :
    (ratScaledStepLtR hU hR hS).isPure = Bool.true :=
  (ratScaledStepPos_isPure h1 h2 h3).2.2.2

private theorem realDZeroUniv_isPure : realDZeroUniv.isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure; prove_pure

private theorem realDOneUniv_isPure : realDOneUniv.isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; have _ := ratOneUniv_isPure; prove_pure
private def ratHalfSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a : Γ ⟶ ℚₜ) :
    (ratHalf a ∘ σ) ≅ ratHalf (a ∘ σ) :=
  binComp ratMul σ a (ratPow2InvT (natSucT natZeroT)) ⟫
  binCong ratMul (Protop.Proof.refl (a ∘ σ))
    (ratPow2InvSubst σ (natSucT natZeroT) ⟫
     ratPow2InvCong (Protop.Proof.ass Mor.suc natZeroT σ ⟫ Proof.compCongR Mor.suc (natZeroSubst σ)))

private theorem ratHalfSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratHalfSubst σ a).isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def ratLtZeroSubst {Δ Γ : Ob} {θ : Pred Γ} (σ : Δ ⟶ Γ) {a : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT <ᵣ a)) : (θ ∘ σ) ⊢ₜ (ratZeroT <ᵣ (a ∘ σ)) :=
  entailsCong (Protop.Proof.refl (θ ∘ σ))
    (ratLtSubst σ ratZeroT a ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.refl (a ∘ σ)))
    (entailsSubst σ h)

private theorem ratLtZeroSubst_isPure {Δ Γ : Ob} {θ : Pred Γ} {σ : Δ ⟶ Γ} {a : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (ratZeroT <ᵣ a)} (hσ : σ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratLtZeroSubst σ h).isPure = Bool.true := by
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; prove_pure

private def ratLtZeroFst {Γ X : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ X)} {a : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT <ᵣ a)) : (θ ∘ Mor.fst ∧ₜ ψ) ⊢ₜ (ratZeroT <ᵣ (a ∘ Mor.fst)) :=
  entailsTrans (andElim1 (θ ∘ Mor.fst) ψ) (ratLtZeroSubst Mor.fst h)

private theorem ratLtZeroFst_isPure {Γ X : Ob} {θ : Pred Γ} {ψ : Pred (Γ ×ₜ X)} {a : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (ratZeroT <ᵣ a)} (hX : X.isPure = Bool.true) (hψ : ψ.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratLtZeroFst (ψ := ψ) h).isPure = Bool.true := by
  have _ := @ratLtZeroSubst_isPure; prove_pure

private def inCenterStep {Γ X : Ob} {θ : Pred (Γ ×ₜ X)} {x : Γ ⟶ ℝ_D} {c δ : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (inCenter x c δ ∘ Mor.fst)) :
    θ ⊢ₜ inCenter (x ∘ Mor.fst) (c ∘ Mor.fst) (δ ∘ Mor.fst) :=
  entailsCong (Protop.Proof.refl θ) (inCenterSubst Mor.fst x c δ) h

private theorem inCenterStep_isPure {Γ X : Ob} {θ : Pred (Γ ×ₜ X)} {x : Γ ⟶ ℝ_D} {c δ : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (inCenter x c δ ∘ Mor.fst)} (hh : h.isPure = Bool.true) :
    (inCenterStep h).isPure = Bool.true := by
  have _ := @inCenterSubst_isPure; prove_pure

private def realDAddComp {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x +d y) ∘ σ) ≅ ((x ∘ σ) +d (y ∘ σ)) :=
  binComp realDAdd σ x y

private def realDMulComp {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x *d y) ∘ σ) ≅ ((x ∘ σ) *d (y ∘ σ)) :=
  binComp realDMul σ x y

private theorem realDCompHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_D},
      σ.isPure = Bool.true → x.isPure = Bool.true → y.isPure = Bool.true →
      (realDAddComp σ x y).isPure = Bool.true ∧ (realDMulComp σ x y).isPure = Bool.true) := by
  intro Δ Γ σ x y hσ hx hy
  have _ := realDOb_isPure; have _ := realDAdd_isPure; have _ := realDMul_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def realDZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realDZeroT (Γ := Γ) ∘ σ) ≅ realDZeroT :=
  Protop.Proof.ass realDZeroUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realDZeroUniv (Proof.bangComp σ)

private def realDOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realDOneT (Γ := Γ) ∘ σ) ≅ realDOneT :=
  Protop.Proof.ass realDOneUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realDOneUniv (Proof.bangComp σ)

private theorem realDZeroOneSubstHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ}, Γ.isPure = Bool.true → σ.isPure = Bool.true →
      (realDZeroSubst σ).isPure = Bool.true ∧ (realDOneSubst σ).isPure = Bool.true) := by
  intro Δ Γ σ hΓ hσ
  have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def withCenter {Γ : Ob} {θ ψ : Pred Γ} (x : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ)
    (hPos : θ ⊢ₜ (ratZeroT <ᵣ δ))
    (hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter (x ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  existsElimCtx (realDCenterEx θ x δ hPos) hStep

private theorem withCenter_isPure {Γ : Ob} {θ ψ : Pred Γ} {x : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    {hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)}
    {hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter (x ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)) ⊢ₜ (ψ ∘ Mor.fst)}
    (hx : x.isPure = Bool.true) (h1 : hPos.isPure = Bool.true) (h2 : hStep.isPure = Bool.true) :
    (withCenter x δ hPos hStep).isPure = Bool.true := by
  have _ := @realDCenterEx_isPure; have _ := @inCenter_isPure; have _ := ratOb_isPure
  prove_pure

-- Clean 2- and 3-variable bracketing helpers
private def inCenter2 {Γ : Ob} (x y : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ (ℚₜ ×ₜ ℚₜ)) :=
  inCenter (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (δ ∘ Mor.fst) ∧ₜ
  inCenter (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst)

private theorem inCenter2_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hδ : δ.isPure = Bool.true) :
    (inCenter2 x y δ).isPure = Bool.true := by
  have _ := @inCenter_isPure; prove_pure

private def with2Centers {Γ : Ob} {θ ψ : Pred Γ} (x y : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ)
    (hPos : θ ⊢ₜ (ratZeroT <ᵣ δ))
    (hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter2 x y δ) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  withCenter x δ hPos (
    let Γ₁ := Γ ×ₜ ℚₜ
    let θ₁ : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ inCenter (x ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)
    withCenter (y ∘ Mor.fst) (δ ∘ Mor.fst) (ratLtZeroFst hPos) (
      let Γ₂ := Γ₁ ×ₜ ℚₜ
      let θ₂ : Pred Γ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter ((y ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((δ ∘ Mor.fst) ∘ Mor.fst)
      let π : Γ₂ ⟶ Γ := Mor.fst ∘ Mor.fst
      let u : Γ₂ ⟶ ℚₜ := Mor.snd ∘ Mor.fst
      let v : Γ₂ ⟶ ℚₜ := Mor.snd
      let σ : Γ₂ ⟶ (Γ ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.pair π (Mor.pair u v)
      let hTheta2 : θ₂ ⊢ₜ ((θ ∘ Mor.fst) ∘ σ) :=
        entailsCong (Protop.Proof.refl θ₂)
          (Protop.Proof.sym (Protop.Proof.ass θ Mor.fst σ ⟫ Proof.compCongR θ (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
            Protop.Proof.sym (Protop.Proof.ass θ Mor.fst Mor.fst)))
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))
      let hInX : θ₂ ⊢ₜ (inCenter (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (δ ∘ Mor.fst) ∘ σ) :=
        let eqSub := inCenterSubst σ (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (δ ∘ Mor.fst) ⟫
          inCenterCong
            (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
              Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
            (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 π (Mor.pair u v)) ⟫
              Protop.Proof.pair1 u v)
            (Protop.Proof.ass δ Mor.fst σ ⟫ Proof.compCongR δ (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
              Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst))
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqSub)
          (inCenterStep (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))))
      let hInY : θ₂ ⊢ₜ (inCenter (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst) ∘ σ) :=
        let eqSub := inCenterSubst σ (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst) ⟫
          inCenterCong
            (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
              Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))
            (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 π (Mor.pair u v)) ⟫
              Protop.Proof.pair2 u v)
            (Protop.Proof.ass δ Mor.fst σ ⟫ Proof.compCongR δ (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
              Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst))
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqSub) (andElim2 _ _)
      let hAnt : θ₂ ⊢ₜ (((θ ∘ Mor.fst) ∧ₜ inCenter2 x y δ) ∘ σ) :=
        entailsCong (Protop.Proof.refl θ₂)
          (Protop.Proof.sym (andSubst σ _ _ ⟫ andCong (Protop.Proof.refl _) (andSubst σ _ _)))
          (andIntro hTheta2 (andIntro hInX hInY))
      let hRes := entailsTrans hAnt (entailsSubst σ hStep)
      entailsCong (Protop.Proof.refl θ₂)
        (Protop.Proof.ass ψ Mor.fst σ ⟫ Proof.compCongR ψ (Protop.Proof.pair1 π (Mor.pair u v)) ⟫
          Protop.Proof.sym (Protop.Proof.ass ψ Mor.fst Mor.fst))
        hRes))

private theorem with2Centers_isPure {Γ : Ob} {θ ψ : Pred Γ} {x y : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    {hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)}
    {hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter2 x y δ) ⊢ₜ (ψ ∘ Mor.fst)}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true)
    (h1 : hPos.isPure = Bool.true) (h2 : hStep.isPure = Bool.true) :
    (with2Centers x y δ hPos hStep).isPure = Bool.true := by
  have _ := hx; have _ := hy; have _ := h1; have _ := h2
  have _ := @withCenter_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

private def inCenter3 {Γ : Ob} (x y z : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ) :
    Pred (Γ ×ₜ ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ)) :=
  inCenter (x ∘ Mor.fst) ((Mor.fst ∘ Mor.fst) ∘ Mor.snd) (δ ∘ Mor.fst) ∧ₜ
  inCenter (y ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) ∘ Mor.snd) (δ ∘ Mor.fst) ∧ₜ
  inCenter (z ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst)

private theorem inCenter3_isPure {Γ : Ob} {x y z : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hz : z.isPure = Bool.true)
    (hδ : δ.isPure = Bool.true) :
    (inCenter3 x y z δ).isPure = Bool.true := by
  have _ := @inCenter_isPure; prove_pure

private def with3Centers {Γ : Ob} {θ ψ : Pred Γ} (x y z : Γ ⟶ ℝ_D) (δ : Γ ⟶ ℚₜ)
    (hPos : θ ⊢ₜ (ratZeroT <ᵣ δ))
    (hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter3 x y z δ) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  with2Centers x y δ hPos (
    let Γ₁ := Γ ×ₜ (ℚₜ ×ₜ ℚₜ)
    let θ₁ : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ inCenter2 x y δ
    withCenter (z ∘ Mor.fst) (δ ∘ Mor.fst) (ratLtZeroFst hPos) (
      let Γ₂ := Γ₁ ×ₜ ℚₜ
      let θ₂ : Pred Γ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter ((z ∘ Mor.fst) ∘ Mor.fst) Mor.snd ((δ ∘ Mor.fst) ∘ Mor.fst)
      let π : Γ₂ ⟶ Γ := Mor.fst ∘ Mor.fst
      let p12 : Γ₂ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.snd ∘ Mor.fst
      let u : Γ₂ ⟶ ℚₜ := Mor.fst ∘ p12
      let v : Γ₂ ⟶ ℚₜ := Mor.snd ∘ p12
      let w : Γ₂ ⟶ ℚₜ := Mor.snd
      let σ : Γ₂ ⟶ (Γ ×ₜ ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ)) := Mor.pair π (Mor.pair p12 w)
      let pFstS : (Mor.fst ∘ σ) ≅ π := Protop.Proof.pair1 π (Mor.pair p12 w)
      let pSndS : (Mor.snd ∘ σ) ≅ Mor.pair p12 w := Protop.Proof.pair2 π (Mor.pair p12 w)
      let pUS : (((Mor.fst ∘ Mor.fst) ∘ Mor.snd) ∘ σ) ≅ u :=
        Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.snd σ ⟫
        Proof.compCongR (Mor.fst ∘ Mor.fst) pSndS ⟫
        Protop.Proof.ass Mor.fst Mor.fst (Mor.pair p12 w) ⟫
        Proof.compCongR Mor.fst (Protop.Proof.pair1 p12 w)
      let pVS : (((Mor.snd ∘ Mor.fst) ∘ Mor.snd) ∘ σ) ≅ v :=
        Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.snd σ ⟫
        Proof.compCongR (Mor.snd ∘ Mor.fst) pSndS ⟫
        Protop.Proof.ass Mor.snd Mor.fst (Mor.pair p12 w) ⟫
        Proof.compCongR Mor.snd (Protop.Proof.pair1 p12 w)
      let pWS : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ w :=
        Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd pSndS ⟫ Protop.Proof.pair2 p12 w
      let pD : ((δ ∘ Mor.fst) ∘ σ) ≅ (δ ∘ π) := Protop.Proof.ass δ Mor.fst σ ⟫ Proof.compCongR δ pFstS
      let h12Sub : θ₂ ⊢ₜ (inCenter2 x y δ ∘ Mor.fst) :=
        entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
      let hIn12 := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst _ _) h12Sub
      let hInX : θ₂ ⊢ₜ (inCenter (x ∘ Mor.fst) ((Mor.fst ∘ Mor.fst) ∘ Mor.snd) (δ ∘ Mor.fst) ∘ σ) :=
        let eqS := inCenterSubst σ _ _ _ ⟫ inCenterCong
          (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x pFstS ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
          pUS (pD ⟫ Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst))
        let eqF : (inCenter (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (δ ∘ Mor.fst) ∘ Mor.fst) ≅
            inCenter ((x ∘ Mor.fst) ∘ Mor.fst) u ((δ ∘ Mor.fst) ∘ Mor.fst) :=
          inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.fst Mor.snd Mor.fst) (Protop.Proof.refl _)
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqS)
          (entailsCong (Protop.Proof.refl θ₂) eqF (andElim1Ctx hIn12))
      let hInY : θ₂ ⊢ₜ (inCenter (y ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) ∘ Mor.snd) (δ ∘ Mor.fst) ∘ σ) :=
        let eqS := inCenterSubst σ _ _ _ ⟫ inCenterCong
          (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y pFstS ⟫ Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))
          pVS (pD ⟫ Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst))
        let eqF : (inCenter (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst) ∘ Mor.fst) ≅
            inCenter ((y ∘ Mor.fst) ∘ Mor.fst) v ((δ ∘ Mor.fst) ∘ Mor.fst) :=
          inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst) (Protop.Proof.refl _)
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqS)
          (entailsCong (Protop.Proof.refl θ₂) eqF (andElim2Ctx hIn12))
      let hInZ : θ₂ ⊢ₜ (inCenter (z ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (δ ∘ Mor.fst) ∘ σ) :=
        let eqS := inCenterSubst σ _ _ _ ⟫ inCenterCong
          (Protop.Proof.ass z Mor.fst σ ⟫ Proof.compCongR z pFstS ⟫ Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst))
          pWS (pD ⟫ Protop.Proof.sym (Protop.Proof.ass δ Mor.fst Mor.fst))
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym eqS) (andElim2 _ _)
      let hTheta2 : θ₂ ⊢ₜ ((θ ∘ Mor.fst) ∘ σ) :=
        entailsCong (Protop.Proof.refl θ₂)
          (Protop.Proof.sym (Protop.Proof.ass θ Mor.fst σ ⟫ Proof.compCongR θ pFstS ⟫
            Protop.Proof.sym (Protop.Proof.ass θ Mor.fst Mor.fst)))
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim1 _ _)))
      let hAnt : θ₂ ⊢ₜ (((θ ∘ Mor.fst) ∧ₜ inCenter3 x y z δ) ∘ σ) :=
        entailsCong (Protop.Proof.refl θ₂)
          (Protop.Proof.sym (andSubst σ _ _ ⟫
            andCong (Protop.Proof.refl _) (andSubst σ _ _ ⟫ andCong (Protop.Proof.refl _) (andSubst σ _ _))))
          (andIntro hTheta2 (andIntro hInX (andIntro hInY hInZ)))
      entailsCong (Protop.Proof.refl θ₂)
        (Protop.Proof.ass ψ Mor.fst σ ⟫ Proof.compCongR ψ pFstS ⟫
          Protop.Proof.sym (Protop.Proof.ass ψ Mor.fst Mor.fst))
        (entailsTrans hAnt (entailsSubst σ hStep))))

private theorem with3Centers_isPure {Γ : Ob} {θ ψ : Pred Γ} {x y z : Γ ⟶ ℝ_D} {δ : Γ ⟶ ℚₜ}
    {hPos : θ ⊢ₜ (ratZeroT <ᵣ δ)}
    {hStep : ((θ ∘ Mor.fst) ∧ₜ inCenter3 x y z δ) ⊢ₜ (ψ ∘ Mor.fst)}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hz : z.isPure = Bool.true)
    (h1 : hPos.isPure = Bool.true) (h2 : hStep.isPure = Bool.true) :
    (with3Centers x y z δ hPos hStep).isPure = Bool.true := by
  have _ := hx; have _ := hy; have _ := hz; have _ := h1; have _ := h2
  have _ := @with2Centers_isPure; have _ := @withCenter_isPure
  have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := ratOb_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

private def pairFstComp {Δ A B C : Ob} (π : Δ ⟶ ((A ×ₜ B) ×ₜ C)) :
    (Mor.fst ∘ π) ≅ Mor.pair ((Mor.fst ∘ Mor.fst) ∘ π) ((Mor.snd ∘ Mor.fst) ∘ π) :=
  Protop.Proof.sym (Protop.Proof.leftId (Mor.fst ∘ π)) ⟫
  Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst ∘ π) ⟫
  Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst ∘ π) ⟫
  Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst π))
    (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst π))

private theorem pairFstComp_isPure {Δ A B C : Ob} {π : Δ ⟶ ((A ×ₜ B) ×ₜ C)}
    (hπ : π.isPure = Bool.true) : (pairFstComp π).isPure = Bool.true := by
  prove_pure

private def realDAddCommUniv :
    (realDAdd ∘ swap (X := ℝ_D) (Y := ℝ_D)) ≅ realDAdd :=
  realDEqUnivOfApprox (realDAdd ∘ swap) realDAdd (fun () =>
    let Γ₀ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ : Γ₀ ⟶ ℝ_D := (realDAdd ∘ swap) ∘ Mor.fst
    let y₀ : Γ₀ ⟶ ℝ_D := realDAdd ∘ Mor.fst
    let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
    let b₀ : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let δ₀ := ratHalf ε₀
    let hD0Pos : θ₀ ⊢ₜ (ratZeroT <ᵣ δ₀) := ratHalfPos (andElim2 _ _)
    with2Centers a₀ b₀ δ₀ hD0Pos (
      let Γ₁ := Γ₀ ×ₜ (ℚₜ ×ₜ ℚₜ)
      let θ₁ : Pred Γ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter2 a₀ b₀ δ₀
      let a₁ := a₀ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
      let b₁ := b₀ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
      let ε₁ := ε₀ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
      let δ₁ := δ₀ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
      let u : Γ₁ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
      let v : Γ₁ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
      let hInA : θ₁ ⊢ₜ inCenter a₁ u δ₁ := andElim1Ctx (andElim2 _ _)
      let hInB : θ₁ ⊢ₜ inCenter b₁ v δ₁ := andElim2Ctx (andElim2 _ _)
      let eqSum : (δ₁ +ᵣ δ₁) ≅ ε₁ :=
        binCong ratAdd (ratHalfSubst Mor.fst ε₀) (ratHalfSubst Mor.fst ε₀) ⟫ ratHalfAddSelf_cong ε₁
      let eqX : (x₀ ∘ Mor.fst) ≅ (b₁ +d a₁) :=
        Protop.Proof.ass (realDAdd ∘ swap) Mor.fst Mor.fst ⟫
        Protop.Proof.ass realDAdd swap (Mor.fst ∘ Mor.fst) ⟫
        Proof.compCongR realDAdd (Protop.Proof.pairComp Mor.snd Mor.fst (Mor.fst ∘ Mor.fst) ⟫
          Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst))
            (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)))
      let eqY : (y₀ ∘ Mor.fst) ≅ (a₁ +d b₁) :=
        Protop.Proof.ass realDAdd Mor.fst Mor.fst ⟫
        Proof.compCongR realDAdd (Protop.Proof.sym (Protop.Proof.leftId (Mor.fst ∘ Mor.fst)) ⟫
          Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst ∘ Mor.fst) ⟫
          Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst ∘ Mor.fst) ⟫
          Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
            (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
      let hXY := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqX) (ratAddComm_cong v u) eqSum) (realDAddCenter hInB hInA)
      let hYX := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.refl (u +ᵣ v)) eqSum) (realDAddCenter hInA hInB)
      inCenterPairIntro Mor.fst x₀ y₀ ε₀ (u +ᵣ v) hXY hYX))

private def realDAddAssocUniv :
    (realDAdd ∘ Mor.pair (realDAdd ∘ Mor.fst) (Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℝ_D))) ≅
    (realDAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realDAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) :=
  let pA : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let pB : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let pC : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  let lhs := realDAdd ∘ Mor.pair (realDAdd ∘ Mor.fst) pC
  let rhs := realDAdd ∘ Mor.pair pA (realDAdd ∘ Mor.pair pB pC)
  realDEqUnivOfApprox lhs rhs (fun () =>
    let Γ₀ := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ := rhs ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := pA ∘ Mor.fst
    let b₀ : Γ₀ ⟶ ℝ_D := pB ∘ Mor.fst
    let c₀ : Γ₀ ⟶ ℝ_D := pC ∘ Mor.fst
    let δ₀ := ratHalf ε₀ |> fun h => ratHalf h
    let hD0Pos : θ₀ ⊢ₜ (ratZeroT <ᵣ δ₀) := ratHalfPos (ratHalfPos (andElim2 _ _))
    with3Centers a₀ b₀ c₀ δ₀ hD0Pos (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter3 a₀ b₀ c₀ δ₀
      let a₁ := a₀ ∘ Mor.fst; let b₁ := b₀ ∘ Mor.fst; let c₁ := c₀ ∘ Mor.fst
      let ε₁ := ε₀ ∘ Mor.fst; let δ₁ := δ₀ ∘ Mor.fst
      let u := (Mor.fst ∘ Mor.fst) ∘ Mor.snd; let v := (Mor.snd ∘ Mor.fst) ∘ Mor.snd; let w := Mor.snd ∘ Mor.snd
      let hInA := andElim1Ctx (andElim2 _ _)
      let hInB := andElim1Ctx (andElim2Ctx (andElim2 _ _))
      let hInC := andElim2Ctx (andElim2Ctx (andElim2 _ _))
      let hD1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ δ₁) := ratLtZeroFst hD0Pos
      let eqD1 : δ₁ ≅ ratHalf (ratHalf ε₁) :=
        ratHalfSubst Mor.fst (ratHalf ε₀) ⟫ binCong ratMul (ratHalfSubst Mor.fst ε₀) (Protop.Proof.refl _)
      let hSum2 : θ₁ ⊢ₜ (((δ₁ +ᵣ δ₁) +ᵣ δ₁) ≤ᵣ ε₁) :=
        let hDLt : θ₁ ⊢ₜ (δ₁ ≤ᵣ (δ₁ +ᵣ δ₁)) :=
          ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong δ₁) (Protop.Proof.refl _)) (ratAddLtMonoR δ₁ hD1Pos))
        let hLe4 := ratAddLeMonoR (δ₁ +ᵣ δ₁) hDLt
        let eq4 : ((δ₁ +ᵣ δ₁) +ᵣ (δ₁ +ᵣ δ₁)) ≅ ε₁ :=
          binCong ratAdd (binCong ratAdd eqD1 eqD1 ⟫ ratHalfAddSelf_cong (ratHalf ε₁))
            (binCong ratAdd eqD1 eqD1 ⟫ ratHalfAddSelf_cong (ratHalf ε₁)) ⟫
          ratHalfAddSelf_cong ε₁
        predCong (ratLeCong (Protop.Proof.refl _) eq4) hLe4
      let hSum1 := predCong (ratLeCong (Protop.Proof.sym (ratPoly1 δ₁ (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.add (.add (.atom 0) (.atom 0)) (.atom 0)) rfl)) (Protop.Proof.refl ε₁)) hSum2
      let πD : _ ⟶ ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) := Mor.fst ∘ Mor.fst
      let pA1 : (pA ∘ πD) ≅ a₁ := Protop.Proof.sym (Protop.Proof.ass pA Mor.fst Mor.fst)
      let pB1 : (pB ∘ πD) ≅ b₁ := Protop.Proof.sym (Protop.Proof.ass pB Mor.fst Mor.fst)
      let pC1 : (pC ∘ πD) ≅ c₁ := Protop.Proof.sym (Protop.Proof.ass pC Mor.fst Mor.fst)
      let eqX : (x₀ ∘ Mor.fst) ≅ ((a₁ +d b₁) +d c₁) :=
        Protop.Proof.ass lhs Mor.fst Mor.fst ⟫
        binComp realDAdd πD (realDAdd ∘ Mor.fst) pC ⟫
        binCong realDAdd
          (Protop.Proof.ass realDAdd Mor.fst πD ⟫ Proof.compCongR realDAdd (pairFstComp πD) ⟫ binCong realDAdd pA1 pB1)
          pC1
      let eqY : (y₀ ∘ Mor.fst) ≅ (a₁ +d (b₁ +d c₁)) :=
        Protop.Proof.ass rhs Mor.fst Mor.fst ⟫
        binComp realDAdd πD pA (realDAdd ∘ Mor.pair pB pC) ⟫
        binCong realDAdd pA1 (binComp realDAdd πD pB pC ⟫ binCong realDAdd pB1 pC1)
      let hL := entailsCong (Protop.Proof.refl θ₁) (inCenterCong (Protop.Proof.sym eqX) (Protop.Proof.refl _) (Protop.Proof.refl _))
        (realDCenterWiden (realDAddCenter (realDAddCenter hInA hInB) hInC) hSum2)
      let hR := entailsCong (Protop.Proof.refl θ₁) (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.sym (ratAddAssoc_cong u v w)) (Protop.Proof.refl _))
        (realDCenterWiden (realDAddCenter hInA (realDAddCenter hInB hInC)) hSum1)
      inCenterPairIntro Mor.fst x₀ y₀ ε₀ ((u +ᵣ v) +ᵣ w) hL hR))

private def realDAddZeroLUniv :
    (realDAdd ∘ Mor.pair (realDZeroUniv ∘ Mor.bang ℝ_D) Mor.id) ≅ Mor.id :=
  let lhs := realDAdd ∘ Mor.pair (realDZeroUniv ∘ Mor.bang ℝ_D) Mor.id
  realDEqUnivOfApprox lhs Mor.id (fun () =>
    let Γ₀ := ℝ_D ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ : Γ₀ ⟶ ℝ_D := Mor.id ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := Mor.fst
    let δ₀ := ratHalf ε₀
    let hD0Pos : θ₀ ⊢ₜ (ratZeroT <ᵣ δ₀) := ratHalfPos (andElim2 _ _)
    withCenter a₀ δ₀ hD0Pos (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter (a₀ ∘ Mor.fst) Mor.snd (δ₀ ∘ Mor.fst)
      let a₁ := a₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst; let δ₁ := δ₀ ∘ Mor.fst
      let u : _ ⟶ ℚₜ := Mor.snd
      let hD1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ δ₁) := ratLtZeroFst hD0Pos
      let hInZ : θ₁ ⊢ₜ inCenter (realDOfRat ratZeroT) ratZeroT δ₁ := realDOfRatCenter ratZeroT δ₁ hD1Pos
      let hInA : θ₁ ⊢ₜ inCenter a₁ u δ₁ := andElim2 _ _
      let eqSum : (δ₁ +ᵣ δ₁) ≅ ε₁ :=
        binCong ratAdd (ratHalfSubst Mor.fst ε₀) (ratHalfSubst Mor.fst ε₀) ⟫ ratHalfAddSelf_cong ε₁
      let eqX : (x₀ ∘ Mor.fst) ≅ (realDOfRat ratZeroT +d a₁) :=
        Protop.Proof.ass lhs Mor.fst Mor.fst ⟫
        binComp realDAdd (Mor.fst ∘ Mor.fst) (realDZeroUniv ∘ Mor.bang ℝ_D) Mor.id ⟫
        binCong realDAdd
          (Protop.Proof.ass realDZeroUniv (Mor.bang ℝ_D) (Mor.fst ∘ Mor.fst) ⟫
           Proof.compCongR realDZeroUniv (Proof.bangComp (Mor.fst ∘ Mor.fst)) ⟫
           Protop.Proof.ass realDOfRatMor ratZeroUniv (Mor.bang _))
          (Protop.Proof.leftId (Mor.fst ∘ Mor.fst))
      let eqY : (y₀ ∘ Mor.fst) ≅ a₁ :=
        Protop.Proof.ass Mor.id Mor.fst Mor.fst ⟫ Protop.Proof.leftId (Mor.fst ∘ Mor.fst)
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let hDLeE : θ₁ ⊢ₜ (δ₁ ≤ᵣ ε₁) :=
        predCong (ratLeCong (Protop.Proof.sym (ratHalfSubst Mor.fst ε₀)) (Protop.Proof.refl ε₁))
          (ratLeOfLt (ratHalfLtSelf hE1Pos))
      let hL := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqX) (ratAddZeroL_cong u) eqSum) (realDAddCenter hInZ hInA)
      let hR := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.refl u) (Protop.Proof.refl ε₁))
        (realDCenterWiden hInA hDLeE)
      inCenterPairIntro Mor.fst x₀ y₀ ε₀ u hL hR))

private def realDAddNegLUniv :
    (realDAdd ∘ Mor.pair realDNeg Mor.id) ≅ (realDZeroUniv ∘ Mor.bang ℝ_D) :=
  let lhs := realDAdd ∘ Mor.pair realDNeg Mor.id
  let rhs := realDZeroUniv ∘ Mor.bang ℝ_D
  realDEqUnivOfApprox lhs rhs (fun () =>
    let Γ₀ := ℝ_D ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ := rhs ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := Mor.fst
    let δ₀ := ratHalf ε₀
    let hD0Pos : θ₀ ⊢ₜ (ratZeroT <ᵣ δ₀) := ratHalfPos (andElim2 _ _)
    withCenter a₀ δ₀ hD0Pos (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter (a₀ ∘ Mor.fst) Mor.snd (δ₀ ∘ Mor.fst)
      let a₁ := a₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst; let δ₁ := δ₀ ∘ Mor.fst
      let u : _ ⟶ ℚₜ := Mor.snd
      let hInA : θ₁ ⊢ₜ inCenter a₁ u δ₁ := andElim2 _ _
      let eqSum : (δ₁ +ᵣ δ₁) ≅ ε₁ :=
        binCong ratAdd (ratHalfSubst Mor.fst ε₀) (ratHalfSubst Mor.fst ε₀) ⟫ ratHalfAddSelf_cong ε₁
      let eqX : (x₀ ∘ Mor.fst) ≅ (realDNegT a₁ +d a₁) :=
        Protop.Proof.ass lhs Mor.fst Mor.fst ⟫
        binComp realDAdd (Mor.fst ∘ Mor.fst) realDNeg Mor.id ⟫
        binCong realDAdd (Protop.Proof.refl _) (Protop.Proof.leftId (Mor.fst ∘ Mor.fst))
      let eqY : (y₀ ∘ Mor.fst) ≅ realDOfRat ratZeroT :=
        Protop.Proof.ass rhs Mor.fst Mor.fst ⟫
        Protop.Proof.ass realDZeroUniv (Mor.bang ℝ_D) (Mor.fst ∘ Mor.fst) ⟫
        Proof.compCongR realDZeroUniv (Proof.bangComp (Mor.fst ∘ Mor.fst)) ⟫
        Protop.Proof.ass realDOfRatMor ratZeroUniv (Mor.bang _)
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let hL := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqX) (ratAddNegL_cong u) eqSum)
        (realDAddCenter (realDNegCenter hInA) hInA)
      let hR := entailsCong (Protop.Proof.refl θ₁)
        (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.refl ratZeroT) (Protop.Proof.refl ε₁))
        (realDOfRatCenter ratZeroT ε₁ hE1Pos)
      inCenterPairIntro Mor.fst x₀ y₀ ε₀ ratZeroT hL hR))

private def realDMulCommUniv :
    (realDMul ∘ swap (X := ℝ_D) (Y := ℝ_D)) ≅ realDMul :=
  realDEqUnivOfApprox (realDMul ∘ swap) realDMul (fun () =>
    let Γ₀ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ : Γ₀ ⟶ ℝ_D := (realDMul ∘ swap) ∘ Mor.fst
    let y₀ : Γ₀ ⟶ ℝ_D := realDMul ∘ Mor.fst
    let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
    let b₀ : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    with2Centers a₀ b₀ ratOneT (ratZeroLtOne θ₀) (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter2 a₀ b₀ ratOneT
      let a₁ := a₀ ∘ Mor.fst; let b₁ := b₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst
      let p₀ := Mor.fst ∘ Mor.snd; let q₀ := Mor.snd ∘ Mor.snd
      let M := (ratAbsT p₀ +ᵣ ratAbsT q₀) +ᵣ ratTwoQ
      let S := (M +ᵣ M) +ᵣ ratOneT
      let δ := ratMin ratOneT (ratHalf (ε₁ *ᵣ ratInvTotalT S))
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let hMPos : θ₁ ⊢ₜ (ratZeroT ≤ᵣ (ratAbsT p₀ +ᵣ ratAbsT q₀)) :=
        predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
          (ratAddLeMono (ratAbsNonneg θ₁ p₀) (ratAbsNonneg θ₁ q₀))
      let h1LeS : θ₁ ⊢ₜ (ratOneT ≤ᵣ S) :=
        let hMNN := ratLeTrans hMPos (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
          (ratAddLeMonoR (ratAbsT p₀ +ᵣ ratAbsT q₀) (ratLeOfLt (ratZeroLtTwo θ₁))))
        let h2M := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono hMNN hMNN)
        predCong (ratLeCong (ratAddZeroL_cong ratOneT) (Protop.Proof.refl S)) (ratAddLeMonoL h2M ratOneT)
      let hStD := ratScaledStepD (ratZeroLtOne θ₁) hE1Pos h1LeS
      let hStMul := ratScaledStepMulLt (ratZeroLtOne θ₁) hE1Pos h1LeS
      let hStLeU := ratScaledStepLeU (ratZeroLtOne θ₁) hE1Pos h1LeS
      with2Centers a₁ b₁ δ hStD (
        let θ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter2 a₁ b₁ δ
        let a₂ := a₁ ∘ Mor.fst; let b₂ := b₁ ∘ Mor.fst; let ε₂ := ε₁ ∘ Mor.fst; let δ₂ := δ ∘ Mor.fst
        let M₂ := M ∘ Mor.fst; let S₂ := S ∘ Mor.fst
        let u := Mor.fst ∘ Mor.snd; let v := Mor.snd ∘ Mor.snd
        let p₂ := p₀ ∘ Mor.fst; let q₂ := q₀ ∘ Mor.fst
        let eqM2 : M₂ ≅ ((ratAbsT p₂ +ᵣ ratAbsT q₂) +ᵣ ratTwoQ) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
            (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs p₀ Mor.fst) (Protop.Proof.ass ratAbs q₀ Mor.fst))
            (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst))
        let eqS2 : S₂ ≅ ((M₂ +ᵣ M₂) +ᵣ ratOneT) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (ratAddSubst Mor.fst M M) (ratOneSubst Mor.fst)
        let hD2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ δ₂) := entailsTrans (andElim1 _ _) (ratLtZeroSubst Mor.fst hStD)
        let hD2Le1 : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratOneT) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLeSubst Mor.fst δ ratOneT ⟫ ratLeCong (Protop.Proof.refl δ₂) (ratOneSubst Mor.fst))
            (entailsSubst Mor.fst hStLeU))
        let hMulLt : θ₂ ⊢ₜ ((δ₂ *ᵣ ((M₂ +ᵣ M₂) +ᵣ ratOneT)) <ᵣ ε₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst δ S ⟫ binCong ratMul (Protop.Proof.refl δ₂) eqS2) (Protop.Proof.refl ε₂))
            (entailsSubst Mor.fst hStMul))
        let h12Sub := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst _ _)
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _)))
        let eqOne2 : ((ratOneT (Γ := Γ₀) ∘ Mor.fst) ∘ Mor.fst) ≅ ratOneT :=
          Proof.compCongL (ratOneSubst Mor.fst) Mor.fst ⟫ ratOneSubst Mor.fst
        let hA1 := entailsCong (Protop.Proof.refl θ₂)
          (inCenterSubst Mor.fst (a₀ ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (ratOneT ∘ Mor.fst) ⟫
           inCenterCong (Protop.Proof.refl a₂) (Protop.Proof.refl p₂) eqOne2)
          (andElim1Ctx h12Sub)
        let hB1 := entailsCong (Protop.Proof.refl θ₂)
          (inCenterSubst Mor.fst (b₀ ∘ Mor.fst) (Mor.snd ∘ Mor.snd) (ratOneT ∘ Mor.fst) ⟫
           inCenterCong (Protop.Proof.refl b₂) (Protop.Proof.refl q₂) eqOne2)
          (andElim2Ctx h12Sub)
        let hInA := andElim1Ctx (andElim2 _ _); let hInB := andElim2Ctx (andElim2 _ _)
        let hULe : θ₂ ⊢ₜ (ratAbsT u ≤ᵣ M₂) :=
          ratLeTrans (realDCenterBound hA1 hInA hD2Le1)
            (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqM2))
              (ratAddLeMonoL (predCong (ratLeCong (ratAddZeroR_cong (ratAbsT p₂)) (Protop.Proof.refl _))
                (ratAddLeMonoR (ratAbsT p₂) (ratAbsNonneg θ₂ q₂))) ratTwoQ))
        let hVLe : θ₂ ⊢ₜ (ratAbsT v ≤ᵣ M₂) :=
          ratLeTrans (realDCenterBound hB1 hInB hD2Le1)
            (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqM2))
              (ratAddLeMonoL (predCong (ratLeCong (ratAddZeroL_cong (ratAbsT q₂)) (Protop.Proof.refl _))
                (ratAddLeMonoL (ratAbsNonneg θ₂ p₂) (ratAbsT q₂))) ratTwoQ))
        let π := (Mor.fst (X := Γ₀) (Y := ℚₜ ×ₜ ℚₜ)) ∘ Mor.fst
        let eqX : (x₀ ∘ π) ≅ (b₂ *d a₂) :=
          Protop.Proof.ass (realDMul ∘ swap) Mor.fst π ⟫
          Protop.Proof.ass realDMul swap (Mor.fst ∘ π) ⟫
          Proof.compCongR realDMul (Protop.Proof.pairComp Mor.snd Mor.fst (Mor.fst ∘ π) ⟫
            Protop.Proof.pairCong
              (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass b₀ Mor.fst Mor.fst))
              (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst)))
        let eqY : (y₀ ∘ π) ≅ (a₂ *d b₂) :=
          Protop.Proof.ass realDMul Mor.fst π ⟫
          Proof.compCongR realDMul (Protop.Proof.sym (Protop.Proof.leftId (Mor.fst ∘ π)) ⟫
            Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst ∘ π) ⟫
            Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst ∘ π) ⟫
            Protop.Proof.pairCong
              (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst))
              (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass b₀ Mor.fst Mor.fst)))
        let pEps2 : ε₂ ≅ (ε₀ ∘ π) := Protop.Proof.ass ε₀ Mor.fst Mor.fst
        let hXY := entailsCong (Protop.Proof.refl θ₂)
          (inCenterCong (Protop.Proof.sym eqX) (ratMulComm_cong v u) pEps2)
          (realDMulCenterUniform hD2Pos hD2Le1 hInB hInA hVLe hULe hMulLt)
        let hYX := entailsCong (Protop.Proof.refl θ₂)
          (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.refl (u *ᵣ v)) pEps2)
          (realDMulCenterUniform hD2Pos hD2Le1 hInA hInB hULe hVLe hMulLt)
        let hPair := inCenterPairIntro π x₀ y₀ ε₀ (u *ᵣ v) hXY hYX
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hPair)))

private def realDMulOneLUniv :
    (realDMul ∘ Mor.pair (realDOneUniv ∘ Mor.bang ℝ_D) Mor.id) ≅ Mor.id :=
  let lhs := realDMul ∘ Mor.pair (realDOneUniv ∘ Mor.bang ℝ_D) Mor.id
  realDEqUnivOfApprox lhs Mor.id (fun () =>
    let Γ₀ := ℝ_D ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ : Γ₀ ⟶ ℝ_D := Mor.id ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := Mor.fst
    withCenter a₀ ratOneT (ratZeroLtOne θ₀) (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter (a₀ ∘ Mor.fst) Mor.snd (ratOneT ∘ Mor.fst)
      let a₁ := a₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst; let p₀ : _ ⟶ ℚₜ := Mor.snd
      let M := ratAbsT p₀ +ᵣ ratTwoQ
      let S := (M +ᵣ M) +ᵣ ratOneT
      let δ := ratMin ratOneT (ratHalf (ε₁ *ᵣ ratInvTotalT S))
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let h1LeM : θ₁ ⊢ₜ (ratOneT ≤ᵣ M) :=
        ratLeTrans (ratOneLeTwo θ₁)
          (predCong (ratLeCong (ratAddZeroL_cong ratTwoQ) (Protop.Proof.refl M))
            (ratAddLeMonoL (ratAbsNonneg θ₁ p₀) ratTwoQ))
      let h1LeS : θ₁ ⊢ₜ (ratOneT ≤ᵣ S) :=
        let h2M := ratLeTrans (ratOneLeTwo θ₁)
          (predCong (ratLeCong ratOnePlusOne_eq_two (Protop.Proof.refl _)) (ratAddLeMono h1LeM h1LeM))
        let hSNN := ratLeTrans (ratLeOfLt (ratZeroLtOne θ₁)) h2M
        predCong (ratLeCong (ratAddZeroL_cong ratOneT) (Protop.Proof.refl S)) (ratAddLeMonoL hSNN ratOneT)
      let hStD := ratScaledStepD (ratZeroLtOne θ₁) hE1Pos h1LeS
      let hStLeU := ratScaledStepLeU (ratZeroLtOne θ₁) hE1Pos h1LeS
      let hStMul := ratScaledStepMulLt (ratZeroLtOne θ₁) hE1Pos h1LeS
      let hStLtR := ratScaledStepLtR (ratZeroLtOne θ₁) hE1Pos h1LeS
      withCenter a₁ δ hStD (
        let θ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter (a₁ ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)
        let a₂ := a₁ ∘ Mor.fst; let ε₂ := ε₁ ∘ Mor.fst; let δ₂ := δ ∘ Mor.fst
        let M₂ := M ∘ Mor.fst; let S₂ := S ∘ Mor.fst
        let u : _ ⟶ ℚₜ := Mor.snd; let p₂ := p₀ ∘ Mor.fst
        let eqM2 : M₂ ≅ (ratAbsT p₂ +ᵣ ratTwoQ) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs p₀ Mor.fst)
            (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst))
        let eqS2 : S₂ ≅ ((M₂ +ᵣ M₂) +ᵣ ratOneT) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (ratAddSubst Mor.fst M M) (ratOneSubst Mor.fst)
        let hD2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ δ₂) := entailsTrans (andElim1 _ _) (ratLtZeroSubst Mor.fst hStD)
        let hD2Le1 : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratOneT) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLeSubst Mor.fst δ ratOneT ⟫ ratLeCong (Protop.Proof.refl δ₂) (ratOneSubst Mor.fst))
            (entailsSubst Mor.fst hStLeU))
        let hMulLt : θ₂ ⊢ₜ ((δ₂ *ᵣ ((M₂ +ᵣ M₂) +ᵣ ratOneT)) <ᵣ ε₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst δ S ⟫ binCong ratMul (Protop.Proof.refl δ₂) eqS2) (Protop.Proof.refl ε₂))
            (entailsSubst Mor.fst hStMul))
        let hDLtE : θ₂ ⊢ₜ (δ₂ ≤ᵣ ε₂) :=
          ratLeOfLt (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst δ ε₁) (entailsSubst Mor.fst hStLtR)))
        let hA1 := entailsCong (Protop.Proof.refl θ₂)
          (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl a₂) (Protop.Proof.refl p₂) (Protop.Proof.ass ratOneT _ _ ⟫ ratOneSubst (Mor.fst ∘ Mor.fst)))
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _)))
        let hInA := andElim2 _ _
        let hULe : θ₂ ⊢ₜ (ratAbsT u ≤ᵣ M₂) :=
          predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqM2)) (realDCenterBound hA1 hInA hD2Le1)
        let hOneLeM : θ₂ ⊢ₜ (ratAbsT (ratOneT (Γ := _)) ≤ᵣ M₂) :=
          predEqCongL ratLeOp (eqSymm (impElim (andElim1Ctx (ratAbsSpec θ₂ ratOneT)) (ratLeOfLt (ratZeroLtOne θ₂)))) M₂
            (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
              (ratLeSubst Mor.fst ratOneT M ⟫ ratLeCong (ratOneSubst Mor.fst) (Protop.Proof.refl M₂)) (entailsSubst Mor.fst h1LeM)))
        let hIn1 := realDOfRatCenter ratOneT δ₂ hD2Pos
        let π := (Mor.fst (X := Γ₀) (Y := ℚₜ)) ∘ Mor.fst
        let eqX : (x₀ ∘ π) ≅ (realDOfRat ratOneT *d a₂) :=
          Protop.Proof.ass lhs Mor.fst π ⟫
          binComp realDMul (Mor.fst ∘ π) (realDOneUniv ∘ Mor.bang ℝ_D) Mor.id ⟫
          binCong realDMul
            (Protop.Proof.ass realDOneUniv (Mor.bang ℝ_D) (Mor.fst ∘ π) ⟫
             Proof.compCongR realDOneUniv (Proof.bangComp (Mor.fst ∘ π)) ⟫
             Protop.Proof.ass realDOfRatMor ratOneUniv (Mor.bang _))
            (Protop.Proof.leftId (Mor.fst ∘ π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst))
        let eqY : (y₀ ∘ π) ≅ a₂ :=
          Protop.Proof.ass Mor.id Mor.fst π ⟫ Protop.Proof.leftId (Mor.fst ∘ π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst)
        let pEps2 : ε₂ ≅ (ε₀ ∘ π) := Protop.Proof.ass ε₀ Mor.fst Mor.fst
        let hL := entailsCong (Protop.Proof.refl θ₂)
          (inCenterCong (Protop.Proof.sym eqX) (ratMulOneL_cong u) pEps2)
          (realDMulCenterUniform hD2Pos hD2Le1 hIn1 hInA hOneLeM hULe hMulLt)
        let hR := entailsCong (Protop.Proof.refl θ₂)
          (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.refl u) pEps2)
          (realDCenterWiden hInA hDLtE)
        let hPair := inCenterPairIntro π x₀ y₀ ε₀ u hL hR
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hPair)))

private def realD3SumBoundL {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {p q r u δ B : Γ ⟶ ℚₜ}
    (h0 : θ ⊢ₜ inCenter x p ratOneT) (h1 : θ ⊢ₜ inCenter x u δ) (hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT))
    (eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))) :
    θ ⊢ₜ (ratAbsT u ≤ᵣ B) :=
  let hS1 := predCong (ratLeCong (ratAddZeroR_cong (ratAbsT p)) (Protop.Proof.refl _)) (ratAddLeMonoR (ratAbsT p) (ratAbsNonneg θ q))
  let hS2 := predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLeMono hS1 (ratAbsNonneg θ r))
  let h22 := predCong (ratLeCong (ratAddZeroR_cong ratTwoQ) (Protop.Proof.refl _)) (ratAddLeMonoR ratTwoQ (ratLeOfLt (ratZeroLtTwo θ)))
  ratLeTrans (realDCenterBound h0 h1 hLe)
    (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqB)) (ratAddLeMono hS2 h22))

private def realD3SumBoundM {Γ : Ob} {θ : Pred Γ} {y : Γ ⟶ ℝ_D} {p q r v δ B : Γ ⟶ ℚₜ}
    (h0 : θ ⊢ₜ inCenter y q ratOneT) (h1 : θ ⊢ₜ inCenter y v δ) (hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT))
    (eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))) :
    θ ⊢ₜ (ratAbsT v ≤ᵣ B) :=
  let hS1 := predCong (ratLeCong (ratAddZeroL_cong (ratAbsT q)) (Protop.Proof.refl _)) (ratAddLeMonoL (ratAbsNonneg θ p) (ratAbsT q))
  let hS2 := predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLeMono hS1 (ratAbsNonneg θ r))
  let h22 := predCong (ratLeCong (ratAddZeroR_cong ratTwoQ) (Protop.Proof.refl _)) (ratAddLeMonoR ratTwoQ (ratLeOfLt (ratZeroLtTwo θ)))
  ratLeTrans (realDCenterBound h0 h1 hLe)
    (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqB)) (ratAddLeMono hS2 h22))

private def realD3SumBoundR {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℝ_D} {p q r w δ B : Γ ⟶ ℚₜ}
    (h0 : θ ⊢ₜ inCenter z r ratOneT) (h1 : θ ⊢ₜ inCenter z w δ) (hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT))
    (eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))) :
    θ ⊢ₜ (ratAbsT w ≤ᵣ B) :=
  let hPNN := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ p) (ratAbsNonneg θ q))
  let h2 := predCong (ratLeCong (ratAddZeroL_cong (ratAbsT r)) (Protop.Proof.refl _)) (ratAddLeMono hPNN (ratLeRefl θ (ratAbsT r)))
  let h22 := predCong (ratLeCong (ratAddZeroR_cong ratTwoQ) (Protop.Proof.refl _)) (ratAddLeMonoR ratTwoQ (ratLeOfLt (ratZeroLtTwo θ)))
  ratLeTrans (realDCenterBound h0 h1 hLe)
    (predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqB)) (ratAddLeMono h2 h22))

private theorem realD3SumBounds_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {p q r u δ B : Γ ⟶ ℚₜ}
      {h0 : θ ⊢ₜ inCenter x p ratOneT} {h1 : θ ⊢ₜ inCenter x u δ} {hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT)}
      {eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))},
      q.isPure = Bool.true → r.isPure = Bool.true → h0.isPure = Bool.true → h1.isPure = Bool.true →
      hLe.isPure = Bool.true → eqB.isPure = Bool.true →
      (realD3SumBoundL h0 h1 hLe eqB).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {y : Γ ⟶ ℝ_D} {p q r v δ B : Γ ⟶ ℚₜ}
      {h0 : θ ⊢ₜ inCenter y q ratOneT} {h1 : θ ⊢ₜ inCenter y v δ} {hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT)}
      {eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))},
      p.isPure = Bool.true → r.isPure = Bool.true → h0.isPure = Bool.true → h1.isPure = Bool.true →
      hLe.isPure = Bool.true → eqB.isPure = Bool.true →
      (realD3SumBoundM h0 h1 hLe eqB).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℝ_D} {p q r w δ B : Γ ⟶ ℚₜ}
      {h0 : θ ⊢ₜ inCenter z r ratOneT} {h1 : θ ⊢ₜ inCenter z w δ} {hLe : θ ⊢ₜ (δ ≤ᵣ ratOneT)}
      {eqB : B ≅ (((ratAbsT p +ᵣ ratAbsT q) +ᵣ ratAbsT r) +ᵣ (ratTwoQ +ᵣ ratTwoQ))},
      p.isPure = Bool.true → q.isPure = Bool.true → h0.isPure = Bool.true → h1.isPure = Bool.true →
      hLe.isPure = Bool.true → eqB.isPure = Bool.true →
      (realD3SumBoundR h0 h1 hLe eqB).isPure = Bool.true) := by
  have ⟨_, _⟩ := ratZeroLtTwo_helpers_isPure
  have _ := @realDCenterBound_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ θ x p q r u δ B h0 h1 hLe eqB hq hr hh0 hh1 hhLe heqB; prove_pure
  · intro Γ θ y p q r v δ B h0 h1 hLe eqB hp hr hh0 hh1 hhLe heqB; prove_pure
  · intro Γ θ z p q r w δ B h0 h1 hLe eqB hp hq hh0 hh1 hhLe heqB; prove_pure

private def realDMulAssocUniv :
    (realDMul ∘ Mor.pair (realDMul ∘ Mor.fst) (Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℝ_D))) ≅
    (realDMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realDMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) :=
  let pA : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let pB : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let pC : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  let lhs := realDMul ∘ Mor.pair (realDMul ∘ Mor.fst) pC
  let rhs := realDMul ∘ Mor.pair pA (realDMul ∘ Mor.pair pB pC)
  realDEqUnivOfApprox lhs rhs (fun () =>
    let Γ₀ := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ := rhs ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := pA ∘ Mor.fst
    let b₀ : Γ₀ ⟶ ℝ_D := pB ∘ Mor.fst
    let c₀ : Γ₀ ⟶ ℝ_D := pC ∘ Mor.fst
    with3Centers a₀ b₀ c₀ ratOneT (ratZeroLtOne θ₀) (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter3 a₀ b₀ c₀ ratOneT
      let a₁ := a₀ ∘ Mor.fst; let b₁ := b₀ ∘ Mor.fst; let c₁ := c₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst
      let p₀ := (Mor.fst ∘ Mor.fst) ∘ Mor.snd
      let q₀ := (Mor.snd ∘ Mor.fst) ∘ Mor.snd
      let r₀ := Mor.snd ∘ Mor.snd
      let B := ((ratAbsT p₀ +ᵣ ratAbsT q₀) +ᵣ ratAbsT r₀) +ᵣ (ratTwoQ +ᵣ ratTwoQ)
      let MOut := (B *ᵣ B) +ᵣ B
      let SOut := (MOut +ᵣ MOut) +ᵣ ratOneT
      let SIn := (B +ᵣ B) +ᵣ ratOneT
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let hBGe2 : θ₁ ⊢ₜ (ratTwoQ ≤ᵣ B) :=
        let h12 := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ₁ p₀) (ratAbsNonneg θ₁ q₀))
        let hAbsNN := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono h12 (ratAbsNonneg θ₁ r₀))
        let h2Le4 := predCong (ratLeCong (ratAddZeroR_cong ratTwoQ) (Protop.Proof.refl _))
          (ratAddLeMonoR ratTwoQ (ratLeOfLt (ratZeroLtTwo θ₁)))
        predCong (ratLeCong (ratAddZeroL_cong ratTwoQ) (Protop.Proof.refl B)) (ratAddLeMono hAbsNN h2Le4)
      let h1LeB := ratLeTrans (ratOneLeTwo θ₁) hBGe2
      let h1LeSIn : θ₁ ⊢ₜ (ratOneT ≤ᵣ SIn) :=
        let h2B := ratLeTrans (ratOneLeTwo θ₁) (predCong (ratLeCong ratOnePlusOne_eq_two (Protop.Proof.refl _)) (ratAddLeMono h1LeB h1LeB))
        predCong (ratLeCong (ratAddZeroL_cong ratOneT) (Protop.Proof.refl SIn)) (ratAddLeMonoL (ratLeTrans (ratLeOfLt (ratZeroLtOne θ₁)) h2B) ratOneT)
      let h1LeMOut : θ₁ ⊢ₜ (ratOneT ≤ᵣ MOut) :=
        let hB0 := ratLeTrans (ratLeOfLt (ratZeroLtOne θ₁)) h1LeB
        let hB2NN := predCong (ratLeCong (ratMulZeroL_cong B) (Protop.Proof.refl _)) (ratMulLeMonoR hB0 hB0)
        ratLeTrans h1LeB (predCong (ratLeCong (ratAddZeroL_cong B) (Protop.Proof.refl MOut)) (ratAddLeMonoL hB2NN B))
      let h1LeSOut : θ₁ ⊢ₜ (ratOneT ≤ᵣ SOut) :=
        let h2M := ratLeTrans (ratOneLeTwo θ₁) (predCong (ratLeCong ratOnePlusOne_eq_two (Protop.Proof.refl _)) (ratAddLeMono h1LeMOut h1LeMOut))
        predCong (ratLeCong (ratAddZeroL_cong ratOneT) (Protop.Proof.refl SOut)) (ratAddLeMonoL (ratLeTrans (ratLeOfLt (ratZeroLtOne θ₁)) h2M) ratOneT)
      let R := ratMin ratOneT (ratHalf (ε₁ *ᵣ ratInvTotalT SOut))
      let hRPos := ratScaledStepD (ratZeroLtOne θ₁) hE1Pos h1LeSOut
      let hRLeU := ratScaledStepLeU (ratZeroLtOne θ₁) hE1Pos h1LeSOut
      let hOutMul := ratScaledStepMulLt (ratZeroLtOne θ₁) hE1Pos h1LeSOut
      let δ := ratMin ratOneT (ratHalf (R *ᵣ ratInvTotalT SIn))
      let hDPos := ratScaledStepD (ratZeroLtOne θ₁) hRPos h1LeSIn
      let hDLeU := ratScaledStepLeU (ratZeroLtOne θ₁) hRPos h1LeSIn
      let hInMul := ratScaledStepMulLt (ratZeroLtOne θ₁) hRPos h1LeSIn
      let hDLtR := ratScaledStepLtR (ratZeroLtOne θ₁) hRPos h1LeSIn
      with3Centers a₁ b₁ c₁ δ hDPos (
        let θ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter3 a₁ b₁ c₁ δ
        let a₂ := a₁ ∘ Mor.fst; let b₂ := b₁ ∘ Mor.fst; let c₂ := c₁ ∘ Mor.fst
        let ε₂ := ε₁ ∘ Mor.fst; let δ₂ := δ ∘ Mor.fst; let R₂ := R ∘ Mor.fst
        let B₂ := B ∘ Mor.fst; let M₂ := MOut ∘ Mor.fst
        let p₂ := p₀ ∘ Mor.fst; let q₂ := q₀ ∘ Mor.fst; let r₂ := r₀ ∘ Mor.fst
        let u := (Mor.fst ∘ Mor.fst) ∘ Mor.snd
        let v := (Mor.snd ∘ Mor.fst) ∘ Mor.snd
        let w := Mor.snd ∘ Mor.snd
        let eqB2 : B₂ ≅ (((ratAbsT p₂ +ᵣ ratAbsT q₂) +ᵣ ratAbsT r₂) +ᵣ (ratTwoQ +ᵣ ratTwoQ)) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
            (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
              (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs p₀ Mor.fst) (Protop.Proof.ass ratAbs q₀ Mor.fst))
              (Protop.Proof.ass ratAbs r₀ Mor.fst))
            (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
              (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst))
              (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst)))
        let eqM2 : M₂ ≅ ((B₂ *ᵣ B₂) +ᵣ B₂) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (binComp ratMul Mor.fst B B) (Protop.Proof.refl B₂)
        let eqSIn2 : (SIn ∘ Mor.fst) ≅ ((B₂ +ᵣ B₂) +ᵣ ratOneT) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (ratAddSubst Mor.fst B B) (ratOneSubst Mor.fst)
        let eqSOut2 : (SOut ∘ Mor.fst) ≅ ((M₂ +ᵣ M₂) +ᵣ ratOneT) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (ratAddSubst Mor.fst MOut MOut) (ratOneSubst Mor.fst)
        let hD2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ δ₂) := entailsTrans (andElim1 _ _) (ratLtZeroSubst Mor.fst hDPos)
        let hR2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ R₂) := entailsTrans (andElim1 _ _) (ratLtZeroSubst Mor.fst hRPos)
        let hD2Le1 : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratOneT) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst δ ratOneT ⟫ ratLeCong (Protop.Proof.refl δ₂) (ratOneSubst Mor.fst)) (entailsSubst Mor.fst hDLeU))
        let hR2Le1 : θ₂ ⊢ₜ (R₂ ≤ᵣ ratOneT) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst R ratOneT ⟫ ratLeCong (Protop.Proof.refl R₂) (ratOneSubst Mor.fst)) (entailsSubst Mor.fst hRLeU))
        let hD2LeR2 : θ₂ ⊢ₜ (δ₂ ≤ᵣ R₂) :=
          ratLeOfLt (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst δ R) (entailsSubst Mor.fst hDLtR)))
        let hInMulLt : θ₂ ⊢ₜ ((δ₂ *ᵣ ((B₂ +ᵣ B₂) +ᵣ ratOneT)) <ᵣ R₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst δ SIn ⟫ binCong ratMul (Protop.Proof.refl δ₂) eqSIn2) (Protop.Proof.refl R₂))
            (entailsSubst Mor.fst hInMul))
        let hOutMulLt : θ₂ ⊢ₜ ((R₂ *ᵣ ((M₂ +ᵣ M₂) +ᵣ ratOneT)) <ᵣ ε₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst R SOut ⟫ binCong ratMul (Protop.Proof.refl R₂) eqSOut2) (Protop.Proof.refl ε₂))
            (entailsSubst Mor.fst hOutMul))
        let hPre0 : θ₂ ⊢ₜ (inCenter3 a₀ b₀ c₀ ratOneT ∘ Mor.fst) :=
          entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
        let hPre1 := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst (inCenter (a₀ ∘ Mor.fst) ((Mor.fst ∘ Mor.fst) ∘ Mor.snd) (ratOneT ∘ Mor.fst)) _) hPre0
        let hPre2 := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst (inCenter (b₀ ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) ∘ Mor.snd) (ratOneT ∘ Mor.fst)) _) (andElim2Ctx hPre1)
        let eqOne2 : ((ratOneT (Γ := Γ₀) ∘ Mor.fst) ∘ Mor.fst) ≅ ratOneT :=
          Proof.compCongL (ratOneSubst Mor.fst) Mor.fst ⟫ ratOneSubst Mor.fst
        let hInA0 : θ₂ ⊢ₜ inCenter a₂ p₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl a₂) (Protop.Proof.refl p₂) eqOne2) (andElim1Ctx hPre1)
        let hInB0 : θ₂ ⊢ₜ inCenter b₂ q₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl b₂) (Protop.Proof.refl q₂) eqOne2) (andElim1Ctx hPre2)
        let hInC0 : θ₂ ⊢ₜ inCenter c₂ r₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl c₂) (Protop.Proof.refl r₂) eqOne2) (andElim2Ctx hPre2)
        let hInA := andElim1Ctx (andElim2 _ _)
        let hInB := andElim1Ctx (andElim2Ctx (andElim2 _ _))
        let hInC := andElim2Ctx (andElim2Ctx (andElim2 _ _))
        let hULeB : θ₂ ⊢ₜ (ratAbsT u ≤ᵣ B₂) := realD3SumBoundL hInA0 hInA hD2Le1 eqB2
        let hVLeB : θ₂ ⊢ₜ (ratAbsT v ≤ᵣ B₂) := realD3SumBoundM hInB0 hInB hD2Le1 eqB2
        let hWLeB : θ₂ ⊢ₜ (ratAbsT w ≤ᵣ B₂) := realD3SumBoundR hInC0 hInC hD2Le1 eqB2
        let hInAB : θ₂ ⊢ₜ inCenter (a₂ *d b₂) (u *ᵣ v) R₂ := realDMulCenterUniform hD2Pos hD2Le1 hInA hInB hULeB hVLeB hInMulLt
        let hInBC : θ₂ ⊢ₜ inCenter (b₂ *d c₂) (v *ᵣ w) R₂ := realDMulCenterUniform hD2Pos hD2Le1 hInB hInC hVLeB hWLeB hInMulLt
        let hB2NN : θ₂ ⊢ₜ (ratZeroT ≤ᵣ B₂) := ratLeTrans (ratAbsNonneg θ₂ u) hULeB
        let hB2LeM2 : θ₂ ⊢ₜ (B₂ ≤ᵣ M₂) :=
          let hB2SqNN := predCong (ratLeCong (ratMulZeroL_cong B₂) (Protop.Proof.refl _)) (ratMulLeMonoR hB2NN hB2NN)
          predCong (ratLeCong (ratAddZeroL_cong B₂) (Protop.Proof.sym eqM2)) (ratAddLeMonoL hB2SqNN B₂)
        let hBBLeM2 : θ₂ ⊢ₜ ((B₂ *ᵣ B₂) ≤ᵣ M₂) :=
          predCong (ratLeCong (ratAddZeroR_cong (B₂ *ᵣ B₂)) (Protop.Proof.sym eqM2)) (ratAddLeMonoR (B₂ *ᵣ B₂) hB2NN)
        let hUVLeM : θ₂ ⊢ₜ (ratAbsT (u *ᵣ v) ≤ᵣ M₂) :=
          predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong u v)) (Protop.Proof.refl M₂))
            (ratLeTrans (ratMulLeMono hULeB hVLeB (ratAbsNonneg θ₂ v) hB2NN) hBBLeM2)
        let hVWLeM : θ₂ ⊢ₜ (ratAbsT (v *ᵣ w) ≤ᵣ M₂) :=
          predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong v w)) (Protop.Proof.refl M₂))
            (ratLeTrans (ratMulLeMono hVLeB hWLeB (ratAbsNonneg θ₂ w) hB2NN) hBBLeM2)
        let hULeM := ratLeTrans hULeB hB2LeM2
        let hWLeM := ratLeTrans hWLeB hB2LeM2
        let hInAW := realDCenterWiden hInA hD2LeR2
        let hInCW := realDCenterWiden hInC hD2LeR2
        let hLHS := realDMulCenterUniform hR2Pos hR2Le1 hInAB hInCW hUVLeM hWLeM hOutMulLt
        let hRHS := realDMulCenterUniform hR2Pos hR2Le1 hInAW hInBC hULeM hVWLeM hOutMulLt
        let π := (Mor.fst (X := Γ₀) (Y := (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ)) ∘ Mor.fst
        let πD : _ ⟶ ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) := Mor.fst ∘ π
        let pA2 : (pA ∘ πD) ≅ a₂ :=
          Protop.Proof.sym (Protop.Proof.ass pA Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst)
        let pB2 : (pB ∘ πD) ≅ b₂ :=
          Protop.Proof.sym (Protop.Proof.ass pB Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass b₀ Mor.fst Mor.fst)
        let pC2 : (pC ∘ πD) ≅ c₂ :=
          Protop.Proof.sym (Protop.Proof.ass pC Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass c₀ Mor.fst Mor.fst)
        let eqX : (x₀ ∘ π) ≅ ((a₂ *d b₂) *d c₂) :=
          Protop.Proof.ass lhs Mor.fst π ⟫
          binComp realDMul πD (realDMul ∘ Mor.fst) pC ⟫
          binCong realDMul (Protop.Proof.ass realDMul Mor.fst πD ⟫ Proof.compCongR realDMul (pairFstComp πD ⟫ Protop.Proof.pairCong pA2 pB2)) pC2
        let eqY : (y₀ ∘ π) ≅ (a₂ *d (b₂ *d c₂)) :=
          Protop.Proof.ass rhs Mor.fst π ⟫
          binComp realDMul πD pA (realDMul ∘ Mor.pair pB pC) ⟫
          binCong realDMul pA2 (binComp realDMul πD pB pC ⟫ binCong realDMul pB2 pC2)
        let pEps2 : ε₂ ≅ (ε₀ ∘ π) := Protop.Proof.ass ε₀ Mor.fst Mor.fst
        let hL := entailsCong (Protop.Proof.refl θ₂) (inCenterCong (Protop.Proof.sym eqX) (Protop.Proof.refl _) pEps2) hLHS
        let hR := entailsCong (Protop.Proof.refl θ₂) (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.sym (ratMulAssoc_cong u v w)) pEps2) hRHS
        let hPair := inCenterPairIntro π x₀ y₀ ε₀ ((u *ᵣ v) *ᵣ w) hL hR
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hPair)))

private def realDMulDistribLUniv :
    (realDMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realDAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℝ_D)))) ≅
    (realDAdd ∘ Mor.pair (realDMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
      (realDMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) :=
  let pA : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let pB : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let pC : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  let lhs := realDMul ∘ Mor.pair pA (realDAdd ∘ Mor.pair pB pC)
  let rhs := realDAdd ∘ Mor.pair (realDMul ∘ Mor.pair pA pB) (realDMul ∘ Mor.pair pA pC)
  realDEqUnivOfApprox lhs rhs (fun () =>
    let Γ₀ := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := lhs ∘ Mor.fst; let y₀ := rhs ∘ Mor.fst; let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let a₀ : Γ₀ ⟶ ℝ_D := pA ∘ Mor.fst
    let b₀ : Γ₀ ⟶ ℝ_D := pB ∘ Mor.fst
    let c₀ : Γ₀ ⟶ ℝ_D := pC ∘ Mor.fst
    with3Centers a₀ b₀ c₀ ratOneT (ratZeroLtOne θ₀) (
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ inCenter3 a₀ b₀ c₀ ratOneT
      let a₁ := a₀ ∘ Mor.fst; let b₁ := b₀ ∘ Mor.fst; let c₁ := c₀ ∘ Mor.fst; let ε₁ := ε₀ ∘ Mor.fst
      let p₀ := (Mor.fst ∘ Mor.fst) ∘ Mor.snd
      let q₀ := (Mor.snd ∘ Mor.fst) ∘ Mor.snd
      let r₀ := Mor.snd ∘ Mor.snd
      let B := ((ratAbsT p₀ +ᵣ ratAbsT q₀) +ᵣ ratAbsT r₀) +ᵣ (ratTwoQ +ᵣ ratTwoQ)
      let M₂ := B +ᵣ B
      let S₂ := (M₂ +ᵣ M₂) +ᵣ ratOneT
      let η := ratHalf ε₁
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let hEtaPos : θ₁ ⊢ₜ (ratZeroT <ᵣ η) := ratHalfPos hE1Pos
      let hBGe2 : θ₁ ⊢ₜ (ratTwoQ ≤ᵣ B) :=
        let h12 := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ₁ p₀) (ratAbsNonneg θ₁ q₀))
        let hAbsNN := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono h12 (ratAbsNonneg θ₁ r₀))
        let h2Le4 := predCong (ratLeCong (ratAddZeroR_cong ratTwoQ) (Protop.Proof.refl _))
          (ratAddLeMonoR ratTwoQ (ratLeOfLt (ratZeroLtTwo θ₁)))
        predCong (ratLeCong (ratAddZeroL_cong ratTwoQ) (Protop.Proof.refl B)) (ratAddLeMono hAbsNN h2Le4)
      let h1LeM₂ := ratLeTrans (ratOneLeTwo θ₁)
        (ratLeTrans hBGe2 (predCong (ratLeCong (ratAddZeroR_cong B) (Protop.Proof.refl M₂))
          (ratAddLeMonoR B (ratLeTrans (ratLeOfLt (ratZeroLtTwo θ₁)) hBGe2))))
      let h1LeS₂ : θ₁ ⊢ₜ (ratOneT ≤ᵣ S₂) :=
        let h2M := ratLeTrans (ratOneLeTwo θ₁) (predCong (ratLeCong ratOnePlusOne_eq_two (Protop.Proof.refl _)) (ratAddLeMono h1LeM₂ h1LeM₂))
        predCong (ratLeCong (ratAddZeroL_cong ratOneT) (Protop.Proof.refl S₂)) (ratAddLeMonoL (ratLeTrans (ratLeOfLt (ratZeroLtOne θ₁)) h2M) ratOneT)
      let cap := ratHalf (ratOneT (Γ := _))
      let δ := ratMin cap (ratHalf (ratHalf η *ᵣ ratInvTotalT S₂))
      let hDPos := ratScaledStepD (ratHalfPos (ratZeroLtOne θ₁)) (ratHalfPos hEtaPos) h1LeS₂
      let hDLeU := ratScaledStepLeU (ratHalfPos (ratZeroLtOne θ₁)) (ratHalfPos hEtaPos) h1LeS₂
      let hDMul := ratScaledStepMulLt (ratHalfPos (ratZeroLtOne θ₁)) (ratHalfPos hEtaPos) h1LeS₂
      with3Centers a₁ b₁ c₁ δ hDPos (
        let θ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter3 a₁ b₁ c₁ δ
        let a₂ := a₁ ∘ Mor.fst; let b₂ := b₁ ∘ Mor.fst; let c₂ := c₁ ∘ Mor.fst
        let ε₂ := ε₁ ∘ Mor.fst; let η₂ := ratHalf ε₂; let δ₂ := δ ∘ Mor.fst
        let B₂ := B ∘ Mor.fst; let M₂' := M₂ ∘ Mor.fst
        let p₂ := p₀ ∘ Mor.fst; let q₂ := q₀ ∘ Mor.fst; let r₂ := r₀ ∘ Mor.fst
        let u := (Mor.fst ∘ Mor.fst) ∘ Mor.snd
        let v := (Mor.snd ∘ Mor.fst) ∘ Mor.snd
        let w := Mor.snd ∘ Mor.snd
        let eqB2 : B₂ ≅ (((ratAbsT p₂ +ᵣ ratAbsT q₂) +ᵣ ratAbsT r₂) +ᵣ (ratTwoQ +ᵣ ratTwoQ)) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
            (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
              (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs p₀ Mor.fst) (Protop.Proof.ass ratAbs q₀ Mor.fst))
              (Protop.Proof.ass ratAbs r₀ Mor.fst))
            (ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd
              (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst))
              (Protop.Proof.ass ratOfNatMor (natNumT 2) Mor.fst ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 Mor.fst)))
        let eqM2 : M₂' ≅ (B₂ +ᵣ B₂) := ratAddSubst Mor.fst B B
        let eqS2 : (S₂ ∘ Mor.fst) ≅ ((M₂' +ᵣ M₂') +ᵣ ratOneT) :=
          ratAddSubst Mor.fst _ _ ⟫ binCong ratAdd (ratAddSubst Mor.fst M₂ M₂) (ratOneSubst Mor.fst)
        let eqEta : (η ∘ Mor.fst) ≅ η₂ := ratHalfSubst Mor.fst ε₁
        let hD2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ δ₂) := entailsTrans (andElim1 _ _) (ratLtZeroSubst Mor.fst hDPos)
        let hD2LeHalf : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratHalf ratOneT) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLeSubst Mor.fst δ cap ⟫ ratLeCong (Protop.Proof.refl δ₂) (ratHalfSubst Mor.fst ratOneT ⟫ binCong ratMul (ratOneSubst Mor.fst) (Protop.Proof.refl _)))
            (entailsSubst Mor.fst hDLeU))
        let h2DLe1 : θ₂ ⊢ₜ ((δ₂ +ᵣ δ₂) ≤ᵣ ratOneT) :=
          predCong (ratLeCong (Protop.Proof.refl _) (ratHalfAddSelf_cong (ratOneT (Γ := _)))) (ratAddLeMono hD2LeHalf hD2LeHalf)
        let hD2Le1 : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratOneT) :=
          ratLeTrans (ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong δ₂) (Protop.Proof.refl _)) (ratAddLtMonoR δ₂ hD2Pos))) h2DLe1
        let hDMulLtHalfEta : θ₂ ⊢ₜ ((δ₂ *ᵣ ((M₂' +ᵣ M₂') +ᵣ ratOneT)) <ᵣ ratHalf η₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
            (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst δ S₂ ⟫ binCong ratMul (Protop.Proof.refl δ₂) eqS2)
              (ratHalfSubst Mor.fst η ⟫ binCong ratMul eqEta (Protop.Proof.refl _)))
            (entailsSubst Mor.fst hDMul))
        let hDMulLtEta : θ₂ ⊢ₜ ((δ₂ *ᵣ ((M₂' +ᵣ M₂') +ᵣ ratOneT)) <ᵣ η₂) :=
          ratLtTrans hDMulLtHalfEta (ratHalfLtSelf (ratHalfPos (ratLtZeroFst hE1Pos)))
        let h2DMulLtEta : θ₂ ⊢ₜ (((δ₂ +ᵣ δ₂) *ᵣ ((M₂' +ᵣ M₂') +ᵣ ratOneT)) <ᵣ η₂) :=
          let s := (M₂' +ᵣ M₂') +ᵣ ratOneT
          let hSum := ratLtTrans (ratAddLtMonoL hDMulLtHalfEta (δ₂ *ᵣ s)) (ratAddLtMonoR (ratHalf η₂) hDMulLtHalfEta)
          predCong (ratLtCong
            (ratPoly2 δ₂ s (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
              (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) rfl)
            (ratHalfAddSelf_cong η₂)) hSum
        let h2DMulLtEps : θ₂ ⊢ₜ (((δ₂ +ᵣ δ₂) *ᵣ ((M₂' +ᵣ M₂') +ᵣ ratOneT)) <ᵣ ε₂) :=
          ratLtTrans h2DMulLtEta (ratHalfLtSelf (ratLtZeroFst hE1Pos))
        let hPre0 : θ₂ ⊢ₜ (inCenter3 a₀ b₀ c₀ ratOneT ∘ Mor.fst) :=
          entailsTrans (andElim1 _ _) (entailsSubst Mor.fst (andElim2 _ _))
        let hPre1 := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst (inCenter (a₀ ∘ Mor.fst) ((Mor.fst ∘ Mor.fst) ∘ Mor.snd) (ratOneT ∘ Mor.fst)) _) hPre0
        let hPre2 := entailsCong (Protop.Proof.refl θ₂) (andSubst Mor.fst (inCenter (b₀ ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) ∘ Mor.snd) (ratOneT ∘ Mor.fst)) _) (andElim2Ctx hPre1)
        let eqOne2 : ((ratOneT (Γ := Γ₀) ∘ Mor.fst) ∘ Mor.fst) ≅ ratOneT :=
          Proof.compCongL (ratOneSubst Mor.fst) Mor.fst ⟫ ratOneSubst Mor.fst
        let hInA0 : θ₂ ⊢ₜ inCenter a₂ p₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl a₂) (Protop.Proof.refl p₂) eqOne2) (andElim1Ctx hPre1)
        let hInB0 : θ₂ ⊢ₜ inCenter b₂ q₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl b₂) (Protop.Proof.refl q₂) eqOne2) (andElim1Ctx hPre2)
        let hInC0 : θ₂ ⊢ₜ inCenter c₂ r₂ ratOneT :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterSubst Mor.fst _ _ _ ⟫ inCenterCong (Protop.Proof.refl c₂) (Protop.Proof.refl r₂) eqOne2) (andElim2Ctx hPre2)
        let hInA := andElim1Ctx (andElim2 _ _)
        let hInB := andElim1Ctx (andElim2Ctx (andElim2 _ _))
        let hInC := andElim2Ctx (andElim2Ctx (andElim2 _ _))
        let hULeB : θ₂ ⊢ₜ (ratAbsT u ≤ᵣ B₂) := realD3SumBoundL hInA0 hInA hD2Le1 eqB2
        let hVLeB : θ₂ ⊢ₜ (ratAbsT v ≤ᵣ B₂) := realD3SumBoundM hInB0 hInB hD2Le1 eqB2
        let hWLeB : θ₂ ⊢ₜ (ratAbsT w ≤ᵣ B₂) := realD3SumBoundR hInC0 hInC hD2Le1 eqB2
        let hB2NN : θ₂ ⊢ₜ (ratZeroT ≤ᵣ B₂) := ratLeTrans (ratAbsNonneg θ₂ u) hULeB
        let hB2LeM2 : θ₂ ⊢ₜ (B₂ ≤ᵣ M₂') :=
          predCong (ratLeCong (ratAddZeroR_cong B₂) (Protop.Proof.sym eqM2)) (ratAddLeMonoR B₂ hB2NN)
        let hULeM := ratLeTrans hULeB hB2LeM2
        let hVLeM := ratLeTrans hVLeB hB2LeM2
        let hWLeM := ratLeTrans hWLeB hB2LeM2
        let hVWLeM : θ₂ ⊢ₜ (ratAbsT (v +ᵣ w) ≤ᵣ M₂') :=
          predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqM2)) (ratLeTrans (ratAbsAddLe θ₂ v w) (ratAddLeMono hVLeB hWLeB))
        let hInAB := realDMulCenterUniform hD2Pos hD2Le1 hInA hInB hULeM hVLeM hDMulLtEta
        let hInAC := realDMulCenterUniform hD2Pos hD2Le1 hInA hInC hULeM hWLeM hDMulLtEta
        let hRHS := entailsCong (Protop.Proof.refl θ₂)
          (inCenterCong (Protop.Proof.refl _) (Protop.Proof.refl _) (ratHalfAddSelf_cong ε₂)) (realDAddCenter hInAB hInAC)
        let h2DPos : θ₂ ⊢ₜ (ratZeroT <ᵣ (δ₂ +ᵣ δ₂)) :=
          ratLtTrans hD2Pos (predCong (ratLtCong (ratAddZeroR_cong δ₂) (Protop.Proof.refl _)) (ratAddLtMonoR δ₂ hD2Pos))
        let hDLe2D : θ₂ ⊢ₜ (δ₂ ≤ᵣ (δ₂ +ᵣ δ₂)) :=
          ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong δ₂) (Protop.Proof.refl _)) (ratAddLtMonoR δ₂ hD2Pos))
        let hLHS := realDMulCenterUniform h2DPos h2DLe1 (realDCenterWiden hInA hDLe2D) (realDAddCenter hInB hInC) hULeM hVWLeM h2DMulLtEps
        let π := (Mor.fst (X := Γ₀) (Y := (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ)) ∘ Mor.fst
        let πD : _ ⟶ ((ℝ_D ×ₜ ℝ_D) ×ₜ ℝ_D) := Mor.fst ∘ π
        let pA2 : (pA ∘ πD) ≅ a₂ :=
          Protop.Proof.sym (Protop.Proof.ass pA Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass a₀ Mor.fst Mor.fst)
        let pB2 : (pB ∘ πD) ≅ b₂ :=
          Protop.Proof.sym (Protop.Proof.ass pB Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass b₀ Mor.fst Mor.fst)
        let pC2 : (pC ∘ πD) ≅ c₂ :=
          Protop.Proof.sym (Protop.Proof.ass pC Mor.fst π) ⟫ Protop.Proof.sym (Protop.Proof.ass c₀ Mor.fst Mor.fst)
        let eqX : (x₀ ∘ π) ≅ (a₂ *d (b₂ +d c₂)) :=
          Protop.Proof.ass lhs Mor.fst π ⟫
          binComp realDMul πD pA (realDAdd ∘ Mor.pair pB pC) ⟫
          binCong realDMul pA2 (binComp realDAdd πD pB pC ⟫ binCong realDAdd pB2 pC2)
        let eqY : (y₀ ∘ π) ≅ ((a₂ *d b₂) +d (a₂ *d c₂)) :=
          Protop.Proof.ass rhs Mor.fst π ⟫
          binComp realDAdd πD (realDMul ∘ Mor.pair pA pB) (realDMul ∘ Mor.pair pA pC) ⟫
          binCong realDAdd
            (binComp realDMul πD pA pB ⟫ binCong realDMul pA2 pB2)
            (binComp realDMul πD pA pC ⟫ binCong realDMul pA2 pC2)
        let pEps2 : ε₂ ≅ (ε₀ ∘ π) := Protop.Proof.ass ε₀ Mor.fst Mor.fst
        let hL := entailsCong (Protop.Proof.refl θ₂) (inCenterCong (Protop.Proof.sym eqX) (Protop.Proof.refl _) pEps2) hLHS
        let hR := entailsCong (Protop.Proof.refl θ₂) (inCenterCong (Protop.Proof.sym eqY) (Protop.Proof.sym (ratMulDistribL_cong u v w)) pEps2) hRHS
        let hPair := inCenterPairIntro π x₀ y₀ ε₀ (u *ᵣ (v +ᵣ w)) hL hR
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hPair)))

private theorem realDAddCommUniv_isPure : realDAddCommUniv.isPure = Bool.true := by
  have _ := @realDEqUnivOfApprox_isPure; have _ := @with2Centers_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDAddCenter_isPure; have _ := @ratHalfPos_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @ratHalfSubst_isPure; have _ := @rAddComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := @inCenterCong_isPure; have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  dsimp only [realDAddCommUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDAddAssocUniv_isPure : realDAddAssocUniv.isPure = Bool.true := by
  have _ := @realDEqUnivOfApprox_isPure; have _ := @with3Centers_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterWiden_isPure; have _ := @realDAddCenter_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalfSubst_isPure
  have _ := @ratLtZeroFst_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddAssoc_cong_isPure; have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @inCenterCong_isPure; have _ := @pairFstComp_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDAddAssocUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDAddZeroLUniv_isPure : realDAddZeroLUniv.isPure = Bool.true := by
  have _ := @realDEqUnivOfApprox_isPure; have _ := @withCenter_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterWiden_isPure; have _ := @realDOfRatCenter_isPure; have _ := @realDAddCenter_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalfSubst_isPure
  have _ := @ratLtZeroFst_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratHalfLtSelf_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure; have _ := realDZeroUniv_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDAddZeroLUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDAddNegLUniv_isPure : realDAddNegLUniv.isPure = Bool.true := by
  have _ := @realDEqUnivOfApprox_isPure; have _ := @withCenter_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDOfRatCenter_isPure; have _ := @realDNegCenter_isPure; have _ := @realDAddCenter_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalfSubst_isPure
  have _ := @ratLtZeroFst_isPure; have _ := @rAddNegL_cong_isPure; have _ := ratRingOps_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDZeroUniv_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDAddNegLUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDMulCommUniv_isPure : realDMulCommUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := ratZeroLtTwo_helpers_isPure
  have _ := @realDEqUnivOfApprox_isPure; have _ := @with2Centers_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterBound_isPure; have _ := @realDMulCenterUniform_isPure
  have _ := @ratScaledStepD_isPure; have _ := @ratScaledStepLeU_isPure; have _ := @ratScaledStepMulLt_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratLtZeroFst_isPure; have _ := @ratLtZeroSubst_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratArithSubstHelpers_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDMul_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := @ratMin_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDMulCommUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDMulOneLUniv_isPure : realDMulOneLUniv.isPure = Bool.true := by
  have _ := @realDEqUnivOfApprox_isPure; have _ := @withCenter_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterWiden_isPure; have _ := @realDCenterBound_isPure; have _ := @realDOfRatCenter_isPure
  have _ := @realDMulCenterUniform_isPure
  have _ := @ratScaledStepD_isPure; have _ := @ratScaledStepLeU_isPure
  have _ := @ratScaledStepMulLt_isPure; have _ := @ratScaledStepLtR_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratOneLeTwo_isPure; have _ := @ratLtZeroFst_isPure; have _ := @ratLtZeroSubst_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratAbsSpec_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratArithSubstHelpers_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDMul_isPure
  have _ := realDOneUniv_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := @ratMin_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDMulOneLUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDMulAssocUniv_isPure : realDMulAssocUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := ratZeroLtTwo_helpers_isPure
  have ⟨_, _, _⟩ := @realD3SumBounds_isPure
  have _ := @realDEqUnivOfApprox_isPure; have _ := @with3Centers_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterWiden_isPure; have _ := @realDMulCenterUniform_isPure
  have _ := @ratScaledStepD_isPure; have _ := @ratScaledStepLeU_isPure
  have _ := @ratScaledStepMulLt_isPure; have _ := @ratScaledStepLtR_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratOneLeTwo_isPure; have _ := @ratLtZeroFst_isPure; have _ := @ratLtZeroSubst_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratMulLeMono_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @ratArithSubstHelpers_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulAssoc_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure; have _ := @pairFstComp_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDMul_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := @ratMin_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDMulAssocUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDMulDistribLUniv_isPure : realDMulDistribLUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := ratZeroLtTwo_helpers_isPure
  have ⟨_, _, _⟩ := @realD3SumBounds_isPure
  have _ := @realDEqUnivOfApprox_isPure; have _ := @with3Centers_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDCenterWiden_isPure; have _ := @realDAddCenter_isPure; have _ := @realDMulCenterUniform_isPure
  have _ := @ratScaledStepD_isPure; have _ := @ratScaledStepLeU_isPure; have _ := @ratScaledStepMulLt_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratOneLeTwo_isPure; have _ := @ratLtZeroFst_isPure; have _ := @ratLtZeroSubst_isPure
  have _ := @ratHalfPos_isPure; have _ := @ratHalfLtSelf_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalfSubst_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratAbsNonneg_isPure; have _ := @ratAbsAddLe_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratArithSubstHelpers_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulDistribL_cong_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure; have _ := realDMul_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := @ratMin_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDMulDistribLUniv]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private theorem realDRingAxioms_isPure :
    realDAddCommUniv.isPure = Bool.true ∧ realDAddAssocUniv.isPure = Bool.true ∧
    realDAddZeroLUniv.isPure = Bool.true ∧ realDAddNegLUniv.isPure = Bool.true ∧
    realDMulCommUniv.isPure = Bool.true ∧ realDMulAssocUniv.isPure = Bool.true ∧
    realDMulOneLUniv.isPure = Bool.true ∧ realDMulDistribLUniv.isPure = Bool.true :=
  ⟨realDAddCommUniv_isPure, realDAddAssocUniv_isPure, realDAddZeroLUniv_isPure, realDAddNegLUniv_isPure,
   realDMulCommUniv_isPure, realDMulAssocUniv_isPure, realDMulOneLUniv_isPure, realDMulDistribLUniv_isPure⟩

def realDRingOps : CommRingOps ℝ_D where
  zero := realDZeroUniv
  one := realDOneUniv
  neg := realDNeg
  add := realDAdd
  mul := realDMul
  addComm := realDAddCommUniv
  addAssoc := realDAddAssocUniv
  addZeroL := realDAddZeroLUniv
  addNegL := realDAddNegLUniv
  mulComm := realDMulCommUniv
  mulAssoc := realDMulAssocUniv
  mulOneL := realDMulOneLUniv
  mulDistribL := realDMulDistribLUniv

theorem realDRingOps_isPure : realDRingOps.isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := realDRingAxioms_isPure
  exact CommRingOps.mk_isPure
    realDZeroUniv_isPure realDOneUniv_isPure realDNeg_isPure realDAdd_isPure realDMul_isPure
    h1 h2 h3 h4 h5 h6 h7 h8

def realDPoly1 {Γ : Ob} (a : Γ ⟶ ℝ_D) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realDRingOps e₁ ≅ RingPoly.eval realDRingOps e₂ :=
  ringPolyEqFalse realDRingOps rfl rfl e₁ e₂ h

def realDPoly2 {Γ : Ob} (a b : Γ ⟶ ℝ_D) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realDRingOps e₁ ≅ RingPoly.eval realDRingOps e₂ :=
  ringPolyEqFalse realDRingOps rfl rfl e₁ e₂ h

def realDPoly3 {Γ : Ob} (a b c : Γ ⟶ ℝ_D) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realDRingOps e₁ ≅ RingPoly.eval realDRingOps e₂ :=
  ringPolyEqFalse realDRingOps rfl rfl e₁ e₂ h

def realDPoly4 {Γ : Ob} (a b c d : Γ ⟶ ℝ_D) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realDRingOps e₁ ≅ RingPoly.eval realDRingOps e₂ :=
  ringPolyEqFalse realDRingOps rfl rfl e₁ e₂ h

theorem realDPoly1_isPure {Γ : Ob} {a : Γ ⟶ ℝ_D} {e₁ e₂ : RingPoly [a]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) :
    (realDPoly1 a e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realDRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha ringAtomsPure_nil) e₁ e₂ h

theorem realDPoly2_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_D} {e₁ e₂ : RingPoly [a, b]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realDPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realDRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb ringAtomsPure_nil)) e₁ e₂ h

theorem realDPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ ℝ_D} {e₁ e₂ : RingPoly [a, b, c]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (realDPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realDRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil))) e₁ e₂ h

theorem realDPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ ℝ_D} {e₁ e₂ : RingPoly [a, b, c, d]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (realDPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realDRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd ringAtomsPure_nil)))) e₁ e₂ h

-- Pure `CommRingOps ℝ_C` transferred faithfully via `cauchyToDedekind`
def realCEqOfDedekind {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ ((cauchyToDedekind ∘ x) =ₜ (cauchyToDedekind ∘ y))) : θ ⊢ₜ (x =ₜ y) :=
  cauchyToDedekind_mono h

theorem realCEqOfDedekind_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ ((cauchyToDedekind ∘ x) =ₜ (cauchyToDedekind ∘ y))} (hh : h.isPure = Bool.true) :
    (realCEqOfDedekind h).isPure = Bool.true := by
  have _ := @cauchyToDedekind_mono_isPure; prove_pure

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

private def realCAddCommUniv :
    (realCAdd ∘ swap (X := ℝ_C) (Y := ℝ_C)) ≅ realCAdd :=
  let a : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.fst; let b : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
  realCProofOfDedekind (fun () =>
    cauchyToDedekindAdd b a ⟫
    rAddComm_cong realDRingOps (cauchyToDedekind ∘ b) (cauchyToDedekind ∘ a) ⟫
    Protop.Proof.sym (cauchyToDedekindAdd a b) ⟫
    Proof.compCongR cauchyToDedekind (Proof.compCongR realCAdd Proof.pairEta ⟫ Protop.Proof.rightId realCAdd))

private def realCAddAssocUniv :
    (realCAdd ∘ Mor.pair (realCAdd ∘ Mor.fst) (Mor.snd (X := ℝ_C ×ₜ ℝ_C) (Y := ℝ_C))) ≅
    (realCAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realCAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) :=
  let a : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.fst ∘ Mor.fst
  let b : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd ∘ Mor.fst
  let c : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
  let ab : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := realCAdd ∘ Mor.fst
  let bc : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := realCAdd ∘ Mor.pair b c
  realCProofOfDedekind (fun () =>
    let dA := cauchyToDedekind ∘ a; let dB := cauchyToDedekind ∘ b; let dC := cauchyToDedekind ∘ c
    let pAB : (cauchyToDedekind ∘ ab) ≅ (dA +d dB) :=
      Proof.compCongR cauchyToDedekind (Proof.compCongR realCAdd
        (Protop.Proof.sym (Protop.Proof.rightId Mor.fst) ⟫
         pairFstComp (Mor.id (X := (ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C)) ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.rightId _))) ⟫
      cauchyToDedekindAdd a b
    let pBC : (cauchyToDedekind ∘ bc) ≅ (dB +d dC) := cauchyToDedekindAdd b c
    cauchyToDedekindAdd ab c ⟫
    binCong realDAdd pAB (Protop.Proof.refl dC) ⟫
    rAddAssoc_cong realDRingOps dA dB dC ⟫
    Protop.Proof.sym (cauchyToDedekindAdd a bc ⟫ binCong realDAdd (Protop.Proof.refl dA) pBC))

private def realCAddZeroLUniv :
    (realCAdd ∘ Mor.pair (realCZeroUniv ∘ Mor.bang ℝ_C) Mor.id) ≅ Mor.id :=
  let zC := realCZeroUniv ∘ Mor.bang ℝ_C
  realCProofOfDedekind (fun () =>
    let pZ : (cauchyToDedekind ∘ zC) ≅ realDZeroT :=
      Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind realCZeroUniv (Mor.bang ℝ_C)) ⟫
      Proof.compCongL (cauchyToDedekindOfRat ratZeroUniv) (Mor.bang ℝ_C)
    cauchyToDedekindAdd zC Mor.id ⟫
    binCong realDAdd pZ (Protop.Proof.refl (cauchyToDedekind ∘ Mor.id)) ⟫
    rAddZeroL_cong realDRingOps (cauchyToDedekind ∘ Mor.id))

private def realCAddNegLUniv :
    (realCAdd ∘ Mor.pair realCNeg Mor.id) ≅ (realCZeroUniv ∘ Mor.bang ℝ_C) :=
  let zC := realCZeroUniv ∘ Mor.bang ℝ_C
  realCProofOfDedekind (fun () =>
    let pZ : (cauchyToDedekind ∘ zC) ≅ realDZeroT :=
      Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind realCZeroUniv (Mor.bang ℝ_C)) ⟫
      Proof.compCongL (cauchyToDedekindOfRat ratZeroUniv) (Mor.bang ℝ_C)
    Proof.compCongR cauchyToDedekind (Proof.compCongR realCAdd
      (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.rightId realCNeg)) (Protop.Proof.refl Mor.id))) ⟫
    cauchyToDedekindAdd (realCNegT Mor.id) Mor.id ⟫
    binCong realDAdd (cauchyToDedekindNeg Mor.id) (Protop.Proof.refl (cauchyToDedekind ∘ Mor.id)) ⟫
    rAddNegL_cong realDRingOps (cauchyToDedekind ∘ Mor.id) ⟫
    Protop.Proof.sym pZ)

private def realCMulCommUniv :
    (realCMul ∘ swap (X := ℝ_C) (Y := ℝ_C)) ≅ realCMul :=
  let a : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.fst; let b : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
  realCProofOfDedekind (fun () =>
    cauchyToDedekindMul b a ⟫
    rMulComm_cong realDRingOps (cauchyToDedekind ∘ b) (cauchyToDedekind ∘ a) ⟫
    Protop.Proof.sym (cauchyToDedekindMul a b) ⟫
    Proof.compCongR cauchyToDedekind (Proof.compCongR realCMul Proof.pairEta ⟫ Protop.Proof.rightId realCMul))

private def realCMulAssocUniv :
    (realCMul ∘ Mor.pair (realCMul ∘ Mor.fst) (Mor.snd (X := ℝ_C ×ₜ ℝ_C) (Y := ℝ_C))) ≅
    (realCMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realCMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) :=
  let a : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.fst ∘ Mor.fst
  let b : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd ∘ Mor.fst
  let c : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
  let ab : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := realCMul ∘ Mor.fst
  let bc : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := realCMul ∘ Mor.pair b c
  realCProofOfDedekind (fun () =>
    let dA := cauchyToDedekind ∘ a; let dB := cauchyToDedekind ∘ b; let dC := cauchyToDedekind ∘ c
    let pAB : (cauchyToDedekind ∘ ab) ≅ (dA *d dB) :=
      Proof.compCongR cauchyToDedekind (Proof.compCongR realCMul
        (Protop.Proof.sym (Protop.Proof.rightId Mor.fst) ⟫
         pairFstComp (Mor.id (X := (ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C)) ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.rightId _))) ⟫
      cauchyToDedekindMul a b
    let pBC : (cauchyToDedekind ∘ bc) ≅ (dB *d dC) := cauchyToDedekindMul b c
    cauchyToDedekindMul ab c ⟫
    binCong realDMul pAB (Protop.Proof.refl dC) ⟫
    rMulAssoc_cong realDRingOps dA dB dC ⟫
    Protop.Proof.sym (cauchyToDedekindMul a bc ⟫ binCong realDMul (Protop.Proof.refl dA) pBC))

private def realCMulOneLUniv :
    (realCMul ∘ Mor.pair (realCOneUniv ∘ Mor.bang ℝ_C) Mor.id) ≅ Mor.id :=
  let oC := realCOneUniv ∘ Mor.bang ℝ_C
  realCProofOfDedekind (fun () =>
    let pO : (cauchyToDedekind ∘ oC) ≅ realDOneT :=
      Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind realCOneUniv (Mor.bang ℝ_C)) ⟫
      Proof.compCongL (cauchyToDedekindOfRat ratOneUniv) (Mor.bang ℝ_C)
    cauchyToDedekindMul oC Mor.id ⟫
    binCong realDMul pO (Protop.Proof.refl (cauchyToDedekind ∘ Mor.id)) ⟫
    rMulOneL_cong realDRingOps (cauchyToDedekind ∘ Mor.id))

private def realCMulDistribLUniv :
    (realCMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (realCAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.snd (X := ℝ_C ×ₜ ℝ_C) (Y := ℝ_C)))) ≅
    (realCAdd ∘ Mor.pair (realCMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
      (realCMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) :=
  let a : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.fst ∘ Mor.fst
  let b : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd ∘ Mor.fst
  let c : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
  realCProofOfDedekind (fun () =>
    let dA := cauchyToDedekind ∘ a; let dB := cauchyToDedekind ∘ b; let dC := cauchyToDedekind ∘ c
    cauchyToDedekindMul a (b +c c) ⟫
    binCong realDMul (Protop.Proof.refl dA) (cauchyToDedekindAdd b c) ⟫
    rMulDistribL_cong realDRingOps dA dB dC ⟫
    Protop.Proof.sym (cauchyToDedekindAdd (a *c b) (a *c c) ⟫
      binCong realDAdd (cauchyToDedekindMul a b) (cauchyToDedekindMul a c)))

private theorem realCRingAxioms_isPure :
    realCAddCommUniv.isPure = Bool.true ∧ realCAddAssocUniv.isPure = Bool.true ∧
    realCAddZeroLUniv.isPure = Bool.true ∧ realCAddNegLUniv.isPure = Bool.true ∧
    realCMulCommUniv.isPure = Bool.true ∧ realCMulAssocUniv.isPure = Bool.true ∧
    realCMulOneLUniv.isPure = Bool.true ∧ realCMulDistribLUniv.isPure = Bool.true := by
  have _ := @realCProofOfDedekind_isPure; have _ := @pairFstComp_isPure
  have _ := @cauchyToDedekindOfRat_isPure; have _ := @cauchyToDedekindNeg_isPure
  have _ := @cauchyToDedekindAdd_isPure; have _ := @cauchyToDedekindMul_isPure
  have _ := @rAddComm_cong_isPure; have _ := @rAddAssoc_cong_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @rAddNegL_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @rMulDistribL_cong_isPure
  have _ := realDRingOps_isPure
  have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure
  have _ := realCNeg_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realDAdd_isPure; have _ := realDMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [realCAddCommUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCAddAssocUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCAddZeroLUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCAddNegLUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCMulCommUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCMulAssocUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCMulOneLUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)
  · dsimp only [realCMulDistribLUniv]; exact realCProofOfDedekind_isPure (by prove_pure) (by prove_pure) (by prove_pure)

def realCRingOps : CommRingOps ℝ_C where
  zero := realCZeroUniv
  one := realCOneUniv
  neg := realCNeg
  add := realCAdd
  mul := realCMul
  addComm := realCAddCommUniv
  addAssoc := realCAddAssocUniv
  addZeroL := realCAddZeroLUniv
  addNegL := realCAddNegLUniv
  mulComm := realCMulCommUniv
  mulAssoc := realCMulAssocUniv
  mulOneL := realCMulOneLUniv
  mulDistribL := realCMulDistribLUniv

theorem realCRingOps_isPure : realCRingOps.isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := realCRingAxioms_isPure
  exact CommRingOps.mk_isPure
    realCZeroUniv_isPure realCOneUniv_isPure realCNeg_isPure realCAdd_isPure realCMul_isPure
    h1 h2 h3 h4 h5 h6 h7 h8

def realCPoly1 {Γ : Ob} (a : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

def realCPoly2 {Γ : Ob} (a b : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

def realCPoly3 {Γ : Ob} (a b c : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

def realCPoly4 {Γ : Ob} (a b c d : Γ ⟶ ℝ_C) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval realCRingOps e₁ ≅ RingPoly.eval realCRingOps e₂ :=
  ringPolyEqFalse realCRingOps rfl rfl e₁ e₂ h

theorem realCPoly1_isPure {Γ : Ob} {a : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) :
    (realCPoly1 a e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha ringAtomsPure_nil) e₁ e₂ h

theorem realCPoly2_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb ringAtomsPure_nil)) e₁ e₂ h

theorem realCPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (realCPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil))) e₁ e₂ h

theorem realCPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ ℝ_C} {e₁ e₂ : RingPoly [a, b, c, d]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (realCPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure realCRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd ringAtomsPure_nil)))) e₁ e₂ h

-- ============================================================
-- 3. Constructive Apartness & Apartness-Aware Reciprocals
-- ============================================================

-- 3A. Constructive apartness on ℝ_D and ℝ_C

def realDApart {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Pred Γ :=
  (x <d y) ∨ₜ (y <d x)

scoped infix:50 " #d " => realDApart

theorem realDApart_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x #d y).isPure = Bool.true := by
  have _ := realDLt_isPure hx hy; prove_pure

def realDApartSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x #d y) ∘ σ) ≅ ((x ∘ σ) #d (y ∘ σ)) :=
  orSubst σ (x <d y) (y <d x) ⟫ orCong (realDLtSubst σ x y) (realDLtSubst σ y x)

def realDApartCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) :
    (x₁ #d y₁) ≅ (x₂ #d y₂) :=
  orCong (realDLtCong hx hy) (realDLtCong hy hx)

theorem realDApartSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_D}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (realDApartSubst σ x y).isPure = Bool.true := by
  have _ := realDLtOp_isPure; prove_pure

theorem realDApartCong_isPure {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} {hx : x₁ ≅ x₂} {hy : y₁ ≅ y₂}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) :
    (realDApartCong hx hy).isPure = Bool.true := by
  have _ := realDLtOp_isPure; prove_pure

def realDApartIrrefl {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x #d x)) : θ ⊢ₜ ff :=
  orElimCtx h (realDLtIrrefl (andElim2 _ _)) (realDLtIrrefl (andElim2 _ _))

theorem realDApartIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x #d x)} (hh : h.isPure = Bool.true) :
    (realDApartIrrefl h).isPure = Bool.true := by
  have _ := @realDLtIrrefl_isPure; have _ := realDLtOp_isPure; prove_pure

def realDApartSymm {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x #d y)) : θ ⊢ₜ (y #d x) :=
  orElimCtx h (orIntro2Ctx (andElim2 _ _)) (orIntro1Ctx (andElim2 _ _))

theorem realDApartSymm_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x #d y)} (hh : h.isPure = Bool.true) :
    (realDApartSymm h).isPure = Bool.true := by
  have _ := realDLtOp_isPure; prove_pure

def realDApartCotrans {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} (z : Γ ⟶ ℝ_D)
    (h : θ ⊢ₜ (x #d y)) : θ ⊢ₜ ((x #d z) ∨ₜ (z #d y)) :=
  orElimCtx h
    (let C := θ ∧ₜ (x <d y)
     orElimCtx (realDLtLocated z (andElim2 θ (x <d y)))
       (orIntro1Ctx (orIntro1Ctx (andElim2 C (x <d z))))
       (orIntro2Ctx (orIntro1Ctx (andElim2 C (z <d y)))))
    (let C := θ ∧ₜ (y <d x)
     orElimCtx (realDLtLocated z (andElim2 θ (y <d x)))
       (orIntro2Ctx (orIntro2Ctx (andElim2 C (y <d z))))
       (orIntro1Ctx (orIntro2Ctx (andElim2 C (z <d x)))))

theorem realDApartCotrans_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {z : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x #d y)} (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDApartCotrans z h).isPure = Bool.true := by
  have _ := hz; have _ := hh
  have _ := @realDLtLocated_isPure; have _ := realDLtOp_isPure; prove_pure

private def realDLeOfNotLtUniv :
    Valid ((¬ₜ (Mor.snd (X := ℝ_D) (Y := ℝ_D) <d Mor.fst)) ⇒ₜ (Mor.fst ≤d Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let x₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.fst
    let y₀ : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
    let θ₀ : Pred (ℝ_D ×ₜ ℝ_D) := ¬ₜ (y₀ <d x₀)
    impIntroValid (realDLeIntro (
      let Γ₁ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ
      let C₁ : Pred Γ₁ := (θ₀ ∘ Mor.fst) ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd
      let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
      let y₁ := y₀ ∘ Mor.fst (Y := ℚₜ)
      let q : Γ₁ ⟶ ℚₜ := Mor.snd
      let hRd := realDRoundedLFwd (andElim2 (θ₀ ∘ Mor.fst) (cutL x₁ q))
      existsElimCtx hRd (
        let Γ₂ := Γ₁ ×ₜ ℚₜ
        let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x₁ ∘ Mor.fst) Mor.snd)
        let r : Γ₂ ⟶ ℚₜ := Mor.snd
        let q₂ := q ∘ Mor.fst (Y := ℚₜ)
        let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ)
        let y₂ := y₁ ∘ Mor.fst (Y := ℚₜ)
        let hQltR : C₂ ⊢ₜ (q₂ <ᵣ r) := andElim1Ctx (andElim2 (C₁ ∘ Mor.fst) _)
        let hX2Lr : C₂ ⊢ₜ cutL x₂ r := andElim2Ctx (andElim2 (C₁ ∘ Mor.fst) _)
        let hNot1 : C₁ ⊢ₜ (¬ₜ (y₁ <d x₁)) :=
          entailsCong (Protop.Proof.refl C₁)
            (notSubst Mor.fst (y₀ <d x₀) ⟫ notCong (realDLtSubst Mor.fst y₀ x₀))
            (andElim1 (θ₀ ∘ Mor.fst) (cutL x₁ q))
        let hNotFin : C₂ ⊢ₜ (¬ₜ (y₂ <d x₂)) :=
          entailsTrans (andElim1 (C₁ ∘ Mor.fst) _)
            (entailsCong (Protop.Proof.refl (C₁ ∘ Mor.fst))
              (notSubst Mor.fst (y₁ <d x₁) ⟫ notCong (realDLtSubst Mor.fst y₁ x₁))
              (entailsSubst Mor.fst hNot1))
        orElimCtx (realDLocated y₂ hQltR)
          (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutLSubst Mor.fst y₁ q)) (andElim2 C₂ (cutL y₂ q₂)))
          (let hYLtX : (C₂ ∧ₜ cutU y₂ r) ⊢ₜ (y₂ <d x₂) :=
             realDLtIntro r (andElim2 C₂ (cutU y₂ r)) (entailsTrans (andElim1 C₂ _) hX2Lr)
           notElim (entailsTrans (andElim1 C₂ (cutU y₂ r)) hNotFin) hYLtX (cutL y₁ q ∘ Mor.fst))))))
  (by
    dsimp only [realDLeIntro]
    exact impIntroValid_extEq _)

private theorem realDLeOfNotLtUniv_isPure : realDLeOfNotLtUniv.isPure = Bool.true := by
  have _ := @realDRoundedLFwd_isPure; have _ := @realDLocated_isPure; have _ := @realDLtIntro_isPure
  have _ := @cutLSubst_isPure; have _ := @realDLeIntro_isPure
  have _ := realDLtOp_isPure; have _ := realDLeOp_isPure; have _ := realDOb_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  dsimp only [realDLeOfNotLtUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDLeOfNotLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (¬ₜ (y <d x))) : θ ⊢ₜ (x ≤d y) :=
  let σ : Γ ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.pair x y
  let eqAnt : ((¬ₜ (Mor.snd (X := ℝ_D) (Y := ℝ_D) <d Mor.fst)) ∘ σ) ≅ (¬ₜ (y <d x)) :=
    notSubst σ _ ⟫ notCong (realDLtSubst σ Mor.snd Mor.fst ⟫ realDLtCong (Protop.Proof.pair2 x y) (Protop.Proof.pair1 x y))
  let eqCon : ((Mor.fst (X := ℝ_D) (Y := ℝ_D) ≤d Mor.snd) ∘ σ) ≅ (x ≤d y) :=
    realDLeSubst σ Mor.fst Mor.snd ⟫ realDLeCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y)
  let hImp : θ ⊢ₜ ((¬ₜ (y <d x)) ⇒ₜ (x ≤d y)) :=
    entailsOfValid θ (validCong (impSubst σ _ _ ⟫ impCong eqAnt eqCon) (validSubst σ realDLeOfNotLtUniv))
  impElim hImp h

theorem realDLeOfNotLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (¬ₜ (y <d x))} (hh : h.isPure = Bool.true) :
    (realDLeOfNotLt h).isPure = Bool.true := by
  have _ := hh
  have _ := realDLeOfNotLtUniv_isPure; have _ := realDLtOp_isPure; have _ := realDLeOp_isPure
  prove_pure

def realDApartTight {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (¬ₜ (x #d y))) : θ ⊢ₜ (x =ₜ y) :=
  let hNotXY : θ ⊢ₜ (¬ₜ (x <d y)) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (orIntro1Ctx (andElim2 _ _)) ff)
  let hNotYX : θ ⊢ₜ (¬ₜ (y <d x)) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (orIntro2Ctx (andElim2 _ _)) ff)
  realDLeAntisym (realDLeOfNotLt hNotYX) (realDLeOfNotLt hNotXY)

theorem realDApartTight_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (¬ₜ (x #d y))} (hh : h.isPure = Bool.true) :
    (realDApartTight h).isPure = Bool.true := by
  have _ := @realDLeOfNotLt_isPure; have _ := @realDLeAntisym_isPure; have _ := realDLtOp_isPure
  prove_pure

def realCApart {Γ : Ob} (x y : Γ ⟶ ℝ_C) : Pred Γ :=
  (x <c y) ∨ₜ (y <c x)

scoped infix:50 " #c " => realCApart

theorem realCApart_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x #c y).isPure = Bool.true := by
  have _ := realCLt_isPure hx hy; prove_pure

def realCApartSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_C) :
    ((x #c y) ∘ σ) ≅ ((x ∘ σ) #c (y ∘ σ)) :=
  orSubst σ (x <c y) (y <c x) ⟫ orCong (realCLtSubst σ x y) (realCLtSubst σ y x)

def realCApartCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_C} (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) :
    (x₁ #c y₁) ≅ (x₂ #c y₂) :=
  orCong (realCLtCong hx hy) (realCLtCong hy hx)

theorem realCApartSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_C}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (realCApartSubst σ x y).isPure = Bool.true := by
  have _ := realCLtOp_isPure; prove_pure

theorem realCApartCong_isPure {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_C} {hx : x₁ ≅ x₂} {hy : y₁ ≅ y₂}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) :
    (realCApartCong hx hy).isPure = Bool.true := by
  have _ := realCLtOp_isPure; prove_pure

def cauchyToDedekindApartIff {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    Valid (((cauchyToDedekind ∘ x) #d (cauchyToDedekind ∘ y)) ⇔ₜ (x #c y)) :=
  let h1 := cauchyToDedekindLtIff x y
  let h2 := cauchyToDedekindLtIff y x
  iffIntroValid
    (orElimCtx (entailsRefl _)
      (orIntro1Ctx (iffValidFwd h1 (andElim2 _ _)))
      (orIntro2Ctx (iffValidFwd h2 (andElim2 _ _))))
    (orElimCtx (entailsRefl _)
      (orIntro1Ctx (iffValidBwd h1 (andElim2 _ _)))
      (orIntro2Ctx (iffValidBwd h2 (andElim2 _ _))))

theorem cauchyToDedekindApartIff_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindApartIff x y).isPure = Bool.true := by
  have _ := @cauchyToDedekindLtIff_isPure; have _ := cauchyToDedekind_isPure
  have _ := realDLtOp_isPure; have _ := realCLtOp_isPure
  prove_pure

def realCApartIrrefl {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (x #c x)) : θ ⊢ₜ ff :=
  realDApartIrrefl (iffValidBwd (cauchyToDedekindApartIff x x) h)

def realCApartSymm {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (x #c y)) : θ ⊢ₜ (y #c x) :=
  iffValidFwd (cauchyToDedekindApartIff y x) (realDApartSymm (iffValidBwd (cauchyToDedekindApartIff x y) h))

def realCApartCotrans {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} (z : Γ ⟶ ℝ_C)
    (h : θ ⊢ₜ (x #c y)) : θ ⊢ₜ ((x #c z) ∨ₜ (z #c y)) :=
  let hd := realDApartCotrans (cauchyToDedekind ∘ z) (iffValidBwd (cauchyToDedekindApartIff x y) h)
  orElimCtx hd
    (orIntro1Ctx (iffValidFwd (cauchyToDedekindApartIff x z) (andElim2 _ _)))
    (orIntro2Ctx (iffValidFwd (cauchyToDedekindApartIff z y) (andElim2 _ _)))

def realCApartTight {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (¬ₜ (x #c y))) : θ ⊢ₜ (x =ₜ y) :=
  let hNotD : θ ⊢ₜ (¬ₜ ((cauchyToDedekind ∘ x) #d (cauchyToDedekind ∘ y))) :=
    notIntro (notElim (entailsTrans (andElim1 _ _) h) (iffValidFwd (cauchyToDedekindApartIff x y) (andElim2 _ _)) ff)
  realCEqOfDedekind (realDApartTight hNotD)

theorem realCApartLaws_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c x)}, h.isPure = Bool.true → (realCApartIrrefl h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c y)}, h.isPure = Bool.true → (realCApartSymm h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c y)}, z.isPure = Bool.true → h.isPure = Bool.true → (realCApartCotrans z h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (¬ₜ (x #c y))}, h.isPure = Bool.true → (realCApartTight h).isPure = Bool.true) := by
  have _ := @cauchyToDedekindApartIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @realDApartIrrefl_isPure; have _ := @realDApartSymm_isPure
  have _ := @realDApartCotrans_isPure; have _ := @realDApartTight_isPure; have _ := @realCEqOfDedekind_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDLtOp_isPure; have _ := realCLtOp_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ θ x h hh; prove_pure
  · intro Γ θ x y h hh; prove_pure
  · intro Γ θ x y z h hz hh; prove_pure
  · intro Γ θ x y h hh; prove_pure

theorem realCApartIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c x)} (hh : h.isPure = Bool.true) :
    (realCApartIrrefl h).isPure = Bool.true := realCApartLaws_isPure.1 hh

theorem realCApartSymm_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c y)} (hh : h.isPure = Bool.true) :
    (realCApartSymm h).isPure = Bool.true := realCApartLaws_isPure.2.1 hh

theorem realCApartCotrans_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {z : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (x #c y)}
    (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) : (realCApartCotrans z h).isPure = Bool.true :=
  realCApartLaws_isPure.2.2.1 hz hh

theorem realCApartTight_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (¬ₜ (x #c y))} (hh : h.isPure = Bool.true) :
    (realCApartTight h).isPure = Bool.true := realCApartLaws_isPure.2.2.2 hh

-- 3B. Apartness-aware Dedekind reciprocal (RealDPos, realDInvPos, RealDUnit, realDInv, realDInvT)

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
  refine ⟨?_, ?_⟩
  · intro Γ θ x q₁ q₂ hEq h h1 h2; prove_pure
  · intro Γ θ x r₁ r₂ hEq h h1 h2; prove_pure

private def realDZero_eq_ofRat {Γ : Ob} : realDZeroT (Γ := Γ) ≅ realDOfRat ratZeroT :=
  Protop.Proof.ass realDOfRatMor ratZeroUniv (Mor.bang Γ)

private def realDOne_eq_ofRat {Γ : Ob} : realDOneT (Γ := Γ) ≅ realDOfRat ratOneT :=
  Protop.Proof.ass realDOfRatMor ratOneUniv (Mor.bang Γ)

private theorem realDZeroOne_ofRat_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realDZero_eq_ofRat (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realDOne_eq_ofRat (Γ := Γ)).isPure = Bool.true) := by
  have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  refine ⟨fun hΓ => by prove_pure, fun hΓ => by prove_pure⟩

private def realDMkCompL {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (q : Δ ⟶ ℚₜ) :
    cutL (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) q ≅ (L ∘ Mor.pair σ q) :=
  memCong (Protop.Proof.refl q)
    (Proof.compCongR Mor.fst
      (Protop.Proof.sym (Protop.Proof.ass realDInc (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc) σ) ⟫
       Proof.compCongL (compLiftComm isDedekindPred (Mor.pair (Mor.curry L) (Mor.curry U)) _) σ ⟫
       Protop.Proof.pairComp (Mor.curry L) (Mor.curry U) σ) ⟫
     Protop.Proof.pair1 (Mor.curry L ∘ σ) (Mor.curry U ∘ σ)) ⟫
  memCurry L σ q

private def realDMkCompU {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (r : Δ ⟶ ℚₜ) :
    cutU (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) r ≅ (U ∘ Mor.pair σ r) :=
  memCong (Protop.Proof.refl r)
    (Proof.compCongR Mor.snd
      (Protop.Proof.sym (Protop.Proof.ass realDInc (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc) σ) ⟫
       Proof.compCongL (compLiftComm isDedekindPred (Mor.pair (Mor.curry L) (Mor.curry U)) _) σ ⟫
       Protop.Proof.pairComp (Mor.curry L) (Mor.curry U) σ) ⟫
     Protop.Proof.pair2 (Mor.curry L ∘ σ) (Mor.curry U ∘ σ)) ⟫
  memCurry U σ r

private theorem realDMkComp_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {L U : Pred (Γ ×ₜ ℚₜ)}
      {hInhL hInhU hRoundL hRoundU hOrd hLoc} {q : Δ ⟶ ℚₜ},
      L.isPure = Bool.true → U.isPure = Bool.true →
      hInhL.isPure = Bool.true → hInhU.isPure = Bool.true →
      hRoundL.isPure = Bool.true → hRoundU.isPure = Bool.true →
      hOrd.isPure = Bool.true → hLoc.isPure = Bool.true →
      σ.isPure = Bool.true → q.isPure = Bool.true →
      (realDMkCompL σ L U q (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL)
        (hRoundU := hRoundU) (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {L U : Pred (Γ ×ₜ ℚₜ)}
      {hInhL hInhU hRoundL hRoundU hOrd hLoc} {r : Δ ⟶ ℚₜ},
      L.isPure = Bool.true → U.isPure = Bool.true →
      hInhL.isPure = Bool.true → hInhU.isPure = Bool.true →
      hRoundL.isPure = Bool.true → hRoundU.isPure = Bool.true →
      hOrd.isPure = Bool.true → hLoc.isPure = Bool.true →
      σ.isPure = Bool.true → r.isPure = Bool.true →
      (realDMkCompU σ L U r (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL)
        (hRoundU := hRoundU) (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true) := by
  have _ := isDedekindPred_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := @compLiftComm_isPure
  refine ⟨?_, ?_⟩
  · intro Δ Γ σ L U _ _ _ _ _ _ q hL hU h1 h2 h3 h4 h5 h6 hσ hq
    have hM := realDMk_isPure hL hU h1 h2 h3 h4 h5 h6
    have _ := Mor.fib_p_isPure (by exact hM)
    prove_pure
  · intro Δ Γ σ L U _ _ _ _ _ _ r hL hU h1 h2 h3 h4 h5 h6 hσ hr
    have hM := realDMk_isPure hL hU h1 h2 h3 h4 h5 h6
    have _ := Mor.fib_p_isPure (by exact hM)
    prove_pure

private def isRealDPos : Pred ℝ_D :=
  realDZeroT <d Mor.id

private def RealDPos : Ob := Comp isRealDPos
private def realDPosInc : RealDPos ⟶ ℝ_D := compInc isRealDPos

private theorem realDPosDefs_isPure :
    isRealDPos.isPure = Bool.true ∧ RealDPos.isPure = Bool.true ∧ realDPosInc.isPure = Bool.true := by
  have _ := realDOb_isPure; have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def realDPosValid : Valid (realDZeroT <d realDPosInc) :=
  validCong
    (realDLtSubst realDPosInc realDZeroT Mor.id ⟫
     realDLtCong (realDZeroSubst realDPosInc) (Protop.Proof.leftId realDPosInc))
    (compIncValid isRealDPos)

private theorem realDPosValid_isPure : realDPosValid.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure
  prove_pure

private def invPosCutL : Pred (RealDPos ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  (Mor.snd ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ Mor.snd) ∧ₜ cutU (realDPosInc ∘ Mor.fst) (ratInvTotalT Mor.snd)))
  (by dsimp only [Internal.or, orOp, Internal.and, andOp]; exact Mor.comp_comp_shape_other _ _ _)

private def invPosCutU : Pred (RealDPos ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  (ratZeroT <ᵣ Mor.snd) ∧ₜ cutL (realDPosInc ∘ Mor.fst) (ratInvTotalT Mor.snd))
  (by dsimp only [Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private def invPosCutLSubst {Δ : Ob} (σ : Δ ⟶ (RealDPos ×ₜ ℚₜ)) :
    (invPosCutL ∘ σ) ≅
    (((Mor.snd ∘ σ) ≤ᵣ ratZeroT) ∨ₜ
      ((ratZeroT <ᵣ (Mor.snd ∘ σ)) ∧ₜ cutU (realDPosInc ∘ (Mor.fst ∘ σ)) (ratInvTotalT (Mor.snd ∘ σ)))) :=
  orSubst σ _ _ ⟫ orCong
    (ratLeSubst σ Mor.snd ratZeroT ⟫ ratLeCong (Protop.Proof.refl _) (ratZeroSubst σ))
    (andSubst σ _ _ ⟫ andCong
      (ratLtSubst σ ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.refl _))
      (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.ass realDPosInc Mor.fst σ) (Protop.Proof.ass ratInvTotal Mor.snd σ)))

private def invPosCutUSubst {Δ : Ob} (σ : Δ ⟶ (RealDPos ×ₜ ℚₜ)) :
    (invPosCutU ∘ σ) ≅
    ((ratZeroT <ᵣ (Mor.snd ∘ σ)) ∧ₜ cutL (realDPosInc ∘ (Mor.fst ∘ σ)) (ratInvTotalT (Mor.snd ∘ σ))) :=
  andSubst σ _ _ ⟫ andCong
    (ratLtSubst σ ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.refl _))
    (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass realDPosInc Mor.fst σ) (Protop.Proof.ass ratInvTotal Mor.snd σ))

private def invPosCutLPair {Δ : Ob} (p : Δ ⟶ RealDPos) (q : Δ ⟶ ℚₜ) :
    (invPosCutL ∘ Mor.pair p q) ≅
    ((q ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ q) ∧ₜ cutU (realDPosInc ∘ p) (ratInvTotalT q))) :=
  invPosCutLSubst (Mor.pair p q) ⟫ orCong
    (ratLeCong (Protop.Proof.pair2 p q) (Protop.Proof.refl _))
    (andCong (ratLtCong (Protop.Proof.refl _) (Protop.Proof.pair2 p q))
      (cutUCong (Proof.compCongR realDPosInc (Protop.Proof.pair1 p q))
        (Proof.compCongR ratInvTotal (Protop.Proof.pair2 p q))))

private def invPosCutUPair {Δ : Ob} (p : Δ ⟶ RealDPos) (r : Δ ⟶ ℚₜ) :
    (invPosCutU ∘ Mor.pair p r) ≅
    ((ratZeroT <ᵣ r) ∧ₜ cutL (realDPosInc ∘ p) (ratInvTotalT r)) :=
  invPosCutUSubst (Mor.pair p r) ⟫ andCong
    (ratLtCong (Protop.Proof.refl _) (Protop.Proof.pair2 p r))
    (cutLCong (Proof.compCongR realDPosInc (Protop.Proof.pair1 p r))
      (Proof.compCongR ratInvTotal (Protop.Proof.pair2 p r)))

private theorem invPosCutHelpers_isPure :
    invPosCutL.isPure = Bool.true ∧ invPosCutU.isPure = Bool.true ∧
    (∀ {Δ : Ob} {p : Δ ⟶ RealDPos} {q : Δ ⟶ ℚₜ},
      p.isPure = Bool.true → q.isPure = Bool.true →
      (invPosCutLPair p q).isPure = Bool.true ∧ (invPosCutUPair p q).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratInvTotal_isPure; have _ := ratZeroUniv_isPure
  refine ⟨by prove_pure, by prove_pure, ?_⟩
  intro Δ p q hp hq; exact ⟨by prove_pure, by prove_pure⟩

private def invPosInhL : Valid (existsₜ (Γ := RealDPos) (X := ℚₜ) invPosCutL) :=
  Protop.Proof.delayFalse (fun () =>
    let z : RealDPos ⟶ ℚₜ := ratZeroT
    let θ := tt (Γ := RealDPos)
    let hLe0 : θ ⊢ₜ ((z ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ z) ∧ₜ cutU (realDPosInc ∘ Mor.id) (ratInvTotalT z))) :=
      orIntro1Ctx (ratLeRefl θ z)
    validOfTtEntails (existsIntroCtx z
      (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (invPosCutLPair Mor.id z)) hLe0)))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsIntroCtx_extEq _ _))

private def invPosInhU : Valid (existsₜ (Γ := RealDPos) (X := ℚₜ) invPosCutU) :=
  Protop.Proof.delayFalse (fun () =>
    let hPos := entailsOfValid (tt (Γ := RealDPos)) realDPosValid
    validOfTtEntails (realDLtElim hPos (
      let C := (tt (Γ := RealDPos) ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (realDPosInc ∘ Mor.fst) Mor.snd)
      let p : (RealDPos ×ₜ ℚₜ) ⟶ RealDPos := Mor.fst
      let a : (RealDPos ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
      let r := ratInvTotalT a
      let hU0 : C ⊢ₜ cutU (realDOfRat ratZeroT) a :=
        entailsCong (Protop.Proof.refl C) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl a)) (andElim1Ctx (andElim2 _ _))
      let hAPos : C ⊢ₜ (ratZeroT <ᵣ a) :=
        entailsCong (Protop.Proof.refl C) (realDOfRatU_cong ratZeroT a) hU0
      let hRPos : C ⊢ₜ (ratZeroT <ᵣ r) := ratInvPos hAPos
      let hInvInv : C ⊢ₜ (a =ₜ ratInvTotalT r) := eqSymm (ratInvInv (ratPosNeZero hAPos))
      let hLxr : C ⊢ₜ cutL (realDPosInc ∘ p) (ratInvTotalT r) :=
        cutLEq hInvInv (andElim2Ctx (andElim2 _ _))
      let hConj : C ⊢ₜ (invPosCutU ∘ Mor.pair p r) :=
        entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (invPosCutUPair p r)) (andIntro hRPos hLxr)
      let σ : (RealDPos ×ₜ ℚₜ) ⟶ ((RealDPos ×ₜ ℚₜ) ×ₜ ℚₜ) := Mor.pair Mor.id r
      let eqSub : ((invPosCutU ∘ (p ×ₘ Mor.id (X := ℚₜ))) ∘ σ) ≅ (invPosCutU ∘ Mor.pair p r) :=
        Protop.Proof.ass invPosCutU (p ×ₘ Mor.id) σ ⟫
        Proof.compCongR invPosCutU (Proof.prodMapPair p (Mor.id (X := ℚₜ)) (Mor.id (X := RealDPos ×ₜ ℚₜ)) r ⟫
          Protop.Proof.pairCong (Protop.Proof.rightId p) (Protop.Proof.leftId r))
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst p invPosCutU))
        (existsIntroCtx r (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) hConj)))))
  (by dsimp only [validOfTtEntails, realDLtElim]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def invPosRoundL :
    Valid (forallₜ (Γ := RealDPos) (X := ℚₜ)
      (invPosCutL ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := RealDPos ×ₜ ℚₜ
    let p₀ : Γ₀ ⟶ RealDPos := Mor.fst
    let q₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let x₀ := realDPosInc ∘ p₀
    let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := ((q₀ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (p₀ ∘ Mor.fst) Mor.snd)
    -- Fwd: invPosCutL → existsₜ rhsBody
    let hFwd : invPosCutL ⊢ₜ existsₜ rhsBody :=
      let θ := invPosCutL
      let hUnfold : θ ⊢ₜ ((q₀ ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ q₀) ∧ₜ cutU x₀ (ratInvTotalT q₀))) :=
        entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (Proof.compCongR invPosCutL Proof.pairEta ⟫ Protop.Proof.rightId invPosCutL) ⟫
          invPosCutLPair p₀ q₀) (entailsRefl θ)
      orElimCtx hUnfold
        (let C₁ := θ ∧ₜ (q₀ ≤ᵣ ratZeroT)
         let hPosD : C₁ ⊢ₜ (realDZeroT <d x₀) :=
           entailsOfValid C₁ (validCong (realDLtSubst p₀ realDZeroT realDPosInc ⟫
             realDLtCong (realDZeroSubst p₀) (Protop.Proof.refl x₀)) (validSubst p₀ realDPosValid))
         realDLtElim hPosD (
           let Γ₂ := Γ₀ ×ₜ ℚₜ
           let C₂ := (C₁ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
           let m : Γ₂ ⟶ ℚₜ := Mor.snd
           let x₂ := x₀ ∘ Mor.fst (Y := ℚₜ)
           let p₂ := p₀ ∘ Mor.fst (Y := ℚₜ)
           let q₂ := q₀ ∘ Mor.fst (Y := ℚₜ)
           let hM0 : C₂ ⊢ₜ (ratZeroT <ᵣ m) :=
             entailsCong (Protop.Proof.refl C₂) (realDOfRatU_cong ratZeroT m)
               (entailsCong (Protop.Proof.refl C₂) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl m)) (andElim1Ctx (andElim2 _ _)))
           let hQLe0 : C₂ ⊢ₜ (q₂ ≤ᵣ ratZeroT) :=
             entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst q₀ ratZeroT ⟫ ratLeCong (Protop.Proof.refl _) (ratZeroSubst Mor.fst)) (entailsSubst Mor.fst (andElim2 _ _)))
           existsElimCtx (realDInhabitedU C₂ x₂) (
             let Γ₃ := Γ₂ ×ₜ ℚₜ
             let C₃ := (C₂ ∘ Mor.fst) ∧ₜ cutU (x₂ ∘ Mor.fst) Mor.snd
             let u : Γ₃ ⟶ ℚₜ := Mor.snd
             let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ)
             let p₃ := p₂ ∘ Mor.fst (Y := ℚₜ)
             let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ)
             let pInc3 : (realDPosInc ∘ p₃) ≅ x₃ :=
               Protop.Proof.sym (Protop.Proof.ass realDPosInc p₂ Mor.fst) ⟫
               Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDPosInc p₀ Mor.fst)) Mor.fst
             let hLm : C₃ ⊢ₜ cutL x₃ (m ∘ Mor.fst) :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₂ m) (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
             let hMLtU : C₃ ⊢ₜ ((m ∘ Mor.fst) <ᵣ u) := realDOrdered hLm (andElim2 _ _)
             let hM3Pos : C₃ ⊢ₜ (ratZeroT <ᵣ (m ∘ Mor.fst)) :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT m ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hM0))
             let hUPos : C₃ ⊢ₜ (ratZeroT <ᵣ u) := ratLtTrans hM3Pos hMLtU
             let s := ratInvTotalT u
             let hSPos : C₃ ⊢ₜ (ratZeroT <ᵣ s) := ratInvPos hUPos
             let hQ3Le0 : C₃ ⊢ₜ (q₃ ≤ᵣ ratZeroT) :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst q₂ ratZeroT ⟫ ratLeCong (Protop.Proof.refl _) (ratZeroSubst Mor.fst)) (entailsSubst Mor.fst hQLe0))
             let hQLtS : C₃ ⊢ₜ (q₃ <ᵣ s) := ratLtOfLeOfLt hQ3Le0 hSPos
             let hUxS : C₃ ⊢ₜ cutU (realDPosInc ∘ p₃) (ratInvTotalT s) :=
               entailsCong (Protop.Proof.refl C₃) (cutUCong (Protop.Proof.sym pInc3) (Protop.Proof.refl _))
                 (cutUEq (eqSymm (ratInvInv (ratPosNeZero hUPos))) (andElim2 _ _))
             let hCutS : C₃ ⊢ₜ (invPosCutL ∘ Mor.pair p₃ s) :=
               entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (invPosCutLPair p₃ s)) (orIntro2Ctx (andIntro hSPos hUxS))
             let π := Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst (X := Γ₂) (Y := ℚₜ)
             let eqStep : (existsₜ rhsBody ∘ π) ≅ existsₜ (((q₃ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (p₃ ∘ Mor.fst) Mor.snd)) :=
               existsSubst π rhsBody ⟫ existsCong
                 (let m0 := π ×ₘ Mor.id (X := ℚₜ)
                  andSubst m0 _ _ ⟫ andCong
                    (ratLtSubst m0 _ _ ⟫ ratLtCong (Protop.Proof.ass q₀ Mor.fst m0 ⟫ Proof.compCongR q₀ (Proof.fstProdMap π Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q₀ π Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass q₀ Mor.fst Mor.fst)) Mor.fst) (Proof.sndProdMap π Mor.id ⟫ Protop.Proof.leftId Mor.snd))
                    (Protop.Proof.ass invPosCutL _ m0 ⟫ Proof.compCongR invPosCutL
                      (Protop.Proof.pairComp (p₀ ∘ Mor.fst) Mor.snd m0 ⟫ Protop.Proof.pairCong
                        (Protop.Proof.ass p₀ Mor.fst m0 ⟫ Proof.compCongR p₀ (Proof.fstProdMap π Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass p₀ π Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass p₀ Mor.fst Mor.fst)) Mor.fst)
                        (Proof.sndProdMap π Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
             let σS := Mor.pair (Mor.id (X := Γ₃)) s
             let eqSubS : ((((q₃ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (p₃ ∘ Mor.fst) Mor.snd)) ∘ σS) ≅
                 ((q₃ <ᵣ s) ∧ₜ (invPosCutL ∘ Mor.pair p₃ s)) :=
               andSubst σS _ _ ⟫ andCong
                 (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.ass q₃ Mor.fst σS ⟫ Proof.compCongR q₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q₃) (Protop.Proof.pair2 _ _))
                 (Protop.Proof.ass invPosCutL _ σS ⟫ Proof.compCongR invPosCutL
                   (Protop.Proof.pairComp (p₃ ∘ Mor.fst) Mor.snd σS ⟫ Protop.Proof.pairCong
                     (Protop.Proof.ass p₃ Mor.fst σS ⟫ Proof.compCongR p₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId p₃) (Protop.Proof.pair2 _ _)))
             entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqStep ⟫ Protop.Proof.sym (Protop.Proof.ass (existsₜ rhsBody) Mor.fst Mor.fst))
               (existsIntroCtx s (entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqSubS) (andIntro hQLtS hCutS))))))
        (let C₁ := θ ∧ₜ ((ratZeroT <ᵣ q₀) ∧ₜ cutU x₀ (ratInvTotalT q₀))
         let hQ0 : C₁ ⊢ₜ (ratZeroT <ᵣ q₀) := andElim1Ctx (andElim2 _ _)
         let hRdU := realDRoundedUFwd (andElim2Ctx (andElim2 _ _))
         existsElimCtx hRdU (
           let Γ₂ := Γ₀ ×ₜ ℚₜ
           let C₂ := (C₁ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (ratInvTotalT q₀ ∘ Mor.fst)) ∧ₜ cutU (x₀ ∘ Mor.fst) Mor.snd)
           let t : Γ₂ ⟶ ℚₜ := Mor.snd
           let p₂ := p₀ ∘ Mor.fst (Y := ℚₜ); let q₂ := q₀ ∘ Mor.fst (Y := ℚₜ); let x₂ := x₀ ∘ Mor.fst (Y := ℚₜ)
           let pInc2 : (realDPosInc ∘ p₂) ≅ x₂ := Protop.Proof.sym (Protop.Proof.ass realDPosInc p₀ Mor.fst)
           let hQ2Pos : C₂ ⊢ₜ (ratZeroT <ᵣ q₂) :=
             entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT q₀ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hQ0))
           let hTLtInvQ : C₂ ⊢ₜ (t <ᵣ ratInvTotalT q₂) :=
             entailsCong (Protop.Proof.refl C₂) (ratLtCong (Protop.Proof.refl t) (Protop.Proof.ass ratInvTotal q₀ Mor.fst)) (andElim1Ctx (andElim2 _ _))
           let hPosD : C₂ ⊢ₜ (realDZeroT <d x₂) :=
             entailsOfValid C₂ (validCong (realDLtSubst p₂ realDZeroT realDPosInc ⟫ realDLtCong (realDZeroSubst p₂) pInc2) (validSubst p₂ realDPosValid))
           realDLtElim hPosD (
             let Γ₃ := Γ₂ ×ₜ ℚₜ
             let C₃ := (C₂ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (x₂ ∘ Mor.fst) Mor.snd)
             let a : Γ₃ ⟶ ℚₜ := Mor.snd
             let p₃ := p₂ ∘ Mor.fst (Y := ℚₜ); let q₃ := q₂ ∘ Mor.fst (Y := ℚₜ); let x₃ := x₂ ∘ Mor.fst (Y := ℚₜ); let t₃ := t ∘ Mor.fst (Y := ℚₜ)
             let pInc3 : (realDPosInc ∘ p₃) ≅ x₃ :=
               Protop.Proof.sym (Protop.Proof.ass realDPosInc p₂ Mor.fst) ⟫ Proof.compCongL pInc2 Mor.fst
             let hAPos : C₃ ⊢ₜ (ratZeroT <ᵣ a) :=
               entailsCong (Protop.Proof.refl C₃) (realDOfRatU_cong ratZeroT a)
                 (entailsCong (Protop.Proof.refl C₃) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl a)) (andElim1Ctx (andElim2 _ _)))
             let hUt3 : C₃ ⊢ₜ cutU x₃ t₃ :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutUSubst Mor.fst x₂ t) (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
             let hALtT : C₃ ⊢ₜ (a <ᵣ t₃) := realDOrdered (andElim2Ctx (andElim2 _ _)) hUt3
             let hTPos : C₃ ⊢ₜ (ratZeroT <ᵣ t₃) := ratLtTrans hAPos hALtT
             let s := ratInvTotalT t₃
             let hSPos : C₃ ⊢ₜ (ratZeroT <ᵣ s) := ratInvPos hTPos
             let hQ3Pos : C₃ ⊢ₜ (ratZeroT <ᵣ q₃) :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT q₂ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hQ2Pos))
             let hT3LtInvQ : C₃ ⊢ₜ (t₃ <ᵣ ratInvTotalT q₃) :=
               entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst t (ratInvTotalT q₂) ⟫ ratLtCong (Protop.Proof.refl t₃) (Protop.Proof.ass ratInvTotal q₂ Mor.fst)) (entailsSubst Mor.fst hTLtInvQ))
             let hInvInvLt := ratInvAntiLt hTPos hT3LtInvQ
             let hQ3LtS : C₃ ⊢ₜ (q₃ <ᵣ s) :=
               predEqCongL ratLtOp (ratInvInv (ratPosNeZero hQ3Pos)) s hInvInvLt
             let hUxS : C₃ ⊢ₜ cutU (realDPosInc ∘ p₃) (ratInvTotalT s) :=
               entailsCong (Protop.Proof.refl C₃) (cutUCong (Protop.Proof.sym pInc3) (Protop.Proof.refl _))
                 (cutUEq (eqSymm (ratInvInv (ratPosNeZero hTPos))) hUt3)
             let hCutS : C₃ ⊢ₜ (invPosCutL ∘ Mor.pair p₃ s) :=
               entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (invPosCutLPair p₃ s)) (orIntro2Ctx (andIntro hSPos hUxS))
             let π := Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst (X := Γ₂) (Y := ℚₜ)
             let eqStep : (existsₜ rhsBody ∘ π) ≅ existsₜ (((q₃ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (p₃ ∘ Mor.fst) Mor.snd)) :=
               existsSubst π rhsBody ⟫ existsCong
                 (let m0 := π ×ₘ Mor.id (X := ℚₜ)
                  andSubst m0 _ _ ⟫ andCong
                    (ratLtSubst m0 _ _ ⟫ ratLtCong (Protop.Proof.ass q₀ Mor.fst m0 ⟫ Proof.compCongR q₀ (Proof.fstProdMap π Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass q₀ π Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass q₀ Mor.fst Mor.fst)) Mor.fst) (Proof.sndProdMap π Mor.id ⟫ Protop.Proof.leftId Mor.snd))
                    (Protop.Proof.ass invPosCutL _ m0 ⟫ Proof.compCongR invPosCutL
                      (Protop.Proof.pairComp (p₀ ∘ Mor.fst) Mor.snd m0 ⟫ Protop.Proof.pairCong
                        (Protop.Proof.ass p₀ Mor.fst m0 ⟫ Proof.compCongR p₀ (Proof.fstProdMap π Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass p₀ π Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass p₀ Mor.fst Mor.fst)) Mor.fst)
                        (Proof.sndProdMap π Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
             let σS := Mor.pair (Mor.id (X := Γ₃)) s
             let eqSubS : ((((q₃ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (invPosCutL ∘ Mor.pair (p₃ ∘ Mor.fst) Mor.snd)) ∘ σS) ≅
                 ((q₃ <ᵣ s) ∧ₜ (invPosCutL ∘ Mor.pair p₃ s)) :=
               andSubst σS _ _ ⟫ andCong
                 (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.ass q₃ Mor.fst σS ⟫ Proof.compCongR q₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q₃) (Protop.Proof.pair2 _ _))
                 (Protop.Proof.ass invPosCutL _ σS ⟫ Proof.compCongR invPosCutL
                   (Protop.Proof.pairComp (p₃ ∘ Mor.fst) Mor.snd σS ⟫ Protop.Proof.pairCong
                     (Protop.Proof.ass p₃ Mor.fst σS ⟫ Proof.compCongR p₃ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId p₃) (Protop.Proof.pair2 _ _)))
             entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqStep ⟫ Protop.Proof.sym (Protop.Proof.ass (existsₜ rhsBody) Mor.fst Mor.fst))
               (existsIntroCtx s (entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqSubS) (andIntro hQ3LtS hCutS))))))
    -- Bwd: existsₜ rhsBody → invPosCutL
    let hBwd : existsₜ rhsBody ⊢ₜ invPosCutL :=
      existsElimCtx (entailsRefl (existsₜ rhsBody)) (
        let C₁ := (existsₜ rhsBody ∘ Mor.fst) ∧ₜ rhsBody
        let s : (Γ₀ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
        let p₁ := p₀ ∘ Mor.fst (Y := ℚₜ); let q₁ := q₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let pInc1 : (realDPosInc ∘ p₁) ≅ x₁ := Protop.Proof.sym (Protop.Proof.ass realDPosInc p₀ Mor.fst)
        let eqOut : (invPosCutL ∘ Mor.fst) ≅ ((q₁ ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ q₁) ∧ₜ cutU x₁ (ratInvTotalT q₁))) :=
          Proof.compCongR invPosCutL
            (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
             Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
             Protop.Proof.pairComp p₀ q₀ Mor.fst) ⟫
          invPosCutLPair p₁ q₁ ⟫
          orCong (Protop.Proof.refl _) (andCong (Protop.Proof.refl _) (cutUCong pInc1 (Protop.Proof.refl _)))
        let hQLtS : C₁ ⊢ₜ (q₁ <ᵣ s) := andElim1Ctx (andElim2 _ _)
        let hCutS : C₁ ⊢ₜ ((s ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ s) ∧ₜ cutU x₁ (ratInvTotalT s))) :=
          entailsCong (Protop.Proof.refl C₁)
            (invPosCutLPair p₁ s ⟫ orCong (Protop.Proof.refl _) (andCong (Protop.Proof.refl _) (cutUCong pInc1 (Protop.Proof.refl _))))
            (andElim2Ctx (andElim2 _ _))
        orElimCtx (entailsOfValid C₁ (ratLeDecidable q₁ ratZeroT))
          (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqOut) (orIntro1Ctx (andElim2 _ _)))
          (let C₂ := C₁ ∧ₜ (¬ₜ (q₁ ≤ᵣ ratZeroT))
           let hQPos : C₂ ⊢ₜ (ratZeroT <ᵣ q₁) := ratNotLeToLt (andElim2 _ _)
           let hQLtS2 : C₂ ⊢ₜ (q₁ <ᵣ s) := entailsTrans (andElim1 _ _) hQLtS
           let hSPos2 : C₂ ⊢ₜ (ratZeroT <ᵣ s) := ratLtTrans hQPos hQLtS2
           orElimCtx (entailsTrans (andElim1 _ _) hCutS)
             (notElim (ratLtToNotLe (entailsTrans (andElim1 _ _) hSPos2)) (andElim2 _ _) (invPosCutL ∘ Mor.fst))
             (let C₃ := C₂ ∧ₜ ((ratZeroT <ᵣ s) ∧ₜ cutU x₁ (ratInvTotalT s))
              let hQPos3 := entailsTrans (andElim1 _ _) hQPos
              let hQLtS3 := entailsTrans (andElim1 _ _) hQLtS2
              let hInvLt : C₃ ⊢ₜ (ratInvTotalT s <ᵣ ratInvTotalT q₁) := ratInvAntiLt hQPos3 hQLtS3
              let hUxQ : C₃ ⊢ₜ cutU x₁ (ratInvTotalT q₁) := realDUpU (ratLeOfLt hInvLt) (andElim2Ctx (andElim2 _ _))
              entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqOut) (orIntro2Ctx (andIntro hQPos3 hUxQ)))))
    forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only [iffIntroValid]; exact forallIntroValid_extEq _)

private def invPosRoundU :
    Valid (forallₜ (Γ := RealDPos) (X := ℚₜ)
      (invPosCutU ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (invPosCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := RealDPos ×ₜ ℚₜ
    let p₀ : Γ₀ ⟶ RealDPos := Mor.fst
    let r₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let x₀ := realDPosInc ∘ p₀
    let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := (Mor.snd <ᵣ (r₀ ∘ Mor.fst)) ∧ₜ (invPosCutU ∘ Mor.pair (p₀ ∘ Mor.fst) Mor.snd)
    -- Fwd: invPosCutU → existsₜ rhsBody
    let hFwd : invPosCutU ⊢ₜ existsₜ rhsBody :=
      let θ := invPosCutU
      let hUnfold : θ ⊢ₜ ((ratZeroT <ᵣ r₀) ∧ₜ cutL x₀ (ratInvTotalT r₀)) :=
        entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (Proof.compCongR invPosCutU Proof.pairEta ⟫ Protop.Proof.rightId invPosCutU) ⟫
          invPosCutUPair p₀ r₀) (entailsRefl θ)
      let hRPos := andElim1Ctx hUnfold
      let hRdL := realDRoundedLFwd (andElim2Ctx hUnfold)
      existsElimCtx hRdL (
        let Γ₁ := Γ₀ ×ₜ ℚₜ
        let C₁ := (θ ∘ Mor.fst) ∧ₜ ((ratInvTotalT r₀ ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
        let t : Γ₁ ⟶ ℚₜ := Mor.snd
        let p₁ := p₀ ∘ Mor.fst (Y := ℚₜ); let r₁ := r₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let pInc1 : (realDPosInc ∘ p₁) ≅ x₁ := Protop.Proof.sym (Protop.Proof.ass realDPosInc p₀ Mor.fst)
        let hR1Pos : C₁ ⊢ₜ (ratZeroT <ᵣ r₁) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT r₀ ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl _)) (entailsSubst Mor.fst hRPos))
        let hInvRPos : C₁ ⊢ₜ (ratZeroT <ᵣ ratInvTotalT r₁) := ratInvPos hR1Pos
        let hInvRLtT : C₁ ⊢ₜ (ratInvTotalT r₁ <ᵣ t) :=
          entailsCong (Protop.Proof.refl C₁) (ratLtCong (Protop.Proof.ass ratInvTotal r₀ Mor.fst) (Protop.Proof.refl t)) (andElim1Ctx (andElim2 _ _))
        let hTPos : C₁ ⊢ₜ (ratZeroT <ᵣ t) := ratLtTrans hInvRPos hInvRLtT
        let s := ratInvTotalT t
        let hSPos : C₁ ⊢ₜ (ratZeroT <ᵣ s) := ratInvPos hTPos
        let hSLtR : C₁ ⊢ₜ (s <ᵣ r₁) :=
          predEqCongR ratLtOp s (ratInvInv (ratPosNeZero hR1Pos)) (ratInvAntiLt hInvRPos hInvRLtT)
        let hLxS : C₁ ⊢ₜ cutL (realDPosInc ∘ p₁) (ratInvTotalT s) :=
          entailsCong (Protop.Proof.refl C₁) (cutLCong (Protop.Proof.sym pInc1) (Protop.Proof.refl _))
            (cutLEq (eqSymm (ratInvInv (ratPosNeZero hTPos))) (andElim2Ctx (andElim2 _ _)))
        let hCutS : C₁ ⊢ₜ (invPosCutU ∘ Mor.pair p₁ s) :=
          entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym (invPosCutUPair p₁ s)) (andIntro hSPos hLxS)
        let eqEx : (existsₜ rhsBody ∘ Mor.fst) ≅ existsₜ ((Mor.snd <ᵣ (r₁ ∘ Mor.fst)) ∧ₜ (invPosCutU ∘ Mor.pair (p₁ ∘ Mor.fst) Mor.snd)) :=
          existsSubst Mor.fst rhsBody ⟫ existsCong
            (let m := Mor.fst (X := Γ₀) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)
             andSubst m _ _ ⟫ andCong
               (ratLtSubst m _ _ ⟫ ratLtCong (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Protop.Proof.ass r₀ Mor.fst m ⟫ Proof.compCongR r₀ (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass r₀ Mor.fst Mor.fst)))
               (Protop.Proof.ass invPosCutU _ m ⟫ Proof.compCongR invPosCutU
                 (Protop.Proof.pairComp (p₀ ∘ Mor.fst) Mor.snd m ⟫ Protop.Proof.pairCong
                   (Protop.Proof.ass p₀ Mor.fst m ⟫ Proof.compCongR p₀ (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass p₀ Mor.fst Mor.fst))
                   (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))))
        let σS := Mor.pair (Mor.id (X := Γ₁)) s
        let eqSubS : (((Mor.snd <ᵣ (r₁ ∘ Mor.fst)) ∧ₜ (invPosCutU ∘ Mor.pair (p₁ ∘ Mor.fst) Mor.snd)) ∘ σS) ≅
            ((s <ᵣ r₁) ∧ₜ (invPosCutU ∘ Mor.pair p₁ s)) :=
          andSubst σS _ _ ⟫ andCong
            (ratLtSubst σS _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass r₁ Mor.fst σS ⟫ Proof.compCongR r₁ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r₁))
            (Protop.Proof.ass invPosCutU _ σS ⟫ Proof.compCongR invPosCutU
              (Protop.Proof.pairComp (p₁ ∘ Mor.fst) Mor.snd σS ⟫ Protop.Proof.pairCong
                (Protop.Proof.ass p₁ Mor.fst σS ⟫ Proof.compCongR p₁ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId p₁) (Protop.Proof.pair2 _ _)))
        entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqEx)
          (existsIntroCtx s (entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqSubS) (andIntro hSLtR hCutS))))
    -- Bwd: existsₜ rhsBody → invPosCutU
    let hBwd : existsₜ rhsBody ⊢ₜ invPosCutU :=
      existsElimCtx (entailsRefl (existsₜ rhsBody)) (
        let C₁ := (existsₜ rhsBody ∘ Mor.fst) ∧ₜ rhsBody
        let s : (Γ₀ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
        let p₁ := p₀ ∘ Mor.fst (Y := ℚₜ); let r₁ := r₀ ∘ Mor.fst (Y := ℚₜ); let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
        let pInc1 : (realDPosInc ∘ p₁) ≅ x₁ := Protop.Proof.sym (Protop.Proof.ass realDPosInc p₀ Mor.fst)
        let eqOut : (invPosCutU ∘ Mor.fst) ≅ ((ratZeroT <ᵣ r₁) ∧ₜ cutL x₁ (ratInvTotalT r₁)) :=
          Proof.compCongR invPosCutU
            (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
             Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫
             Protop.Proof.pairComp p₀ r₀ Mor.fst) ⟫
          invPosCutUPair p₁ r₁ ⟫
          andCong (Protop.Proof.refl _) (cutLCong pInc1 (Protop.Proof.refl _))
        let hSLtR : C₁ ⊢ₜ (s <ᵣ r₁) := andElim1Ctx (andElim2 _ _)
        let hCutS : C₁ ⊢ₜ ((ratZeroT <ᵣ s) ∧ₜ cutL x₁ (ratInvTotalT s)) :=
          entailsCong (Protop.Proof.refl C₁)
            (invPosCutUPair p₁ s ⟫ andCong (Protop.Proof.refl _) (cutLCong pInc1 (Protop.Proof.refl _)))
            (andElim2Ctx (andElim2 _ _))
        let hSPos := andElim1Ctx hCutS
        let hRPos := ratLtTrans hSPos hSLtR
        let hInvLt := ratInvAntiLt hSPos hSLtR
        let hLxR := realDDownL (ratLeOfLt hInvLt) (andElim2Ctx hCutS)
        entailsCong (Protop.Proof.refl C₁) (Protop.Proof.sym eqOut) (andIntro hRPos hLxR))
    forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only [iffIntroValid]; exact forallIntroValid_extEq _)

private def invPosOrd :
    Valid (forallₜ (Γ := RealDPos) (X := ℚₜ ×ₜ ℚₜ)
      (((invPosCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (invPosCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
       ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) :=
  Protop.Proof.delayFalse (fun () =>
    let p : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ RealDPos := Mor.fst
    let q : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
    let r : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let x := realDPosInc ∘ p
    let θ := (invPosCutL ∘ Mor.pair p q) ∧ₜ (invPosCutU ∘ Mor.pair p r)
    let hL : θ ⊢ₜ ((q ≤ᵣ ratZeroT) ∨ₜ ((ratZeroT <ᵣ q) ∧ₜ cutU x (ratInvTotalT q))) :=
      entailsCong (Protop.Proof.refl θ) (invPosCutLPair p q) (andElim1 _ _)
    let hU : θ ⊢ₜ ((ratZeroT <ᵣ r) ∧ₜ cutL x (ratInvTotalT r)) :=
      entailsCong (Protop.Proof.refl θ) (invPosCutUPair p r) (andElim2 _ _)
    let hRPos : θ ⊢ₜ (ratZeroT <ᵣ r) := andElim1Ctx hU
    let hLxr : θ ⊢ₜ cutL x (ratInvTotalT r) := andElim2Ctx hU
    let hStep := orElimCtx hL
      (ratLtOfLeOfLt (andElim2 _ _) (entailsTrans (andElim1 _ _) hRPos))
      (let C := θ ∧ₜ ((ratZeroT <ᵣ q) ∧ₜ cutU x (ratInvTotalT q))
       let hQPos : C ⊢ₜ (ratZeroT <ᵣ q) := andElim1Ctx (andElim2 _ _)
       let hUxQ : C ⊢ₜ cutU x (ratInvTotalT q) := andElim2Ctx (andElim2 _ _)
       let hLxrC : C ⊢ₜ cutL x (ratInvTotalT r) := entailsTrans (andElim1 _ _) hLxr
       let hRPosC : C ⊢ₜ (ratZeroT <ᵣ r) := entailsTrans (andElim1 _ _) hRPos
       let hInvLt : C ⊢ₜ (ratInvTotalT r <ᵣ ratInvTotalT q) := realDOrdered hLxrC hUxQ
       let hAnti := ratInvAntiLt (ratInvPos hRPosC) hInvLt
       predEqCongL ratLtOp (ratInvInv (ratPosNeZero hQPos)) r
         (predEqCongR ratLtOp _ (ratInvInv (ratPosNeZero hRPosC)) hAnti))
    forallIntroValid (impIntroValid hStep))
  (by dsimp only; exact forallIntroValid_extEq _)

private def invPosLoc :
    Valid (forallₜ (Γ := RealDPos) (X := ℚₜ ×ₜ ℚₜ)
      (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
       ((invPosCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (invPosCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) :=
  Protop.Proof.delayFalse (fun () =>
    let p : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ RealDPos := Mor.fst
    let q : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
    let r : (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let x := realDPosInc ∘ p
    let C : Pred (RealDPos ×ₜ (ℚₜ ×ₜ ℚₜ)) := q <ᵣ r
    let hStep : C ⊢ₜ ((invPosCutL ∘ Mor.pair p q) ∨ₜ (invPosCutU ∘ Mor.pair p r)) :=
      orElimCtx (entailsOfValid C (ratLeDecidable q ratZeroT))
        (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (invPosCutLPair p q)) (orIntro1Ctx (andElim2 _ _))))
        (let C₁ := C ∧ₜ (¬ₜ (q ≤ᵣ ratZeroT))
         let hQPos : C₁ ⊢ₜ (ratZeroT <ᵣ q) := ratNotLeToLt (andElim2 _ _)
         let hQLtR : C₁ ⊢ₜ (q <ᵣ r) := andElim1 _ _
         let hRPos : C₁ ⊢ₜ (ratZeroT <ᵣ r) := ratLtTrans hQPos hQLtR
         let hInvLt : C₁ ⊢ₜ (ratInvTotalT r <ᵣ ratInvTotalT q) := ratInvAntiLt hQPos hQLtR
         orElimCtx (realDLocated x hInvLt)
           (orIntro2Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (invPosCutUPair p r))
             (andIntro (entailsTrans (andElim1 _ _) hRPos) (andElim2 _ _))))
           (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (invPosCutLPair p q))
             (orIntro2Ctx (andIntro (entailsTrans (andElim1 _ _) hQPos) (andElim2 _ _))))))
    forallIntroValid (impIntroValid hStep))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem invPosAxioms_isPure :
    invPosInhL.isPure = Bool.true ∧ invPosInhU.isPure = Bool.true ∧
    invPosRoundL.isPure = Bool.true ∧ invPosRoundU.isPure = Bool.true ∧
    invPosOrd.isPure = Bool.true ∧ invPosLoc.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _, _⟩ := @invPosCutHelpers_isPure
  have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := realDPosValid_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure; have _ := @realDOrdered_isPure; have _ := @realDLocated_isPure
  have _ := @realDLtElim_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @ratInvPos_isPure; have _ := @ratInvInv_isPure; have _ := @ratInvAntiLt_isPure; have _ := @ratPosNeZero_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLtToNotLe_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLeRefl_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := @validOfTtEntails_isPure
  have _ := ratOb_isPure; have _ := ratInvTotal_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [invPosInhL]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [invPosInhU]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [invPosRoundL]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [invPosRoundU]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [invPosOrd]; exact Protop.Proof.delayFalse_isPure (by prove_pure)
  · dsimp only [invPosLoc]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realDInvPosRaw : RealDPos ⟶ ℝ_D :=
  realDMk invPosCutL invPosCutU invPosInhL invPosInhU invPosRoundL invPosRoundU invPosOrd invPosLoc

private def realDInvPos : RealDPos ⟶ ℝ_D := Mor.delayOther (fun () => realDInvPosRaw)
  (by dsimp only [realDInvPosRaw, realDMk, compLift, Mor.fib]; exact rfl)

private theorem realDInvPos_isPure : realDInvPos.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have ⟨_, _, _⟩ := @invPosCutHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := invPosAxioms_isPure
  have _ := @realDMk_isPure
  prove_pure

private def realDPosInvPos : Valid (realDZeroT <d realDInvPos) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := RealDPos)
    let x := realDPosInc
    let hPos : θ ⊢ₜ (realDZeroT <d x) := entailsOfValid θ realDPosValid
    validOfTtEntails (realDLtElim hPos (
      let Γ₁ := RealDPos ×ₜ ℚₜ
      let C₁ := (θ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
      let p₁ : Γ₁ ⟶ RealDPos := Mor.fst
      let a : Γ₁ ⟶ ℚₜ := Mor.snd
      let x₁ := x ∘ Mor.fst (Y := ℚₜ)
      let hAPos : C₁ ⊢ₜ (ratZeroT <ᵣ a) :=
        entailsCong (Protop.Proof.refl C₁) (realDOfRatU_cong ratZeroT a)
          (entailsCong (Protop.Proof.refl C₁) (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl a)) (andElim1Ctx (andElim2 _ _)))
      existsElimCtx (realDInhabitedU C₁ x₁) (
        let Γ₂ := Γ₁ ×ₜ ℚₜ
        let C₂ := (C₁ ∘ Mor.fst) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd
        let p₂ := p₁ ∘ Mor.fst (Y := ℚₜ)
        let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ)
        let u : Γ₂ ⟶ ℚₜ := Mor.snd
        let a₂ := a ∘ Mor.fst (Y := ℚₜ)
        let hLa2 : C₂ ⊢ₜ cutL x₂ a₂ :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₁ a) (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
        let hA2Pos : C₂ ⊢ₜ (ratZeroT <ᵣ a₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst ratZeroT a ⟫ ratLtCong (ratZeroSubst Mor.fst) (Protop.Proof.refl a₂)) (entailsSubst Mor.fst hAPos))
        let hA2LtU : C₂ ⊢ₜ (a₂ <ᵣ u) := realDOrdered hLa2 (andElim2 _ _)
        let hUPos : C₂ ⊢ₜ (ratZeroT <ᵣ u) := ratLtTrans hA2Pos hA2LtU
        let u1 := u +ᵣ ratOneT
        let hULtU1 : C₂ ⊢ₜ (u <ᵣ u1) :=
          predCong (ratLtCong (ratAddZeroR_cong u) (Protop.Proof.refl u1)) (ratAddLtMonoR u (ratZeroLtOne C₂))
        let hU1Pos : C₂ ⊢ₜ (ratZeroT <ᵣ u1) := ratLtTrans hUPos hULtU1
        let hUxU1 : C₂ ⊢ₜ cutU x₂ u1 := realDUpU (ratLeOfLt hULtU1) (andElim2 _ _)
        let q := ratInvTotalT u1
        let hQPos : C₂ ⊢ₜ (ratZeroT <ᵣ q) := ratInvPos hU1Pos
        let hUxQ : C₂ ⊢ₜ cutU (x ∘ p₂) (ratInvTotalT q) :=
          entailsCong (Protop.Proof.refl C₂) (cutUCong (Protop.Proof.ass x p₁ Mor.fst) (Protop.Proof.refl _))
            (cutUEq (eqSymm (ratInvInv (ratPosNeZero hU1Pos))) hUxU1)
        let hCutLq : C₂ ⊢ₜ cutL (realDInvPos ∘ p₂) q :=
          entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDMkCompL p₂ invPosCutL invPosCutU q ⟫ invPosCutLPair p₂ q))
            (orIntro2Ctx (andIntro hQPos hUxQ))
        let hCutUz : C₂ ⊢ₜ cutU (realDZeroT (Γ := Γ₂)) q :=
          entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl q) ⟫ realDOfRatU_cong ratZeroT q)) hQPos
        let hLt2 : C₂ ⊢ₜ ((realDZeroT <d realDInvPos) ∘ p₂) :=
          entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDLtSubst p₂ realDZeroT realDInvPos ⟫ realDLtCong (realDZeroSubst p₂) (Protop.Proof.refl _)))
            (realDLtIntro q hCutUz hCutLq)
        entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hLt2))))
  (by dsimp only [validOfTtEntails, realDLtElim]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private theorem realDPosInvPos_isPure : realDPosInvPos.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _, _⟩ := @invPosCutHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := invPosAxioms_isPure
  have ⟨_, _⟩ := @realDMkComp_isPure
  have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := realDPosValid_isPure; have _ := realDInvPos_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @realDOrdered_isPure; have _ := @realDUpU_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratInvPos_isPure; have _ := @ratInvInv_isPure; have _ := @ratPosNeZero_isPure
  have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratAdd_isPure; have _ := ratOneUniv_isPure; have _ := ratZeroUniv_isPure
  have _ := ratInvTotal_isPure; have _ := ratLtOp_isPure
  dsimp only [realDPosInvPos]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realDPosMulInvR :
    (realDPosInc *d realDInvPos) ≅ realDOneT :=
  let lhs := realDPosInc *d realDInvPos
  realDEqUnivOfApprox lhs realDOneT (fun () =>
    let Γ₀ := RealDPos ×ₜ ℚₜ
    let θ₀ : Pred Γ₀ := (tt ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ Mor.snd)
    let x₀ := realDPosInc ∘ Mor.fst (Y := ℚₜ)
    let ε₀ : Γ₀ ⟶ ℚₜ := Mor.snd
    let hPos0 : θ₀ ⊢ₜ (realDZeroT <d x₀) :=
      entailsOfValid θ₀ (validCong (realDLtSubst Mor.fst realDZeroT realDPosInc ⟫ realDLtCong (realDZeroSubst Mor.fst) (Protop.Proof.refl _))
        (validSubst Mor.fst realDPosValid))
    realDLtElim hPos0 (
      let Γ₁ := Γ₀ ×ₜ ℚₜ
      let θ₁ := (θ₀ ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL (x₀ ∘ Mor.fst) Mor.snd)
      let x₁ := x₀ ∘ Mor.fst (Y := ℚₜ)
      let ε₁ := ε₀ ∘ Mor.fst (Y := ℚₜ)
      let a : Γ₁ ⟶ ℚₜ := Mor.snd
      let hAPos : θ₁ ⊢ₜ (ratZeroT <ᵣ a) :=
        entailsCong (Protop.Proof.refl θ₁)
          (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl a) ⟫ realDOfRatU_cong ratZeroT a)
          (andElim1Ctx (andElim2 _ _))
      let hE1Pos : θ₁ ⊢ₜ (ratZeroT <ᵣ ε₁) := ratLtZeroFst (andElim2 _ _)
      let halfA := ratHalf a
      let quarterA := ratHalf halfA
      let δ := ratMin quarterA (ratHalf (ratHalf (halfA *ᵣ ε₁)))
      let hHAPos : θ₁ ⊢ₜ (ratZeroT <ᵣ halfA) := ratHalfPos hAPos
      let hQAPos : θ₁ ⊢ₜ (ratZeroT <ᵣ quarterA) := ratHalfPos hHAPos
      let hDPos : θ₁ ⊢ₜ (ratZeroT <ᵣ δ) := ratMinPos hQAPos (ratHalfPos (ratHalfPos (ratMulPos hHAPos hE1Pos)))
      withCenter x₁ δ hDPos (
        let Γ₂ := Γ₁ ×ₜ ℚₜ
        let θ₂ := (θ₁ ∘ Mor.fst) ∧ₜ inCenter (x₁ ∘ Mor.fst) Mor.snd (δ ∘ Mor.fst)
        let p₂ : Γ₂ ⟶ RealDPos := (Mor.fst ∘ Mor.fst) ∘ Mor.fst
        let x₂ := x₁ ∘ Mor.fst (Y := ℚₜ)
        let ε₂ := ε₁ ∘ Mor.fst (Y := ℚₜ)
        let δ₂ := δ ∘ Mor.fst (Y := ℚₜ)
        let a₂ := a ∘ Mor.fst (Y := ℚₜ)
        let halfA₂ := ratHalf a₂
        let quarterA₂ := ratHalf halfA₂
        let c : Γ₂ ⟶ ℚₜ := Mor.snd
        let b₁ := c -ᵣ δ₂
        let b₂ := c +ᵣ δ₂
        let hInX := andElim2 (θ₁ ∘ Mor.fst) _
        let hE2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ ε₂) := ratLtZeroFst hE1Pos
        let hA2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ a₂) := ratLtZeroFst hAPos
        let hHA2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ halfA₂) := ratHalfPos hA2Pos
        let hD2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ δ₂) := ratLtZeroFst hDPos
        let eqHA : (halfA ∘ Mor.fst) ≅ halfA₂ := ratHalfSubst Mor.fst a
        let eqQA : (quarterA ∘ Mor.fst) ≅ quarterA₂ :=
          ratHalfSubst Mor.fst halfA ⟫ binCong ratMul eqHA (Protop.Proof.refl _)
        let hD2LeQA : θ₂ ⊢ₜ (δ₂ ≤ᵣ quarterA₂) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst δ quarterA ⟫ ratLeCong (Protop.Proof.refl δ₂) eqQA)
            (entailsSubst Mor.fst (ratMinLeL θ₁ quarterA _)))
        let h2DLeHA : θ₂ ⊢ₜ ((δ₂ +ᵣ δ₂) ≤ᵣ halfA₂) :=
          predCong (ratLeCong (Protop.Proof.refl _) (ratHalfAddSelf_cong halfA₂)) (ratAddLeMono hD2LeQA hD2LeQA)
        let hD2LeHalf : θ₂ ⊢ₜ (δ₂ ≤ᵣ ratHalf (ratHalf (halfA₂ *ᵣ ε₂))) :=
          let eqRHS : (ratHalf (ratHalf (halfA *ᵣ ε₁)) ∘ Mor.fst) ≅ ratHalf (ratHalf (halfA₂ *ᵣ ε₂)) :=
            ratHalfSubst Mor.fst _ ⟫ binCong ratMul (ratHalfSubst Mor.fst _ ⟫ binCong ratMul (binComp ratMul Mor.fst halfA ε₁ ⟫ binCong ratMul eqHA (Protop.Proof.refl ε₂)) (Protop.Proof.refl _)) (Protop.Proof.refl _)
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst δ _ ⟫ ratLeCong (Protop.Proof.refl δ₂) eqRHS)
            (entailsSubst Mor.fst (ratMinLeR θ₁ quarterA _)))
        let h2DLtHAEps : θ₂ ⊢ₜ ((δ₂ +ᵣ δ₂) <ᵣ (halfA₂ *ᵣ ε₂)) :=
          let hLt := ratLtOfLeOfLt hD2LeHalf (ratHalfLtSelf (ratHalfPos (ratMulPos hHA2Pos hE2Pos)))
          predCong (ratLtCong (Protop.Proof.refl _) (ratHalfAddSelf_cong (halfA₂ *ᵣ ε₂))) (ratLtTrans (ratAddLtMonoL hLt δ₂) (ratAddLtMonoR _ hLt))
        let hLA2 : θ₂ ⊢ₜ cutL x₂ a₂ :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (cutLSubst Mor.fst x₁ a) (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
        let hA2LtB2 : θ₂ ⊢ₜ (a₂ <ᵣ b₂) := realDOrdered hLA2 (andElim2Ctx hInX)
        let hHA2LtB1 : θ₂ ⊢ₜ (halfA₂ <ᵣ b₁) :=
          let hStep1 : θ₂ ⊢ₜ ((halfA₂ +ᵣ (δ₂ +ᵣ δ₂)) ≤ᵣ a₂) :=
            predCong (ratLeCong (Protop.Proof.refl _) (ratHalfAddSelf_cong a₂)) (ratAddLeMonoR halfA₂ h2DLeHA)
          let hStep2 : θ₂ ⊢ₜ ((halfA₂ +ᵣ (δ₂ +ᵣ δ₂)) <ᵣ (c +ᵣ δ₂)) := ratLtOfLeOfLt hStep1 hA2LtB2
          let hSub := ratAddLtMonoL hStep2 (ratNegT δ₂)
          predCong (ratLtCong
            (ratPoly2 halfA₂ δ₂ (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl)
            (ratPoly2 c δ₂ (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)) hSub |> fun hMid =>
          predCong (ratLtCong
            (ratPoly2 halfA₂ δ₂ (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
            (Protop.Proof.refl b₁)) (ratAddLtMonoL hMid (ratNegT δ₂))
        let hB1Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ b₁) := ratLtTrans hHA2Pos hHA2LtB1
        let h2DPos : θ₂ ⊢ₜ (ratZeroT <ᵣ (δ₂ +ᵣ δ₂)) :=
          ratLtTrans hD2Pos (predCong (ratLtCong (ratAddZeroR_cong δ₂) (Protop.Proof.refl _)) (ratAddLtMonoR δ₂ hD2Pos))
        let hB1LtB2 : θ₂ ⊢ₜ (b₁ <ᵣ b₂) :=
          predCong (ratLtCong (ratAddZeroR_cong b₁) (ratPoly2 c δ₂ (.add (.sub (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 1))) (.add (.atom 0) (.atom 1)) rfl))
            (ratAddLtMonoR b₁ h2DPos)
        let hB2Pos : θ₂ ⊢ₜ (ratZeroT <ᵣ b₂) := ratLtTrans hB1Pos hB1LtB2
        let u := ratInvTotalT b₂
        let v := ratInvTotalT b₁
        let hUPos := ratInvPos hB2Pos
        let hVPos := ratInvPos hB1Pos
        let pInc2 : (realDPosInc ∘ p₂) ≅ x₂ :=
          Protop.Proof.sym (Protop.Proof.ass realDPosInc (Mor.fst ∘ Mor.fst) Mor.fst) ⟫
          Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass realDPosInc Mor.fst Mor.fst)) Mor.fst
        let hCutYLo : θ₂ ⊢ₜ cutL (realDInvPos ∘ p₂) u :=
          let hU := cutUEq (eqSymm (ratInvInv (ratPosNeZero hB2Pos)))
            (entailsCong (Protop.Proof.refl θ₂) (cutUCong (Protop.Proof.sym pInc2) (Protop.Proof.refl _)) (andElim2Ctx hInX))
          entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (realDMkCompL p₂ invPosCutL invPosCutU u ⟫ invPosCutLPair p₂ u))
            (orIntro2Ctx (andIntro hUPos hU))
        let hCutYHi : θ₂ ⊢ₜ cutU (realDInvPos ∘ p₂) v :=
          let hL := cutLEq (eqSymm (ratInvInv (ratPosNeZero hB1Pos)))
            (entailsCong (Protop.Proof.refl θ₂) (cutLCong (Protop.Proof.sym pInc2) (Protop.Proof.refl _)) (andElim1Ctx hInX))
          entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (realDMkCompU p₂ invPosCutL invPosCutU v ⟫ invPosCutUPair p₂ v))
            (andIntro hVPos hL)
        -- Corner bounds vs 1 - ε₂ and 1 + ε₂
        let h1mELt1 : θ₂ ⊢ₜ ((ratOneT -ᵣ ε₂) <ᵣ ratOneT) :=
          let hNegE := iffValidFwd (ratNegLtIff ratZeroT ε₂) hE2Pos
          predCong (ratLtCong (Protop.Proof.refl (ratOneT -ᵣ ε₂)) (ratAddZeroR_cong ratOneT))
            (ratAddLtMonoR ratOneT (predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) hNegE))
        let h1Lt1pE : θ₂ ⊢ₜ (ratOneT <ᵣ (ratOneT +ᵣ ε₂)) :=
          predCong (ratLtCong (ratAddZeroR_cong ratOneT) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT hE2Pos)
        let hB1ULt1 : θ₂ ⊢ₜ ((b₁ *ᵣ u) <ᵣ ratOneT) :=
          predEqCongR ratLtOp (b₁ *ᵣ u) (ratMulInvR (ratPosNeZero hB2Pos)) (ratMulLtMonoR hB1LtB2 hUPos)
        let h1LtB2V : θ₂ ⊢ₜ (ratOneT <ᵣ (b₂ *ᵣ v)) :=
          predEqCongL ratLtOp (ratMulInvR (ratPosNeZero hB1Pos)) (b₂ *ᵣ v) (ratMulLtMonoR hB1LtB2 hVPos)
        let h1mELtB1U : θ₂ ⊢ₜ ((ratOneT -ᵣ ε₂) <ᵣ (b₁ *ᵣ u)) :=
          let hHA2LtB2 := ratLtTrans hHA2LtB1 hB1LtB2
          let h2DLtEB2 := ratLtTrans h2DLtHAEps (predCong (ratLtCong (Protop.Proof.refl (halfA₂ *ᵣ ε₂)) (ratMulComm_cong b₂ ε₂)) (ratMulLtMonoR hHA2LtB2 hE2Pos))
          let hAdded := ratAddLtMonoL h2DLtEB2 (b₁ -ᵣ (ε₂ *ᵣ b₂))
          let hPoly := predCong (ratLtCong
            (ratPoly4 c δ₂ ε₂ b₂
              (.add (.add (.atom 1) (.atom 1)) (.sub (.sub (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))))
              (.sub (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl ⟫
             binCong ratAdd (Protop.Proof.refl b₂) (Protop.Proof.refl _) ⟫
             ratPoly2 ε₂ b₂ (.sub (.atom 1) (.mul (.atom 0) (.atom 1))) (.mul (.sub .one (.atom 0)) (.atom 1)) rfl)
            (ratPoly3 b₁ ε₂ b₂ (.add (.mul (.atom 1) (.atom 2)) (.sub (.atom 0) (.mul (.atom 1) (.atom 2)))) (.atom 0) rfl))
            hAdded
          let hScaled := ratMulLtMonoR hPoly hUPos
          let hLhs := predCong (ratLtCong
            (ratPoly3 (ratOneT -ᵣ ε₂) b₂ u (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl)
            (Protop.Proof.refl (b₁ *ᵣ u))) hScaled
          predEqCongL ratLtOp (eqTrans (eqBinCong ratMul (eqReflEntails θ₂ (ratOneT -ᵣ ε₂)) (ratMulInvR (ratPosNeZero hB2Pos)))
            (entailsOfValid θ₂ (eqOfProof (ratMulOneR_cong (ratOneT -ᵣ ε₂))))) (b₁ *ᵣ u) hLhs
        let hB2VLt1pE : θ₂ ⊢ₜ ((b₂ *ᵣ v) <ᵣ (ratOneT +ᵣ ε₂)) :=
          let h2DLtEB1 := ratLtTrans h2DLtHAEps (predCong (ratLtCong (Protop.Proof.refl (halfA₂ *ᵣ ε₂)) (ratMulComm_cong b₁ ε₂)) (ratMulLtMonoR hHA2LtB1 hE2Pos))
          let hAdded := ratAddLtMonoR b₁ h2DLtEB1
          let hPoly := predCong (ratLtCong
            (ratPoly2 c δ₂ (.add (.sub (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 1))) (.add (.atom 0) (.atom 1)) rfl)
            (ratPoly2 b₁ ε₂ (.add (.atom 0) (.mul (.atom 1) (.atom 0))) (.mul (.add .one (.atom 1)) (.atom 0)) rfl))
            hAdded
          let hScaled := ratMulLtMonoR hPoly hVPos
          let hRhs := predCong (ratLtCong (Protop.Proof.refl (b₂ *ᵣ v))
            (ratPoly3 (ratOneT +ᵣ ε₂) b₁ v (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl)) hScaled
          predEqCongR ratLtOp (b₂ *ᵣ v) (eqTrans (eqBinCong ratMul (eqReflEntails θ₂ (ratOneT +ᵣ ε₂)) (ratMulInvR (ratPosNeZero hB1Pos)))
            (entailsOfValid θ₂ (eqOfProof (ratMulOneR_cong (ratOneT +ᵣ ε₂))))) hRhs
        let hB1V1 := ratMulInvR (ratPosNeZero hB1Pos)
        let hB2U1 := ratMulInvR (ratPosNeZero hB2Pos)
        let hMin : θ₂ ⊢ₜ ((ratOneT -ᵣ ε₂) <ᵣ ratCornerMin b₁ b₂ u v) :=
          ratLtMinIntro
            (ratLtMinIntro h1mELtB1U (predEqCongR ratLtOp (ratOneT -ᵣ ε₂) (eqSymm hB1V1) h1mELt1))
            (ratLtMinIntro (predEqCongR ratLtOp (ratOneT -ᵣ ε₂) (eqSymm hB2U1) h1mELt1) (ratLtTrans h1mELt1 h1LtB2V))
        let hMax : θ₂ ⊢ₜ (ratCornerMax b₁ b₂ u v <ᵣ (ratOneT +ᵣ ε₂)) :=
          ratMaxLtIntro
            (ratMaxLtIntro (ratLtTrans hB1ULt1 h1Lt1pE) (predEqCongL ratLtOp (eqSymm hB1V1) (ratOneT +ᵣ ε₂) h1Lt1pE))
            (ratMaxLtIntro (predEqCongL ratLtOp (eqSymm hB2U1) (ratOneT +ᵣ ε₂) h1Lt1pE) hB2VLt1pE)
        let hProdCutL : θ₂ ⊢ₜ cutL (x₂ *d (realDInvPos ∘ p₂)) (ratOneT -ᵣ ε₂) :=
          realDMulLIntro (andElim1Ctx hInX) (andElim2Ctx hInX) hCutYLo hCutYHi hMin
        let hProdCutU : θ₂ ⊢ₜ cutU (x₂ *d (realDInvPos ∘ p₂)) (ratOneT +ᵣ ε₂) :=
          realDMulUIntro (andElim1Ctx hInX) (andElim2Ctx hInX) hCutYLo hCutYHi hMax
        let eqXProd : ((lhs ∘ Mor.fst) ∘ (Mor.fst ∘ Mor.fst)) ≅ (x₂ *d (realDInvPos ∘ p₂)) :=
          Protop.Proof.ass lhs Mor.fst (Mor.fst ∘ Mor.fst) ⟫
          Proof.compCongR lhs (Protop.Proof.sym (Protop.Proof.ass (Mor.fst (X := RealDPos) (Y := ℚₜ)) Mor.fst Mor.fst)) ⟫
          binComp realDMul p₂ realDPosInc realDInvPos ⟫
          binCong realDMul pInc2 (Protop.Proof.refl (realDInvPos ∘ p₂))
        let hLHS : θ₂ ⊢ₜ inCenter ((lhs ∘ Mor.fst) ∘ (Mor.fst ∘ Mor.fst)) ratOneT (ε₀ ∘ (Mor.fst ∘ Mor.fst)) :=
          entailsCong (Protop.Proof.refl θ₂)
            (inCenterCong (Protop.Proof.sym eqXProd) (Protop.Proof.refl ratOneT) (Protop.Proof.ass ε₀ Mor.fst Mor.fst))
            (andIntro hProdCutL hProdCutU)
        let eqOneY : ((realDOneT ∘ Mor.fst) ∘ (Mor.fst ∘ Mor.fst)) ≅ realDOfRat ratOneT :=
          Protop.Proof.ass realDOneT Mor.fst (Mor.fst ∘ Mor.fst) ⟫
          realDOneSubst (Mor.fst ∘ (Mor.fst ∘ Mor.fst)) ⟫
          realDOne_eq_ofRat
        let hRHS : θ₂ ⊢ₜ inCenter ((realDOneT ∘ Mor.fst) ∘ (Mor.fst ∘ Mor.fst)) ratOneT (ε₀ ∘ (Mor.fst ∘ Mor.fst)) :=
          entailsCong (Protop.Proof.refl θ₂) (inCenterCong (Protop.Proof.sym eqOneY) (Protop.Proof.refl ratOneT) (Protop.Proof.ass ε₀ Mor.fst Mor.fst))
            (realDOfRatCenter ratOneT ε₂ hE2Pos)
        let hPair := inCenterPairIntro (Mor.fst ∘ Mor.fst) (lhs ∘ Mor.fst) (realDOneT ∘ Mor.fst) ε₀ ratOneT hLHS hRHS
        entailsCong (Protop.Proof.refl θ₂) (Protop.Proof.sym (Protop.Proof.ass _ Mor.fst Mor.fst)) hPair)))

private theorem realDPosMulInvR_isPure : realDPosMulInvR.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _, _⟩ := @invPosCutHelpers_isPure
  have _ := realDPosValid_isPure; have _ := realDInvPos_isPure; have _ := realDOneUniv_isPure
  have ⟨_, _⟩ := @realDMkComp_isPure; have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := @realDEqUnivOfApprox_isPure; have _ := @withCenter_isPure; have _ := @inCenterPairIntro_isPure
  have _ := @realDLtElim_isPure; have _ := @realDOfRatU_cong_isPure; have _ := @realDOfRatCenter_isPure
  have _ := @realDOrdered_isPure; have _ := @realDMulLIntro_isPure; have _ := @realDMulUIntro_isPure
  have _ := @ratLtZeroFst_isPure; have _ := @ratHalfPos_isPure; have _ := @ratHalfLtSelf_isPure
  have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalfSubst_isPure; have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure
  have _ := @ratMulPos_isPure; have _ := @ratInvPos_isPure; have _ := @ratInvInv_isPure; have _ := @ratPosNeZero_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratMulInvR_isPure; have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratLtMinIntro_isPure; have _ := @ratMaxLtIntro_isPure; have _ := @rNegZero_cong_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddComm_cong_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @validOfTtEntails_isPure; have _ := @inCenterCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDMul_isPure; have _ := realDZeroUniv_isPure; have _ := realDOfRatMor_isPure; have _ := realDLtOp_isPure
  have _ := ratOb_isPure; have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratInvTotal_isPure; have _ := @ratMin_isPure; have _ := @ratMax_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  dsimp only [realDPosMulInvR]
  exact realDEqUnivOfApprox_isPure (by prove_pure) (by prove_pure) (by prove_pure)

private def realDLtNegFlip {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d realDZeroT)) : θ ⊢ₜ (realDZeroT <d realDNegT x) :=
  realDLtElim h (
    let C := (θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (realDZeroT ∘ Mor.fst) Mor.snd)
    let x₁ := x ∘ Mor.fst (Y := ℚₜ); let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let hUx : C ⊢ₜ cutU x₁ q := andElim1Ctx (andElim2 _ _)
    let hLz : C ⊢ₜ cutL (realDOfRat ratZeroT) q :=
      entailsCong (Protop.Proof.refl C) (cutLCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q)) (andElim2Ctx (andElim2 _ _))
    let hQLt0 : C ⊢ₜ (q <ᵣ ratZeroT) := entailsCong (Protop.Proof.refl C) (realDOfRatL_cong ratZeroT q) hLz
    let h0LtNegQ : C ⊢ₜ (ratZeroT <ᵣ ratNegT q) :=
      predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLtIff q ratZeroT) hQLt0)
    let hU0 : C ⊢ₜ cutU realDZeroT (ratNegT q) :=
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cutUCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatU_cong ratZeroT (ratNegT q))) h0LtNegQ
    let hLxNeg : C ⊢ₜ cutL (realDNegT x₁) (ratNegT q) :=
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDNegL_cong x₁ (ratNegT q)))
        (cutUEq (entailsOfValid C (eqOfProof (ratPoly1 q (.atom 0) (.neg (.neg (.atom 0))) rfl))) hUx)
    let hLt := realDLtIntro (ratNegT q) hU0 hLxNeg
    entailsCong (Protop.Proof.refl C)
      (Protop.Proof.sym (realDLtSubst Mor.fst realDZeroT (realDNegT x) ⟫ realDLtCong (realDZeroSubst Mor.fst) (Protop.Proof.ass realDNeg x Mor.fst)))
      hLt)

private theorem realDLtNegFlip_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d realDZeroT)} (hh : h.isPure = Bool.true) :
    (realDLtNegFlip h).isPure = Bool.true := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure; have _ := @realDNegL_cong_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDZeroUniv_isPure; have _ := realDNeg_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

def isRealDUnit : Pred ℝ_D := Mor.id #d realDZeroT

def RealDUnit : Ob := Comp isRealDUnit
def realDUnitInc : RealDUnit ⟶ ℝ_D := compInc isRealDUnit

theorem realDUnitDefs_isPure :
    isRealDUnit.isPure = Bool.true ∧ RealDUnit.isPure = Bool.true ∧ realDUnitInc.isPure = Bool.true := by
  have _ := realDOb_isPure; have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def realDUnitValid : Valid (realDUnitInc #d realDZeroT) :=
  validCong
    (realDApartSubst realDUnitInc Mor.id realDZeroT ⟫
     realDApartCong (Protop.Proof.leftId realDUnitInc) (realDZeroSubst realDUnitInc))
    (compIncValid isRealDUnit)

private def realDInvRel : Pred (RealDUnit ×ₜ ℝ_D) :=
  ((realDUnitInc ∘ Mor.fst) *d Mor.snd) =ₜ realDOneT

private theorem realDInvRel_isPure : realDInvRel.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDMul_isPure; have _ := realDOneUniv_isPure; prove_pure

private def realDInvUniq :
    ((realDInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (realDInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd (X := RealDUnit) (Y := ℝ_D) ∘ Mor.fst) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let x := realDUnitInc ∘ (Mor.fst ∘ Mor.fst)
    let b : ((RealDUnit ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let c : ((RealDUnit ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
    let θ := (realDInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) b) ∧ₜ (realDInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) c)
    let eqSide (y : ((RealDUnit ×ₜ ℝ_D) ×ₜ ℝ_D) ⟶ ℝ_D) :
        (realDInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) y) ≅ ((x *d y) =ₜ realDOneT) :=
      eqSubstMap (Mor.pair (Mor.fst ∘ Mor.fst) y) ((realDUnitInc ∘ Mor.fst) *d Mor.snd) realDOneT ⟫
      eqCongTerm
        (binComp realDMul (Mor.pair (Mor.fst ∘ Mor.fst) y) (realDUnitInc ∘ Mor.fst) Mor.snd ⟫
         binCong realDMul (Protop.Proof.ass realDUnitInc Mor.fst _ ⟫ Proof.compCongR realDUnitInc (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _))
        (realDOneSubst _)
    let hAB : θ ⊢ₜ ((x *d b) =ₜ realDOneT) := entailsCong (Protop.Proof.refl θ) (eqSide b) (andElim1 _ _)
    let hAC : θ ⊢ₜ ((x *d c) =ₜ realDOneT) := entailsCong (Protop.Proof.refl θ) (eqSide c) (andElim2 _ _)
    let hStep1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (rMulOneR_cong realDRingOps b))))
      (eqBinCong realDMul (eqReflEntails θ b) (eqSymm hAC))
    let pAssoc := realDPoly3 x b c
      (.mul (.atom 1) (.mul (.atom 0) (.atom 2)))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
    let hStep2 := eqTrans hStep1 (entailsOfValid θ (eqOfProof pAssoc))
    let hStep3 := eqTrans hStep2 (eqBinCong realDMul hAB (eqReflEntails θ c))
    eqTrans hStep3 (entailsOfValid θ (eqOfProof (rMulOneL_cong realDRingOps c))))
  (by dsimp only [eqTrans]; exact eqTrans_extEq _ _)

private theorem realDInvUniq_isPure : realDInvUniq.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDInvRel_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @realDPoly3_isPure; have _ := realDRingOps_isPure
  have _ := realDMul_isPure; have _ := realDOneUniv_isPure
  dsimp only [realDInvUniq]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realDInvEx : Valid (existsₜ (Γ := RealDUnit) (X := ℝ_D) realDInvRel) :=
  Protop.Proof.delayFalse (fun () =>
    let hPosOr : Valid ((realDUnitInc <d realDZeroT) ∨ₜ (realDZeroT <d realDUnitInc)) := realDUnitValid
    orElimValid hPosOr
      (let C := realDUnitInc <d realDZeroT
       let incC := compInc C
       let xNeg := realDNegT (realDUnitInc ∘ incC)
       let hNegC : Valid ((realDUnitInc ∘ incC) <d realDZeroT) :=
         validCong (realDLtSubst incC realDUnitInc realDZeroT ⟫ realDLtCong (Protop.Proof.refl _) (realDZeroSubst incC)) (compIncValid C)
       let hPosX : Valid (isRealDPos ∘ xNeg) :=
         validCong (Protop.Proof.sym (realDLtSubst xNeg realDZeroT Mor.id ⟫ realDLtCong (realDZeroSubst xNeg) (Protop.Proof.leftId xNeg)))
           (validOfTtEntails (realDLtNegFlip (entailsOfValid tt hNegC)))
       let lPos := compLift isRealDPos xNeg hPosX
       let y := realDNegT (realDInvPos ∘ lPos)
       let pNegL : ((realDUnitInc ∘ incC) *d y) ≅ ((realDPosInc ∘ lPos) *d (realDInvPos ∘ lPos)) :=
         binCong realDMul
           (realDPoly1 (realDUnitInc ∘ incC) (.atom 0) (.neg (.neg (.atom 0))) rfl ⟫
            Proof.compCongR realDNeg (Protop.Proof.sym (compLiftComm isRealDPos xNeg hPosX)))
           (Protop.Proof.refl y) ⟫
         realDPoly2 (realDPosInc ∘ lPos) (realDInvPos ∘ lPos)
           (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl
       let pOne := pNegL ⟫
         Protop.Proof.sym (binComp realDMul lPos realDPosInc realDInvPos) ⟫
         Proof.compCongL realDPosMulInvR lPos ⟫
         realDOneSubst lPos
       let σ := Mor.pair incC y
       let eqRel : (realDInvRel ∘ σ) ≅ (((realDUnitInc ∘ incC) *d y) =ₜ realDOneT) :=
         eqSubstMap σ ((realDUnitInc ∘ Mor.fst) *d Mor.snd) realDOneT ⟫
         eqCongTerm (binComp realDMul σ _ _ ⟫ binCong realDMul (Protop.Proof.ass realDUnitInc Mor.fst σ ⟫ Proof.compCongR realDUnitInc (Protop.Proof.pair1 incC y)) (Protop.Proof.pair2 incC y))
           (realDOneSubst σ)
       let hRel : Valid (realDInvRel ∘ σ) := validCong (Protop.Proof.sym eqRel) (eqOfProof pOne)
       existsIntroValidAt incC y hRel)
      (let C := realDZeroT <d realDUnitInc
       let incC := compInc C
       let xC := realDUnitInc ∘ incC
       let hPosC : Valid (realDZeroT <d xC) :=
         validCong (realDLtSubst incC realDZeroT realDUnitInc ⟫ realDLtCong (realDZeroSubst incC) (Protop.Proof.refl _)) (compIncValid C)
       let hPosX : Valid (isRealDPos ∘ xC) :=
         validCong (Protop.Proof.sym (realDLtSubst xC realDZeroT Mor.id ⟫ realDLtCong (realDZeroSubst xC) (Protop.Proof.leftId xC))) hPosC
       let lPos := compLift isRealDPos xC hPosX
       let y := realDInvPos ∘ lPos
       let pOne : (xC *d y) ≅ realDOneT :=
         binCong realDMul (Protop.Proof.sym (compLiftComm isRealDPos xC hPosX)) (Protop.Proof.refl y) ⟫
         Protop.Proof.sym (binComp realDMul lPos realDPosInc realDInvPos) ⟫
         Proof.compCongL realDPosMulInvR lPos ⟫
         realDOneSubst lPos
       let σ := Mor.pair incC y
       let eqRel : (realDInvRel ∘ σ) ≅ ((xC *d y) =ₜ realDOneT) :=
         eqSubstMap σ ((realDUnitInc ∘ Mor.fst) *d Mor.snd) realDOneT ⟫
         eqCongTerm (binComp realDMul σ _ _ ⟫ binCong realDMul (Protop.Proof.ass realDUnitInc Mor.fst σ ⟫ Proof.compCongR realDUnitInc (Protop.Proof.pair1 incC y)) (Protop.Proof.pair2 incC y))
           (realDOneSubst σ)
       let hRel : Valid (realDInvRel ∘ σ) := validCong (Protop.Proof.sym eqRel) (eqOfProof pOne)
       existsIntroValidAt incC y hRel))
  (by dsimp only; exact orElimValid_extEq _ _ _)

private theorem realDInvEx_isPure : realDInvEx.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have ⟨_, _, _⟩ := realDPosDefs_isPure
  have _ := realDInvRel_isPure; have _ := realDPosInvPos_isPure; have _ := realDPosMulInvR_isPure; have _ := realDInvPos_isPure
  have _ := @realDLtNegFlip_isPure; have _ := @realDPoly1_isPure; have _ := @realDPoly2_isPure; have _ := realDRingOps_isPure
  have _ := @existsIntroValidAt_isPure
  have _ := @validOfTtEntails_isPure
  have _ := realDOb_isPure; have _ := realDMul_isPure; have _ := realDNeg_isPure; have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure; have _ := realDLtOp_isPure
  dsimp only [realDInvEx]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDInv : RealDUnit ⟶ ℝ_D := Mor.delayOther (fun () =>
  the realDInvRel realDInvEx realDInvUniq)
  (by dsimp only; exact the_shape _ _ _)

theorem realDInv_isPure : realDInv.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDInvRel_isPure
  have _ := realDInvEx_isPure; have _ := realDInvUniq_isPure; have _ := @the_isPure
  prove_pure

def realDInvSpec : Valid ((realDUnitInc *d realDInv) =ₜ realDOneT) :=
  let hS := theSpec realDInvRel realDInvEx realDInvUniq
  let σ := Mor.pair (Mor.id (X := RealDUnit)) realDInv
  let eqRel : (realDInvRel ∘ σ) ≅ ((realDUnitInc *d realDInv) =ₜ realDOneT) :=
    eqSubstMap σ ((realDUnitInc ∘ Mor.fst) *d Mor.snd) realDOneT ⟫
    eqCongTerm (binComp realDMul σ _ _ ⟫ binCong realDMul (Protop.Proof.ass realDUnitInc Mor.fst σ ⟫ Proof.compCongR realDUnitInc (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId realDUnitInc) (Protop.Proof.pair2 _ _))
      (realDOneSubst σ)
  validCong eqRel hS

theorem realDInvSpec_isPure : realDInvSpec.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDInvRel_isPure
  have _ := realDInvEx_isPure; have _ := realDInvUniq_isPure; have _ := @theSpec_isPure
  have _ := realDMul_isPure; have _ := realDOneUniv_isPure
  prove_pure

private def realDUnitLift {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) : Γ ⟶ RealDUnit :=
  compLift isRealDUnit x
    (validCong (Protop.Proof.sym (realDApartSubst x Mor.id realDZeroT ⟫
      realDApartCong (Protop.Proof.leftId x) (realDZeroSubst x))) h)

def realDInvT {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) : Γ ⟶ ℝ_D :=
  realDInv ∘ realDUnitLift x h

theorem realDInvT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {h : Valid (x #d realDZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDInvT x h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDInv_isPure
  have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  prove_pure

def realDMulInvR {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) :
    θ ⊢ₜ ((x *d realDInvT x h) =ₜ realDOneT) :=
  let u := realDUnitLift x h
  let hS := validCong
    (eqSubstMap u (realDUnitInc *d realDInv) realDOneT ⟫
     eqCongTerm (binComp realDMul u realDUnitInc realDInv ⟫
       binCong realDMul (compLiftComm isRealDUnit x _) (Protop.Proof.refl (realDInv ∘ u)))
       (realDOneSubst u))
    (validSubst u realDInvSpec)
  entailsOfValid θ hS

def realDMulInvL {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) :
    θ ⊢ₜ ((realDInvT x h *d x) =ₜ realDOneT) :=
  eqTrans (entailsOfValid θ (eqOfProof (rMulComm_cong realDRingOps (realDInvT x h) x))) (realDMulInvR θ x h)

def realDInvRelUnique {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_D}
    (h1 : θ ⊢ₜ ((a *d b₁) =ₜ realDOneT)) (h2 : θ ⊢ₜ ((a *d b₂) =ₜ realDOneT)) :
    θ ⊢ₜ (b₁ =ₜ b₂) :=
  let hStep1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (rMulOneR_cong realDRingOps b₁))))
    (eqBinCong realDMul (eqReflEntails θ b₁) (eqSymm h2))
  let pAssoc := realDPoly3 a b₁ b₂
    (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hStep2 := eqTrans hStep1 (entailsOfValid θ (eqOfProof pAssoc))
  let hStep3 := eqTrans hStep2 (eqBinCong realDMul h1 (eqReflEntails θ b₂))
  eqTrans hStep3 (entailsOfValid θ (eqOfProof (rMulOneL_cong realDRingOps b₂)))

def realDInvUnique {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_D}
    (ha : Valid (a #d realDZeroT)) (h : θ ⊢ₜ ((a *d b) =ₜ realDOneT)) :
    θ ⊢ₜ (b =ₜ realDInvT a ha) :=
  realDInvRelUnique h (realDMulInvR θ a ha)

theorem realDMulInv_helpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {h : Valid (x #d realDZeroT)},
      θ.isPure = Bool.true → x.isPure = Bool.true → h.isPure = Bool.true →
      (realDMulInvR θ x h).isPure = Bool.true ∧ (realDMulInvL θ x h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_D} {ha : Valid (a #d realDZeroT)} {h : θ ⊢ₜ ((a *d b) =ₜ realDOneT)},
      a.isPure = Bool.true → b.isPure = Bool.true → ha.isPure = Bool.true → h.isPure = Bool.true →
      (realDInvUnique ha h).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := realDUnitDefs_isPure; have _ := realDInv_isPure; have _ := realDInvSpec_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realDPoly3_isPure; have _ := realDRingOps_isPure
  have _ := realDMul_isPure; have _ := realDOneUniv_isPure; have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ x h hθ hx hh; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b ha h haP hbP hha hh; prove_pure

def realDInvApart {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) :
    Valid (realDInvT x h #d realDZeroT) :=
  Protop.Proof.delayFalse (fun () =>
    let hCase : Valid ((x <d realDZeroT) ∨ₜ (realDZeroT <d x)) := h
    orElimValid hCase
      (let C := x <d realDZeroT
       let incC := compInc C
       let xNeg := realDNegT (x ∘ incC)
       let hNegC : Valid ((x ∘ incC) <d realDZeroT) :=
         validCong (realDLtSubst incC x realDZeroT ⟫ realDLtCong (Protop.Proof.refl _) (realDZeroSubst incC)) (compIncValid C)
       let hPosX : Valid (isRealDPos ∘ xNeg) :=
         validCong (Protop.Proof.sym (realDLtSubst xNeg realDZeroT Mor.id ⟫ realDLtCong (realDZeroSubst xNeg) (Protop.Proof.leftId xNeg)))
           (validOfTtEntails (realDLtNegFlip (entailsOfValid tt hNegC)))
       let lPos := compLift isRealDPos xNeg hPosX
       let yCand := realDNegT (realDInvPos ∘ lPos)
       let pNegL : ((x ∘ incC) *d yCand) ≅ ((realDPosInc ∘ lPos) *d (realDInvPos ∘ lPos)) :=
         binCong realDMul (realDPoly1 (x ∘ incC) (.atom 0) (.neg (.neg (.atom 0))) rfl ⟫ Proof.compCongR realDNeg (Protop.Proof.sym (compLiftComm isRealDPos xNeg hPosX))) (Protop.Proof.refl yCand) ⟫
         realDPoly2 (realDPosInc ∘ lPos) (realDInvPos ∘ lPos) (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl
       let pOne : ((x ∘ incC) *d yCand) ≅ realDOneT :=
         pNegL ⟫ Protop.Proof.sym (binComp realDMul lPos realDPosInc realDInvPos) ⟫ Proof.compCongL realDPosMulInvR lPos ⟫ realDOneSubst lPos
       let hEq : Valid (yCand =ₜ (realDInvT x h ∘ incC)) :=
         validOfTtEntails (realDInvRelUnique (entailsOfValid (tt (Γ := Comp C)) (eqOfProof pOne))
           (entailsOfValid (tt (Γ := Comp C)) (validCong (eqSubstMap incC (x *d realDInvT x h) realDOneT ⟫ eqCongTerm (binComp realDMul incC x (realDInvT x h)) (realDOneSubst incC)) (validSubst incC (validOfTtEntails (realDMulInvR tt x h))))))
       let hPosInv : Valid (realDZeroT <d (realDInvPos ∘ lPos)) :=
         validCong (realDLtSubst lPos realDZeroT realDInvPos ⟫ realDLtCong (realDZeroSubst lPos) (Protop.Proof.refl _)) (validSubst lPos realDPosInvPos)
       let hNegCand : Valid (yCand <d realDZeroT) :=
         validOfTtEntails (realDLtElim (entailsOfValid tt hPosInv)
           (let C1 := (tt (Γ := Comp C) ∘ Mor.fst) ∧ₜ (cutU (realDZeroT ∘ Mor.fst) Mor.snd ∧ₜ cutL ((realDInvPos ∘ lPos) ∘ Mor.fst) Mor.snd)
            let q : (Comp C ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
            let hQPos : C1 ⊢ₜ (ratZeroT <ᵣ q) :=
              entailsCong (Protop.Proof.refl C1)
                (cutUCong (realDZeroSubst Mor.fst ⟫ realDZero_eq_ofRat) (Protop.Proof.refl q) ⟫ realDOfRatU_cong ratZeroT q)
                (andElim1Ctx (andElim2 _ _))
            let hNegQ : C1 ⊢ₜ (ratNegT q <ᵣ ratZeroT) :=
              predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLtIff ratZeroT q) hQPos)
            let hLz : C1 ⊢ₜ cutL realDZeroT (ratNegT q) :=
              entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (cutLCong realDZero_eq_ofRat (Protop.Proof.refl _) ⟫ realDOfRatL_cong ratZeroT (ratNegT q))) hNegQ
            let hUInv : C1 ⊢ₜ cutU (yCand ∘ Mor.fst) (ratNegT q) :=
              entailsCong (Protop.Proof.refl C1)
                (Protop.Proof.sym (cutUCong (Protop.Proof.ass realDNeg (realDInvPos ∘ lPos) Mor.fst) (Protop.Proof.refl _) ⟫ realDNegU_cong ((realDInvPos ∘ lPos) ∘ Mor.fst) (ratNegT q)))
                (cutLEq (entailsOfValid C1 (eqOfProof (ratPoly1 q (.atom 0) (.neg (.neg (.atom 0))) rfl))) (andElim2Ctx (andElim2 _ _)))
            entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (realDLtSubst Mor.fst yCand realDZeroT ⟫ realDLtCong (Protop.Proof.refl _) (realDZeroSubst Mor.fst)))
              (realDLtIntro (ratNegT q) hUInv hLz)))
       let hNegOut : Valid ((realDInvT x h <d realDZeroT) ∘ incC) :=
         validCong (Protop.Proof.sym (realDLtSubst incC (realDInvT x h) realDZeroT ⟫ realDLtCong (Protop.Proof.refl _) (realDZeroSubst incC)))
           (validOfTtEntails (predEqCongL realDLtOp (entailsOfValid tt hEq) realDZeroT (entailsOfValid tt hNegCand)))
       validCong (Protop.Proof.sym (orSubst incC (realDInvT x h <d realDZeroT) (realDZeroT <d realDInvT x h))) (orIntro1Valid hNegOut))
      (let C := realDZeroT <d x
       let incC := compInc C
       let hPosC : Valid (realDZeroT <d (x ∘ incC)) :=
         validCong (realDLtSubst incC realDZeroT x ⟫ realDLtCong (realDZeroSubst incC) (Protop.Proof.refl _)) (compIncValid C)
       let hPosX : Valid (isRealDPos ∘ (x ∘ incC)) :=
         validCong (Protop.Proof.sym (realDLtSubst (x ∘ incC) realDZeroT Mor.id ⟫ realDLtCong (realDZeroSubst _) (Protop.Proof.leftId _))) hPosC
       let lPos := compLift isRealDPos (x ∘ incC) hPosX
       let yCand := realDInvPos ∘ lPos
       let pOne : ((x ∘ incC) *d yCand) ≅ realDOneT :=
         binCong realDMul (Protop.Proof.sym (compLiftComm isRealDPos (x ∘ incC) hPosX)) (Protop.Proof.refl yCand) ⟫
         Protop.Proof.sym (binComp realDMul lPos realDPosInc realDInvPos) ⟫
         Proof.compCongL realDPosMulInvR lPos ⟫ realDOneSubst lPos
       let hEq : Valid (yCand =ₜ (realDInvT x h ∘ incC)) :=
         validOfTtEntails (realDInvRelUnique (entailsOfValid (tt (Γ := Comp C)) (eqOfProof pOne))
           (entailsOfValid (tt (Γ := Comp C)) (validCong (eqSubstMap incC (x *d realDInvT x h) realDOneT ⟫ eqCongTerm (binComp realDMul incC x (realDInvT x h)) (realDOneSubst incC)) (validSubst incC (validOfTtEntails (realDMulInvR tt x h))))))
       let hPosInv : Valid (realDZeroT <d yCand) :=
         validCong (realDLtSubst lPos realDZeroT realDInvPos ⟫ realDLtCong (realDZeroSubst lPos) (Protop.Proof.refl _)) (validSubst lPos realDPosInvPos)
       let hPosOut : Valid ((realDZeroT <d realDInvT x h) ∘ incC) :=
         validCong (Protop.Proof.sym (realDLtSubst incC realDZeroT (realDInvT x h) ⟫ realDLtCong (realDZeroSubst incC) (Protop.Proof.refl _)))
           (validOfTtEntails (predEqCongR realDLtOp realDZeroT (entailsOfValid tt hEq) (entailsOfValid tt hPosInv)))
       validCong (Protop.Proof.sym (orSubst incC (realDInvT x h <d realDZeroT) (realDZeroT <d realDInvT x h))) (orIntro2Valid hPosOut)))
  (by dsimp only; exact orElimValid_extEq _ _ _)

theorem realDInvApart_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {h : Valid (x #d realDZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDInvApart x h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDPosDefs_isPure; have ⟨_, _, _⟩ := realDUnitDefs_isPure
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have _ := realDInvPos_isPure; have _ := realDPosInvPos_isPure; have _ := realDPosMulInvR_isPure
  have _ := @realDInvT_isPure; have _ := @realDMulInv_helpers_isPure
  have _ := @realDLtNegFlip_isPure; have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure
  have _ := @realDOfRatU_cong_isPure; have _ := @realDOfRatL_cong_isPure; have _ := @realDNegU_cong_isPure
  have ⟨_, _⟩ := @cutEqHelpers_isPure
  have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratPoly1_isPure; have _ := @realDPoly1_isPure; have _ := @realDPoly2_isPure; have _ := @realDPoly3_isPure
  have _ := ratRingOps_isPure; have _ := realDRingOps_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @validOfTtEntails_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := realDMul_isPure; have _ := realDNeg_isPure
  have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure; have _ := realDLtOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOb_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  dsimp only [realDInvApart]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDInvNeg {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) (hNeg : Valid (realDNegT x #d realDZeroT)) :
    Valid (realDInvT (realDNegT x) hNeg =ₜ realDNegT (realDInvT x h)) :=
  let θ := tt (Γ := Γ)
  let hProd : θ ⊢ₜ ((realDNegT x *d realDNegT (realDInvT x h)) =ₜ realDOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (realDPoly2 x (realDInvT x h)
      (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl)))
      (realDMulInvR θ x h)
  validOfTtEntails (eqSymm (realDInvUnique hNeg hProd))

def realDInvInv {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) :
    Valid (realDInvT (realDInvT x h) (realDInvApart x h) =ₜ x) :=
  let θ := tt (Γ := Γ)
  validOfTtEntails (eqSymm (realDInvUnique (realDInvApart x h) (realDMulInvL θ x h)))

theorem realDInvLaws_isPure :
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_D} {h : Valid (x #d realDZeroT)} {hNeg : Valid (realDNegT x #d realDZeroT)},
      x.isPure = Bool.true → h.isPure = Bool.true → hNeg.isPure = Bool.true →
      (realDInvNeg x h hNeg).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_D} {h : Valid (x #d realDZeroT)},
      x.isPure = Bool.true → h.isPure = Bool.true → (realDInvInv x h).isPure = Bool.true) := by
  have ⟨_, _⟩ := @realDMulInv_helpers_isPure
  have _ := @realDInvT_isPure; have _ := @realDInvApart_isPure
  have _ := @realDPoly2_isPure; have _ := realDRingOps_isPure
  have _ := realDNeg_isPure; have _ := realDMul_isPure; have _ := realDOneUniv_isPure
  refine ⟨?_, ?_⟩
  · intro Γ x h hNeg hx hh hhNeg; prove_pure
  · intro Γ x h hx hh; prove_pure

-- 3C. Executable pure Cauchy reciprocal (RealCUnit, realCInv, realCInvT, cauchyToDedekindInv)

private def realCZero_eq_ofRat {Γ : Ob} : realCZeroT (Γ := Γ) ≅ realCOfRat ratZeroT :=
  Protop.Proof.ass realCOfRatMor ratZeroUniv (Mor.bang Γ)

private def realCOne_eq_ofRat {Γ : Ob} : realCOneT (Γ := Γ) ≅ realCOfRat ratOneT :=
  Protop.Proof.ass realCOfRatMor ratOneUniv (Mor.bang Γ)

private theorem realCZeroOne_ofRat_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realCZero_eq_ofRat (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (realCOne_eq_ofRat (Γ := Γ)).isPure = Bool.true) := by
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  refine ⟨fun hΓ => by prove_pure, fun hΓ => by prove_pure⟩

def cauchyToDedekindZero {Γ : Ob} :
    (cauchyToDedekind ∘ realCZeroT (Γ := Γ)) ≅ realDZeroT :=
  Proof.compCongR cauchyToDedekind realCZero_eq_ofRat ⟫
  cauchyToDedekindOfRat ratZeroT ⟫
  Protop.Proof.sym realDZero_eq_ofRat

def cauchyToDedekindOne {Γ : Ob} :
    (cauchyToDedekind ∘ realCOneT (Γ := Γ)) ≅ realDOneT :=
  Proof.compCongR cauchyToDedekind realCOne_eq_ofRat ⟫
  cauchyToDedekindOfRat ratOneT ⟫
  Protop.Proof.sym realDOne_eq_ofRat

def cauchyToDedekindApartZero {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    Valid (((cauchyToDedekind ∘ x) #d realDZeroT) ⇔ₜ (x #c realCZeroT)) :=
  let eqA := realDApartCong (Protop.Proof.refl (cauchyToDedekind ∘ x)) cauchyToDedekindZero
  let hIff := cauchyToDedekindApartIff x realCZeroT
  iffIntroValid
    (iffValidFwd hIff (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqA) (entailsRefl _)))
    (entailsCong (Protop.Proof.refl _) eqA (iffValidBwd hIff (entailsRefl _)))

theorem cauchyToDedekindZeroOneApart_isPure :
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (cauchyToDedekindZero (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (cauchyToDedekindOne (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C}, x.isPure = Bool.true → (cauchyToDedekindApartZero x).isPure = Bool.true) := by
  have ⟨_, _⟩ := @realDZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure
  have _ := @cauchyToDedekindOfRat_isPure; have _ := @cauchyToDedekindApartIff_isPure
  have _ := @realDApartCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDLtOp_isPure; have _ := realCLtOp_isPure
  have _ := realDZeroUniv_isPure; have _ := realDOneUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  refine ⟨fun hΓ => by prove_pure, fun hΓ => by prove_pure, ?_⟩
  intro Γ x hx; prove_pure

def isRealCUnit : Pred ℝ_C := Mor.id #c realCZeroT

def RealCUnit : Ob := Comp isRealCUnit
def realCUnitInc : RealCUnit ⟶ ℝ_C := compInc isRealCUnit

theorem realCUnitDefs_isPure :
    isRealCUnit.isPure = Bool.true ∧ RealCUnit.isPure = Bool.true ∧ realCUnitInc.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def realCUnitValid : Valid (realCUnitInc #c realCZeroT) :=
  validCong
    (realCApartSubst realCUnitInc Mor.id realCZeroT ⟫
     realCApartCong (Protop.Proof.leftId realCUnitInc) (realCZeroSubst realCUnitInc))
    (compIncValid isRealCUnit)

private def realCInvRel : Pred (RealCUnit ×ₜ ℝ_C) :=
  ((realCUnitInc ∘ Mor.fst) *c Mor.snd) =ₜ realCOneT

private theorem realCInvRel_isPure : realCInvRel.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCMul_isPure; have _ := realCOneUniv_isPure; prove_pure

private def realCInvExistsPred : Pred ℝ_C :=
  existsₜ (Γ := ℝ_C) (X := ℝ_C) ((Mor.fst *c Mor.snd) =ₜ realCOneT)

private theorem realCInvExistsPred_isPure : realCInvExistsPred.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCMul_isPure; have _ := realCOneUniv_isPure; prove_pure

private def realCInvUniq :
    ((realCInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (realCInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd (X := RealCUnit) (Y := ℝ_C) ∘ Mor.fst) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let x := realCUnitInc ∘ (Mor.fst ∘ Mor.fst)
    let b : ((RealCUnit ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd ∘ Mor.fst
    let c : ((RealCUnit ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
    let θ := (realCInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) b) ∧ₜ (realCInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) c)
    let eqSide (y : ((RealCUnit ×ₜ ℝ_C) ×ₜ ℝ_C) ⟶ ℝ_C) :
        (realCInvRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) y) ≅ ((x *c y) =ₜ realCOneT) :=
      eqSubstMap (Mor.pair (Mor.fst ∘ Mor.fst) y) ((realCUnitInc ∘ Mor.fst) *c Mor.snd) realCOneT ⟫
      eqCongTerm
        (binComp realCMul (Mor.pair (Mor.fst ∘ Mor.fst) y) (realCUnitInc ∘ Mor.fst) Mor.snd ⟫
         binCong realCMul (Protop.Proof.ass realCUnitInc Mor.fst _ ⟫ Proof.compCongR realCUnitInc (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _))
        (realCOneSubst _)
    let hAB : θ ⊢ₜ ((x *c b) =ₜ realCOneT) := entailsCong (Protop.Proof.refl θ) (eqSide b) (andElim1 _ _)
    let hAC : θ ⊢ₜ ((x *c c) =ₜ realCOneT) := entailsCong (Protop.Proof.refl θ) (eqSide c) (andElim2 _ _)
    let hStep1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (rMulOneR_cong realCRingOps b))))
      (eqBinCong realCMul (eqReflEntails θ b) (eqSymm hAC))
    let pAssoc := realCPoly3 x b c
      (.mul (.atom 1) (.mul (.atom 0) (.atom 2)))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
    let hStep2 := eqTrans hStep1 (entailsOfValid θ (eqOfProof pAssoc))
    let hStep3 := eqTrans hStep2 (eqBinCong realCMul hAB (eqReflEntails θ c))
    eqTrans hStep3 (entailsOfValid θ (eqOfProof (rMulOneL_cong realCRingOps c))))
  (by dsimp only [eqTrans]; exact eqTrans_extEq _ _)

private theorem realCInvUniq_isPure : realCInvUniq.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCInvRel_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @realCPoly3_isPure; have _ := realCRingOps_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure
  dsimp only [realCInvUniq]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def ratAbsZeroUnivC : ratAbsT (ratZeroT (Γ := Ob.top)) ≅ ratZeroT :=
  Protop.Proof.delayFalse (fun () =>
    proofOfEq (validOfTtEntails (impElim (andElim1Ctx (ratAbsSpec (tt (Γ := Ob.top)) ratZeroT)) (ratLeRefl _ ratZeroT))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratAbsZeroUnivC_isPure : ratAbsZeroUnivC.isPure = Bool.true := by
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @ratAbsSpec_isPure; have _ := @ratLeRefl_isPure
  have _ := ratZeroUniv_isPure; have _ := ratAbs_isPure; have _ := ratLeOp_isPure
  dsimp only [ratAbsZeroUnivC]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def ratAbsZeroC_cong {Γ : Ob} : ratAbsT (ratZeroT (Γ := Γ)) ≅ ratZeroT :=
  Proof.compCongR ratAbs (Protop.Proof.sym (ratZeroSubst (Mor.bang Γ))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratAbs (ratZeroT (Γ := Ob.top)) (Mor.bang Γ)) ⟫
  Proof.compCongL ratAbsZeroUnivC (Mor.bang Γ) ⟫
  ratZeroSubst (Mor.bang Γ)

private theorem ratAbsZeroC_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratAbsZeroC_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := ratAbsZeroUnivC_isPure; have _ := @ratZeroSubst_isPure
  have _ := ratAbs_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratAddPosC {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
  ratLtTrans ha (predCong (ratLtCong (ratAddZeroR_cong a) (Protop.Proof.refl (a +ᵣ b))) (ratAddLtMonoR a hb))

private theorem ratAddPosC_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratAddPosC ha hb).isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @predCong_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratAbsPosNeZero {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ ratAbsT a)) : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
  notIntro
    (let C := θ ∧ₜ (a =ₜ ratZeroT)
     let hAbsZero : C ⊢ₜ (ratAbsT a =ₜ ratZeroT) :=
       eqTrans (eqCong ratAbs (andElim2 _ _)) (entailsOfValid C (eqOfProof ratAbsZeroC_cong))
     ratLtIrrefl (predEqCongR ratLtOp ratZeroT hAbsZero (entailsTrans (andElim1 _ _) ha)))

private theorem ratAbsPosNeZero_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ ratAbsT a)} (hha : ha.isPure = Bool.true) :
    (ratAbsPosNeZero ha).isPure = Bool.true := by
  have _ := @ratAbsZeroC_cong_isPure; have _ := @ratLtIrrefl_isPure; have _ := @predEqCongR_isPure
  have _ := ratAbs_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure
  prove_pure

private def ratInvSub_eq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) (hb : θ ⊢ₜ (¬ₜ (b =ₜ ratZeroT))) :
    θ ⊢ₜ ((ratInvTotalT a -ᵣ ratInvTotalT b) =ₜ ((b -ᵣ a) *ᵣ (ratInvTotalT a *ᵣ ratInvTotalT b))) :=
  let ia := ratInvTotalT a
  let ib := ratInvTotalT b
  let pDist := ratPoly4 b a ia ib
    (.mul (.sub (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
    (.sub (.mul (.mul (.atom 0) (.atom 3)) (.atom 2)) (.mul (.mul (.atom 1) (.atom 2)) (.atom 3))) rfl
  let hSub := eqBinCong ratAdd
    (eqBinCong ratMul (ratMulInvR hb) (eqReflEntails θ ia))
    (eqCong ratNeg (eqBinCong ratMul (ratMulInvR ha) (eqReflEntails θ ib)))
  let pOne := ratPoly2 ia ib
    (.sub (.mul .one (.atom 0)) (.mul .one (.atom 1)))
    (.sub (.atom 0) (.atom 1)) rfl
  eqSymm (eqTrans (entailsOfValid θ (eqOfProof pDist)) (eqTrans hSub (entailsOfValid θ (eqOfProof pOne))))

private theorem ratInvSub_eq_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} {hb : θ ⊢ₜ (¬ₜ (b =ₜ ratZeroT))}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratInvSub_eq ha hb).isPure = Bool.true := by
  have _ := @ratMulInvR_isPure; have _ := @ratPoly4_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := ratInvTotal_isPure; have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def ratThreePow2Inv {Γ : Ob} (k : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratPow2InvT k +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k)

private def ratThreePow2InvSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (k : Γ ⟶ Ob.nat) :
    (ratThreePow2Inv k ∘ σ) ≅ ratThreePow2Inv (k ∘ σ) :=
  binComp ratAdd σ _ _ ⟫
  binCong ratAdd (ratPow2InvSubst σ k)
    (binComp ratAdd σ _ _ ⟫ binCong ratAdd (ratPow2InvSubst σ k) (ratPow2InvSubst σ k))

private def ratThreePow2InvCong {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} (h : k₁ ≅ k₂) :
    ratThreePow2Inv k₁ ≅ ratThreePow2Inv k₂ :=
  let e := ratPow2InvCong h
  binCong ratAdd e (binCong ratAdd e e)

private theorem ratThreePow2Inv_helpers_isPure :
    (∀ {Γ : Ob} {k : Γ ⟶ Ob.nat}, k.isPure = Bool.true → (ratThreePow2Inv k).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {k : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → k.isPure = Bool.true → (ratThreePow2InvSubst σ k).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {k₁ k₂ : Γ ⟶ Ob.nat} {h : k₁ ≅ k₂},
      h.isPure = Bool.true → (ratThreePow2InvCong h).isPure = Bool.true) := by
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  refine ⟨fun hk => by prove_pure, fun hσ hk => by prove_pure, fun hh => by prove_pure⟩

private def isSeparatedAt : Pred (CauchySeq ×ₜ Ob.nat) :=
  ratThreePow2Inv Mor.snd <ᵣ ratAbsT (cauchyAt Mor.fst Mor.snd)

private def SeparatedSeq : Ob := Comp isSeparatedAt
private def sepSeq : SeparatedSeq ⟶ CauchySeq := Mor.fst ∘ compInc isSeparatedAt
private def sepK : SeparatedSeq ⟶ Ob.nat := Mor.snd ∘ compInc isSeparatedAt

private theorem sepDefs_isPure :
    isSeparatedAt.isPure = Bool.true ∧ SeparatedSeq.isPure = Bool.true ∧
    sepSeq.isPure = Bool.true ∧ sepK.isPure = Bool.true := by
  have ⟨_, _, _⟩ := ratThreePow2Inv_helpers_isPure
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure
  have _ := ratLtOp_isPure; have _ := ratAbs_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private def sepLowerBound {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ SeparatedSeq) {m : Γ ⟶ Ob.nat}
    (hm : θ ⊢ₜ (sepK ∘ p ≤ₙ m)) :
    θ ⊢ₜ (ratPow2InvT (sepK ∘ p) <ᵣ ratAbsT (cauchyAt (sepSeq ∘ p) m)) :=
  let k := sepK ∘ p
  let s := sepSeq ∘ p
  let eqSep : ((isSeparatedAt ∘ compInc isSeparatedAt) ∘ p) ≅ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s k)) :=
    Protop.Proof.ass isSeparatedAt (compInc isSeparatedAt) p ⟫
    ratLtSubst (compInc isSeparatedAt ∘ p) _ _ ⟫
    ratLtCong
      (ratThreePow2InvSubst (compInc isSeparatedAt ∘ p) Mor.snd ⟫
       ratThreePow2InvCong (Protop.Proof.sym (Protop.Proof.ass Mor.snd (compInc isSeparatedAt) p)))
      (Protop.Proof.ass ratAbs _ _ ⟫ Proof.compCongR ratAbs
        (cauchyAtSubst (compInc isSeparatedAt ∘ p) Mor.fst Mor.snd ⟫
         cauchyAtCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst (compInc isSeparatedAt) p))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd (compInc isSeparatedAt) p))))
  let hSep : θ ⊢ₜ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s k)) :=
    entailsOfValid θ (validCong eqSep (validSubst p (compIncValid isSeparatedAt)))
  let eK := ratPow2InvT k
  let hDiffLe : θ ⊢ₜ (ratAbsT (cauchyAt s k -ᵣ cauchyAt s m) ≤ᵣ (eK +ᵣ eK)) :=
    ratLeTrans (cauchyModulus θ s k m) (ratAddLeMonoR eK (ratPow2InvAnti hm))
  let pSplit : cauchyAt s k ≅ ((cauchyAt s k -ᵣ cauchyAt s m) +ᵣ cauchyAt s m) :=
    ratPoly2 (cauchyAt s k) (cauchyAt s m) (.atom 0) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) rfl
  let hTri : θ ⊢ₜ (ratAbsT (cauchyAt s k) ≤ᵣ ((eK +ᵣ eK) +ᵣ ratAbsT (cauchyAt s m))) :=
    ratLeTrans
      (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pSplit)) (Protop.Proof.refl _))
        (ratAbsAddLe θ (cauchyAt s k -ᵣ cauchyAt s m) (cauchyAt s m)))
      (ratAddLeMonoL hDiffLe (ratAbsT (cauchyAt s m)))
  let hLtPad := ratLtOfLtOfLe hSep hTri
  let hCancel := ratAddLtMonoL hLtPad (ratNegT (eK +ᵣ eK))
  predCong (ratLtCong
    (ratPoly2 eK (ratAbsT (cauchyAt s m)) (.sub (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.add (.atom 0) (.atom 0))) (.atom 0) rfl)
    (ratPoly2 eK (ratAbsT (cauchyAt s m)) (.sub (.add (.add (.atom 0) (.atom 0)) (.atom 1)) (.add (.atom 0) (.atom 0))) (.atom 1) rfl))
    hCancel

private def sepInvBounds {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ SeparatedSeq) {m : Γ ⟶ Ob.nat}
    (hm : θ ⊢ₜ (sepK ∘ p ≤ₙ m)) :
    (θ ⊢ₜ (¬ₜ (cauchyAt (sepSeq ∘ p) m =ₜ ratZeroT))) ×
    (θ ⊢ₜ (ratAbsT (ratInvTotalT (cauchyAt (sepSeq ∘ p) m)) ≤ᵣ ratOfNat (natPow2T (sepK ∘ p)))) :=
  let k := sepK ∘ p
  let sM := cauchyAt (sepSeq ∘ p) m
  let hLow := sepLowerBound p hm
  let hPos : θ ⊢ₜ (ratZeroT <ᵣ ratAbsT sM) := ratLtTrans (ratPow2InvPos θ k) hLow
  let hNe : θ ⊢ₜ (¬ₜ (sM =ₜ ratZeroT)) := ratAbsPosNeZero hPos
  let hAnti : θ ⊢ₜ (ratInvTotalT (ratAbsT sM) ≤ᵣ ratInvTotalT (ratPow2InvT k)) :=
    ratInvAntiLe (ratPow2InvPos θ k) (ratLeOfLt hLow)
  let hBd : θ ⊢ₜ (ratAbsT (ratInvTotalT sM) ≤ᵣ ratOfNat (natPow2T k)) :=
    predEqCongL ratLeOp (eqSymm (ratInvAbs hNe)) _
      (predEqCongR ratLeOp _ (ratInvPow2Inv θ k) hAnti)
  (hNe, hBd)

private theorem sepBounds_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ SeparatedSeq} {m : Γ ⟶ Ob.nat} {hm : θ ⊢ₜ (sepK ∘ p ≤ₙ m)},
      hm.isPure = Bool.true → (sepLowerBound p hm).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ SeparatedSeq} {m : Γ ⟶ Ob.nat} {hm : θ ⊢ₜ (sepK ∘ p ≤ₙ m)},
      hm.isPure = Bool.true →
      (sepInvBounds p hm).1.isPure = Bool.true ∧ (sepInvBounds p hm).2.isPure = Bool.true) := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have ⟨_, _, _⟩ := @ratThreePow2Inv_helpers_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure; have _ := @cauchyModulus_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @ratAbsAddLe_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratAbsPosNeZero_isPure
  have _ := @ratInvAntiLe_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratInvAbs_isPure; have _ := @ratInvPow2Inv_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratInvTotal_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := cauchySeq_isPure; have _ := ratZeroUniv_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ p m hm hhm; prove_pure
  · intro Γ θ p m hm hhm; exact ⟨by prove_pure, by prove_pure⟩

private def invSeqTerm : (SeparatedSeq ×ₜ Ob.nat) ⟶ ℚₜ :=
  let k := sepK ∘ Mor.fst
  ratInvTotalT (cauchyAt (sepSeq ∘ Mor.fst) (Mor.snd +ₙ (k +ₙ k)))

private theorem invSeqTerm_isPure : invSeqTerm.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have _ := ratInvTotal_isPure; have _ := @cauchyAt_isPure
  prove_pure

private def invSeqValid : Valid (isCauchyPred ∘ Mor.curry invSeqTerm) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := (SeparatedSeq ×ₜ Ob.nat) ×ₜ Ob.nat
    let θ := tt (Γ := Γ)
    let p : Γ ⟶ SeparatedSeq := Mor.fst ∘ Mor.fst
    let m : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let n : Γ ⟶ Ob.nat := Mor.snd
    let k := sepK ∘ p
    let s := sepSeq ∘ p
    let kk := k +ₙ k
    let M := m +ₙ kk
    let N := n +ₙ kk
    let evalTerm (idx : Γ ⟶ Ob.nat) :
        (invSeqTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) idx) ≅ ratInvTotalT (cauchyAt s (idx +ₙ kk)) :=
      let σ := Mor.pair (Mor.fst ∘ Mor.fst) idx
      let hP : ((Mor.fst (X := SeparatedSeq) (Y := Ob.nat) ∘ σ)) ≅ p :=
        Protop.Proof.pair1 (Mor.fst ∘ Mor.fst) idx
      let hK : ((sepK ∘ Mor.fst) ∘ σ) ≅ k :=
        Protop.Proof.ass sepK Mor.fst σ ⟫ Proof.compCongR sepK hP
      let hS : ((sepSeq ∘ Mor.fst) ∘ σ) ≅ s :=
        Protop.Proof.ass sepSeq Mor.fst σ ⟫ Proof.compCongR sepSeq hP
      let hIdx : (Mor.snd ∘ σ) ≅ idx := Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) idx
      let hKK : ((sepK ∘ Mor.fst +ₙ sepK ∘ Mor.fst) ∘ σ) ≅ kk :=
        binComp add σ _ _ ⟫ binCong add hK hK
      Protop.Proof.ass ratInvTotal _ σ ⟫ Proof.compCongR ratInvTotal
        (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hS (binComp add σ _ _ ⟫ binCong add hIdx hKK))
    let hKLeKK : θ ⊢ₜ (k ≤ₙ kk) := natLeAddR θ k k
    let hKLeM : θ ⊢ₜ (k ≤ₙ M) := natLeTrans hKLeKK (natLeAddL θ m kk)
    let hKLeN : θ ⊢ₜ (k ≤ₙ N) := natLeTrans hKLeKK (natLeAddL θ n kk)
    let ⟨hNeM, hBdM⟩ := sepInvBounds p hKLeM
    let ⟨hNeN, hBdN⟩ := sepInvBounds p hKLeN
    let sM := cauchyAt s M
    let sN := cauchyAt s N
    let ivM := ratInvTotalT sM
    let ivN := ratInvTotalT sN
    let hInvProd : θ ⊢ₜ (ratAbsT (ivM *ᵣ ivN) ≤ᵣ ratOfNat (natPow2T kk)) :=
      predCong
        (ratLeCong (Protop.Proof.sym (ratAbsMul_cong ivM ivN))
          (ratOfNatMul_cong (natPow2T k) (natPow2T k) ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.sym (pow2Add_cong k k))))
        (ratMulLeMono hBdM hBdN (ratAbsNonneg θ ivN) (ratOfNatNonneg θ (natPow2T k)))
    let hMod := cauchyModulus θ s N M
    let hMulBd : θ ⊢ₜ ((ratAbsT (sN -ᵣ sM) *ᵣ ratAbsT (ivM *ᵣ ivN)) ≤ᵣ
        ((ratPow2InvT N +ᵣ ratPow2InvT M) *ᵣ ratOfNat (natPow2T kk))) :=
      ratMulLeMono hMod hInvProd (ratAbsNonneg θ (ivM *ᵣ ivN))
        (ratLeOfLt (ratAddPosC (ratPow2InvPos θ N) (ratPow2InvPos θ M)))
    let hAbsEq : θ ⊢ₜ (ratAbsT (ivM -ᵣ ivN) =ₜ (ratAbsT (sN -ᵣ sM) *ᵣ ratAbsT (ivM *ᵣ ivN))) :=
      eqTrans (eqCong ratAbs (ratInvSub_eq hNeM hNeN))
        (entailsOfValid θ (eqOfProof (ratAbsMul_cong (sN -ᵣ sM) (ivM *ᵣ ivN))))
    let pPow : ((ratPow2InvT N +ᵣ ratPow2InvT M) *ᵣ ratOfNat (natPow2T kk)) ≅ (ratPow2InvT m +ᵣ ratPow2InvT n) :=
      binCong ratMul
        (binCong ratAdd (Protop.Proof.sym (ratPow2InvAdd_cong n kk)) (Protop.Proof.sym (ratPow2InvAdd_cong m kk)))
        (Protop.Proof.refl _) ⟫
      ratPoly4 (ratPow2InvT m) (ratPow2InvT n) (ratPow2InvT kk) (ratOfNat (natPow2T kk))
        (.mul (.add (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2))) (.atom 3))
        (.add (.mul (.atom 0) (.mul (.atom 2) (.atom 3))) (.mul (.atom 1) (.mul (.atom 2) (.atom 3)))) rfl ⟫
      binCong ratAdd
        (binCong ratMul (Protop.Proof.refl _) (ratPow2InvMulPow2_cong kk))
        (binCong ratMul (Protop.Proof.refl _) (ratPow2InvMulPow2_cong kk)) ⟫
      ratPoly2 (ratPow2InvT m) (ratPow2InvT n)
        (.add (.mul (.atom 0) .one) (.mul (.atom 1) .one))
        (.add (.atom 0) (.atom 1)) rfl
    let hBdCore : θ ⊢ₜ (ratAbsT (ivM -ᵣ ivN) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
      predEqCongL ratLeOp (eqSymm hAbsEq) _ (predCong (ratLeCong (Protop.Proof.refl _) pPow) hMulBd)
    let hBd : θ ⊢ₜ (ratAbsT ((invSeqTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) m) -ᵣ
                              (invSeqTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) n)) ≤ᵣ
                     (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
      predCong
        (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (binCong ratAdd (evalTerm m) (Proof.compCongR ratNeg (evalTerm n)))))
          (Protop.Proof.refl _))
        hBdCore
    cauchyLiftValid invSeqTerm (validOfTtEntails hBd))
  (by dsimp only [cauchyLiftValid]; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private theorem invSeqValid_isPure : invSeqValid.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have ⟨_, _⟩ := @sepBounds_isPure
  have _ := invSeqTerm_isPure; have _ := @cauchyLiftValid_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @natLeAddR_isPure; have _ := @natLeAddL_isPure; have _ := @natLeTrans_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratOfNatMul_cong_isPure; have _ := @pow2Add_cong_isPure
  have _ := @ratMulLeMono_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratOfNatNonneg_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddPosC_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratInvSub_eq_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @validOfTtEntails_isPure
  have _ := @ratPoly4_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := cauchySeq_isPure; have _ := ratInvTotal_isPure; have _ := ratAbs_isPure; have _ := ratMul_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure
  dsimp only [invSeqValid]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def invSeq : SeparatedSeq ⟶ CauchySeq :=
  cauchyLift invSeqTerm invSeqValid

private theorem invSeq_isPure : invSeq.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have _ := invSeqTerm_isPure; have _ := invSeqValid_isPure; have _ := @cauchyLift_isPure
  prove_pure

private def invSeqMulOneEq :
    ((realCProj ∘ sepSeq) *c (realCProj ∘ invSeq)) ≅ (realCOneT (Γ := SeparatedSeq)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₁ := SeparatedSeq ×ₜ Ob.nat
    let θ₁ := tt (Γ := SeparatedSeq) ∘ Mor.fst (Y := Ob.nat)
    let p : Γ₁ ⟶ SeparatedSeq := Mor.fst
    let n : Γ₁ ⟶ Ob.nat := Mor.snd
    let s := sepSeq ∘ p
    let k := sepK ∘ p
    let t := invSeq ∘ p
    let u := realCMulSeq ∘ Mor.pair s t
    let m := natSucT (natSucT n) +ₙ k
    let hModU := cauchyModulus θ₁ u n m
    let hSucLeM : θ₁ ⊢ₜ (natSucT n ≤ₙ m) :=
      natLeTrans (natLeSelfSuc θ₁ (natSucT n)) (natLeAddR θ₁ (natSucT (natSucT n)) k)
    let hU1 : θ₁ ⊢ₜ (ratAbsT (cauchyAt u n -ᵣ cauchyAt u m) ≤ᵣ (ratPow2InvT n +ᵣ ratPow2InvT (natSucT n))) :=
      ratLeTrans hModU (ratAddLeMonoR (ratPow2InvT n) (ratPow2InvAnti hSucLeM))
    let sh := m +ₙ mulShift s t
    let q := sh +ₙ (k +ₙ k)
    let hSepAtSh :
        cauchyAt t sh ≅ ratInvTotalT (cauchyAt s q) :=
      let σ := Mor.pair p sh
      let hP1 : (Mor.fst (X := SeparatedSeq) (Y := Ob.nat) ∘ σ) ≅ p := Protop.Proof.pair1 p sh
      let hK1 : ((sepK ∘ Mor.fst) ∘ σ) ≅ k := Protop.Proof.ass sepK Mor.fst σ ⟫ Proof.compCongR sepK hP1
      let hS1 : ((sepSeq ∘ Mor.fst) ∘ σ) ≅ s := Protop.Proof.ass sepSeq Mor.fst σ ⟫ Proof.compCongR sepSeq hP1
      let hSh1 : (Mor.snd ∘ σ) ≅ sh := Protop.Proof.pair2 p sh
      cauchyLiftAtComp invSeqTerm invSeqValid p sh ⟫
      Protop.Proof.ass ratInvTotal _ σ ⟫ Proof.compCongR ratInvTotal
        (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hS1 (binComp add σ _ _ ⟫ binCong add hSh1 (binComp add σ _ _ ⟫ binCong add hK1 hK1)))
    let eqUM : cauchyAt u m ≅ (cauchyAt s sh *ᵣ ratInvTotalT (cauchyAt s q)) :=
      realCMulEval s t m ⟫ binCong ratMul (Protop.Proof.refl (cauchyAt s sh)) hSepAtSh
    let hKLeM : θ₁ ⊢ₜ (k ≤ₙ m) := natLeAddL θ₁ (natSucT (natSucT n)) k
    let hMLeSh : θ₁ ⊢ₜ (m ≤ₙ sh) := natLeAddR θ₁ m (mulShift s t)
    let hKLeSh : θ₁ ⊢ₜ (k ≤ₙ sh) := natLeTrans hKLeM hMLeSh
    let hMLeQ : θ₁ ⊢ₜ (m ≤ₙ q) := natLeTrans hMLeSh (natLeAddR θ₁ sh (k +ₙ k))
    let hKLeQ : θ₁ ⊢ₜ (k ≤ₙ q) := natLeTrans hKLeSh (natLeAddR θ₁ sh (k +ₙ k))
    let ⟨hNeQ, hInvQBd⟩ := sepInvBounds p hKLeQ
    let sSh := cauchyAt s sh
    let sQ := cauchyAt s q
    let ivQ := ratInvTotalT sQ
    let hProdSub : θ₁ ⊢ₜ (((sSh *ᵣ ivQ) -ᵣ ratOneT) =ₜ ((sSh -ᵣ sQ) *ᵣ ivQ)) :=
      eqTrans
        (eqBinCong ratAdd (eqReflEntails θ₁ (sSh *ᵣ ivQ)) (eqCong ratNeg (eqSymm (ratMulInvR hNeQ))))
        (entailsOfValid θ₁ (eqOfProof (ratPoly3 sSh sQ ivQ
          (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
          (.mul (.sub (.atom 0) (.atom 1)) (.atom 2)) rfl)))
    let hDiffS : θ₁ ⊢ₜ (ratAbsT (sSh -ᵣ sQ) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT m)) :=
      ratLeTrans (cauchyModulus θ₁ s sh q) (ratAddLeMono (ratPow2InvAnti hMLeSh) (ratPow2InvAnti hMLeQ))
    let hMul2 : θ₁ ⊢ₜ ((ratAbsT (sSh -ᵣ sQ) *ᵣ ratAbsT ivQ) ≤ᵣ ((ratPow2InvT m +ᵣ ratPow2InvT m) *ᵣ ratOfNat (natPow2T k))) :=
      ratMulLeMono hDiffS hInvQBd (ratAbsNonneg θ₁ ivQ) (ratLeOfLt (ratAddPosC (ratPow2InvPos θ₁ m) (ratPow2InvPos θ₁ m)))
    let pHalf : ((ratPow2InvT m +ᵣ ratPow2InvT m) *ᵣ ratOfNat (natPow2T k)) ≅ ratPow2InvT (natSucT n) :=
      binCong ratMul
        (binCong ratAdd
          (Protop.Proof.sym (ratPow2InvAdd_cong (natSucT (natSucT n)) k))
          (Protop.Proof.sym (ratPow2InvAdd_cong (natSucT (natSucT n)) k)))
        (Protop.Proof.refl _) ⟫
      ratPoly3 (ratPow2InvT (natSucT (natSucT n))) (ratPow2InvT k) (ratOfNat (natPow2T k))
        (.mul (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.atom 2))
        (.mul (.add (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 2))) rfl ⟫
      binCong ratMul (ratPow2InvHalf_cong (natSucT n)) (ratPow2InvMulPow2_cong k) ⟫
      ratMulOneR_cong (ratPow2InvT (natSucT n))
    let hU2 : θ₁ ⊢ₜ (ratAbsT (cauchyAt u m -ᵣ ratOneT) ≤ᵣ ratPow2InvT (natSucT n)) :=
      predEqCongL ratLeOp
        (eqSymm (eqTrans
          (entailsOfValid θ₁ (eqOfProof (Proof.compCongR ratAbs (binCong ratAdd eqUM (Protop.Proof.refl (ratNegT ratOneT))))))
          (eqTrans (eqCong ratAbs hProdSub) (entailsOfValid θ₁ (eqOfProof (ratAbsMul_cong (sSh -ᵣ sQ) ivQ))))))
        (ratPow2InvT (natSucT n))
        (predCong (ratLeCong (Protop.Proof.refl _) pHalf) hMul2)
    let pSplit : (cauchyAt u n -ᵣ ratOneT) ≅ ((cauchyAt u n -ᵣ cauchyAt u m) +ᵣ (cauchyAt u m -ᵣ ratOneT)) :=
      ratPoly3 (cauchyAt u n) (cauchyAt u m) ratOneT
        (.sub (.atom 0) (.atom 2)) (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) rfl
    let pSum : ((ratPow2InvT n +ᵣ ratPow2InvT (natSucT n)) +ᵣ ratPow2InvT (natSucT n)) ≅
        (ratPow2InvT n +ᵣ ratPow2InvT n) :=
      ratPoly2 (ratPow2InvT n) (ratPow2InvT (natSucT n))
        (.add (.add (.atom 0) (.atom 1)) (.atom 1)) (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
      binCong ratAdd (Protop.Proof.refl (ratPow2InvT n)) (ratPow2InvHalf_cong n)
    let hUnBd : θ₁ ⊢ₜ (ratAbsT (cauchyAt u n -ᵣ ratOneT) ≤ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
      ratLeTrans
        (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pSplit)) (Protop.Proof.refl _)) (ratAbsAddLe θ₁ _ _))
        (predCong (ratLeCong (Protop.Proof.refl _) pSum) (ratAddLeMono hU1 hU2))
    let eqU0 : (cauchyAt ((realCMulSeq ∘ Mor.pair sepSeq invSeq) ∘ Mor.fst) n) ≅ cauchyAt u n :=
      cauchyAtCong (Protop.Proof.ass realCMulSeq _ Mor.fst ⟫ Proof.compCongR realCMulSeq (Protop.Proof.pairComp sepSeq invSeq Mor.fst))
        (Protop.Proof.refl n)
    let eqOne0 : (cauchyAt ((realCOfRatSeqMor ∘ ratOneT) ∘ Mor.fst) n) ≅ ratOneT :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor ratOneT Mor.fst ⟫
        Proof.compCongR realCOfRatSeqMor (ratOneSubst Mor.fst)) (Protop.Proof.refl n) ⟫
      realCOfRatSeqAt_cong ratOneT n
    let hRel : θ₁ ⊢ₜ (ratAbsT (cauchyAt ((realCMulSeq ∘ Mor.pair sepSeq invSeq) ∘ Mor.fst) n -ᵣ
                               cauchyAt ((realCOfRatSeqMor ∘ ratOneT) ∘ Mor.fst) n) ≤ᵣ
                      (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
      predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (binCong ratAdd eqU0 (Proof.compCongR ratNeg eqOne0)))) (Protop.Proof.refl _))
        hUnBd
    realCMulProj_cong sepSeq invSeq ⟫
    proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hRel))) ⟫
    Protop.Proof.sym (realCOne_eq_ofRat ⟫ realCOfRatAsProj ratOneT))
  (by
    dsimp only
    exact Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (proofOfEq_extEq (X := ℝ_C) _ rfl)))

private def invSeqMulOne : Valid (((realCProj ∘ sepSeq) *c (realCProj ∘ invSeq)) =ₜ realCOneT) :=
  eqOfProof invSeqMulOneEq

private theorem invSeqMulOne_isPure : invSeqMulOne.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have _ := invSeqTerm_isPure; have _ := invSeqValid_isPure; have _ := invSeq_isPure
  have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure
  have ⟨_, _⟩ := @sepBounds_isPure
  have _ := @cauchyModulus_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeAddR_isPure; have _ := @natLeAddL_isPure
  have _ := @natLeTrans_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeMono_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @realCMulEval_isPure; have _ := @mulShift_isPure; have _ := @ratMulInvR_isPure
  have _ := @ratMulLeMono_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddPosC_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @ratPow2InvMulPow2_cong_isPure; have _ := @rMulOneR_cong_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratAbsAddLe_isPure; have _ := @ratOneSubst_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCSound_isPure; have _ := @cauchyRelIntro_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := realCProj_isPure; have _ := realCMulSeq_isPure; have _ := realCMul_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOneUniv_isPure
  have _ := cauchySeq_isPure; have _ := ratInvTotal_isPure; have _ := ratAbs_isPure; have _ := ratMul_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratOneUniv_isPure; have _ := ratOfNatMor_isPure
  have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  dsimp only [invSeqMulOne, invSeqMulOneEq]
  exact eqOfProof_isPure (Protop.Proof.delayFalse_isPure (by prove_pure))

private def sepToInvExists {Γ : Ob} {θ : Pred Γ} (s : Γ ⟶ CauchySeq) (k : Γ ⟶ Ob.nat)
    (hSep : θ ⊢ₜ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s k))) :
    θ ⊢ₜ (realCInvExistsPred ∘ (realCProj ∘ s)) :=
  let C := Comp θ
  let inc := compInc θ
  let sC := s ∘ inc; let kC := k ∘ inc
  let hValidSep : Valid (isSeparatedAt ∘ Mor.pair sC kC) :=
    validCong (Protop.Proof.sym (ratLtSubst (Mor.pair sC kC) _ _ ⟫ ratLtCong
      (ratThreePow2InvSubst (Mor.pair sC kC) Mor.snd ⟫ ratThreePow2InvCong (Protop.Proof.pair2 sC kC))
      (Protop.Proof.ass ratAbs _ _ ⟫ Proof.compCongR ratAbs
        (cauchyAtSubst (Mor.pair sC kC) Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 sC kC) (Protop.Proof.pair2 sC kC)))))
      (validCong (ratLtSubst inc _ _ ⟫ ratLtCong (ratThreePow2InvSubst inc k) (Protop.Proof.ass ratAbs _ inc ⟫ Proof.compCongR ratAbs (cauchyAtSubst inc s k)))
        hSep)
  let u : C ⟶ SeparatedSeq := compLift isSeparatedAt (Mor.pair sC kC) hValidSep
  let pSeq : (sepSeq ∘ u) ≅ sC :=
    Protop.Proof.ass Mor.fst (compInc isSeparatedAt) u ⟫
    Proof.compCongR Mor.fst (compLiftComm isSeparatedAt (Mor.pair sC kC) hValidSep) ⟫
    Protop.Proof.pair1 sC kC
  let y : C ⟶ ℝ_C := realCProj ∘ (invSeq ∘ u)
  let hMulOne : Valid (((realCProj ∘ sC) *c y) =ₜ realCOneT) :=
    validCong
      (eqSubstMap u ((realCProj ∘ sepSeq) *c (realCProj ∘ invSeq)) realCOneT ⟫
       eqCongTerm (binComp realCMul u _ _ ⟫ binCong realCMul
         (Protop.Proof.ass realCProj sepSeq u ⟫ Proof.compCongR realCProj pSeq)
         (Protop.Proof.ass realCProj invSeq u))
         (realCOneSubst u))
      (validSubst u invSeqMulOne)
  let hBody : Valid (((Mor.fst *c Mor.snd) =ₜ realCOneT) ∘ Mor.pair (realCProj ∘ sC) y) :=
    validCong
      (Protop.Proof.sym (eqSubstMap (Mor.pair (realCProj ∘ sC) y) (Mor.fst *c Mor.snd) realCOneT ⟫
        eqCongTerm (binComp realCMul (Mor.pair (realCProj ∘ sC) y) Mor.fst Mor.snd ⟫
          binCong realCMul (Protop.Proof.pair1 (realCProj ∘ sC) y) (Protop.Proof.pair2 (realCProj ∘ sC) y))
          (realCOneSubst (Mor.pair (realCProj ∘ sC) y))))
      hMulOne
  validCong
    (Proof.compCongR realCInvExistsPred (Protop.Proof.sym (Protop.Proof.ass realCProj s inc)) ⟫
     Protop.Proof.sym (Protop.Proof.ass realCInvExistsPred (realCProj ∘ s) inc))
    (existsIntroValidAt (realCProj ∘ sC) y hBody)

private theorem sepToInvExists_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {k : Γ ⟶ Ob.nat}
    {hSep : θ ⊢ₜ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s k))}
    (hs : s.isPure = Bool.true) (hk : k.isPure = Bool.true) (hhSep : hSep.isPure = Bool.true) :
    (sepToInvExists s k hSep).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := sepDefs_isPure
  have ⟨_, _, _⟩ := @ratThreePow2Inv_helpers_isPure
  have _ := invSeq_isPure; have _ := invSeqMulOne_isPure; have _ := realCInvExistsPred_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @realCOneSubst_isPure; have _ := @existsIntroValidAt_isPure
  have _ := realCProj_isPure; have _ := realCMul_isPure; have _ := realCOneUniv_isPure
  have _ := cauchySeq_isPure; have _ := ratAbs_isPure; have _ := ratLtOp_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  prove_pure

private def realCInvDomEx : Valid (isRealCUnit ⇒ₜ realCInvExistsPred) :=
  Protop.Proof.delayFalse (fun () =>
    let z : CauchySeq ⟶ CauchySeq := realCOfRatSeqMor ∘ ratZeroT
    let stepSeq : Valid ((isRealCUnit ⇒ₜ realCInvExistsPred) ∘ realCProj) :=
      let s₀ := Mor.id (X := CauchySeq)
      let θ := isRealCUnit ∘ realCProj
      let eqUnit : θ ≅ ((cauchyLtRel ∘ Mor.pair s₀ z) ∨ₜ (cauchyLtRel ∘ Mor.pair z s₀)) :=
        realCApartSubst realCProj Mor.id realCZeroT ⟫
        realCApartCong (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj))
          (realCZeroSubst realCProj ⟫ realCZero_eq_ofRat ⟫ realCOfRatAsProj ratZeroT) ⟫
        orCong (realCLtProj_cong s₀ z) (realCLtProj_cong z s₀)
      let hUnit : θ ⊢ₜ ((cauchyLtRel ∘ Mor.pair s₀ z) ∨ₜ (cauchyLtRel ∘ Mor.pair z s₀)) :=
        entailsCong (Protop.Proof.refl θ) eqUnit (entailsRefl θ)
      let hBody : θ ⊢ₜ (realCInvExistsPred ∘ realCProj) :=
        orElimCtx hUnit
          (cauchyLtRelElim (andElim2 _ _)
            (let C := ((θ ∧ₜ (cauchyLtRel ∘ Mor.pair s₀ z)) ∘ Mor.fst) ∧ₜ
                ((cauchyAt (s₀ ∘ Mor.fst) Mor.snd +ᵣ ratThreePow2Inv Mor.snd) <ᵣ cauchyAt (z ∘ Mor.fst) Mor.snd)
             let s₁ := s₀ ∘ Mor.fst (Y := Ob.nat); let k : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
             let eqZ : cauchyAt (z ∘ Mor.fst) k ≅ ratZeroT :=
               cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫
                 Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)) (Protop.Proof.refl k) ⟫
               realCOfRatSeqAt_cong ratZeroT k
             let hLt0 : C ⊢ₜ ((cauchyAt s₁ k +ᵣ ratThreePow2Inv k) <ᵣ ratZeroT) :=
               predCong (ratLtCong (Protop.Proof.refl _) eqZ) (andElim2 _ _)
             let hNegGt : C ⊢ₜ (ratThreePow2Inv k <ᵣ ratNegT (cauchyAt s₁ k)) :=
               predCong (ratLtCong
                 (ratPoly2 (cauchyAt s₁ k) (ratThreePow2Inv k)
                   (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 0))) (.atom 1) rfl)
                 (ratPoly1 (cauchyAt s₁ k) (.add .zero (.neg (.atom 0))) (.neg (.atom 0)) rfl))
                 (ratAddLtMonoL hLt0 (ratNegT (cauchyAt s₁ k)))
             let hSep : C ⊢ₜ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s₁ k)) :=
               ratLtOfLtOfLe hNegGt (andElim2Ctx (ratAbsBound C (cauchyAt s₁ k)))
             entailsCong (Protop.Proof.refl C)
               (Proof.compCongR realCInvExistsPred (Proof.compCongR realCProj (Protop.Proof.leftId (Mor.fst (X := CauchySeq) (Y := Ob.nat)))) ⟫
                Protop.Proof.sym (Protop.Proof.ass realCInvExistsPred realCProj Mor.fst))
               (sepToInvExists s₁ k hSep)))
          (cauchyLtRelElim (andElim2 _ _)
            (let C := ((θ ∧ₜ (cauchyLtRel ∘ Mor.pair z s₀)) ∘ Mor.fst) ∧ₜ
                ((cauchyAt (z ∘ Mor.fst) Mor.snd +ᵣ ratThreePow2Inv Mor.snd) <ᵣ cauchyAt (s₀ ∘ Mor.fst) Mor.snd)
             let s₁ := s₀ ∘ Mor.fst (Y := Ob.nat); let k : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
             let eqZ : cauchyAt (z ∘ Mor.fst) k ≅ ratZeroT :=
               cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor ratZeroT Mor.fst ⟫
                 Proof.compCongR realCOfRatSeqMor (ratZeroSubst Mor.fst)) (Protop.Proof.refl k) ⟫
               realCOfRatSeqAt_cong ratZeroT k
             let hPosGt : C ⊢ₜ (ratThreePow2Inv k <ᵣ cauchyAt s₁ k) :=
               predCong (ratLtCong (binCong ratAdd eqZ (Protop.Proof.refl _) ⟫ rAddZeroL_cong ratRingOps _)
                 (Protop.Proof.refl _)) (andElim2 _ _)
             let hSep : C ⊢ₜ (ratThreePow2Inv k <ᵣ ratAbsT (cauchyAt s₁ k)) :=
               ratLtOfLtOfLe hPosGt (andElim1Ctx (ratAbsBound C (cauchyAt s₁ k)))
             entailsCong (Protop.Proof.refl C)
               (Proof.compCongR realCInvExistsPred (Proof.compCongR realCProj (Protop.Proof.leftId (Mor.fst (X := CauchySeq) (Y := Ob.nat)))) ⟫
                Protop.Proof.sym (Protop.Proof.ass realCInvExistsPred realCProj Mor.fst))
               (sepToInvExists s₁ k hSep)))
      validCong (Protop.Proof.sym (impSubst realCProj isRealCUnit realCInvExistsPred)) (impIntroValid hBody)
    quotInd cauchyEquiv (isRealCUnit ⇒ₜ realCInvExistsPred) stepSeq)
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem realCInvDomEx_isPure : realCInvDomEx.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have ⟨_, _⟩ := @realCZeroOne_ofRat_isPure
  have _ := realCInvExistsPred_isPure; have ⟨_, _, _⟩ := @ratThreePow2Inv_helpers_isPure
  have _ := @realCApartSubst_isPure; have _ := @realCApartCong_isPure; have _ := @realCZeroSubst_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCLtProj_cong_isPure; have _ := @cauchyLtRelElim_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratZeroSubst_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAbsBound_isPure
  have _ := @rAddZeroL_cong_isPure; have _ := @sepToInvExists_isPure; have _ := @quotInd_isPure
  have _ := @predCong_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := cauchyEquiv_isPure; have _ := cauchySeq_isPure; have _ := realCProj_isPure; have _ := realCLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOfRatSeqMor_isPure; have _ := realCOfRatMor_isPure
  have _ := ratZeroUniv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratAbs_isPure
  have _ := ratLtOp_isPure; have _ := ratPow2Inv_isPure; have _ := cauchyLtRel_isPure
  dsimp only [realCInvDomEx]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def realCInvEx : Valid (existsₜ (Γ := RealCUnit) (X := ℝ_C) realCInvRel) :=
  Protop.Proof.delayFalse (fun () =>
    let eqEx : (realCInvExistsPred ∘ realCUnitInc) ≅ existsₜ realCInvRel :=
      existsSubst realCUnitInc _ ⟫ existsCong
        (eqSubstMap (realCUnitInc ×ₘ Mor.id) (Mor.fst *c Mor.snd) realCOneT ⟫
         eqCongTerm (binComp realCMul (realCUnitInc ×ₘ Mor.id) Mor.fst Mor.snd ⟫
           binCong realCMul (Proof.fstProdMap realCUnitInc Mor.id) (Proof.sndProdMap realCUnitInc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
           (realCOneSubst (realCUnitInc ×ₘ Mor.id)))
    validOfTtEntails (entailsCong (Protop.Proof.refl _) eqEx
      (impElim (entailsOfValid (tt (Γ := RealCUnit))
        (validCong (impSubst realCUnitInc isRealCUnit realCInvExistsPred) (validSubst realCUnitInc realCInvDomEx)))
        (entailsOfValid (tt (Γ := RealCUnit)) (compIncValid isRealCUnit)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (impElim_extEq _ _)))

private theorem realCInvEx_isPure : realCInvEx.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure
  have _ := realCInvRel_isPure; have _ := realCInvExistsPred_isPure; have _ := realCInvDomEx_isPure
  have _ := @realCOneSubst_isPure; have _ := @validOfTtEntails_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure; have _ := realCOb_isPure
  dsimp only [realCInvEx]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCInv : RealCUnit ⟶ ℝ_C := Mor.delayOther (fun () =>
  the realCInvRel realCInvEx realCInvUniq)
  (by dsimp only; exact the_shape _ _ _)

theorem realCInv_isPure : realCInv.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCInvRel_isPure
  have _ := realCInvEx_isPure; have _ := realCInvUniq_isPure; have _ := @the_isPure
  prove_pure

def realCInvSpec : Valid ((realCUnitInc *c realCInv) =ₜ realCOneT) :=
  let hS := theSpec realCInvRel realCInvEx realCInvUniq
  let σ := Mor.pair (Mor.id (X := RealCUnit)) realCInv
  let eqRel : (realCInvRel ∘ σ) ≅ ((realCUnitInc *c realCInv) =ₜ realCOneT) :=
    eqSubstMap σ ((realCUnitInc ∘ Mor.fst) *c Mor.snd) realCOneT ⟫
    eqCongTerm (binComp realCMul σ _ _ ⟫ binCong realCMul (Protop.Proof.ass realCUnitInc Mor.fst σ ⟫ Proof.compCongR realCUnitInc (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId realCUnitInc) (Protop.Proof.pair2 _ _))
      (realCOneSubst σ)
  validCong eqRel hS

theorem realCInvSpec_isPure : realCInvSpec.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCInvRel_isPure
  have _ := realCInvEx_isPure; have _ := realCInvUniq_isPure; have _ := @theSpec_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure
  prove_pure

private def realCUnitLift {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) : Γ ⟶ RealCUnit :=
  compLift isRealCUnit x
    (validCong (Protop.Proof.sym (realCApartSubst x Mor.id realCZeroT ⟫
      realCApartCong (Protop.Proof.leftId x) (realCZeroSubst x))) h)

def realCInvT {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) : Γ ⟶ ℝ_C :=
  realCInv ∘ realCUnitLift x h

theorem realCInvT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realCInvT x h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCInv_isPure
  have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure
  prove_pure

def realCMulInvR {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    θ ⊢ₜ ((x *c realCInvT x h) =ₜ realCOneT) :=
  let u := realCUnitLift x h
  let hS := validCong
    (eqSubstMap u (realCUnitInc *c realCInv) realCOneT ⟫
     eqCongTerm (binComp realCMul u realCUnitInc realCInv ⟫
       binCong realCMul (compLiftComm isRealCUnit x _) (Protop.Proof.refl (realCInv ∘ u)))
       (realCOneSubst u))
    (validSubst u realCInvSpec)
  entailsOfValid θ hS

def realCMulInvL {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    θ ⊢ₜ ((realCInvT x h *c x) =ₜ realCOneT) :=
  eqTrans (entailsOfValid θ (eqOfProof (rMulComm_cong realCRingOps (realCInvT x h) x))) (realCMulInvR θ x h)

def realCInvRelUnique {Γ : Ob} {θ : Pred Γ} {a b₁ b₂ : Γ ⟶ ℝ_C}
    (h1 : θ ⊢ₜ ((a *c b₁) =ₜ realCOneT)) (h2 : θ ⊢ₜ ((a *c b₂) =ₜ realCOneT)) :
    θ ⊢ₜ (b₁ =ₜ b₂) :=
  let hStep1 := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (rMulOneR_cong realCRingOps b₁))))
    (eqBinCong realCMul (eqReflEntails θ b₁) (eqSymm h2))
  let pAssoc := realCPoly3 a b₁ b₂
    (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hStep2 := eqTrans hStep1 (entailsOfValid θ (eqOfProof pAssoc))
  let hStep3 := eqTrans hStep2 (eqBinCong realCMul h1 (eqReflEntails θ b₂))
  eqTrans hStep3 (entailsOfValid θ (eqOfProof (rMulOneL_cong realCRingOps b₂)))

def realCInvUnique {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (ha : Valid (a #c realCZeroT)) (h : θ ⊢ₜ ((a *c b) =ₜ realCOneT)) :
    θ ⊢ₜ (b =ₜ realCInvT a ha) :=
  realCInvRelUnique h (realCMulInvR θ a ha)

theorem realCMulInv_helpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)},
      θ.isPure = Bool.true → x.isPure = Bool.true → h.isPure = Bool.true →
      (realCMulInvR θ x h).isPure = Bool.true ∧ (realCMulInvL θ x h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {ha : Valid (a #c realCZeroT)} {h : θ ⊢ₜ ((a *c b) =ₜ realCOneT)},
      a.isPure = Bool.true → b.isPure = Bool.true → ha.isPure = Bool.true → h.isPure = Bool.true →
      (realCInvUnique ha h).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := realCUnitDefs_isPure; have _ := realCInv_isPure; have _ := realCInvSpec_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realCPoly3_isPure; have _ := realCRingOps_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ x h hθ hx hh; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b ha h haP hbP hha hh; prove_pure

def cauchyToDedekindInv {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    (cauchyToDedekind ∘ realCInvT x h) ≅
    realDInvT (cauchyToDedekind ∘ x) (validOfTtEntails (iffValidBwd (cauchyToDedekindApartZero x) (entailsOfValid tt h))) :=
  let hd := validOfTtEntails (iffValidBwd (cauchyToDedekindApartZero x) (entailsOfValid tt h))
  let θ := tt (Γ := Γ)
  let hProd : θ ⊢ₜ (((cauchyToDedekind ∘ x) *d (cauchyToDedekind ∘ realCInvT x h)) =ₜ realDOneT) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (Protop.Proof.sym (cauchyToDedekindMul x (realCInvT x h)))))
      (eqTrans (eqCong cauchyToDedekind (realCMulInvR θ x h)) (entailsOfValid θ (eqOfProof cauchyToDedekindOne)))
  proofOfEq (validOfTtEntails (realDInvUnique hd hProd))

theorem cauchyToDedekindInv_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (cauchyToDedekindInv x h).isPure = Bool.true := by
  have ⟨_, _, _⟩ := cauchyToDedekindZeroOneApart_isPure
  have _ := @realCInvT_isPure; have ⟨_, _⟩ := @realCMulInv_helpers_isPure; have ⟨_, _⟩ := @realDMulInv_helpers_isPure
  have _ := @cauchyToDedekindMul_isPure; have _ := @iffValidBwd_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure; have _ := realDMul_isPure; have _ := realDOneUniv_isPure
  prove_pure

def realCInvApart {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    Valid (realCInvT x h #c realCZeroT) :=
  let hd := validOfTtEntails (iffValidBwd (cauchyToDedekindApartZero x) (entailsOfValid tt h))
  let hdInv := realDInvApart (cauchyToDedekind ∘ x) hd
  let hdInvC := validCong (realDApartCong (Protop.Proof.sym (cauchyToDedekindInv x h)) (Protop.Proof.refl _)) hdInv
  validOfTtEntails (iffValidFwd (cauchyToDedekindApartZero (realCInvT x h)) (entailsOfValid tt hdInvC))

def realCInvNeg {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) (hNeg : Valid (realCNegT x #c realCZeroT)) :
    Valid (realCInvT (realCNegT x) hNeg =ₜ realCNegT (realCInvT x h)) :=
  let θ := tt (Γ := Γ)
  let hProd : θ ⊢ₜ ((realCNegT x *c realCNegT (realCInvT x h)) =ₜ realCOneT) :=
    eqTrans (entailsOfValid θ (eqOfProof (realCPoly2 x (realCInvT x h)
      (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 0) (.atom 1)) rfl)))
      (realCMulInvR θ x h)
  validOfTtEntails (eqSymm (realCInvUnique hNeg hProd))

def realCInvInv {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    Valid (realCInvT (realCInvT x h) (realCInvApart x h) =ₜ x) :=
  let θ := tt (Γ := Γ)
  validOfTtEntails (eqSymm (realCInvUnique (realCInvApart x h) (realCMulInvL θ x h)))

theorem realCInvLaws_isPure :
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)},
      x.isPure = Bool.true → h.isPure = Bool.true → (realCInvApart x h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)} {hNeg : Valid (realCNegT x #c realCZeroT)},
      x.isPure = Bool.true → h.isPure = Bool.true → hNeg.isPure = Bool.true →
      (realCInvNeg x h hNeg).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {h : Valid (x #c realCZeroT)},
      x.isPure = Bool.true → h.isPure = Bool.true → (realCInvInv x h).isPure = Bool.true) := by
  have ⟨_, _, _⟩ := cauchyToDedekindZeroOneApart_isPure
  have _ := @cauchyToDedekindInv_isPure; have _ := @realDInvApart_isPure
  have ⟨_, _⟩ := @realCMulInv_helpers_isPure; have _ := @realCInvT_isPure
  have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure
  have _ := @realDApartCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDLtOp_isPure; have _ := realDZeroUniv_isPure
  have _ := realCNeg_isPure; have _ := realCMul_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure; have _ := realCZeroUniv_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ x h hx hh; prove_pure
  · intro Γ x h hNeg hx hh hhNeg; prove_pure
  · intro Γ x h hx hh; prove_pure

-- ============================================================
-- 4. Prefix-Max Modulus Reindexing & Arbitrary-Modulus Completeness
-- ============================================================

-- 4A. Natural modulus space, max, and linear-time prefix-max `modMonotone`

def NatMod : Ob := Ob.nat ^ₜ Ob.nat

theorem natMod_isPure : NatMod.isPure = Bool.true := by prove_pure

def modAt {Γ : Ob} (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  Mor.eval ∘ Mor.pair M n

theorem modAt_isPure {Γ : Ob} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat}
    (hM : M.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (modAt M n).isPure = Bool.true := by
  prove_pure

def modAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    (modAt M n ∘ σ) ≅ modAt (M ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair M n) σ ⟫ Proof.compCongR Mor.eval (Protop.Proof.pairComp M n σ)

def modAtCong {Γ : Ob} {M₁ M₂ : Γ ⟶ NatMod} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hM : M₁ ≅ M₂) (hn : n₁ ≅ n₂) : modAt M₁ n₁ ≅ modAt M₂ n₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hM hn)

theorem modAtHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → M.isPure = Bool.true → n.isPure = Bool.true →
      (modAtSubst σ M n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {M₁ M₂ : Γ ⟶ NatMod} {n₁ n₂ : Γ ⟶ Ob.nat} {hM : M₁ ≅ M₂} {hn : n₁ ≅ n₂},
      hM.isPure = Bool.true → hn.isPure = Bool.true → (modAtCong hM hn).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Δ Γ σ M n hσ hM hn; prove_pure
  · intro Γ M₁ M₂ n₁ n₂ hM hn hhM hhn; prove_pure

def natMaxT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  a +ₙ (b -ₙ a)

theorem natMaxT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natMaxT a b).isPure = Bool.true := by
  prove_pure

def natMaxSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    (natMaxT a b ∘ σ) ≅ natMaxT (a ∘ σ) (b ∘ σ) :=
  binComp add σ a (b -ₙ a) ⟫ binCong add (Protop.Proof.refl (a ∘ σ)) (binComp monus σ b a)

def natMaxCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    natMaxT a₁ b₁ ≅ natMaxT a₂ b₂ :=
  binCong add ha (binCong monus hb ha)

theorem natMaxHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → a.isPure = Bool.true → b.isPure = Bool.true →
      (natMaxSubst σ a b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat} {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂},
      ha.isPure = Bool.true → hb.isPure = Bool.true → (natMaxCong ha hb).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Δ Γ σ a b hσ ha hb; prove_pure
  · intro Γ a₁ a₂ b₁ b₂ ha hb hha hhb; prove_pure

private def natLeEqCongL {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat}
    (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (h : θ ⊢ₜ (a₁ ≤ₙ b)) : θ ⊢ₜ (a₂ ≤ₙ b) :=
  eqTrans (eqBinCong monus (eqSymm ha) (eqReflEntails θ b)) h

private def natLeEqCongR {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ Ob.nat) {b₁ b₂ : Γ ⟶ Ob.nat}
    (hb : θ ⊢ₜ (b₁ =ₜ b₂)) (h : θ ⊢ₜ (a ≤ₙ b₁)) : θ ⊢ₜ (a ≤ₙ b₂) :=
  eqTrans (eqBinCong monus (eqReflEntails θ a) (eqSymm hb)) h

private theorem natLeEqCong_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b : Γ ⟶ Ob.nat} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {h : θ ⊢ₜ (a₁ ≤ₙ b)},
      ha.isPure = Bool.true → h.isPure = Bool.true → (natLeEqCongL ha h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ Ob.nat) {b₁ b₂ : Γ ⟶ Ob.nat} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (a ≤ₙ b₁)},
      a.isPure = Bool.true → hb.isPure = Bool.true → h.isPure = Bool.true → (natLeEqCongR a hb h).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Γ θ a₁ a₂ b ha h hha hh; prove_pure
  · intro Γ θ a b₁ b₂ hb h ha hhb hh; prove_pure

def natLeMaxL {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (a ≤ₙ natMaxT a b) :=
  natLeAddR θ a (b -ₙ a)

def natLeMaxR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (b ≤ₙ natMaxT a b) :=
  orElimCtx (entailsOfValid θ (natLeTotality a b))
    (natLeEqCongR b (eqSymm (natAddSubOfLe (andElim2 _ _))) (natLeRefl _ b))
    (natLeTrans (andElim2 _ _) (natLeAddR _ a (b -ₙ a)))

def natMaxLeIntro {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat}
    (ha : θ ⊢ₜ (a ≤ₙ c)) (hb : θ ⊢ₜ (b ≤ₙ c)) :
    θ ⊢ₜ (natMaxT a b ≤ₙ c) :=
  orElimCtx (entailsOfValid θ (natLeTotality a b))
    (natLeEqCongL (eqSymm (natAddSubOfLe (andElim2 _ _))) (entailsTrans (andElim1 _ _) hb))
    (let hSubZ : (θ ∧ₜ (b ≤ₙ a)) ⊢ₜ ((b -ₙ a) =ₜ natZeroT) := andElim2 _ _
     let hEqA : (θ ∧ₜ (b ≤ₙ a)) ⊢ₜ (natMaxT a b =ₜ a) :=
       eqTrans (eqBinCong add (eqReflEntails _ a) hSubZ) (entailsOfValid _ (eqOfProof (addZeroR_cong a)))
     natLeEqCongL (eqSymm hEqA) (entailsTrans (andElim1 _ _) ha))

theorem natMaxOrder_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → a.isPure = Bool.true → b.isPure = Bool.true →
      (natLeMaxL θ a b).isPure = Bool.true ∧ (natLeMaxR θ a b).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ Ob.nat} {ha : θ ⊢ₜ (a ≤ₙ c)} {hb : θ ⊢ₜ (b ≤ₙ c)},
      ha.isPure = Bool.true → hb.isPure = Bool.true → (natMaxLeIntro ha hb).isPure = Bool.true) := by
  have _ := @natLeAddR_isPure; have _ := @natLeTotality_isPure; have _ := @natAddSubOfLe_isPure
  have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure; have _ := @addZeroR_cong_isPure
  have ⟨_, _⟩ := @natLeEqCong_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ a b hθ ha hb; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ a b c ha hb hha hhb; prove_pure

private abbrev ModStateOb : Ob := (Ob.nat ×ₜ Ob.nat) ^ₜ NatMod

private def modBase : Ob.top ⟶ ModStateOb :=
  Mor.curry (Mor.pair (natZeroT (Γ := Ob.top ×ₜ NatMod)) (modAt Mor.snd natZeroT))

private def modAdvance : (NatMod ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ (Ob.nat ×ₜ Ob.nat) :=
  let M := Mor.fst (X := NatMod) (Y := Ob.nat ×ₜ Ob.nat)
  let k := Mor.fst ∘ (Mor.snd (X := NatMod) (Y := Ob.nat ×ₜ Ob.nat))
  let v := Mor.snd ∘ (Mor.snd (X := NatMod) (Y := Ob.nat ×ₜ Ob.nat))
  Mor.pair (natSucT k) (natMaxT v (modAt M (natSucT k)))

private def modStep : ModStateOb ⟶ ModStateOb :=
  Mor.curry (modAdvance ∘ Mor.pair (Mor.snd (X := ModStateOb) (Y := NatMod)) Mor.eval)

private def prefixMaxPairRaw : Ob.nat ⟶ ModStateOb :=
  Mor.natRec modBase modStep

private def prefixMaxPair {Γ : Ob} (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) : Γ ⟶ (Ob.nat ×ₜ Ob.nat) :=
  Mor.eval ∘ Mor.pair (prefixMaxPairRaw ∘ n) M

private theorem prefixMaxDefs_isPure :
    modBase.isPure = Bool.true ∧ modAdvance.isPure = Bool.true ∧
    modStep.isPure = Bool.true ∧ prefixMaxPairRaw.isPure = Bool.true := by
  have _ := @natMaxT_isPure; have _ := @modAt_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private def prefixMaxPairSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    (prefixMaxPair M n ∘ σ) ≅ prefixMaxPair (M ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair (prefixMaxPairRaw ∘ n) M) σ ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (prefixMaxPairRaw ∘ n) M σ ⟫
     Protop.Proof.pairCong (Protop.Proof.ass prefixMaxPairRaw n σ) (Protop.Proof.refl (M ∘ σ)))

private def prefixMaxPairCong {Γ : Ob} {M₁ M₂ : Γ ⟶ NatMod} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hM : M₁ ≅ M₂) (hn : n₁ ≅ n₂) : prefixMaxPair M₁ n₁ ≅ prefixMaxPair M₂ n₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong (Proof.compCongR prefixMaxPairRaw hn) hM)

private def prefixMaxPairZero_cong {Γ : Ob} (M : Γ ⟶ NatMod) :
    prefixMaxPair M natZeroT ≅ Mor.pair natZeroT (modAt M natZeroT) :=
  let eqRaw : (prefixMaxPairRaw ∘ natZeroT (Γ := Γ)) ≅ (modBase ∘ Mor.bang Γ) :=
    Protop.Proof.sym (Protop.Proof.ass prefixMaxPairRaw Mor.zero (Mor.bang Γ)) ⟫
    Proof.compCongL (Protop.Proof.recZ modBase modStep) (Mor.bang Γ)
  let σ := Mor.pair (Mor.bang Γ) M
  let pBang : (natZeroT (Γ := Ob.top ×ₜ NatMod) ∘ σ) ≅ natZeroT :=
    Protop.Proof.ass Mor.zero (Mor.bang (Ob.top ×ₜ NatMod)) σ ⟫ Proof.compCongR Mor.zero (Proof.bangComp σ)
  let pMod : (modAt (Mor.snd (X := Ob.top) (Y := NatMod)) natZeroT ∘ σ) ≅ modAt M natZeroT :=
    modAtSubst σ Mor.snd natZeroT ⟫ modAtCong (Protop.Proof.pair2 (Mor.bang Γ) M) pBang
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqRaw (Protop.Proof.refl M)) ⟫
  Protop.Proof.betaExp (Mor.pair (natZeroT (Γ := Ob.top ×ₜ NatMod)) (modAt Mor.snd natZeroT)) (Mor.bang Γ) M ⟫
  Protop.Proof.pairComp (natZeroT (Γ := Ob.top ×ₜ NatMod)) (modAt Mor.snd natZeroT) σ ⟫
  Protop.Proof.pairCong pBang pMod

private def prefixMaxPairSuc_cong {Γ : Ob} (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    prefixMaxPair M (natSucT n) ≅
    Mor.pair (natSucT (Mor.fst ∘ prefixMaxPair M n))
      (natMaxT (Mor.snd ∘ prefixMaxPair M n) (modAt M (natSucT (Mor.fst ∘ prefixMaxPair M n)))) :=
  let eqRaw : (prefixMaxPairRaw ∘ natSucT n) ≅ (modStep ∘ (prefixMaxPairRaw ∘ n)) :=
    Protop.Proof.sym (Protop.Proof.ass prefixMaxPairRaw Mor.suc n) ⟫
    Proof.compCongL (Protop.Proof.recS modBase modStep) n ⟫
    Protop.Proof.ass modStep prefixMaxPairRaw n
  let τ := Mor.pair (prefixMaxPairRaw ∘ n) M
  let pEval : (Mor.eval ∘ τ) ≅ prefixMaxPair M n := Protop.Proof.refl (prefixMaxPair M n)
  let pPair : (Mor.pair (Mor.snd (X := ModStateOb) (Y := NatMod)) Mor.eval ∘ τ) ≅ Mor.pair M (prefixMaxPair M n) :=
    Protop.Proof.pairComp (Mor.snd (X := ModStateOb) (Y := NatMod)) Mor.eval τ ⟫
    Protop.Proof.pairCong (Protop.Proof.pair2 (prefixMaxPairRaw ∘ n) M) pEval
  let ρ := Mor.pair M (prefixMaxPair M n)
  let pK : ((Mor.fst ∘ Mor.snd) ∘ ρ) ≅ (Mor.fst ∘ prefixMaxPair M n) :=
    Protop.Proof.ass Mor.fst Mor.snd ρ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 M (prefixMaxPair M n))
  let pV : ((Mor.snd ∘ Mor.snd) ∘ ρ) ≅ (Mor.snd ∘ prefixMaxPair M n) :=
    Protop.Proof.ass Mor.snd Mor.snd ρ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 M (prefixMaxPair M n))
  let pM : (Mor.fst (X := NatMod) (Y := Ob.nat ×ₜ Ob.nat) ∘ ρ) ≅ M := Protop.Proof.pair1 M (prefixMaxPair M n)
  let pSuc : (natSucT (Mor.fst ∘ Mor.snd) ∘ ρ) ≅ natSucT (Mor.fst ∘ prefixMaxPair M n) :=
    Protop.Proof.ass Mor.suc (Mor.fst ∘ Mor.snd) ρ ⟫ Proof.compCongR Mor.suc pK
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqRaw (Protop.Proof.refl M)) ⟫
  Protop.Proof.betaExp (modAdvance ∘ Mor.pair (Mor.snd (X := ModStateOb) (Y := NatMod)) Mor.eval) (prefixMaxPairRaw ∘ n) M ⟫
  Protop.Proof.ass modAdvance (Mor.pair (Mor.snd (X := ModStateOb) (Y := NatMod)) Mor.eval) τ ⟫
  Proof.compCongR modAdvance pPair ⟫
  Protop.Proof.pairComp (natSucT (Mor.fst ∘ Mor.snd)) _ ρ ⟫
  Protop.Proof.pairCong pSuc
    (natMaxSubst ρ (Mor.snd ∘ Mor.snd) (modAt Mor.fst (natSucT (Mor.fst ∘ Mor.snd))) ⟫
     natMaxCong pV (modAtSubst ρ Mor.fst (natSucT (Mor.fst ∘ Mor.snd)) ⟫ modAtCong pM pSuc))

private theorem prefixMaxPairHelpers_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → M.isPure = Bool.true → n.isPure = Bool.true →
      (prefixMaxPairSubst σ M n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {M₁ M₂ : Γ ⟶ NatMod} {n₁ n₂ : Γ ⟶ Ob.nat} {hM : M₁ ≅ M₂} {hn : n₁ ≅ n₂},
      hM.isPure = Bool.true → hn.isPure = Bool.true → (prefixMaxPairCong hM hn).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {M : Γ ⟶ NatMod}, M.isPure = Bool.true → (prefixMaxPairZero_cong M).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat},
      M.isPure = Bool.true → n.isPure = Bool.true → (prefixMaxPairSuc_cong M n).isPure = Bool.true) := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure; have ⟨_, _⟩ := @natMaxHelpers_isPure
  have _ := @modAt_isPure; have _ := @natMaxT_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Δ Γ σ M n hσ hM hn; prove_pure
  · intro Γ M₁ M₂ n₁ n₂ hM hn hhM hhn; prove_pure
  · intro Γ M hM; prove_pure
  · intro Γ M n hM hn; prove_pure

private def prefixMaxFstIdUniv :
    Valid ((Mor.fst ∘ prefixMaxPair (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd) =ₜ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let φ : Pred (NatMod ×ₜ Ob.nat) := (Mor.fst ∘ prefixMaxPair Mor.fst Mor.snd) =ₜ Mor.snd
    let σ₀ := Mor.pair (Mor.id (X := NatMod)) (natZeroT (Γ := NatMod))
    let eqZ : (φ ∘ σ₀) ≅ ((Mor.fst ∘ prefixMaxPair Mor.id natZeroT) =ₜ natZeroT) :=
      eqSubstMap σ₀ _ _ ⟫ eqCongTerm
        (Protop.Proof.ass Mor.fst (prefixMaxPair Mor.fst Mor.snd) σ₀ ⟫ Proof.compCongR Mor.fst
          (prefixMaxPairSubst σ₀ Mor.fst Mor.snd ⟫
           prefixMaxPairCong (Protop.Proof.pair1 Mor.id natZeroT) (Protop.Proof.pair2 Mor.id natZeroT)))
        (Protop.Proof.pair2 Mor.id natZeroT)
    let hZero : Valid (φ ∘ σ₀) :=
      validCong (Protop.Proof.sym eqZ)
        (eqOfProof (Proof.compCongR Mor.fst (prefixMaxPairZero_cong Mor.id) ⟫
          Protop.Proof.pair1 natZeroT (modAt Mor.id natZeroT)))
    let m := Mor.id (X := NatMod) ×ₘ Mor.suc
    let hStep : φ ⊢ₜ (φ ∘ m) :=
      let C := φ
      let M₁ := Mor.fst (X := NatMod) (Y := Ob.nat)
      let n₁ := Mor.snd (X := NatMod) (Y := Ob.nat)
      let hIH : C ⊢ₜ ((Mor.fst ∘ prefixMaxPair M₁ n₁) =ₜ n₁) := entailsRefl C
      let hSucEq : C ⊢ₜ ((Mor.fst ∘ prefixMaxPair M₁ (natSucT n₁)) =ₜ natSucT n₁) :=
        eqTrans
          (entailsOfValid C (eqOfProof (Proof.compCongR Mor.fst (prefixMaxPairSuc_cong M₁ n₁) ⟫
            Protop.Proof.pair1 _ _)))
          (eqCong Mor.suc hIH)
      let eqM : (φ ∘ m) ≅ ((Mor.fst ∘ prefixMaxPair M₁ (natSucT n₁)) =ₜ natSucT n₁) :=
        eqSubstMap m _ _ ⟫ eqCongTerm
          (Protop.Proof.ass Mor.fst (prefixMaxPair Mor.fst Mor.snd) m ⟫ Proof.compCongR Mor.fst
            (prefixMaxPairSubst m Mor.fst Mor.snd ⟫
             prefixMaxPairCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Proof.sndProdMap Mor.id Mor.suc)))
          (Proof.sndProdMap Mor.id Mor.suc)
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqM) hSucEq
    natIndValid hZero hStep)
  (by dsimp only [natIndValid]; exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))

private theorem prefixMaxFstIdUniv_isPure : prefixMaxFstIdUniv.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  have ⟨_, _, _, _⟩ := @prefixMaxPairHelpers_isPure
  have _ := @modAt_isPure; have _ := @natMaxT_isPure
  dsimp only [prefixMaxFstIdUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def prefixMaxFstId {Γ : Ob} (θ : Pred Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((Mor.fst ∘ prefixMaxPair M n) =ₜ n) :=
  let σ := Mor.pair M n
  let eqP : (((Mor.fst ∘ prefixMaxPair (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd) =ₜ Mor.snd) ∘ σ) ≅
      ((Mor.fst ∘ prefixMaxPair M n) =ₜ n) :=
    eqSubstMap σ _ _ ⟫ eqCongTerm
      (Protop.Proof.ass Mor.fst (prefixMaxPair Mor.fst Mor.snd) σ ⟫ Proof.compCongR Mor.fst
        (prefixMaxPairSubst σ Mor.fst Mor.snd ⟫ prefixMaxPairCong (Protop.Proof.pair1 M n) (Protop.Proof.pair2 M n)))
      (Protop.Proof.pair2 M n)
  entailsOfValid θ (validCong eqP (validSubst σ prefixMaxFstIdUniv))

private theorem prefixMaxFstId_isPure {Γ : Ob} {θ : Pred Γ} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hM : M.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (prefixMaxFstId θ M n).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  have ⟨_, _, _, _⟩ := @prefixMaxPairHelpers_isPure
  have _ := prefixMaxFstIdUniv_isPure
  prove_pure

def modMonotone : NatMod ⟶ NatMod :=
  Mor.curry (Mor.snd ∘ prefixMaxPair Mor.fst Mor.snd)

theorem modMonotone_isPure : modMonotone.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  prove_pure

private def modMonotoneEval_cong {Γ : Ob} (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    modAt (modMonotone ∘ M) n ≅ (Mor.snd ∘ prefixMaxPair M n) :=
  Protop.Proof.betaExp (Mor.snd ∘ prefixMaxPair (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd) M n ⟫
  Protop.Proof.ass Mor.snd (prefixMaxPair Mor.fst Mor.snd) (Mor.pair M n) ⟫
  Proof.compCongR Mor.snd
    (prefixMaxPairSubst (Mor.pair M n) Mor.fst Mor.snd ⟫
     prefixMaxPairCong (Protop.Proof.pair1 M n) (Protop.Proof.pair2 M n))

private theorem modMonotoneEval_cong_isPure {Γ : Ob} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat}
    (hM : M.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (modMonotoneEval_cong M n).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  have ⟨_, _, _, _⟩ := @prefixMaxPairHelpers_isPure
  have _ := modMonotone_isPure
  prove_pure

def modMonotoneZero_cong {Γ : Ob} (M : Γ ⟶ NatMod) :
    modAt (modMonotone ∘ M) natZeroT ≅ modAt M natZeroT :=
  modMonotoneEval_cong M natZeroT ⟫
  Proof.compCongR Mor.snd (prefixMaxPairZero_cong M) ⟫
  Protop.Proof.pair2 natZeroT (modAt M natZeroT)

def modMonotoneSuc_eq {Γ : Ob} (θ : Pred Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (modAt (modMonotone ∘ M) (natSucT n) =ₜ
          natMaxT (modAt (modMonotone ∘ M) n) (modAt M (natSucT n))) :=
  let hEvalSuc := entailsOfValid θ (eqOfProof (modMonotoneEval_cong M (natSucT n) ⟫
    Proof.compCongR Mor.snd (prefixMaxPairSuc_cong M n) ⟫ Protop.Proof.pair2 _ _))
  let hEvalN := entailsOfValid θ (eqOfProof (Protop.Proof.sym (modMonotoneEval_cong M n)))
  let hFst := eqCong Mor.suc (prefixMaxFstId θ M n)
  let hRhs := eqBinCong add hEvalN (eqBinCong monus (eqCong Mor.eval (eqPairIntro (eqReflEntails θ M) hFst)) hEvalN)
  eqTrans hEvalSuc hRhs

theorem modMonotoneRec_isPure :
    (∀ {Γ : Ob} {M : Γ ⟶ NatMod}, M.isPure = Bool.true → (modMonotoneZero_cong M).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → M.isPure = Bool.true → n.isPure = Bool.true →
      (modMonotoneSuc_eq θ M n).isPure = Bool.true) := by
  have ⟨_, _, _, _⟩ := prefixMaxDefs_isPure
  have ⟨_, _, _, _⟩ := @prefixMaxPairHelpers_isPure
  have _ := @modMonotoneEval_cong_isPure; have _ := @prefixMaxFstId_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @natMaxT_isPure
  refine ⟨?_, ?_⟩
  · intro Γ M hM; prove_pure
  · intro Γ θ M n hθ hM hn; prove_pure

private def modMonotoneGeUniv :
    Valid (modAt (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd ≤ₙ modAt (modMonotone ∘ Mor.fst) Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let φ : Pred (NatMod ×ₜ Ob.nat) := modAt Mor.fst Mor.snd ≤ₙ modAt (modMonotone ∘ Mor.fst) Mor.snd
    let σ₀ := Mor.pair (Mor.id (X := NatMod)) (natZeroT (Γ := NatMod))
    let pZero : (modAt (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd ∘ σ₀) ≅ modAt Mor.id natZeroT :=
      modAtSubst σ₀ Mor.fst Mor.snd ⟫ modAtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _)
    let pMonoZero : (modAt (modMonotone ∘ Mor.fst) Mor.snd ∘ σ₀) ≅ modAt (modMonotone ∘ Mor.id) natZeroT :=
      modAtSubst σ₀ _ _ ⟫ modAtCong (Protop.Proof.ass modMonotone Mor.fst σ₀ ⟫ Proof.compCongR modMonotone (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _)
    let eqZ : (φ ∘ σ₀) ≅ (modAt Mor.id natZeroT ≤ₙ modAt (modMonotone ∘ Mor.id) natZeroT) :=
      natLeSubst σ₀ _ _ ⟫ natLeCong pZero pMonoZero
    let hZero : Valid (φ ∘ σ₀) :=
      validCong (Protop.Proof.sym eqZ)
        (validCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (modMonotoneZero_cong Mor.id)))
          (validOfTtEntails (natLeRefl tt (modAt (Mor.id (X := NatMod)) natZeroT))))
    let m := Mor.id (X := NatMod) ×ₘ Mor.suc
    let hStep : φ ⊢ₜ (φ ∘ m) :=
      let C := φ
      let M₁ := Mor.fst (X := NatMod) (Y := Ob.nat)
      let n₁ := Mor.snd (X := NatMod) (Y := Ob.nat)
      let hGeMax := natLeMaxR C (modAt (modMonotone ∘ M₁) n₁) (modAt M₁ (natSucT n₁))
      let hSuc := natLeEqCongR (modAt M₁ (natSucT n₁)) (eqSymm (modMonotoneSuc_eq C M₁ n₁)) hGeMax
      let eqM : (φ ∘ m) ≅ (modAt M₁ (natSucT n₁) ≤ₙ modAt (modMonotone ∘ M₁) (natSucT n₁)) :=
        natLeSubst m _ _ ⟫ natLeCong
          (modAtSubst m Mor.fst Mor.snd ⟫ modAtCong (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) (Proof.sndProdMap Mor.id Mor.suc))
          (modAtSubst m _ _ ⟫ modAtCong (Protop.Proof.ass modMonotone Mor.fst m ⟫ Proof.compCongR modMonotone (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst))
            (Proof.sndProdMap Mor.id Mor.suc))
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqM) hSuc
    natIndValid hZero hStep)
  (by dsimp only [natIndValid]; exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))

private theorem modMonotoneGeUniv_isPure : modMonotoneGeUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @modMonotoneRec_isPure
  have ⟨_, _⟩ := @natMaxOrder_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @natMaxT_isPure
  have _ := @natLeRefl_isPure; have _ := @validOfTtEntails_isPure; have ⟨_, _⟩ := @natLeEqCong_isPure
  dsimp only [modMonotoneGeUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def modMonotoneGe {Γ : Ob} (θ : Pred Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (modAt M n ≤ₙ modAt (modMonotone ∘ M) n) :=
  let σ := Mor.pair M n
  let eqP : ((modAt (Mor.fst (X := NatMod) (Y := Ob.nat)) Mor.snd ≤ₙ modAt (modMonotone ∘ Mor.fst) Mor.snd) ∘ σ) ≅
      (modAt M n ≤ₙ modAt (modMonotone ∘ M) n) :=
    natLeSubst σ _ _ ⟫ natLeCong
      (modAtSubst σ Mor.fst Mor.snd ⟫ modAtCong (Protop.Proof.pair1 M n) (Protop.Proof.pair2 M n))
      (modAtSubst σ _ _ ⟫ modAtCong (Protop.Proof.ass modMonotone Mor.fst σ ⟫ Proof.compCongR modMonotone (Protop.Proof.pair1 M n)) (Protop.Proof.pair2 M n))
  entailsOfValid θ (validCong eqP (validSubst σ modMonotoneGeUniv))

def modMonotoneStep {Γ : Ob} (θ : Pred Γ) (M : Γ ⟶ NatMod) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (modAt (modMonotone ∘ M) n ≤ₙ modAt (modMonotone ∘ M) (natSucT n)) :=
  natLeEqCongR (modAt (modMonotone ∘ M) n) (eqSymm (modMonotoneSuc_eq θ M n))
    (natLeMaxL θ (modAt (modMonotone ∘ M) n) (modAt M (natSucT n)))

private def modMonotoneAddUniv :
    Valid (modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) ≤ₙ
           modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₀ := NatMod ×ₜ Ob.nat
    let φ : Pred (Γ₀ ×ₜ Ob.nat) :=
      modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) ≤ₙ
      modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)
    let M₀ := Mor.fst (X := NatMod) (Y := Ob.nat)
    let a₀ := Mor.snd (X := NatMod) (Y := Ob.nat)
    let σ₀ := Mor.pair (Mor.id (X := Γ₀)) (natZeroT (Γ := Γ₀))
    let pM0 : ((modMonotone ∘ (Mor.fst ∘ Mor.fst)) ∘ σ₀) ≅ (modMonotone ∘ M₀) :=
      Protop.Proof.ass modMonotone (Mor.fst ∘ Mor.fst) σ₀ ⟫ Proof.compCongR modMonotone
        (Protop.Proof.ass Mor.fst Mor.fst σ₀ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId Mor.fst)
    let pA0 : ((Mor.snd ∘ Mor.fst) ∘ σ₀) ≅ a₀ :=
      Protop.Proof.ass Mor.snd Mor.fst σ₀ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id natZeroT) ⟫ Protop.Proof.rightId Mor.snd
    let pSum0 : (((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ∘ σ₀) ≅ a₀ :=
      binComp add σ₀ _ _ ⟫ binCong add pA0 (Protop.Proof.pair2 Mor.id natZeroT) ⟫ addZeroR_cong a₀
    let eqZ : (φ ∘ σ₀) ≅ (modAt (modMonotone ∘ M₀) a₀ ≤ₙ modAt (modMonotone ∘ M₀) a₀) :=
      natLeSubst σ₀ _ _ ⟫ natLeCong (modAtSubst σ₀ _ _ ⟫ modAtCong pM0 pA0) (modAtSubst σ₀ _ _ ⟫ modAtCong pM0 pSum0)
    let hZero : Valid (φ ∘ σ₀) :=
      validCong (Protop.Proof.sym eqZ) (validOfTtEntails (natLeRefl tt (modAt (modMonotone ∘ M₀) a₀)))
    let m := Mor.id (X := Γ₀) ×ₘ Mor.suc
    let hStep : φ ⊢ₜ (φ ∘ m) :=
      let C := φ
      let M₂ := Mor.fst (X := NatMod) (Y := Ob.nat) ∘ Mor.fst (X := Γ₀) (Y := Ob.nat)
      let a₂ := Mor.snd (X := NatMod) (Y := Ob.nat) ∘ Mor.fst (X := Γ₀) (Y := Ob.nat)
      let d₂ : (Γ₀ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let hStep1 := modMonotoneStep C M₂ (a₂ +ₙ d₂)
      let hTrans := natLeTrans (entailsRefl C) hStep1
      let pM : ((modMonotone ∘ M₂) ∘ m) ≅ (modMonotone ∘ M₂) :=
        Protop.Proof.ass modMonotone M₂ m ⟫ Proof.compCongR modMonotone
          (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst))
      let pA : (a₂ ∘ m) ≅ a₂ :=
        Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst)
      let pD : (d₂ ∘ m) ≅ natSucT d₂ := Proof.sndProdMap (Mor.id (X := Γ₀)) Mor.suc
      let pRHS : (modAt (modMonotone ∘ M₂) (a₂ +ₙ d₂) ∘ m) ≅ modAt (modMonotone ∘ M₂) (natSucT (a₂ +ₙ d₂)) :=
        modAtSubst m _ _ ⟫ modAtCong pM (binComp add m a₂ d₂ ⟫ binCong add pA pD ⟫ addSucR_cong a₂ d₂)
      let eqM : (φ ∘ m) ≅ (modAt (modMonotone ∘ M₂) a₂ ≤ₙ modAt (modMonotone ∘ M₂) (natSucT (a₂ +ₙ d₂))) :=
        natLeSubst m _ _ ⟫ natLeCong (modAtSubst m _ _ ⟫ modAtCong pM pA) pRHS
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqM) hTrans
    natIndValid hZero hStep)
  (by dsimp only [natIndValid]; exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))

private theorem modMonotoneAddUniv_isPure : modMonotoneAddUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := @modMonotoneRec_isPure
  have ⟨_, _⟩ := @natMaxOrder_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @natMaxT_isPure
  have _ := @addZeroR_cong_isPure; have _ := @addSucR_cong_isPure
  have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure; have _ := @validOfTtEntails_isPure; have ⟨_, _⟩ := @natLeEqCong_isPure
  dsimp only [modMonotoneAddUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def modMonotoneMono {Γ : Ob} {θ : Pred Γ} (M : Γ ⟶ NatMod) {m n : Γ ⟶ Ob.nat}
    (hm : θ ⊢ₜ (m ≤ₙ n)) :
    θ ⊢ₜ (modAt (modMonotone ∘ M) m ≤ₙ modAt (modMonotone ∘ M) n) :=
  let d := n -ₙ m
  let σ := Mor.pair (Mor.pair M m) d
  let pM : ((modMonotone ∘ (Mor.fst ∘ Mor.fst)) ∘ σ) ≅ (modMonotone ∘ M) :=
    Protop.Proof.ass modMonotone (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR modMonotone
      (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 M m)
  let pA : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 M m
  let pSum : (((Mor.snd ∘ Mor.fst) +ₙ Mor.snd) ∘ σ) ≅ (m +ₙ d) :=
    binComp add σ _ _ ⟫ binCong add pA (Protop.Proof.pair2 _ _)
  let eqP : ((modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) (Mor.snd ∘ Mor.fst) ≤ₙ
              modAt (modMonotone ∘ (Mor.fst ∘ Mor.fst)) ((Mor.snd ∘ Mor.fst) +ₙ Mor.snd)) ∘ σ) ≅
      (modAt (modMonotone ∘ M) m ≤ₙ modAt (modMonotone ∘ M) (m +ₙ d)) :=
    natLeSubst σ _ _ ⟫ natLeCong (modAtSubst σ _ _ ⟫ modAtCong pM pA) (modAtSubst σ _ _ ⟫ modAtCong pM pSum)
  let hLeSum : θ ⊢ₜ (modAt (modMonotone ∘ M) m ≤ₙ modAt (modMonotone ∘ M) (m +ₙ d)) :=
    entailsOfValid θ (validCong eqP (validSubst σ modMonotoneAddUniv))
  let hEqN : θ ⊢ₜ ((m +ₙ d) =ₜ n) := natAddSubOfLe hm
  natLeEqCongR (modAt (modMonotone ∘ M) m)
    (eqBinCong Mor.eval (eqReflEntails θ (modMonotone ∘ M)) hEqN) hLeSum

private theorem modMonotoneOrderHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {M : Γ ⟶ NatMod} {n : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → M.isPure = Bool.true → n.isPure = Bool.true →
      (modMonotoneGe θ M n).isPure = Bool.true ∧ (modMonotoneStep θ M n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {M : Γ ⟶ NatMod} {m n : Γ ⟶ Ob.nat} {hm : θ ⊢ₜ (m ≤ₙ n)},
      M.isPure = Bool.true → hm.isPure = Bool.true → (modMonotoneMono M hm).isPure = Bool.true) := by
  have _ := modMonotoneGeUniv_isPure; have _ := modMonotoneAddUniv_isPure
  have ⟨_, _⟩ := @modMonotoneRec_isPure; have ⟨_, _⟩ := @natMaxOrder_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure; have _ := @natAddSubOfLe_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @natMaxT_isPure; have ⟨_, _⟩ := @natLeEqCong_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ M n hθ hM hn; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ θ M m n hm hM hhm; prove_pure

-- 4B. Order / distance monotonicity and triangle helpers

def realDOfRatAdd_cong {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    (realDOfRat p +d realDOfRat q) ≅ realDOfRat (p +ᵣ q) :=
  Protop.Proof.sym (binCong realDAdd (cauchyToDedekindOfRat p) (cauchyToDedekindOfRat q)) ⟫
  Protop.Proof.sym (cauchyToDedekindAdd (realCOfRat p) (realCOfRat q)) ⟫
  Proof.compCongR cauchyToDedekind (realCOfRatAdd_cong p q) ⟫
  cauchyToDedekindOfRat (p +ᵣ q)

theorem realDOfRatAdd_cong_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDOfRatAdd_cong p q).isPure = Bool.true := by
  have _ := @cauchyToDedekindOfRat_isPure; have _ := @cauchyToDedekindAdd_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDAdd_isPure; have _ := realDOfRatMor_isPure; have _ := realCOfRatMor_isPure
  prove_pure

def realDAddLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
    (hab : θ ⊢ₜ (a ≤d b)) (hcd : θ ⊢ₜ (c ≤d d)) :
    θ ⊢ₜ ((a +d c) ≤d (b +d d)) :=
  realDLeIntro
    (let Γ₁ := Γ ×ₜ ℚₜ
     let C₁ : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ cutL ((a +d c) ∘ Mor.fst) Mor.snd
     let q : Γ₁ ⟶ ℚₜ := Mor.snd
     let a₁ := a ∘ Mor.fst (Y := ℚₜ); let b₁ := b ∘ Mor.fst (Y := ℚₜ)
     let c₁ := c ∘ Mor.fst (Y := ℚₜ); let d₁ := d ∘ Mor.fst (Y := ℚₜ)
     let eqAC : cutL ((a +d c) ∘ Mor.fst) q ≅ cutL (a₁ +d c₁) q :=
       cutLCong (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a c Mor.fst)) (Protop.Proof.refl q)
     let hEx := entailsCong (Protop.Proof.refl C₁) (eqAC ⟫ realDAddL_cong a₁ c₁ q) (andElim2 _ _)
     existsElimCtx hEx
       (let Γ₂ := Γ₁ ×ₜ (ℚₜ ×ₜ ℚₜ)
        let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ
          (cutL (a₁ ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (c₁ ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
           ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
        let π := Mor.fst (X := Γ) (Y := ℚₜ) ∘ Mor.fst (X := Γ₁) (Y := ℚₜ ×ₜ ℚₜ)
        let a₂ := a ∘ π; let b₂ := b ∘ π; let c₂ := c ∘ π; let d₂ := d ∘ π
        let q₂ := q ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
        let r₁ := Mor.fst (X := ℚₜ) (Y := ℚₜ) ∘ Mor.snd (X := Γ₁) (Y := ℚₜ ×ₜ ℚₜ)
        let r₂ := Mor.snd (X := ℚₜ) (Y := ℚₜ) ∘ Mor.snd (X := Γ₁) (Y := ℚₜ ×ₜ ℚₜ)
        let hBody := andElim2 (C₁ ∘ Mor.fst) _
        let hLa : C₂ ⊢ₜ cutL a₂ r₁ :=
          entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.ass a Mor.fst Mor.fst) (Protop.Proof.refl r₁)) (andElim1Ctx hBody)
        let hLc : C₂ ⊢ₜ cutL c₂ r₂ :=
          entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.ass c Mor.fst Mor.fst) (Protop.Proof.refl r₂)) (andElim1Ctx (andElim2Ctx hBody))
        let hTh2 : C₂ ⊢ₜ (θ ∘ π) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₁ ∘ Mor.fst)) (Protop.Proof.ass θ Mor.fst Mor.fst)
            (entailsSubst Mor.fst (andElim1 (θ ∘ Mor.fst) _)))
        let hAB2 : C₂ ⊢ₜ (a₂ ≤d b₂) :=
          entailsTrans hTh2 (entailsCong (Protop.Proof.refl _) (realDLeSubst π a b) (entailsSubst π hab))
        let hCD2 : C₂ ⊢ₜ (c₂ ≤d d₂) :=
          entailsTrans hTh2 (entailsCong (Protop.Proof.refl _) (realDLeSubst π c d) (entailsSubst π hcd))
        let hLb : C₂ ⊢ₜ cutL b₂ r₁ := realDLeElim hAB2 hLa
        let hLd : C₂ ⊢ₜ cutL d₂ r₂ := realDLeElim hCD2 hLc
        let hQ : C₂ ⊢ₜ (q₂ <ᵣ (r₁ +ᵣ r₂)) := andElim2Ctx (andElim2Ctx hBody)
        let pPair := Mor.pair r₁ r₂
        let σ := Mor.pair (Mor.id (X := Γ₂)) pPair
        let b₂' := b₁ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let d₂' := d₁ ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
        let hLb' : C₂ ⊢ₜ cutL b₂' r₁ :=
          entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.sym (Protop.Proof.ass b Mor.fst Mor.fst)) (Protop.Proof.refl r₁)) hLb
        let hLd' : C₂ ⊢ₜ cutL d₂' r₂ :=
          entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.sym (Protop.Proof.ass d Mor.fst Mor.fst)) (Protop.Proof.refl r₂)) hLd
        let eqSub : ((cutL (b₂' ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (d₂' ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
            ((q₂ ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) ∘ σ) ≅
            (cutL b₂' r₁ ∧ₜ cutL d₂' r₂ ∧ₜ (q₂ <ᵣ (r₁ +ᵣ r₂))) :=
          andSubst σ _ _ ⟫ andCong
            (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass b₂' Mor.fst σ ⟫ Proof.compCongR b₂' (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId b₂')
              (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 r₁ r₂))
            (andSubst σ _ _ ⟫ andCong
              (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass d₂' Mor.fst σ ⟫ Proof.compCongR d₂' (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId d₂')
                (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 r₁ r₂))
              (ratLtSubst σ _ _ ⟫ ratLtCong
                (Protop.Proof.ass q₂ Mor.fst σ ⟫ Proof.compCongR q₂ (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q₂)
                (binComp ratAdd σ _ _ ⟫ binCong ratAdd
                  (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 r₁ r₂)
                  (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 r₁ r₂))))
        let hExOut : C₂ ⊢ₜ cutL (b₂' +d d₂') q₂ :=
          entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDAddL_cong b₂' d₂' q₂))
            (existsIntroCtx pPair (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqSub) (andIntro hLb' (andIntro hLd' hQ))))
        let eqFin : (cutL ((b +d d) ∘ Mor.fst) Mor.snd ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ≅ cutL (b₂' +d d₂') q₂ :=
          cutLSubst Mor.fst ((b +d d) ∘ Mor.fst) q ⟫ cutLCong
            (Protop.Proof.ass (b +d d) Mor.fst Mor.fst ⟫
             Protop.Proof.ass realDAdd (Mor.pair b d) (Mor.fst ∘ Mor.fst) ⟫
             Proof.compCongR realDAdd (Protop.Proof.pairComp b d (Mor.fst ∘ Mor.fst) ⟫
               Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass b Mor.fst Mor.fst))
                 (Protop.Proof.sym (Protop.Proof.ass d Mor.fst Mor.fst))))
            (Protop.Proof.refl q₂)
        entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqFin) hExOut))

theorem realDAddLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_D}
    {hab : θ ⊢ₜ (a ≤d b)} {hcd : θ ⊢ₜ (c ≤d d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (realDAddLeMono hab hcd).isPure = Bool.true := by
  have _ := @realDLeIntro_isPure; have _ := @realDLeElim_isPure; have _ := @realDAddL_cong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure; have _ := realDAdd_isPure; have _ := realDLeOp_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure
  prove_pure

def realDDistLeMono {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    (hDist : θ ⊢ₜ realDDistLe x y ε₁) (hLe : θ ⊢ₜ (ε₁ ≤ᵣ ε₂)) :
    θ ⊢ₜ realDDistLe x y ε₂ :=
  let hOf := iffValidBwd (realDOfRatLeIff ε₁ ε₂) hLe
  andIntro (realDLeTrans (andElim1Ctx hDist) hOf) (realDLeTrans (andElim2Ctx hDist) hOf)

def realDDistLeTrans {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    (h1 : θ ⊢ₜ realDDistLe x y ε₁) (h2 : θ ⊢ₜ realDDistLe y z ε₂) :
    θ ⊢ₜ realDDistLe x z (ε₁ +ᵣ ε₂) :=
  let pDiff1 : (x -d z) ≅ ((x -d y) +d (y -d z)) :=
    realDPoly3 x y z (.sub (.atom 0) (.atom 2)) (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) rfl
  let pDiff2 : (z -d x) ≅ ((y -d x) +d (z -d y)) :=
    realDPoly3 x y z (.sub (.atom 2) (.atom 0)) (.add (.sub (.atom 1) (.atom 0)) (.sub (.atom 2) (.atom 1))) rfl
  let hHalf1 : θ ⊢ₜ ((x -d z) ≤d realDOfRat (ε₁ +ᵣ ε₂)) :=
    predCong (realDLeCong (Protop.Proof.sym pDiff1) (realDOfRatAdd_cong ε₁ ε₂))
      (realDAddLeMono (andElim1Ctx h1) (andElim1Ctx h2))
  let hHalf2 : θ ⊢ₜ ((z -d x) ≤d realDOfRat (ε₁ +ᵣ ε₂)) :=
    predCong (realDLeCong (Protop.Proof.sym pDiff2) (realDOfRatAdd_cong ε₁ ε₂))
      (realDAddLeMono (andElim2Ctx h1) (andElim2Ctx h2))
  andIntro hHalf1 hHalf2

theorem realDDistHelpers_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
      {hDist : θ ⊢ₜ realDDistLe x y ε₁} {hLe : θ ⊢ₜ (ε₁ ≤ᵣ ε₂)},
      hDist.isPure = Bool.true → hLe.isPure = Bool.true → (realDDistLeMono hDist hLe).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
      {h1 : θ ⊢ₜ realDDistLe x y ε₁} {h2 : θ ⊢ₜ realDDistLe y z ε₂},
      h1.isPure = Bool.true → h2.isPure = Bool.true → (realDDistLeTrans h1 h2).isPure = Bool.true) := by
  have _ := @realDOfRatLeIff_isPure; have _ := @iffValidBwd_isPure; have _ := @realDLeTrans_isPure
  have _ := @realDAddLeMono_isPure; have _ := @realDOfRatAdd_cong_isPure
  have _ := @realDPoly3_isPure; have _ := realDRingOps_isPure; have _ := @predCong_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  refine ⟨?_, ?_⟩
  · intro Γ θ x y ε₁ ε₂ hDist hLe h1 h2; prove_pure
  · intro Γ θ x y z ε₁ ε₂ h1 h2 hh1 hh2; prove_pure

def realCAddLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    (hab : θ ⊢ₜ (a ≤c b)) (hcd : θ ⊢ₜ (c ≤c d)) :
    θ ⊢ₜ ((a +c c) ≤c (b +c d)) :=
  let hd1 := iffValidBwd (cauchyToDedekindLeIff a b) hab
  let hd2 := iffValidBwd (cauchyToDedekindLeIff c d) hcd
  let hSum := realDAddLeMono hd1 hd2
  iffValidFwd (cauchyToDedekindLeIff (a +c c) (b +c d))
    (predCong (realDLeCong (Protop.Proof.sym (cauchyToDedekindAdd a c)) (Protop.Proof.sym (cauchyToDedekindAdd b d))) hSum)

def realCDistLeMono {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    (hDist : θ ⊢ₜ realCDistLe x y ε₁) (hLe : θ ⊢ₜ (ε₁ ≤ᵣ ε₂)) :
    θ ⊢ₜ realCDistLe x y ε₂ :=
  let hPosLe := iffValidBwd (realCOfRatLeIff ε₁ ε₂) hLe
  let hNegLe := iffValidBwd (realCOfRatLeIff (ratNegT ε₂) (ratNegT ε₁)) (iffValidFwd (ratNegLeIff ε₁ ε₂) hLe)
  let hUpper := realCLeTrans (andElim1Ctx hDist) (realCAddLeMono (realCLeRefl θ y) hPosLe)
  let hLower := realCLeTrans
    (predCong (realCLeCong
      (binCong realCAdd (Protop.Proof.refl y) (Protop.Proof.sym (realCOfRatNeg_cong ε₂)))
      (binCong realCAdd (Protop.Proof.refl y) (Protop.Proof.sym (realCOfRatNeg_cong ε₁))))
      (realCAddLeMono (realCLeRefl θ y) hNegLe))
    (andElim2Ctx hDist)
  andIntro hUpper hLower

theorem realCDistMono_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    {hDist : θ ⊢ₜ realCDistLe x y ε₁} {hLe : θ ⊢ₜ (ε₁ ≤ᵣ ε₂)}
    (h1 : hDist.isPure = Bool.true) (h2 : hLe.isPure = Bool.true) :
    (realCDistLeMono hDist hLe).isPure = Bool.true := by
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindAdd_isPure; have _ := @realDAddLeMono_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @ratNegLeIff_isPure; have _ := @realCOfRatNeg_cong_isPure
  have _ := @realCLeTrans_isPure; have _ := @realCLeRefl_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure; have _ := realCLeOp_isPure; have _ := realDAdd_isPure; have _ := realDLeOp_isPure
  prove_pure

-- 4C. Arbitrary-modulus Dedekind completeness (ModCauchyDSeq, reindexDSeq, realDModLim)

private def modCauchyDBody : Pred ((((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat) :=
  let p₃ : (((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ (DSeq ×ₜ NatMod) :=
    ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)
  let s₃ := Mor.fst ∘ p₃
  let M₃ := Mor.snd ∘ p₃
  let k₃ := (Mor.snd (X := DSeq ×ₜ NatMod) (Y := Ob.nat) ∘ Mor.fst) ∘ Mor.fst
  let m₃ := Mor.snd (X := (DSeq ×ₜ NatMod) ×ₜ Ob.nat) (Y := Ob.nat) ∘ Mor.fst
  let n₃ : (((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ Ob.nat := Mor.snd
  ((modAt M₃ k₃ ≤ₙ m₃) ∧ₜ (modAt M₃ k₃ ≤ₙ n₃)) ⇒ₜ
  realDDistLe (dSeqAt s₃ m₃) (dSeqAt s₃ n₃) (ratPow2InvT k₃)

def isModCauchyDSeq : Pred (DSeq ×ₜ NatMod) := Mor.delayOther (fun () =>
  forallₜ (Γ := DSeq ×ₜ NatMod) (X := Ob.nat)
    (forallₜ (Γ := (DSeq ×ₜ NatMod) ×ₜ Ob.nat) (X := Ob.nat)
      (forallₜ (Γ := ((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) (X := Ob.nat) modCauchyDBody)))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

def ModCauchyDSeq : Ob := Comp isModCauchyDSeq
def modDSeq : ModCauchyDSeq ⟶ DSeq := Mor.fst ∘ compInc isModCauchyDSeq
def modDMod : ModCauchyDSeq ⟶ NatMod := Mor.snd ∘ compInc isModCauchyDSeq

theorem modCauchyDDefs_isPure :
    isModCauchyDSeq.isPure = Bool.true ∧ ModCauchyDSeq.isPure = Bool.true ∧
    modDSeq.isPure = Bool.true ∧ modDMod.isPure = Bool.true := by
  have _ := dSeq_isPure; have _ := natMod_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratPow2Inv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def modCauchyDModulus {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ ModCauchyDSeq) {k m n : Γ ⟶ Ob.nat}
    (hm : θ ⊢ₜ (modAt (modDMod ∘ p) k ≤ₙ m))
    (hn : θ ⊢ₜ (modAt (modDMod ∘ p) k ≤ₙ n)) :
    θ ⊢ₜ realDDistLe (dSeqAt (modDSeq ∘ p) m) (dSeqAt (modDSeq ∘ p) n) (ratPow2InvT k) :=
  let dp := compInc isModCauchyDSeq ∘ p
  let hAll : Valid (isModCauchyDSeq ∘ dp) :=
    validCong (Protop.Proof.ass isModCauchyDSeq (compInc isModCauchyDSeq) p) (validSubst p (compIncValid isModCauchyDSeq))
  let body1 : Pred ((DSeq ×ₜ NatMod) ×ₜ Ob.nat) :=
    forallₜ (X := Ob.nat) (forallₜ (X := Ob.nat) modCauchyDBody)
  let hF1 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (body1 ∘ (dp ×ₘ Mor.id))) :=
    validCong (forallSubst dp body1) hAll
  let hEl1 := forallElimValid hF1 k
  let τ₁ : Γ ⟶ ((DSeq ×ₜ NatMod) ×ₜ Ob.nat) := (dp ×ₘ Mor.id) ∘ Mor.pair Mor.id k
  let pDP1 : (Mor.fst ∘ τ₁) ≅ dp :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (dp ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap dp Mor.id) _ ⟫
    Protop.Proof.ass dp Mor.fst _ ⟫ Proof.compCongR dp (Protop.Proof.pair1 Mor.id k) ⟫ Protop.Proof.rightId dp
  let pK1 : (Mor.snd ∘ τ₁) ≅ k :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (dp ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap dp Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id k
  let hF2 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (forallₜ (X := Ob.nat) modCauchyDBody ∘ (τ₁ ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass body1 (dp ×ₘ Mor.id) _ ⟫ forallSubst τ₁ _) hEl1
  let hEl2 := forallElimValid hF2 m
  let τ₂ : Γ ⟶ (((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₁ ×ₘ Mor.id) ∘ Mor.pair Mor.id m
  let pT1 : (Mor.fst ∘ τ₂) ≅ τ₁ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (τ₁ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap τ₁ Mor.id) _ ⟫
    Protop.Proof.ass τ₁ Mor.fst _ ⟫ Proof.compCongR τ₁ (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId τ₁
  let pM2 : (Mor.snd ∘ τ₂) ≅ m :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (τ₁ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap τ₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id m
  let hF3 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (modCauchyDBody ∘ (τ₂ ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass (forallₜ modCauchyDBody) (τ₁ ×ₘ Mor.id) _ ⟫ forallSubst τ₂ modCauchyDBody) hEl2
  let hEl3 := forallElimValid hF3 n
  let τ₃ : Γ ⟶ ((((DSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₂ ×ₘ Mor.id) ∘ Mor.pair Mor.id n
  let pT2 : (Mor.fst ∘ τ₃) ≅ τ₂ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (τ₂ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap τ₂ Mor.id) _ ⟫
    Protop.Proof.ass τ₂ Mor.fst _ ⟫ Proof.compCongR τ₂ (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId τ₂
  let pP3 : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ τ₃) ≅ dp :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst τ₃ ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) pT2 ⟫
    Protop.Proof.ass Mor.fst Mor.fst τ₂ ⟫ Proof.compCongR Mor.fst pT1 ⟫ pDP1
  let pS3 : ((Mor.fst ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ τ₃) ≅ (modDSeq ∘ p) :=
    Protop.Proof.ass Mor.fst _ τ₃ ⟫ Proof.compCongR Mor.fst pP3 ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.fst (compInc isModCauchyDSeq) p)
  let pMod3 : ((Mor.snd ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ τ₃) ≅ (modDMod ∘ p) :=
    Protop.Proof.ass Mor.snd _ τ₃ ⟫ Proof.compCongR Mor.snd pP3 ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.snd (compInc isModCauchyDSeq) p)
  let pK3 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ τ₃) ≅ k :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst τ₃ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) pT2 ⟫
    Protop.Proof.ass Mor.snd Mor.fst τ₂ ⟫ Proof.compCongR Mor.snd pT1 ⟫ pK1
  let pM3 : ((Mor.snd ∘ Mor.fst) ∘ τ₃) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst τ₃ ⟫ Proof.compCongR Mor.snd pT2 ⟫ pM2
  let pN3 : (Mor.snd ∘ τ₃) ≅ n :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (τ₂ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap τ₂ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id n
  let eqBody : (modCauchyDBody ∘ τ₃) ≅
      (((modAt (modDMod ∘ p) k ≤ₙ m) ∧ₜ (modAt (modDMod ∘ p) k ≤ₙ n)) ⇒ₜ
       realDDistLe (dSeqAt (modDSeq ∘ p) m) (dSeqAt (modDSeq ∘ p) n) (ratPow2InvT k)) :=
    impSubst τ₃ _ _ ⟫ impCong
      (andSubst τ₃ _ _ ⟫ andCong
        (natLeSubst τ₃ _ _ ⟫ natLeCong (modAtSubst τ₃ _ _ ⟫ modAtCong pMod3 pK3) pM3)
        (natLeSubst τ₃ _ _ ⟫ natLeCong (modAtSubst τ₃ _ _ ⟫ modAtCong pMod3 pK3) pN3))
      (realDDistLeSubst τ₃ _ _ _ ⟫ realDDistLeCong
        (dSeqAtSubst τ₃ _ _ ⟫ dSeqAtCong pS3 pM3)
        (dSeqAtSubst τ₃ _ _ ⟫ dSeqAtCong pS3 pN3)
        (ratPow2InvSubst τ₃ _ ⟫ ratPow2InvCong pK3))
  let hImp := entailsOfValid θ (validCong (Protop.Proof.ass modCauchyDBody (τ₂ ×ₘ Mor.id) _ ⟫ eqBody) hEl3)
  impElim hImp (andIntro hm hn)

theorem modCauchyDModulus_isPure {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ ModCauchyDSeq} {k m n : Γ ⟶ Ob.nat}
    {hm : θ ⊢ₜ (modAt (modDMod ∘ p) k ≤ₙ m)} {hn : θ ⊢ₜ (modAt (modDMod ∘ p) k ≤ₙ n)}
    (hp : p.isPure = Bool.true) (hhm : hm.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (modCauchyDModulus p hm hn).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := dSeq_isPure; have _ := natMod_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratPow2Inv_isPure
  prove_pure

private def reindexDTerm : (ModCauchyDSeq ×ₜ Ob.nat) ⟶ ℝ_D :=
  dSeqAt (modDSeq ∘ Mor.fst) (modAt (modMonotone ∘ (modDMod ∘ Mor.fst)) Mor.snd)

private theorem reindexDTerm_isPure : reindexDTerm.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @dSeqAt_isPure
  prove_pure

private def reindexDValid : Valid (isCauchyDSeq ∘ Mor.curry reindexDTerm) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := (ModCauchyDSeq ×ₜ Ob.nat) ×ₜ Ob.nat
    let θ := tt (Γ := Γ)
    let p : Γ ⟶ ModCauchyDSeq := Mor.fst ∘ Mor.fst
    let m : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let n : Γ ⟶ Ob.nat := Mor.snd
    let M := modDMod ∘ p
    let s := modDSeq ∘ p
    let M' := modMonotone ∘ M
    let gm := modAt M' m
    let gn := modAt M' n
    let hBody : θ ⊢ₜ realDDistLe (dSeqAt s gm) (dSeqAt s gn) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
      orElimCtx (entailsOfValid θ (natLeTotality m n))
        (let C := θ ∧ₜ (m ≤ₙ n)
         let hmC := andElim2 θ (m ≤ₙ n)
         let hKM := modMonotoneGe C M m
         let hMN := modMonotoneMono M hmC
         let hKN := natLeTrans hKM hMN
         let hDist := modCauchyDModulus p hKM hKN
         realDDistLeMono hDist
           (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
             (ratAddLeMonoR (ratPow2InvT m) (ratLeOfLt (ratPow2InvPos C n)))))
        (let C := θ ∧ₜ (n ≤ₙ m)
         let hnC := andElim2 θ (n ≤ₙ m)
         let hKN := modMonotoneGe C M n
         let hNM := modMonotoneMono M hnC
         let hKM := natLeTrans hKN hNM
         let hDist := modCauchyDModulus p hKM hKN
         realDDistLeMono hDist
           (predCong (ratLeCong (rAddZeroL_cong ratRingOps _) (Protop.Proof.refl _))
             (ratAddLeMonoL (ratLeOfLt (ratPow2InvPos C m)) (ratPow2InvT n))))
    let d₁ := Mor.fst (X := DSeq ×ₜ Ob.nat) (Y := Ob.nat)
    let s₁ := Mor.fst (X := DSeq) (Y := Ob.nat) ∘ d₁
    let m₁ := Mor.snd (X := DSeq) (Y := Ob.nat) ∘ d₁
    let n₁ : ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let body2 : Pred ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) :=
      realDDistLe (dSeqAt s₁ m₁) (dSeqAt s₁ n₁) (ratPow2InvT m₁ +ᵣ ratPow2InvT n₁)
    let f := Mor.curry reindexDTerm
    let σ : Γ ⟶ ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) := (f ×ₘ Mor.id) ×ₘ Mor.id
    let pF1 : (s₁ ∘ σ) ≅ (f ∘ p) :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (f ×ₘ Mor.id) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (f ×ₘ Mor.id) Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap f Mor.id) Mor.fst ⟫
      Protop.Proof.ass f Mor.fst Mor.fst
    let pM1 : (m₁ ∘ σ) ≅ m :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (f ×ₘ Mor.id) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (f ×ₘ Mor.id) Mor.fst) ⟫
      Proof.compCongL (Proof.sndProdMap f Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
    let pN1 : (n₁ ∘ σ) ≅ n := Proof.sndProdMap (f ×ₘ Mor.id) Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let evalIdx (idx0 : ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) (idx : Γ ⟶ Ob.nat) (pIdx : (idx0 ∘ σ) ≅ idx) :
        (dSeqAt s₁ idx0 ∘ σ) ≅ dSeqAt s (modAt M' idx) :=
      let σidx := Mor.pair p idx
      let pM₂ : ((modDMod ∘ Mor.fst) ∘ σidx) ≅ M :=
        Protop.Proof.ass modDMod Mor.fst σidx ⟫ Proof.compCongR modDMod (Protop.Proof.pair1 p idx)
      let pS₂ : ((modDSeq ∘ Mor.fst) ∘ σidx) ≅ s :=
        Protop.Proof.ass modDSeq Mor.fst σidx ⟫ Proof.compCongR modDSeq (Protop.Proof.pair1 p idx)
      let pMono : ((modMonotone ∘ (modDMod ∘ Mor.fst)) ∘ σidx) ≅ M' :=
        Protop.Proof.ass modMonotone (modDMod ∘ Mor.fst) σidx ⟫ Proof.compCongR modMonotone pM₂
      dSeqAtSubst σ _ _ ⟫ dSeqAtCong pF1 pIdx ⟫ Protop.Proof.betaExp reindexDTerm p idx ⟫
      dSeqAtSubst σidx _ _ ⟫ dSeqAtCong pS₂ (modAtSubst σidx _ _ ⟫ modAtCong pMono (Protop.Proof.pair2 p idx))
    let eqM : (dSeqAt s₁ m₁ ∘ σ) ≅ dSeqAt s gm := evalIdx m₁ m pM1
    let eqN : (dSeqAt s₁ n₁ ∘ σ) ≅ dSeqAt s gn := evalIdx n₁ n pN1
    let eqBody : (body2 ∘ σ) ≅ realDDistLe (dSeqAt s gm) (dSeqAt s gn) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
      realDDistLeSubst σ _ _ _ ⟫ realDDistLeCong eqM eqN
        (binComp ratAdd σ _ _ ⟫ binCong ratAdd
          (ratPow2InvSubst σ m₁ ⟫ ratPow2InvCong pM1) (ratPow2InvSubst σ n₁ ⟫ ratPow2InvCong pN1))
    let eqSub : (isCauchyDSeq ∘ f) ≅ forallₜ (forallₜ (realDDistLe (dSeqAt s gm) (dSeqAt s gn) (ratPow2InvT m +ᵣ ratPow2InvT n))) :=
      forallSubst f _ ⟫ forallCong (forallSubst (f ×ₘ Mor.id) body2 ⟫ forallCong eqBody)
    validCong (Protop.Proof.sym eqSub) (forallIntroValid (forallIntroValid (validOfTtEntails hBody))))
  (by dsimp only; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private theorem reindexDValid_isPure : reindexDValid.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := reindexDTerm_isPure; have _ := modMonotone_isPure
  have ⟨_, _⟩ := @modMonotoneOrderHelpers_isPure; have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @modCauchyDModulus_isPure; have _ := @natLeTotality_isPure; have _ := @natLeTrans_isPure
  have ⟨_, _⟩ := @realDDistHelpers_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure
  have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @validOfTtEntails_isPure; have _ := isCauchyDSeq_isPure; have _ := dSeq_isPure; have _ := natMod_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  dsimp only [reindexDValid]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def reindexDSeq : ModCauchyDSeq ⟶ CauchyDSeq :=
  compLift isCauchyDSeq (Mor.curry reindexDTerm) reindexDValid

theorem reindexDSeq_isPure : reindexDSeq.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := reindexDTerm_isPure; have _ := reindexDValid_isPure; have _ := isCauchyDSeq_isPure; have _ := realDOb_isPure
  prove_pure

private def cauchyDAt_reindexDSeq {Γ : Ob} (p : Γ ⟶ ModCauchyDSeq) (k : Γ ⟶ Ob.nat) :
    cauchyDAt (reindexDSeq ∘ p) k ≅
    dSeqAt (modDSeq ∘ p) (modAt (modMonotone ∘ (modDMod ∘ p)) k) :=
  let σ := Mor.pair p k
  let pS : ((modDSeq ∘ Mor.fst) ∘ σ) ≅ (modDSeq ∘ p) :=
    Protop.Proof.ass modDSeq Mor.fst σ ⟫ Proof.compCongR modDSeq (Protop.Proof.pair1 p k)
  let pM : ((modDMod ∘ Mor.fst) ∘ σ) ≅ (modDMod ∘ p) :=
    Protop.Proof.ass modDMod Mor.fst σ ⟫ Proof.compCongR modDMod (Protop.Proof.pair1 p k)
  let pMono : ((modMonotone ∘ (modDMod ∘ Mor.fst)) ∘ σ) ≅ (modMonotone ∘ (modDMod ∘ p)) :=
    Protop.Proof.ass modMonotone (modDMod ∘ Mor.fst) σ ⟫ Proof.compCongR modMonotone pM
  dSeqAtCong (Protop.Proof.sym (Protop.Proof.ass cauchyDInc reindexDSeq p) ⟫
    Proof.compCongL (compLiftComm isCauchyDSeq (Mor.curry reindexDTerm) reindexDValid) p) (Protop.Proof.refl k) ⟫
  Protop.Proof.betaExp reindexDTerm p k ⟫
  dSeqAtSubst σ _ _ ⟫ dSeqAtCong pS (modAtSubst σ _ _ ⟫ modAtCong pMono (Protop.Proof.pair2 p k))

private theorem cauchyDAt_reindexDSeq_isPure {Γ : Ob} {p : Γ ⟶ ModCauchyDSeq} {k : Γ ⟶ Ob.nat}
    (hp : p.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (cauchyDAt_reindexDSeq p k).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := reindexDTerm_isPure; have _ := reindexDValid_isPure; have _ := reindexDSeq_isPure
  have _ := isCauchyDSeq_isPure; have _ := cauchyDInc_isPure; have _ := modMonotone_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure; have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := dSeq_isPure; have _ := natMod_isPure; have _ := realDOb_isPure
  prove_pure

def realDModLim : ModCauchyDSeq ⟶ ℝ_D :=
  realDLim ∘ reindexDSeq

theorem realDModLim_isPure : realDModLim.isPure = Bool.true := by
  have _ := realDLim_isPure; have _ := reindexDSeq_isPure; prove_pure

def realDModLimDyadicSpec {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ ModCauchyDSeq) (k n : Γ ⟶ Ob.nat)
    (hn : θ ⊢ₜ (modAt (modDMod ∘ p) (natSucT k) ≤ₙ n)) :
    θ ⊢ₜ realDDistLe (realDModLim ∘ p) (dSeqAt (modDSeq ∘ p) n) (ratPow2InvT k) :=
  let sk := natSucT k
  let rs := reindexDSeq ∘ p
  let N₁ := modAt (modMonotone ∘ (modDMod ∘ p)) sk
  let hF1 : Valid (forallₜ (Γ := Γ) (X := Ob.nat)
      ((realDDistLe (realDLim ∘ Mor.fst) (cauchyDAt Mor.fst Mor.snd) (ratPow2InvT Mor.snd)) ∘ (rs ×ₘ Mor.id))) :=
    validCong (forallSubst rs _) (validSubst rs realDLimSpec)
  let hEl := forallElimValid hF1 sk
  let τ := (rs ×ₘ Mor.id) ∘ Mor.pair Mor.id sk
  let pRS : (Mor.fst ∘ τ) ≅ rs :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (rs ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap rs Mor.id) _ ⟫
    Protop.Proof.ass rs Mor.fst _ ⟫ Proof.compCongR rs (Protop.Proof.pair1 Mor.id sk) ⟫ Protop.Proof.rightId rs
  let pSK : (Mor.snd ∘ τ) ≅ sk :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (rs ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap rs Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id sk
  let eqLim : ((realDDistLe (realDLim ∘ Mor.fst) (cauchyDAt Mor.fst Mor.snd) (ratPow2InvT Mor.snd)) ∘ τ) ≅
      realDDistLe (realDModLim ∘ p) (dSeqAt (modDSeq ∘ p) N₁) (ratPow2InvT sk) :=
    realDDistLeSubst τ _ _ _ ⟫ realDDistLeCong
      (Protop.Proof.ass realDLim Mor.fst τ ⟫ Proof.compCongR realDLim pRS ⟫ Protop.Proof.sym (Protop.Proof.ass realDLim reindexDSeq p))
      (cauchyDAtSubst τ _ _ ⟫ cauchyDAtCong pRS pSK ⟫ cauchyDAt_reindexDSeq p sk)
      (ratPow2InvSubst τ _ ⟫ ratPow2InvCong pSK)
  let hLim : θ ⊢ₜ realDDistLe (realDModLim ∘ p) (dSeqAt (modDSeq ∘ p) N₁) (ratPow2InvT sk) :=
    entailsOfValid θ (validCong (Protop.Proof.ass _ (rs ×ₘ Mor.id) _ ⟫ eqLim) hEl)
  let hMod := modCauchyDModulus p (modMonotoneGe θ (modDMod ∘ p) sk) hn
  let hTri := realDDistLeTrans hLim hMod
  predCong (realDDistLeCong (Protop.Proof.refl _) (Protop.Proof.refl _) (ratPow2InvHalf_cong k)) hTri

theorem realDModLimDyadicSpec_isPure {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ ModCauchyDSeq} {k n : Γ ⟶ Ob.nat}
    {hn : θ ⊢ₜ (modAt (modDMod ∘ p) (natSucT k) ≤ₙ n)}
    (hp : p.isPure = Bool.true) (hk : k.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (realDModLimDyadicSpec p k n hn).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := reindexDSeq_isPure; have _ := realDLim_isPure; have _ := realDModLim_isPure; have _ := realDLimSpec_isPure
  have _ := @cauchyDAt_reindexDSeq_isPure; have _ := @modCauchyDModulus_isPure; have ⟨_, _⟩ := @modMonotoneOrderHelpers_isPure
  have ⟨_, _⟩ := @realDDistHelpers_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure
  have _ := @cauchyDAtSubst_isPure; have _ := @cauchyDAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @predCong_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @dSeqAt_isPure
  have _ := cauchyDSeq_isPure; have _ := dSeq_isPure; have _ := natMod_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratPow2Inv_isPure
  prove_pure

def realDModLimSpec :
    Valid (forallₜ (Γ := ModCauchyDSeq) (X := ℚₜ)
      ((ratZeroT <ᵣ Mor.snd) ⇒ₜ
       existsₜ (Γ := ModCauchyDSeq ×ₜ ℚₜ) (X := Ob.nat)
         (forallₜ (Γ := (ModCauchyDSeq ×ₜ ℚₜ) ×ₜ Ob.nat) (X := Ob.nat)
           ((Mor.snd (X := ModCauchyDSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ Mor.fst ≤ₙ Mor.snd) ⇒ₜ
            realDDistLe
              (realDModLim ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))
              (dSeqAt (modDSeq ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) Mor.snd)
              ((Mor.snd (X := ModCauchyDSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ Mor.fst))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₁ := ModCauchyDSeq ×ₜ ℚₜ
    let p₁ : Γ₁ ⟶ ModCauchyDSeq := Mor.fst
    let ε₁ : Γ₁ ⟶ ℚₜ := Mor.snd
    let θ₁ : Pred Γ₁ := ratZeroT <ᵣ ε₁
    let k₁ := ratPow2InvWitness ε₁
    let N₁ := modAt (modDMod ∘ p₁) (natSucT k₁)
    let Γ₂ := (Γ₁ ×ₜ Ob.nat) ×ₜ Ob.nat
    let p₂ := (p₁ ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)
    let ε₂ := (ε₁ ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)
    let N₂ := Mor.snd (X := Γ₁) (Y := Ob.nat) ∘ Mor.fst
    let n₂ : Γ₂ ⟶ Ob.nat := Mor.snd
    let bodyAll : Pred ((Γ₁ ×ₜ Ob.nat) ×ₜ Ob.nat) :=
      (N₂ ≤ₙ n₂) ⇒ₜ realDDistLe (realDModLim ∘ p₂) (dSeqAt (modDSeq ∘ p₂) n₂) ε₂
    let σN := Mor.pair (Mor.id (X := Γ₁)) N₁
    let m := σN ×ₘ Mor.id (X := Ob.nat)
    let compFst2M {X : Ob} (f : Γ₁ ⟶ X) :
        (((f ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)) ∘ m) ≅
        (f ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) :=
      Protop.Proof.ass (f ∘ Mor.fst) Mor.fst m ⟫
      Proof.compCongR (f ∘ Mor.fst) (Proof.fstProdMap σN Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (f ∘ Mor.fst) σN Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.ass f Mor.fst σN ⟫ Proof.compCongR f (Protop.Proof.pair1 (Mor.id (X := Γ₁)) N₁) ⟫ Protop.Proof.rightId f) Mor.fst
    let pN : (N₂ ∘ m) ≅ (N₁ ∘ Mor.fst) :=
      Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σN Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd σN Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 Mor.id N₁) Mor.fst
    let pN2 : (n₂ ∘ m) ≅ Mor.snd := Proof.sndProdMap σN Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let eqM : (bodyAll ∘ m) ≅
        (((N₁ ∘ Mor.fst) ≤ₙ Mor.snd) ⇒ₜ
         realDDistLe (realDModLim ∘ (p₁ ∘ Mor.fst)) (dSeqAt (modDSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd) (ε₁ ∘ Mor.fst)) :=
      impSubst m _ _ ⟫ impCong
        (natLeSubst m _ _ ⟫ natLeCong pN pN2)
        (realDDistLeSubst m _ _ _ ⟫ realDDistLeCong
          (Protop.Proof.ass realDModLim p₂ m ⟫ Proof.compCongR realDModLim (compFst2M p₁))
          (dSeqAtSubst m _ _ ⟫ dSeqAtCong (Protop.Proof.ass modDSeq p₂ m ⟫ Proof.compCongR modDSeq (compFst2M p₁)) pN2)
          (compFst2M ε₁))
    let eqForall : (forallₜ bodyAll ∘ σN) ≅
        forallₜ (((N₁ ∘ Mor.fst) ≤ₙ Mor.snd) ⇒ₜ
          realDDistLe (realDModLim ∘ (p₁ ∘ Mor.fst)) (dSeqAt (modDSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd) (ε₁ ∘ Mor.fst)) :=
      forallSubst σN bodyAll ⟫ forallCong eqM
    let hBody1 : ((θ₁ ∘ Mor.fst) ∧ₜ ((N₁ ∘ Mor.fst) ≤ₙ Mor.snd)) ⊢ₜ
        realDDistLe (realDModLim ∘ (p₁ ∘ Mor.fst)) (dSeqAt (modDSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd) (ε₁ ∘ Mor.fst) :=
      let C := (θ₁ ∘ Mor.fst) ∧ₜ ((N₁ ∘ Mor.fst) ≤ₙ Mor.snd)
      let π₁ := Mor.fst (X := Γ₁) (Y := Ob.nat)
      let eqK := ratPow2InvWitnessSubst π₁ ε₁
      let eqN1 : (N₁ ∘ π₁) ≅ modAt (modDMod ∘ (p₁ ∘ π₁)) (natSucT (ratPow2InvWitness (ε₁ ∘ π₁))) :=
        modAtSubst π₁ (modDMod ∘ p₁) (natSucT k₁) ⟫
        modAtCong (Protop.Proof.ass modDMod p₁ π₁) (Protop.Proof.ass Mor.suc k₁ π₁ ⟫ Proof.compCongR Mor.suc eqK)
      let hGeMod := entailsCong (Protop.Proof.refl C) (natLeCong eqN1 (Protop.Proof.refl Mor.snd)) (andElim2 _ _)
      let hDy := realDModLimDyadicSpec (p₁ ∘ π₁) (ratPow2InvWitness (ε₁ ∘ π₁)) Mor.snd hGeMod
      let hEpsPos := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst π₁ ratZeroT ε₁ ⟫ ratLtCong (ratZeroSubst π₁) (Protop.Proof.refl _)) (entailsSubst π₁ (entailsRefl θ₁)))
      let hPowLt := ratLeOfLt (ratPow2InvLt hEpsPos)
      realDDistLeMono hDy hPowLt
    let hEx := existsIntroCtx N₁
      (entailsCong (Protop.Proof.refl θ₁) (Protop.Proof.sym eqForall) (forallIntro (impIntro hBody1)))
    forallIntroValid (impIntroValid hEx))
  (by dsimp only; exact forallIntroValid_extEq _)

theorem realDModLimSpec_isPure : realDModLimSpec.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyDDefs_isPure
  have _ := realDModLim_isPure; have _ := @realDModLimDyadicSpec_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvWitnessSubst_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure; have _ := @modAt_isPure
  have ⟨_, _⟩ := @realDDistHelpers_isPure; have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure; have _ := @dSeqAt_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratPow2InvAnti_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @ratPow2InvLt_isPure
  have _ := dSeq_isPure; have _ := natMod_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratLtOp_isPure; have _ := ratPow2Inv_isPure
  dsimp only [realDModLimSpec]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

-- 4D. Arbitrary-modulus Cauchy completeness (ModCauchyQSeq, reindexQSeq, realCModRatLim)

private def modCauchyQBody : Pred ((((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat) :=
  let p₃ : (((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ (QSeq ×ₜ NatMod) :=
    ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)
  let s₃ := Mor.fst ∘ p₃
  let M₃ := Mor.snd ∘ p₃
  let k₃ := (Mor.snd (X := QSeq ×ₜ NatMod) (Y := Ob.nat) ∘ Mor.fst) ∘ Mor.fst
  let m₃ := Mor.snd (X := (QSeq ×ₜ NatMod) ×ₜ Ob.nat) (Y := Ob.nat) ∘ Mor.fst
  let n₃ : (((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ Ob.nat := Mor.snd
  ((modAt M₃ k₃ ≤ₙ m₃) ∧ₜ (modAt M₃ k₃ ≤ₙ n₃)) ⇒ₜ
  (ratAbsT (seqAt s₃ m₃ -ᵣ seqAt s₃ n₃) ≤ᵣ ratPow2InvT k₃)

def isModCauchyQSeq : Pred (QSeq ×ₜ NatMod) := Mor.delayOther (fun () =>
  forallₜ (Γ := QSeq ×ₜ NatMod) (X := Ob.nat)
    (forallₜ (Γ := (QSeq ×ₜ NatMod) ×ₜ Ob.nat) (X := Ob.nat)
      (forallₜ (Γ := ((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) (X := Ob.nat) modCauchyQBody)))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

def ModCauchyQSeq : Ob := Comp isModCauchyQSeq
def modQSeq : ModCauchyQSeq ⟶ QSeq := Mor.fst ∘ compInc isModCauchyQSeq
def modQMod : ModCauchyQSeq ⟶ NatMod := Mor.snd ∘ compInc isModCauchyQSeq

theorem modCauchyQDefs_isPure :
    isModCauchyQSeq.isPure = Bool.true ∧ ModCauchyQSeq.isPure = Bool.true ∧
    modQSeq.isPure = Bool.true ∧ modQMod.isPure = Bool.true := by
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := ratOb_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def modCauchyQIntro {Γ : Ob} (s : Γ ⟶ QSeq) (M : Γ ⟶ NatMod)
    (h : let Γ₃ := ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat
         let s₃ := s ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)
         let M₃ := M ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)
         let k₃ : Γ₃ ⟶ Ob.nat := (Mor.snd ∘ Mor.fst) ∘ Mor.fst
         let m₃ : Γ₃ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
         let n₃ : Γ₃ ⟶ Ob.nat := Mor.snd
         Valid (((modAt M₃ k₃ ≤ₙ m₃) ∧ₜ (modAt M₃ k₃ ≤ₙ n₃)) ⇒ₜ
           (ratAbsT (seqAt s₃ m₃ -ᵣ seqAt s₃ n₃) ≤ᵣ ratPow2InvT k₃))) :
    Valid (isModCauchyQSeq ∘ Mor.pair s M) :=
  let σ := Mor.pair s M
  let σ₁ := σ ×ₘ Mor.id (X := Ob.nat)
  let σ₂ := σ₁ ×ₘ Mor.id (X := Ob.nat)
  let σ₃ := σ₂ ×ₘ Mor.id (X := Ob.nat)
  let Γ₃ := ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat
  let p3 : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ σ₃) ≅ (σ ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst σ₃ ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) (Proof.fstProdMap σ₂ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ₂ Mor.fst) ⟫ Proof.compCongL
      (Protop.Proof.ass Mor.fst Mor.fst σ₂ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ₁ Mor.id) ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.fst σ₁ Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap σ Mor.id) Mor.fst) Mor.fst ⟫
    Protop.Proof.ass (σ ∘ Mor.fst) Mor.fst Mor.fst ⟫
    Protop.Proof.ass σ Mor.fst (Mor.fst ∘ Mor.fst) ⟫
    Proof.compCongR σ (Protop.Proof.sym (Protop.Proof.ass (Mor.fst (X := Γ) (Y := Ob.nat)) Mor.fst Mor.fst))
  let pS3 : ((Mor.fst ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ σ₃) ≅ (s ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)) :=
    Protop.Proof.ass Mor.fst _ σ₃ ⟫ Proof.compCongR Mor.fst p3 ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst σ _) ⟫ Proof.compCongL (Protop.Proof.pair1 s M) _
  let pM3 : ((Mor.snd ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ σ₃) ≅ (M ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)) :=
    Protop.Proof.ass Mor.snd _ σ₃ ⟫ Proof.compCongR Mor.snd p3 ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ _) ⟫ Proof.compCongL (Protop.Proof.pair2 s M) _
  let pK3 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ σ₃) ≅ ((Mor.snd (X := Γ) (Y := Ob.nat) ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst σ₃ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Proof.fstProdMap σ₂ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ₂ Mor.fst) ⟫ Proof.compCongL
      (Protop.Proof.ass Mor.snd Mor.fst σ₂ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ₁ Mor.id) ⟫
       Protop.Proof.sym (Protop.Proof.ass Mor.snd σ₁ Mor.fst) ⟫
       Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst) Mor.fst
  let pMat3 : ((Mor.snd ∘ Mor.fst) ∘ σ₃) ≅ (Mor.snd (X := Γ ×ₜ Ob.nat) (Y := Ob.nat) ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst σ₃ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ₂ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ₂ Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap σ₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
  let pN3 : (Mor.snd ∘ σ₃) ≅ (Mor.snd (X := (Γ ×ₜ Ob.nat) ×ₜ Ob.nat) (Y := Ob.nat)) :=
    Proof.sndProdMap σ₂ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqBody : (modCauchyQBody ∘ σ₃) ≅ _ :=
    impSubst σ₃ _ _ ⟫ impCong
      (andSubst σ₃ _ _ ⟫ andCong
        (natLeSubst σ₃ _ _ ⟫ natLeCong (modAtSubst σ₃ _ _ ⟫ modAtCong pM3 pK3) pMat3)
        (natLeSubst σ₃ _ _ ⟫ natLeCong (modAtSubst σ₃ _ _ ⟫ modAtCong pM3 pK3) pN3))
      (ratLeSubst σ₃ _ _ ⟫ ratLeCong
        (Protop.Proof.ass ratAbs _ σ₃ ⟫ Proof.compCongR ratAbs
          (binComp ratAdd σ₃ _ _ ⟫ binCong ratAdd
            (seqAtSubst σ₃ _ _ ⟫ seqAtCong pS3 pMat3)
            (Protop.Proof.ass ratNeg _ σ₃ ⟫ Proof.compCongR ratNeg (seqAtSubst σ₃ _ _ ⟫ seqAtCong pS3 pN3))))
        (ratPow2InvSubst σ₃ _ ⟫ ratPow2InvCong pK3))
  let eqSub := forallSubst σ _ ⟫ forallCong (forallSubst σ₁ _ ⟫ forallCong (forallSubst σ₂ _ ⟫ forallCong eqBody))
  validCong (Protop.Proof.sym eqSub) (forallIntroValid (forallIntroValid (forallIntroValid h)))

theorem modCauchyQIntro_isPure {Γ : Ob} {s : Γ ⟶ QSeq} {M : Γ ⟶ NatMod}
    {h : let Γ₃ := ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat
         let s₃ := s ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)
         let M₃ := M ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst : Γ₃ ⟶ Γ)
         let k₃ : Γ₃ ⟶ Ob.nat := (Mor.snd ∘ Mor.fst) ∘ Mor.fst
         let m₃ : Γ₃ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
         let n₃ : Γ₃ ⟶ Ob.nat := Mor.snd
         Valid (((modAt M₃ k₃ ≤ₙ m₃) ∧ₜ (modAt M₃ k₃ ≤ₙ n₃)) ⇒ₜ
           (ratAbsT (seqAt s₃ m₃ -ᵣ seqAt s₃ n₃) ≤ᵣ ratPow2InvT k₃))}
    (hs : s.isPure = Bool.true) (hM : M.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (modCauchyQIntro s M h).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := ratOb_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def modCauchyQModulus {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ ModCauchyQSeq) {k m n : Γ ⟶ Ob.nat}
    (hm : θ ⊢ₜ (modAt (modQMod ∘ p) k ≤ₙ m))
    (hn : θ ⊢ₜ (modAt (modQMod ∘ p) k ≤ₙ n)) :
    θ ⊢ₜ (ratAbsT (seqAt (modQSeq ∘ p) m -ᵣ seqAt (modQSeq ∘ p) n) ≤ᵣ ratPow2InvT k) :=
  let dp := compInc isModCauchyQSeq ∘ p
  let hAll : Valid (isModCauchyQSeq ∘ dp) :=
    validCong (Protop.Proof.ass isModCauchyQSeq (compInc isModCauchyQSeq) p) (validSubst p (compIncValid isModCauchyQSeq))
  let body1 : Pred ((QSeq ×ₜ NatMod) ×ₜ Ob.nat) :=
    forallₜ (X := Ob.nat) (forallₜ (X := Ob.nat) modCauchyQBody)
  let hF1 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (body1 ∘ (dp ×ₘ Mor.id))) :=
    validCong (forallSubst dp body1) hAll
  let hEl1 := forallElimValid hF1 k
  let τ₁ : Γ ⟶ ((QSeq ×ₜ NatMod) ×ₜ Ob.nat) := (dp ×ₘ Mor.id) ∘ Mor.pair Mor.id k
  let pDP1 : (Mor.fst ∘ τ₁) ≅ dp :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (dp ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap dp Mor.id) _ ⟫
    Protop.Proof.ass dp Mor.fst _ ⟫ Proof.compCongR dp (Protop.Proof.pair1 Mor.id k) ⟫ Protop.Proof.rightId dp
  let pK1 : (Mor.snd ∘ τ₁) ≅ k :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (dp ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap dp Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id k
  let hF2 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (forallₜ (X := Ob.nat) modCauchyQBody ∘ (τ₁ ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass body1 (dp ×ₘ Mor.id) _ ⟫ forallSubst τ₁ _) hEl1
  let hEl2 := forallElimValid hF2 m
  let τ₂ : Γ ⟶ (((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₁ ×ₘ Mor.id) ∘ Mor.pair Mor.id m
  let pT1 : (Mor.fst ∘ τ₂) ≅ τ₁ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (τ₁ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap τ₁ Mor.id) _ ⟫
    Protop.Proof.ass τ₁ Mor.fst _ ⟫ Proof.compCongR τ₁ (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId τ₁
  let pM2 : (Mor.snd ∘ τ₂) ≅ m :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (τ₁ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap τ₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id m
  let hF3 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (modCauchyQBody ∘ (τ₂ ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass (forallₜ modCauchyQBody) (τ₁ ×ₘ Mor.id) _ ⟫ forallSubst τ₂ modCauchyQBody) hEl2
  let hEl3 := forallElimValid hF3 n
  let τ₃ : Γ ⟶ ((((QSeq ×ₜ NatMod) ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₂ ×ₘ Mor.id) ∘ Mor.pair Mor.id n
  let pT2 : (Mor.fst ∘ τ₃) ≅ τ₂ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (τ₂ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.fstProdMap τ₂ Mor.id) _ ⟫
    Protop.Proof.ass τ₂ Mor.fst _ ⟫ Proof.compCongR τ₂ (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId τ₂
  let pP3 : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ τ₃) ≅ dp :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst τ₃ ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) pT2 ⟫
    Protop.Proof.ass Mor.fst Mor.fst τ₂ ⟫ Proof.compCongR Mor.fst pT1 ⟫ pDP1
  let pS3 : ((Mor.fst ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ τ₃) ≅ (modQSeq ∘ p) :=
    Protop.Proof.ass Mor.fst _ τ₃ ⟫ Proof.compCongR Mor.fst pP3 ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.fst (compInc isModCauchyQSeq) p)
  let pMod3 : ((Mor.snd ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∘ τ₃) ≅ (modQMod ∘ p) :=
    Protop.Proof.ass Mor.snd _ τ₃ ⟫ Proof.compCongR Mor.snd pP3 ⟫ Protop.Proof.sym (Protop.Proof.ass Mor.snd (compInc isModCauchyQSeq) p)
  let pK3 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ τ₃) ≅ k :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst τ₃ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) pT2 ⟫
    Protop.Proof.ass Mor.snd Mor.fst τ₂ ⟫ Proof.compCongR Mor.snd pT1 ⟫ pK1
  let pM3 : ((Mor.snd ∘ Mor.fst) ∘ τ₃) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst τ₃ ⟫ Proof.compCongR Mor.snd pT2 ⟫ pM2
  let pN3 : (Mor.snd ∘ τ₃) ≅ n :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (τ₂ ×ₘ Mor.id) _) ⟫ Proof.compCongL (Proof.sndProdMap τ₂ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id n
  let eqBody : (modCauchyQBody ∘ τ₃) ≅
      (((modAt (modQMod ∘ p) k ≤ₙ m) ∧ₜ (modAt (modQMod ∘ p) k ≤ₙ n)) ⇒ₜ
       (ratAbsT (seqAt (modQSeq ∘ p) m -ᵣ seqAt (modQSeq ∘ p) n) ≤ᵣ ratPow2InvT k)) :=
    impSubst τ₃ _ _ ⟫ impCong
      (andSubst τ₃ _ _ ⟫ andCong
        (natLeSubst τ₃ _ _ ⟫ natLeCong (modAtSubst τ₃ _ _ ⟫ modAtCong pMod3 pK3) pM3)
        (natLeSubst τ₃ _ _ ⟫ natLeCong (modAtSubst τ₃ _ _ ⟫ modAtCong pMod3 pK3) pN3))
      (ratLeSubst τ₃ _ _ ⟫ ratLeCong
        (Protop.Proof.ass ratAbs _ τ₃ ⟫ Proof.compCongR ratAbs
          (binComp ratAdd τ₃ _ _ ⟫ binCong ratAdd
            (seqAtSubst τ₃ _ _ ⟫ seqAtCong pS3 pM3)
            (Protop.Proof.ass ratNeg _ τ₃ ⟫ Proof.compCongR ratNeg (seqAtSubst τ₃ _ _ ⟫ seqAtCong pS3 pN3))))
        (ratPow2InvSubst τ₃ _ ⟫ ratPow2InvCong pK3))
  let hImp := entailsOfValid θ (validCong (Protop.Proof.ass modCauchyQBody (τ₂ ×ₘ Mor.id) _ ⟫ eqBody) hEl3)
  impElim hImp (andIntro hm hn)

theorem modCauchyQModulus_isPure {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ ModCauchyQSeq} {k m n : Γ ⟶ Ob.nat}
    {hm : θ ⊢ₜ (modAt (modQMod ∘ p) k ≤ₙ m)} {hn : θ ⊢ₜ (modAt (modQMod ∘ p) k ≤ₙ n)}
    (hp : p.isPure = Bool.true) (hhm : hm.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (modCauchyQModulus p hm hn).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := ratOb_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def reindexQTerm : (ModCauchyQSeq ×ₜ Ob.nat) ⟶ ℚₜ :=
  seqAt (modQSeq ∘ Mor.fst) (modAt (modMonotone ∘ (modQMod ∘ Mor.fst)) Mor.snd)

private theorem reindexQTerm_isPure : reindexQTerm.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @seqAt_isPure
  prove_pure

private def reindexQValid : Valid (isCauchyPred ∘ Mor.curry reindexQTerm) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ := (ModCauchyQSeq ×ₜ Ob.nat) ×ₜ Ob.nat
    let θ := tt (Γ := Γ)
    let p : Γ ⟶ ModCauchyQSeq := Mor.fst ∘ Mor.fst
    let m : Γ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let n : Γ ⟶ Ob.nat := Mor.snd
    let M := modQMod ∘ p
    let s := modQSeq ∘ p
    let M' := modMonotone ∘ M
    let gm := modAt M' m
    let gn := modAt M' n
    let evalQ (idx : Γ ⟶ Ob.nat) :
        (reindexQTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) idx) ≅ seqAt s (modAt M' idx) :=
      let σ := Mor.pair (Mor.fst ∘ Mor.fst) idx
      let pP : (Mor.fst (X := ModCauchyQSeq) (Y := Ob.nat) ∘ σ) ≅ p := Protop.Proof.pair1 _ _
      let pS : ((modQSeq ∘ Mor.fst) ∘ σ) ≅ s := Protop.Proof.ass modQSeq Mor.fst σ ⟫ Proof.compCongR modQSeq pP
      let pM : ((modQMod ∘ Mor.fst) ∘ σ) ≅ M := Protop.Proof.ass modQMod Mor.fst σ ⟫ Proof.compCongR modQMod pP
      let pMono : ((modMonotone ∘ (modQMod ∘ Mor.fst)) ∘ σ) ≅ M' := Protop.Proof.ass modMonotone (modQMod ∘ Mor.fst) σ ⟫ Proof.compCongR modMonotone pM
      seqAtSubst σ _ _ ⟫ seqAtCong pS (modAtSubst σ _ _ ⟫ modAtCong pMono (Protop.Proof.pair2 _ _))
    let hCore : θ ⊢ₜ (ratAbsT (seqAt s gm -ᵣ seqAt s gn) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
      orElimCtx (entailsOfValid θ (natLeTotality m n))
        (let C := θ ∧ₜ (m ≤ₙ n)
         let hKM := modMonotoneGe C M m
         let hKN := natLeTrans hKM (modMonotoneMono M (andElim2 θ (m ≤ₙ n)))
         ratLeTrans (modCauchyQModulus p hKM hKN)
           (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
             (ratAddLeMonoR (ratPow2InvT m) (ratLeOfLt (ratPow2InvPos C n)))))
        (let C := θ ∧ₜ (n ≤ₙ m)
         let hKN := modMonotoneGe C M n
         let hKM := natLeTrans hKN (modMonotoneMono M (andElim2 θ (n ≤ₙ m)))
         ratLeTrans (modCauchyQModulus p hKM hKN)
           (predCong (ratLeCong (rAddZeroL_cong ratRingOps _) (Protop.Proof.refl _))
             (ratAddLeMonoL (ratLeOfLt (ratPow2InvPos C m)) (ratPow2InvT n))))
    let hBd := predCong
      (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (binCong ratAdd (evalQ m) (Proof.compCongR ratNeg (evalQ n))))) (Protop.Proof.refl _))
      hCore
    cauchyLiftValid reindexQTerm (validOfTtEntails hBd))
  (by dsimp only [cauchyLiftValid]; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private theorem reindexQValid_isPure : reindexQValid.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := reindexQTerm_isPure; have _ := modMonotone_isPure
  have ⟨_, _⟩ := @modMonotoneOrderHelpers_isPure; have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @modCauchyQModulus_isPure; have _ := @cauchyLiftValid_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure
  have _ := @natLeTotality_isPure; have _ := @natLeTrans_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := @validOfTtEntails_isPure; have _ := qSeq_isPure; have _ := natMod_isPure
  have _ := ratOb_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  dsimp only [reindexQValid]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def reindexQSeq : ModCauchyQSeq ⟶ CauchySeq :=
  cauchyLift reindexQTerm reindexQValid

theorem reindexQSeq_isPure : reindexQSeq.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := reindexQTerm_isPure; have _ := reindexQValid_isPure; have _ := @cauchyLift_isPure
  prove_pure

private def cauchyAt_reindexQSeq {Γ : Ob} (p : Γ ⟶ ModCauchyQSeq) (k : Γ ⟶ Ob.nat) :
    cauchyAt (reindexQSeq ∘ p) k ≅
    seqAt (modQSeq ∘ p) (modAt (modMonotone ∘ (modQMod ∘ p)) k) :=
  let σ := Mor.pair p k
  let pS : ((modQSeq ∘ Mor.fst) ∘ σ) ≅ (modQSeq ∘ p) :=
    Protop.Proof.ass modQSeq Mor.fst σ ⟫ Proof.compCongR modQSeq (Protop.Proof.pair1 p k)
  let pM : ((modQMod ∘ Mor.fst) ∘ σ) ≅ (modQMod ∘ p) :=
    Protop.Proof.ass modQMod Mor.fst σ ⟫ Proof.compCongR modQMod (Protop.Proof.pair1 p k)
  let pMono : ((modMonotone ∘ (modQMod ∘ Mor.fst)) ∘ σ) ≅ (modMonotone ∘ (modQMod ∘ p)) :=
    Protop.Proof.ass modMonotone (modQMod ∘ Mor.fst) σ ⟫ Proof.compCongR modMonotone pM
  cauchyLiftAtComp reindexQTerm reindexQValid p k ⟫
  seqAtSubst σ _ _ ⟫ seqAtCong pS (modAtSubst σ _ _ ⟫ modAtCong pMono (Protop.Proof.pair2 p k))

private theorem cauchyAt_reindexQSeq_isPure {Γ : Ob} {p : Γ ⟶ ModCauchyQSeq} {k : Γ ⟶ Ob.nat}
    (hp : p.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (cauchyAt_reindexQSeq p k).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := reindexQTerm_isPure; have _ := reindexQValid_isPure; have _ := reindexQSeq_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := modMonotone_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure; have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := ratOb_isPure
  prove_pure

def realCModRatLim : ModCauchyQSeq ⟶ ℝ_C :=
  realCProj ∘ reindexQSeq

theorem realCModRatLim_isPure : realCModRatLim.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := reindexQSeq_isPure; prove_pure

def realCModRatLimDyadicSpec {Γ : Ob} {θ : Pred Γ} (p : Γ ⟶ ModCauchyQSeq) (k n : Γ ⟶ Ob.nat)
    (hn : θ ⊢ₜ (modAt (modQMod ∘ p) (natSucT k) ≤ₙ n)) :
    θ ⊢ₜ realCDistLe (realCModRatLim ∘ p) (realCOfRat (seqAt (modQSeq ∘ p) n)) (ratPow2InvT k) :=
  let sk := natSucT k
  let rs := reindexQSeq ∘ p
  let s := modQSeq ∘ p
  let M := modQMod ∘ p
  let N₁ := modAt (modMonotone ∘ M) sk
  let q₁ := seqAt s N₁
  let qn := seqAt s n
  let eSK := ratPow2InvT sk
  let eK := ratPow2InvT k
  let eqAt := cauchyAt_reindexQSeq p sk
  let hUp0 := predCong
    (realCLeCong (Protop.Proof.sym (Protop.Proof.ass realCProj reindexQSeq p))
      (Proof.compCongR realCOfRatMor (binCong ratAdd eqAt (Protop.Proof.refl eSK))))
    (cauchyAtRadiusUpper θ rs sk)
  let hLow0 := predCong
    (realCLeCong
      (Proof.compCongR realCOfRatMor (binCong ratAdd eqAt (Protop.Proof.refl (ratNegT eSK))))
      (Protop.Proof.sym (Protop.Proof.ass realCProj reindexQSeq p)))
    (cauchyAtRadiusLower θ rs sk)
  let hMod := modCauchyQModulus p (modMonotoneGe θ M sk) hn
  let hAbs := iffValidFwd (ratAbsSubLeIff q₁ qn eSK) hMod
  let hUpRat : θ ⊢ₜ ((q₁ +ᵣ eSK) ≤ᵣ (qn +ᵣ eK)) :=
    predCong (ratLeCong (Protop.Proof.refl _)
      (ratPoly3 qn eSK eSK (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl ⟫
       binCong ratAdd (Protop.Proof.refl qn) (ratPow2InvHalf_cong k)))
      (ratAddLeMonoL (andElim1Ctx hAbs) eSK)
  let hLowRat : θ ⊢ₜ ((qn -ᵣ eK) ≤ᵣ (q₁ -ᵣ eSK)) :=
    predCong (ratLeCong (Protop.Proof.refl _)
      (binCong ratAdd (Protop.Proof.refl (q₁ +ᵣ eSK)) (Proof.compCongR ratNeg (Protop.Proof.sym (ratPow2InvHalf_cong k))) ⟫
       ratPoly2 q₁ eSK (.sub (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 1))) (.sub (.atom 0) (.atom 1)) rfl))
      (ratAddLeMonoL (andElim2Ctx hAbs) (ratNegT eK))
  let hUpC : θ ⊢ₜ ((realCModRatLim ∘ p) ≤c (realCOfRat qn +c realCOfRat eK)) :=
    realCLeTrans hUp0
      (predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCOfRatAdd_cong qn eK)))
        (iffValidBwd (realCOfRatLeIff (q₁ +ᵣ eSK) (qn +ᵣ eK)) hUpRat))
  let hLowC : θ ⊢ₜ ((realCOfRat qn -c realCOfRat eK) ≤c (realCModRatLim ∘ p)) :=
    realCLeTrans
      (predCong (realCLeCong (Protop.Proof.sym (realCOfRatSub_cong qn eK)) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLeIff (qn -ᵣ eK) (q₁ -ᵣ eSK)) hLowRat))
      hLow0
  andIntro hUpC hLowC

theorem realCModRatLimDyadicSpec_isPure {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ ModCauchyQSeq} {k n : Γ ⟶ Ob.nat}
    {hn : θ ⊢ₜ (modAt (modQMod ∘ p) (natSucT k) ≤ₙ n)}
    (hp : p.isPure = Bool.true) (hk : k.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (realCModRatLimDyadicSpec p k n hn).isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := reindexQSeq_isPure; have _ := realCModRatLim_isPure
  have _ := @cauchyAt_reindexQSeq_isPure; have _ := @cauchyAtRadiusUpper_isPure; have _ := @cauchyAtRadiusLower_isPure
  have _ := @modCauchyQModulus_isPure; have ⟨_, _⟩ := @modMonotoneOrderHelpers_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatSub_cong_isPure; have _ := @realCOfRatLeIff_isPure
  have _ := @realCLeTrans_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @predCong_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := modMonotone_isPure; have _ := @modAt_isPure; have _ := @seqAt_isPure
  have _ := realCProj_isPure; have _ := realCOfRatMor_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCLeOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := ratOb_isPure
  prove_pure

def realCModRatLimSpec :
    Valid (forallₜ (Γ := ModCauchyQSeq) (X := ℚₜ)
      ((ratZeroT <ᵣ Mor.snd) ⇒ₜ
       existsₜ (Γ := ModCauchyQSeq ×ₜ ℚₜ) (X := Ob.nat)
         (forallₜ (Γ := (ModCauchyQSeq ×ₜ ℚₜ) ×ₜ Ob.nat) (X := Ob.nat)
           ((Mor.snd (X := ModCauchyQSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ Mor.fst ≤ₙ Mor.snd) ⇒ₜ
            realCDistLe
              (realCModRatLim ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst))
              (realCOfRat (seqAt (modQSeq ∘ ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) Mor.snd))
              ((Mor.snd (X := ModCauchyQSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ Mor.fst))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Γ₁ := ModCauchyQSeq ×ₜ ℚₜ
    let p₁ : Γ₁ ⟶ ModCauchyQSeq := Mor.fst
    let ε₁ : Γ₁ ⟶ ℚₜ := Mor.snd
    let θ₁ : Pred Γ₁ := ratZeroT <ᵣ ε₁
    let k₁ := ratPow2InvWitness ε₁
    let N₁ := modAt (modQMod ∘ p₁) (natSucT k₁)
    let Γ₂ := (Γ₁ ×ₜ Ob.nat) ×ₜ Ob.nat
    let p₂ := (p₁ ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)
    let ε₂ := (ε₁ ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)
    let N₂ := Mor.snd (X := Γ₁) (Y := Ob.nat) ∘ Mor.fst
    let n₂ : Γ₂ ⟶ Ob.nat := Mor.snd
    let bodyAll : Pred ((Γ₁ ×ₜ Ob.nat) ×ₜ Ob.nat) :=
      (N₂ ≤ₙ n₂) ⇒ₜ realCDistLe (realCModRatLim ∘ p₂) (realCOfRat (seqAt (modQSeq ∘ p₂) n₂)) ε₂
    let σN := Mor.pair (Mor.id (X := Γ₁)) N₁
    let m := σN ×ₘ Mor.id (X := Ob.nat)
    let compFst2M {X : Ob} (f : Γ₁ ⟶ X) :
        (((f ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) ∘ Mor.fst (X := Γ₁ ×ₜ Ob.nat) (Y := Ob.nat)) ∘ m) ≅
        (f ∘ Mor.fst (X := Γ₁) (Y := Ob.nat)) :=
      Protop.Proof.ass (f ∘ Mor.fst) Mor.fst m ⟫
      Proof.compCongR (f ∘ Mor.fst) (Proof.fstProdMap σN Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (f ∘ Mor.fst) σN Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.ass f Mor.fst σN ⟫ Proof.compCongR f (Protop.Proof.pair1 (Mor.id (X := Γ₁)) N₁) ⟫ Protop.Proof.rightId f) Mor.fst
    let pN : (N₂ ∘ m) ≅ (N₁ ∘ Mor.fst) :=
      Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σN Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd σN Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 Mor.id N₁) Mor.fst
    let pN2 : (n₂ ∘ m) ≅ Mor.snd := Proof.sndProdMap σN Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let eqM : (bodyAll ∘ m) ≅
        (((N₁ ∘ Mor.fst) ≤ₙ Mor.snd) ⇒ₜ
         realCDistLe (realCModRatLim ∘ (p₁ ∘ Mor.fst)) (realCOfRat (seqAt (modQSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd)) (ε₁ ∘ Mor.fst)) :=
      impSubst m _ _ ⟫ impCong
        (natLeSubst m _ _ ⟫ natLeCong pN pN2)
        (realCDistLeSubst m _ _ _ ⟫ realCDistLeCong
          (Protop.Proof.ass realCModRatLim p₂ m ⟫ Proof.compCongR realCModRatLim (compFst2M p₁))
          (Protop.Proof.ass realCOfRatMor _ m ⟫ Proof.compCongR realCOfRatMor
            (seqAtSubst m _ _ ⟫ seqAtCong (Protop.Proof.ass modQSeq p₂ m ⟫ Proof.compCongR modQSeq (compFst2M p₁)) pN2))
          (compFst2M ε₁))
    let eqForall : (forallₜ bodyAll ∘ σN) ≅
        forallₜ (((N₁ ∘ Mor.fst) ≤ₙ Mor.snd) ⇒ₜ
          realCDistLe (realCModRatLim ∘ (p₁ ∘ Mor.fst)) (realCOfRat (seqAt (modQSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd)) (ε₁ ∘ Mor.fst)) :=
      forallSubst σN bodyAll ⟫ forallCong eqM
    let hBody1 : ((θ₁ ∘ Mor.fst) ∧ₜ ((N₁ ∘ Mor.fst) ≤ₙ Mor.snd)) ⊢ₜ
        realCDistLe (realCModRatLim ∘ (p₁ ∘ Mor.fst)) (realCOfRat (seqAt (modQSeq ∘ (p₁ ∘ Mor.fst)) Mor.snd)) (ε₁ ∘ Mor.fst) :=
      let C := (θ₁ ∘ Mor.fst) ∧ₜ ((N₁ ∘ Mor.fst) ≤ₙ Mor.snd)
      let π₁ := Mor.fst (X := Γ₁) (Y := Ob.nat)
      let eqK := ratPow2InvWitnessSubst π₁ ε₁
      let eqN1 : (N₁ ∘ π₁) ≅ modAt (modQMod ∘ (p₁ ∘ π₁)) (natSucT (ratPow2InvWitness (ε₁ ∘ π₁))) :=
        modAtSubst π₁ (modQMod ∘ p₁) (natSucT k₁) ⟫
        modAtCong (Protop.Proof.ass modQMod p₁ π₁) (Protop.Proof.ass Mor.suc k₁ π₁ ⟫ Proof.compCongR Mor.suc eqK)
      let hGeMod := entailsCong (Protop.Proof.refl C) (natLeCong eqN1 (Protop.Proof.refl Mor.snd)) (andElim2 _ _)
      let hDy := realCModRatLimDyadicSpec (p₁ ∘ π₁) (ratPow2InvWitness (ε₁ ∘ π₁)) Mor.snd hGeMod
      let hEpsPos := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst π₁ ratZeroT ε₁ ⟫ ratLtCong (ratZeroSubst π₁) (Protop.Proof.refl _)) (entailsSubst π₁ (entailsRefl θ₁)))
      let hPowLt := ratLeOfLt (ratPow2InvLt hEpsPos)
      realCDistLeMono hDy hPowLt
    let hEx := existsIntroCtx N₁
      (entailsCong (Protop.Proof.refl θ₁) (Protop.Proof.sym eqForall) (forallIntro (impIntro hBody1)))
    forallIntroValid (impIntroValid hEx))
  (by dsimp only; exact forallIntroValid_extEq _)

theorem realCModRatLimSpec_isPure : realCModRatLimSpec.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := realCModRatLim_isPure; have _ := @realCModRatLimDyadicSpec_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvWitnessSubst_isPure
  have ⟨_, _⟩ := @modAtHelpers_isPure; have _ := @modAt_isPure
  have _ := @realCDistMono_isPure; have _ := @realCDistLeSubst_isPure; have _ := @realCDistLeCong_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure; have _ := @seqAt_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratPow2InvAnti_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @ratPow2InvLt_isPure
  have _ := qSeq_isPure; have _ := natMod_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCOfRatMor_isPure; have _ := realCLeOp_isPure
  have _ := ratLtOp_isPure; have _ := ratPow2Inv_isPure
  dsimp only [realCModRatLimSpec]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

end Protop.Analysis







