/-
  Protop/Analysis/Rat.lean

  Constructive ordered field of rational numbers ℚₜ inside Protop's pure free topos:
  - Quotient object `ℚₜ` from `(ℤₜ ×ₜ Ob.nat)` modulo cross-multiplication (`n₁ * (d₂' + 1) = n₂ * (d₁' + 1)`).
  - Pure field operations (`ratNeg`, `ratAdd`, `ratMul`, `ratSub`, `ratInvTotal`).
  - Commutative ring laws + instantiation of `CommRingOps ℚₜ` & `ratPoly1..4`.
  - Pure `ratFloorNat : ℚₜ ⟶ Ob.nat` via `natDivT`.
  - All constructions and proofs are verified pure (zero axioms).
-/
import Protop.Analysis.Int

namespace Protop.Analysis

open Protop.Internal

private theorem intOfNatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatSubst σ n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

-- ============================================================
-- 1. Raw Pairs (n, d'), Denominator, Equivalence, Quotient ℚₜ
-- ============================================================

def ratRaw : Ob := ℤₜ ×ₜ Ob.nat

theorem ratRaw_isPure : ratRaw.isPure = Bool.true := by
  have _ := intOb_isPure
  prove_pure

def ratDen {Γ : Ob} (d' : Γ ⟶ Ob.nat) : Γ ⟶ ℤₜ :=
  intOfNat (natSucT d')

theorem ratDen_isPure {Γ : Ob} {d' : Γ ⟶ Ob.nat} (hd' : d'.isPure = Bool.true) :
    (ratDen d').isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

def ratDenSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d' : Γ ⟶ Ob.nat) :
    (ratDen d' ∘ σ) ≅ ratDen (d' ∘ σ) :=
  intOfNatSubst σ (natSucT d') ⟫ Proof.compCongR intOfNatMor (Protop.Proof.ass Mor.suc d' σ)

theorem ratDenSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d' : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratDenSubst σ d').isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  have _ := @intOfNatSubst_isPure
  prove_pure

private def ratDenPosUniv : Valid (intZeroT (Γ := Ob.nat) <ᵢ ratDen Mor.id) := Protop.Proof.delayFalse (fun () =>
  validOfTtEntails (predCong
    (intLtCong (Protop.Proof.sym (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Ob.nat))) (Protop.Proof.refl _))
    (iffValidBwd (intOfNatLtIff natZeroT (natSucT (Mor.id (X := Ob.nat)))) (natZeroLtSuc (tt (Γ := Ob.nat)) Mor.id))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (predCong_extEq _ _ (iffValidBwd_extEq _ _)))

private theorem ratDenPosUniv_isPure : ratDenPosUniv.isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intLtOp_isPure; have _ := intZeroUniv_isPure
  have _ := @intOfNatLtIff_isPure; have _ := @natZeroLtSuc_isPure
  have _ := @predCong_isPure; have _ := @iffValidBwd_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

def ratDenPos {Γ : Ob} (θ : Pred Γ) (d' : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (intZeroT <ᵢ ratDen d') :=
  let eqSub : ((intZeroT (Γ := Ob.nat) <ᵢ ratDen Mor.id) ∘ d') ≅ (intZeroT <ᵢ ratDen d') :=
    intLtSubst d' intZeroT (ratDen (Mor.id (X := Ob.nat))) ⟫
    intLtCong (intZeroSubst d')
      (ratDenSubst d' (Mor.id (X := Ob.nat)) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.leftId d')))
  entailsOfValid θ (validCong eqSub (validSubst d' ratDenPosUniv))

theorem ratDenPos_isPure {Γ : Ob} {θ : Pred Γ} {d' : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratDenPos θ d').isPure = Bool.true := by
  have _ := ratDenPosUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @ratDenSubst_isPure
  have _ := intOfNatMor_isPure; have _ := intLtOp_isPure; have _ := intZeroUniv_isPure
  prove_pure

def ratDenZero_cong {Γ : Ob} : ratDen (natZeroT (Γ := Γ)) ≅ intOneT :=
  Proof.compCongR intOfNatMor (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ))) ⟫
  Protop.Proof.sym (Protop.Proof.ass intOfNatMor (Mor.numeral 1) (Mor.bang Γ))

theorem ratDenZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratDenZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

def dProd {Γ : Ob} (d₁' d₂' : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  (d₁' *ₙ d₂') +ₙ (d₁' +ₙ d₂')

theorem dProd_isPure {Γ : Ob} {d₁' d₂' : Γ ⟶ Ob.nat}
    (h₁ : d₁'.isPure = Bool.true) (h₂ : d₂'.isPure = Bool.true) :
    (dProd d₁' d₂').isPure = Bool.true := by prove_pure

def dProdSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d₁' d₂' : Γ ⟶ Ob.nat) :
    (dProd d₁' d₂' ∘ σ) ≅ dProd (d₁' ∘ σ) (d₂' ∘ σ) :=
  binComp add σ (d₁' *ₙ d₂') (d₁' +ₙ d₂') ⟫
  binCong add (binComp mul σ d₁' d₂') (binComp add σ d₁' d₂')

def dProdCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) : dProd a₁ b₁ ≅ dProd a₂ b₂ :=
  binCong add (binCong mul ha hb) (binCong add ha hb)

theorem dProdCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ Ob.nat}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (dProdCong ha hb).isPure = Bool.true := by prove_pure

def natSuc_dProd_cong {Γ : Ob} (d₁' d₂' : Γ ⟶ Ob.nat) :
    natSucT (dProd d₁' d₂') ≅ (natSucT d₁' *ₙ natSucT d₂') :=
  natPoly2 d₁' d₂'
    (.suc (.add (.mul (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))))
    (.mul (.suc (.atom 0)) (.suc (.atom 1))) rfl

def ratDen_dProd_cong {Γ : Ob} (d₁' d₂' : Γ ⟶ Ob.nat) :
    ratDen (dProd d₁' d₂') ≅ (ratDen d₁' *ᵢ ratDen d₂') :=
  Proof.compCongR intOfNatMor (natSuc_dProd_cong d₁' d₂') ⟫
  Protop.Proof.sym (intOfNatMul_cong (natSucT d₁') (natSucT d₂'))

theorem dProdSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {d₁' d₂' : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (h₁ : d₁'.isPure = Bool.true) (h₂ : d₂'.isPure = Bool.true) :
    (dProdSubst σ d₁' d₂').isPure = Bool.true := by prove_pure

theorem ratDen_dProd_cong_isPure {Γ : Ob} {d₁' d₂' : Γ ⟶ Ob.nat}
    (h₁ : d₁'.isPure = Bool.true) (h₂ : d₂'.isPure = Bool.true) :
    (ratDen_dProd_cong d₁' d₂').isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  have _ := @intOfNatMul_cong_isPure
  prove_pure

def ratRel : Pred (ratRaw ×ₜ ratRaw) := Mor.delayOther (fun () =>
  let n₁ := Mor.fst ∘ Mor.fst
  let d₁' := Mor.snd ∘ Mor.fst
  let n₂ := Mor.fst ∘ Mor.snd
  let d₂' := Mor.snd ∘ Mor.snd
  ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')))
  (by dsimp only [eq]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

theorem ratRel_isPure : ratRel.isPure = Bool.true := by
  have _ := ratRaw_isPure
  have _ := intOb_isPure
  have _ := intMul_isPure
  have _ := intOfNatMor_isPure
  prove_pure

private def ratRawPairEta {Γ : Ob} (p : Γ ⟶ ratRaw) :
    p ≅ Mor.pair (Mor.fst ∘ p) (Mor.snd ∘ p) :=
  Protop.Proof.sym (Protop.Proof.leftId p) ⟫
  Proof.compCongL (Protop.Proof.sym Proof.pairEta) p ⟫
  Protop.Proof.pairComp Mor.fst Mor.snd p

private theorem ratRawPairEta_isPure {Γ : Ob} {p : Γ ⟶ ratRaw} (hp : p.isPure = Bool.true) :
    (ratRawPairEta p).isPure = Bool.true := by
  have _ := ratRaw_isPure
  prove_pure

private def ratRelPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratRel ∘ Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')) ≅
      ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) :=
  let σ : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  eqSubstMap σ _ _ ⟫
  eqCongTerm
    (binComp intMul σ (Mor.fst ∘ Mor.fst) (ratDen (Mor.snd ∘ Mor.snd)) ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 n₁ d₁')
       (ratDenSubst σ (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂'))))
    (binComp intMul σ (Mor.fst ∘ Mor.snd) (ratDen (Mor.snd ∘ Mor.fst)) ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 n₂ d₂')
       (ratDenSubst σ (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁'))))

private def ratRelRefl : Valid (ratRel ∘ Mor.pair Mor.id Mor.id) := Protop.Proof.delay fun () =>
  let p := Mor.pair (Mor.id (X := ratRaw)) Mor.id
  let eqSub : (ratRel ∘ p) ≅ ((Mor.fst *ᵢ ratDen Mor.snd) =ₜ (Mor.fst *ᵢ ratDen Mor.snd)) :=
    eqSubstMap p _ _ ⟫
    eqCongTerm
      (binComp intMul p (Mor.fst ∘ Mor.fst) (ratDen (Mor.snd ∘ Mor.snd)) ⟫
       binCong intMul
         (Protop.Proof.ass Mor.fst Mor.fst p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst)
         (ratDenSubst p (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
           (Protop.Proof.ass Mor.snd Mor.snd p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd))))
      (binComp intMul p (Mor.fst ∘ Mor.snd) (ratDen (Mor.snd ∘ Mor.fst)) ⟫
       binCong intMul
         (Protop.Proof.ass Mor.fst Mor.snd p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst)
         (ratDenSubst p (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
           (Protop.Proof.ass Mor.snd Mor.fst p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd))))
  validCong (Protop.Proof.sym eqSub) (eqRefl (Mor.fst *ᵢ ratDen Mor.snd))

private def ratRelSymm : ratRel ⊢ₜ (ratRel ∘ Mor.pair Mor.snd Mor.fst) := Protop.Proof.delay fun () =>
  let s := Mor.pair (Mor.snd (X := ratRaw) (Y := ratRaw)) Mor.fst
  let eqSub : (ratRel ∘ s) ≅ ((Mor.fst ∘ Mor.snd *ᵢ ratDen (Mor.snd ∘ Mor.fst)) =ₜ (Mor.fst ∘ Mor.fst *ᵢ ratDen (Mor.snd ∘ Mor.snd))) :=
    eqSubstMap s _ _ ⟫
    eqCongTerm
      (binComp intMul s (Mor.fst ∘ Mor.fst) (ratDen (Mor.snd ∘ Mor.snd)) ⟫
       binCong intMul
         (Protop.Proof.ass Mor.fst Mor.fst s ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.snd Mor.fst))
         (ratDenSubst s (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
           (Protop.Proof.ass Mor.snd Mor.snd s ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.snd Mor.fst)))))
      (binComp intMul s (Mor.fst ∘ Mor.snd) (ratDen (Mor.snd ∘ Mor.fst)) ⟫
       binCong intMul
         (Protop.Proof.ass Mor.fst Mor.snd s ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.snd Mor.fst))
         (ratDenSubst s (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
           (Protop.Proof.ass Mor.snd Mor.fst s ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.snd Mor.fst)))))
  entailsCong (Protop.Proof.refl ratRel) (Protop.Proof.sym eqSub) (eqSymm (entailsRefl ratRel))

private def ratRelTrans :
    ((ratRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (ratRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ⊢ₜ
      (ratRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) := Protop.Proof.delay fun () =>
  let ctx := (ratRaw ×ₜ ratRaw) ×ₜ ratRaw
  let ant := (ratRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
             (ratRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)
  let x : ctx ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ctx ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ctx ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let compRelEq := fun (u v : ctx ⟶ ratRaw) =>
    Proof.compCongR ratRel (Protop.Proof.pairCong (ratRawPairEta u) (ratRawPairEta v)) ⟫
    ratRelPair_cong (Mor.fst ∘ u) (Mor.snd ∘ u) (Mor.fst ∘ v) (Mor.snd ∘ v)
  let h12 : ant ⊢ₜ ((n₁ *ᵢ D₂) =ₜ (n₂ *ᵢ D₁)) :=
    entailsCong (Protop.Proof.refl ant) (compRelEq x y) (andElim1 _ _)
  let h23 : ant ⊢ₜ ((n₂ *ᵢ D₃) =ₜ (n₃ *ᵢ D₂)) :=
    entailsCong (Protop.Proof.refl ant) (compRelEq y z) (andElim2 _ _)
  let step1 : ant ⊢ₜ (((n₁ *ᵢ D₃) *ᵢ D₂) =ₜ ((n₁ *ᵢ D₂) *ᵢ D₃)) :=
    entailsOfValid ant (eqOfProof (intPoly3 n₁ D₂ D₃
      (.mul (.mul (.atom 0) (.atom 2)) (.atom 1))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl))
  let step2 : ant ⊢ₜ (((n₁ *ᵢ D₂) *ᵢ D₃) =ₜ ((n₂ *ᵢ D₁) *ᵢ D₃)) :=
    eqBinCong intMul h12 (eqReflEntails ant D₃)
  let step3 : ant ⊢ₜ (((n₂ *ᵢ D₁) *ᵢ D₃) =ₜ ((n₂ *ᵢ D₃) *ᵢ D₁)) :=
    entailsOfValid ant (eqOfProof (intPoly3 n₂ D₁ D₃
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
      (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl))
  let step4 : ant ⊢ₜ (((n₂ *ᵢ D₃) *ᵢ D₁) =ₜ ((n₃ *ᵢ D₂) *ᵢ D₁)) :=
    eqBinCong intMul h23 (eqReflEntails ant D₁)
  let step5 : ant ⊢ₜ (((n₃ *ᵢ D₂) *ᵢ D₁) =ₜ ((n₃ *ᵢ D₁) *ᵢ D₂)) :=
    entailsOfValid ant (eqOfProof (intPoly3 n₃ D₁ D₂
      (.mul (.mul (.atom 0) (.atom 2)) (.atom 1))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl))
  let hMul : ant ⊢ₜ (((n₁ *ᵢ D₃) *ᵢ D₂) =ₜ ((n₃ *ᵢ D₁) *ᵢ D₂)) :=
    eqTrans step1 (eqTrans step2 (eqTrans step3 (eqTrans step4 step5)))
  let h13 : ant ⊢ₜ ((n₁ *ᵢ D₃) =ₜ (n₃ *ᵢ D₁)) :=
    intMulCancelR (ratDenPos ant d₂') hMul
  entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym (compRelEq x z)) h13

private theorem ratRelRefl_isPure : ratRelRefl.isPure = Bool.true := by
  have _ := ratRel_isPure
  have _ := @ratDenSubst_isPure
  prove_pure

private theorem ratRelSymm_isPure : ratRelSymm.isPure = Bool.true := by
  have _ := ratRel_isPure
  have _ := @ratDenSubst_isPure
  prove_pure

private theorem ratRelTrans_isPure : ratRelTrans.isPure = Bool.true := by
  have _ := ratRel_isPure
  have _ := @ratRawPairEta_isPure
  have _ := @ratDenSubst_isPure
  have _ := @ratDenPos_isPure
  have _ := @intMulCancelR_isPure
  have _ := intRingOps_isPure
  have _ := @rMulComm_cong_isPure
  have _ := @rMulAssoc_cong_isPure
  prove_pure

def ratEquiv : EquivRel ratRaw :=
  EquivRel.mk ratRel ratRelRefl ratRelSymm ratRelTrans

theorem ratEquiv_isPure : ratEquiv.isPure = Bool.true :=
  EquivRel.mk_isPure ratRel_isPure ratRelRefl_isPure ratRelSymm_isPure ratRelTrans_isPure

def ℚₜ : Ob := quotOb ratEquiv

theorem ratOb_isPure : ℚₜ.isPure = Bool.true :=
  quotOb_isPure ratEquiv_isPure

def ratProj : ratRaw ⟶ ℚₜ := Mor.delayOther (fun () => quotProj ratEquiv)
  (by dsimp only [quotProj, compLift]; rfl)

private theorem ratProj_shape : ratProj.shape = .other :=
  Mor.delayOther_shape _ _

theorem ratProj_isPure : ratProj.isPure = Bool.true :=
  Mor.delayOther_isPure (quotProj_isPure ratEquiv_isPure)

def ratPair {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratProj ∘ Mor.pair n d'

def ratFromRaw {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratPair n d'

def ratOfIntMor : ℤₜ ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratProj ∘ Mor.pair Mor.id natZeroT)
  (Mor.comp_shape_other _ _ ratProj_shape)

private theorem ratOfIntMor_shape : ratOfIntMor.shape = .other :=
  Mor.delayOther_shape _ _

def ratOfInt {Γ : Ob} (n : Γ ⟶ ℤₜ) : Γ ⟶ ℚₜ :=
  ratOfIntMor ∘ n

def ratOfNatMor : Ob.nat ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratOfIntMor ∘ intOfNatMor)
  (Mor.comp_shape_other _ _ ratOfIntMor_shape)

def ratOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratOfNatMor ∘ n

def ratZeroUniv : Ob.top ⟶ ℚₜ := Mor.delayOther (fun () => ratOfIntMor ∘ intZeroUniv)
  (Mor.comp_shape_other _ _ ratOfIntMor_shape)
def ratOneUniv  : Ob.top ⟶ ℚₜ := Mor.delayOther (fun () => ratOfIntMor ∘ intOneUniv)
  (Mor.comp_shape_other _ _ ratOfIntMor_shape)

def ratZeroT {Γ : Ob} : Γ ⟶ ℚₜ := ratZeroUniv ∘ Mor.bang Γ
def ratOneT  {Γ : Ob} : Γ ⟶ ℚₜ := ratOneUniv ∘ Mor.bang Γ
def ratNumT  {Γ : Ob} (n : Nat) : Γ ⟶ ℚₜ := ratOfNat (natNumT n)

theorem ratPair_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratPair n d').isPure = Bool.true := by
  have _ := ratProj_isPure
  prove_pure

theorem ratFromRaw_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratFromRaw n d').isPure = Bool.true :=
  ratPair_isPure hn hd'

theorem ratOfIntMor_isPure : ratOfIntMor.isPure = Bool.true := by
  have _ := ratProj_isPure
  prove_pure

theorem ratOfInt_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} (hn : n.isPure = Bool.true) :
    (ratOfInt n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure
  prove_pure

theorem ratOfNatMor_isPure : ratOfNatMor.isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure
  prove_pure

theorem ratOfNat_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratOfNat n).isPure = Bool.true := by
  have _ := ratOfNatMor_isPure
  prove_pure

theorem ratZeroUniv_isPure : ratZeroUniv.isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem ratOneUniv_isPure : ratOneUniv.isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOneUniv_isPure
  prove_pure

theorem ratZeroT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratZeroT (Γ := Γ)).isPure = Bool.true := by
  have _ := ratZeroUniv_isPure
  prove_pure

theorem ratOneT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratOneT (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOneUniv_isPure
  prove_pure

theorem ratNumT_isPure {Γ : Ob} (n : Nat) (hΓ : Γ.isPure = Bool.true) :
    (ratNumT (Γ := Γ) n).isPure = Bool.true := by
  have _ := ratOfNatMor_isPure
  prove_pure

def ratOfIntPair_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) :
    ratOfInt n ≅ ratPair n natZeroT :=
  Protop.Proof.ass ratProj (Mor.pair Mor.id natZeroT) n ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairComp Mor.id natZeroT n ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId n) (natZeroSubst n))

def ratOfNatPair_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    ratOfNat n ≅ ratPair (intOfNat n) natZeroT :=
  Protop.Proof.ass ratOfIntMor intOfNatMor n ⟫ ratOfIntPair_cong (intOfNat n)

def ratZeroPair_cong {Γ : Ob} : ratZeroT (Γ := Γ) ≅ ratPair intZeroT natZeroT :=
  Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang Γ) ⟫ ratOfIntPair_cong intZeroT

def ratOnePair_cong {Γ : Ob} : ratOneT (Γ := Γ) ≅ ratPair intOneT natZeroT :=
  Protop.Proof.ass ratOfIntMor intOneUniv (Mor.bang Γ) ⟫ ratOfIntPair_cong intOneT

theorem ratOfIntPair_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} (hn : n.isPure = Bool.true) :
    (ratOfIntPair_cong n).isPure = Bool.true := by
  have _ := ratProj_isPure
  prove_pure

theorem ratOfNatPair_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratOfNatPair_cong n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure
  have _ := @ratOfIntPair_cong_isPure
  prove_pure

theorem ratZeroPair_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratZeroPair_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intZeroUniv_isPure
  have _ := @ratOfIntPair_cong_isPure
  prove_pure

theorem ratOnePair_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratOnePair_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOneUniv_isPure
  have _ := @ratOfIntPair_cong_isPure
  prove_pure

def ratPairComp {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    (ratPair n d' ∘ σ) ≅ ratPair (n ∘ σ) (d' ∘ σ) :=
  Protop.Proof.ass ratProj (Mor.pair n d') σ ⟫ Proof.compCongR ratProj (Protop.Proof.pairComp n d' σ)

theorem ratPairComp_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratPairComp σ n d').isPure = Bool.true := by
  have _ := ratProj_isPure
  prove_pure

def ratOfIntSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ ℤₜ) :
    (ratOfInt n ∘ σ) ≅ ratOfInt (n ∘ σ) :=
  Protop.Proof.ass ratOfIntMor n σ

def ratOfNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (ratOfNat n ∘ σ) ≅ ratOfNat (n ∘ σ) :=
  Protop.Proof.ass ratOfNatMor n σ

def ratZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) :
    (ratZeroT (Γ := Γ) ∘ σ) ≅ ratZeroT :=
  Protop.Proof.ass ratZeroUniv (Mor.bang Γ) σ ⟫ Proof.compCongR ratZeroUniv (Proof.bangComp σ)

def ratOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) :
    (ratOneT (Γ := Γ) ∘ σ) ≅ ratOneT :=
  Protop.Proof.ass ratOneUniv (Mor.bang Γ) σ ⟫ Proof.compCongR ratOneUniv (Proof.bangComp σ)

theorem ratZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (ratZeroSubst σ).isPure = Bool.true := by
  have _ := ratZeroUniv_isPure
  prove_pure

theorem ratOneSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (ratOneSubst σ).isPure = Bool.true := by
  have _ := ratOneUniv_isPure
  prove_pure

theorem ratOfIntSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ ℤₜ}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfIntSubst σ n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure
  prove_pure

theorem ratOfNatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatSubst σ n).isPure = Bool.true := by
  have _ := ratOfNatMor_isPure
  prove_pure

def ratPairSound {Γ : Ob} {θ : Pred Γ}
    {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat} {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁'))) :
    θ ⊢ₜ (ratPair n₁ d₁' =ₜ ratPair n₂ d₂') :=
  let σ : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  let hRel : θ ⊢ₜ (ratRel ∘ σ) :=
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (ratRelPair_cong n₁ d₁' n₂ d₂')) h
  let hQ := entailsTrans hRel (entailsSubst σ (quotSound ratEquiv))
  let eqPair : (((ratProj ∘ Mor.fst) =ₜ (ratProj ∘ Mor.snd)) ∘ σ) ≅ (ratPair n₁ d₁' =ₜ ratPair n₂ d₂') :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass ratProj Mor.fst σ ⟫ Proof.compCongR ratProj (Protop.Proof.pair1 _ _))
      (Protop.Proof.ass ratProj Mor.snd σ ⟫ Proof.compCongR ratProj (Protop.Proof.pair2 _ _))
  entailsCong (Protop.Proof.refl θ) eqPair hQ

def ratRelOfPairEq {Γ : Ob} {θ : Pred Γ}
    {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat} {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (ratPair n₁ d₁' =ₜ ratPair n₂ d₂')) :
    θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) :=
  let σ : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  let eqPair : (((ratProj ∘ Mor.fst) =ₜ (ratProj ∘ Mor.snd)) ∘ σ) ≅ (ratPair n₁ d₁' =ₜ ratPair n₂ d₂') :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass ratProj Mor.fst σ ⟫ Proof.compCongR ratProj (Protop.Proof.pair1 _ _))
      (Protop.Proof.ass ratProj Mor.snd σ ⟫ Proof.compCongR ratProj (Protop.Proof.pair2 _ _))
  let hRel : θ ⊢ₜ (ratRel ∘ σ) :=
    entailsTrans (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqPair) h)
      (entailsSubst σ (quotRelOfProjEq ratEquiv))
  entailsCong (Protop.Proof.refl θ) (ratRelPair_cong n₁ d₁' n₂ d₂') hRel

theorem ratPairSound_isPure {Γ : Ob} {θ : Pred Γ}
    {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat} {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁'))} (hh : h.isPure = Bool.true) :
    (ratPairSound h).isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := quotSound_isPure ratEquiv_isPure
  have _ := @ratDenSubst_isPure
  prove_pure

private theorem ratPairSound_extEq {Γ : Ob} {θ : Pred Γ}
    {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat} {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁'))) :
    (ratPairSound h).extEq = false := by
  dsimp only [ratPairSound]
  exact entailsCong_extEq_of_h _ _ _
    (entailsTrans_extEq_of_h2 _ _
      (entailsSubst_extEq _ _ (by dsimp only [quotSound, eqCancelMono]; exact validCong_extEq_of_h _ _ (eqOfProof_extEq _))))

private theorem entailsOfImpValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ⇒ₜ ψ)) :
    (entailsOfImpValid h).extEq = false := by
  dsimp only [entailsOfImpValid]
  exact impElim_extEq _ _

private theorem iffToEqEntails_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ⇔ₜ ψ)) :
    (iffToEqEntails h).extEq = false := by
  dsimp only [iffToEqEntails]
  exact validCong_extEq_of_h _ _ (eqOfProof_extEq _)

private theorem andIntroValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (hφ : Valid φ) (hψ : Valid ψ) :
    (andIntroValid hφ hψ).extEq = false := by
  dsimp only [andIntroValid]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _))))

theorem ratRelOfPairEq_isPure {Γ : Ob} {θ : Pred Γ}
    {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat} {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (ratPair n₁ d₁' =ₜ ratPair n₂ d₂')} (hh : h.isPure = Bool.true) :
    (ratRelOfPairEq h).isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := quotRelOfProjEq_isPure ratEquiv_isPure
  have _ := @ratDenSubst_isPure
  prove_pure

-- ============================================================
-- 2. Lifted Arithmetic (+ᵣ, -ᵣ, *ᵣ, ratNeg), Ring Laws & ratRingOps
-- ============================================================

private def ratProjIdPairCong : ratProj ≅ ratPair Mor.fst Mor.snd := Protop.Proof.delay fun () =>
  Protop.Proof.sym (Protop.Proof.rightId ratProj) ⟫
  Proof.compCongR ratProj (Protop.Proof.sym Proof.pairEta)

private theorem ratProjIdPairCong_isPure : ratProjIdPairCong.isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := ratRaw_isPure
  prove_pure

private def ratNegRaw : ratRaw ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratPair (intNegT Mor.fst) Mor.snd)
  (by dsimp only [ratPair]; exact Mor.comp_shape_other _ _ ratProj_shape)

private def ratNegResp : ratRel ⊢ₜ ((ratNegRaw ∘ Mor.fst) =ₜ (ratNegRaw ∘ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let n₁ := Mor.fst ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let d₁' := Mor.snd ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let n₂ := Mor.fst ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let d₂' := Mor.snd ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let hRel : ratRel ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) := entailsRefl ratRel
  let hNegRel : ratRel ⊢ₜ ((intNegT n₁ *ᵢ ratDen d₂') =ₜ (intNegT n₂ *ᵢ ratDen d₁')) :=
    eqTrans (entailsOfValid ratRel (eqOfProof (intMulNegL_cong n₁ (ratDen d₂'))))
      (eqTrans (eqCong intNeg hRel) (entailsOfValid ratRel (eqOfProof (Protop.Proof.sym (intMulNegL_cong n₂ (ratDen d₁'))))))
  let hP := ratPairSound hNegRel
  let compEq := fun (u : (ratRaw ×ₜ ratRaw) ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ u ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp (intNegT Mor.fst) Mor.snd u ⟫
       Protop.Proof.pairCong (Protop.Proof.ass intNeg Mor.fst u) (Protop.Proof.refl (Mor.snd ∘ u)))
  entailsCong (Protop.Proof.refl ratRel)
    (eqCongTerm (Protop.Proof.sym (compEq Mor.fst)) (Protop.Proof.sym (compEq Mor.snd)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

def ratNeg : ℚₜ ⟶ ℚₜ := Mor.delayOther (fun () =>
  quotLift ratEquiv ratNegRaw ratNegResp)
  (quotLift_shape _ _ _)

theorem ratNeg_isPure : ratNeg.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intNeg_isPure
  have _ := intRingOps_isPure; have _ := @rMulNegL_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotLift_isPure
  prove_pure

private def ratAddRaw : (ratRaw ×ₜ ratRaw) ⟶ ℚₜ := Mor.delayOther (fun () =>
  let n₁ := Mor.fst ∘ Mor.fst; let d₁' := Mor.snd ∘ Mor.fst
  let n₂ := Mor.fst ∘ Mor.snd; let d₂' := Mor.snd ∘ Mor.snd
  ratPair ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) (dProd d₁' d₂'))
  (by dsimp only [ratPair]; exact Mor.comp_shape_other _ _ ratProj_shape)

private def ratAddResp₁ :
    (ratRel ∘ Mor.fst : Pred ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw)) ⊢ₜ
      ((ratAddRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (ratAddRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ratRaw ×ₜ ratRaw) ×ₜ ratRaw
  let θ : Pred ctx := ratRel ∘ Mor.fst
  let p₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ p₁; let d₁' := Mor.snd ∘ p₁; let D₁ := ratDen d₁'
  let n₁' := Mor.fst ∘ p₂; let d₁'' := Mor.snd ∘ p₂; let D₁' := ratDen d₁''
  let n₂ := Mor.fst ∘ q; let d₂' := Mor.snd ∘ q; let D₂ := ratDen d₂'
  let hSubRel : θ ⊢ₜ ((n₁ *ᵢ D₁') =ₜ (n₁' *ᵢ D₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))))
      (entailsRefl θ)
  let tL := ((n₁ *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁)) *ᵢ ratDen (dProd d₁'' d₂')
  let tR := ((n₁' *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁')) *ᵢ ratDen (dProd d₁' d₂')
  let eqDen₁ : ratDen (dProd d₁'' d₂') ≅ (D₁' *ᵢ D₂) := ratDen_dProd_cong d₁'' d₂'
  let eqDen₂ : ratDen (dProd d₁' d₂') ≅ (D₁ *ᵢ D₂) := ratDen_dProd_cong d₁' d₂'
  let pExpL : tL ≅ (((n₁ *ᵢ D₁') *ᵢ (D₂ *ᵢ D₂)) +ᵢ ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁'))) :=
    binCong intMul (Protop.Proof.refl _) eqDen₁ ⟫
    intMulDistribR_cong (n₁ *ᵢ D₂) (n₂ *ᵢ D₁) (D₁' *ᵢ D₂) ⟫
    binCong intAdd
      (intPoly3 n₁ D₂ D₁' (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 1))) rfl)
      (intPoly4 n₂ D₁ D₁' D₂ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
        (.mul (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))) rfl)
  let pExpR : (((n₁' *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂)) +ᵢ ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁'))) ≅ tR :=
    let q1 : ((n₁' *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂)) ≅ ((n₁' *ᵢ D₂) *ᵢ (D₁ *ᵢ D₂)) :=
      intPoly3 n₁' D₂ D₁ (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 1))) rfl
    let q2 : ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁')) ≅ ((n₂ *ᵢ D₁') *ᵢ (D₁ *ᵢ D₂)) :=
      intPoly4 n₂ D₁ D₁' D₂ (.mul (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2)))
        (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl
    binCong intAdd q1 q2 ⟫
    Protop.Proof.sym (intMulDistribR_cong (n₁' *ᵢ D₂) (n₂ *ᵢ D₁') (D₁ *ᵢ D₂)) ⟫
    binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym eqDen₂)
  let hMid : θ ⊢ₜ ((((n₁ *ᵢ D₁') *ᵢ (D₂ *ᵢ D₂)) +ᵢ ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁'))) =ₜ
                   (((n₁' *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂)) +ᵢ ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁')))) :=
    eqBinCong intAdd (eqBinCong intMul hSubRel (eqReflEntails θ (D₂ *ᵢ D₂))) (eqReflEntails θ ((n₂ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁')))
  let hGoal : θ ⊢ₜ (tL =ₜ tR) :=
    eqTrans (entailsOfValid θ (eqOfProof pExpL)) (eqTrans hMid (entailsOfValid θ (eqOfProof pExpR)))
  let hP := ratPairSound hGoal
  let compEq := fun (u : ctx ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ (Mor.pair u q) ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp _ _ (Mor.pair u q) ⟫
       Protop.Proof.pairCong
         (binComp intAdd (Mor.pair u q) _ _ ⟫
          binCong intAdd
            (binComp intMul (Mor.pair u q) _ _ ⟫
             binCong intMul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u q))
               (ratDenSubst (Mor.pair u q) (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                 (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q)))))
            (binComp intMul (Mor.pair u q) _ _ ⟫
             binCong intMul (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u q))
               (ratDenSubst (Mor.pair u q) (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                 (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))))))
         (dProdSubst (Mor.pair u q) _ _ ⟫
          dProdCong
            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

private def ratAddResp₂ :
    (ratRel ∘ Mor.snd : Pred (ratRaw ×ₜ (ratRaw ×ₜ ratRaw))) ⊢ₜ
      ((ratAddRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (ratAddRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := ratRaw ×ₜ (ratRaw ×ₜ ratRaw)
  let θ : Pred ctx := ratRel ∘ Mor.snd
  let p  : ctx ⟶ ratRaw := Mor.fst
  let q₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.snd
  let n₁ := Mor.fst ∘ p; let d₁' := Mor.snd ∘ p; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ q₁; let d₂' := Mor.snd ∘ q₁; let D₂ := ratDen d₂'
  let n₂' := Mor.fst ∘ q₂; let d₂'' := Mor.snd ∘ q₂; let D₂' := ratDen d₂''
  let hSubRel : θ ⊢ₜ ((n₂ *ᵢ D₂') =ₜ (n₂' *ᵢ D₂)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))))
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))))
      (entailsRefl θ)
  let tL := ((n₁ *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁)) *ᵢ ratDen (dProd d₁' d₂'')
  let tR := ((n₁ *ᵢ D₂') +ᵢ (n₂' *ᵢ D₁)) *ᵢ ratDen (dProd d₁' d₂')
  let eqDen₁ : ratDen (dProd d₁' d₂'') ≅ (D₁ *ᵢ D₂') := ratDen_dProd_cong d₁' d₂''
  let eqDen₂ : ratDen (dProd d₁' d₂') ≅ (D₁ *ᵢ D₂) := ratDen_dProd_cong d₁' d₂'
  let pExpL : tL ≅ (((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂')) +ᵢ ((n₂ *ᵢ D₂') *ᵢ (D₁ *ᵢ D₁))) :=
    binCong intMul (Protop.Proof.refl _) eqDen₁ ⟫
    intMulDistribR_cong (n₁ *ᵢ D₂) (n₂ *ᵢ D₁) (D₁ *ᵢ D₂') ⟫
    binCong intAdd
      (intPoly4 n₁ D₂ D₁ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
        (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl)
      (intPoly3 n₂ D₁ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 2)))
        (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 1))) rfl)
  let pExpR : (((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂')) +ᵢ ((n₂' *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁))) ≅ tR :=
    let q1 : ((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂')) ≅ ((n₁ *ᵢ D₂') *ᵢ (D₁ *ᵢ D₂)) :=
      intPoly4 n₁ D₂' D₁ D₂ (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 3) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
    let q2 : ((n₂' *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁)) ≅ ((n₂' *ᵢ D₁) *ᵢ (D₁ *ᵢ D₂)) :=
      intPoly3 n₂' D₁ D₂ (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 1) (.atom 2))) rfl
    binCong intAdd q1 q2 ⟫
    Protop.Proof.sym (intMulDistribR_cong (n₁ *ᵢ D₂') (n₂' *ᵢ D₁) (D₁ *ᵢ D₂)) ⟫
    binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym eqDen₂)
  let hMid : θ ⊢ₜ ((((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂')) +ᵢ ((n₂ *ᵢ D₂') *ᵢ (D₁ *ᵢ D₁))) =ₜ
                   (((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂')) +ᵢ ((n₂' *ᵢ D₂) *ᵢ (D₁ *ᵢ D₁)))) :=
    eqBinCong intAdd (eqReflEntails θ ((n₁ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₂'))) (eqBinCong intMul hSubRel (eqReflEntails θ (D₁ *ᵢ D₁)))
  let hGoal : θ ⊢ₜ (tL =ₜ tR) :=
    eqTrans (entailsOfValid θ (eqOfProof pExpL)) (eqTrans hMid (entailsOfValid θ (eqOfProof pExpR)))
  let hP := ratPairSound hGoal
  let compEq := fun (v : ctx ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ (Mor.pair p v) ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp _ _ (Mor.pair p v) ⟫
       Protop.Proof.pairCong
         (binComp intAdd (Mor.pair p v) _ _ ⟫
          binCong intAdd
            (binComp intMul (Mor.pair p v) _ _ ⟫
             binCong intMul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p v))
               (ratDenSubst (Mor.pair p v) (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                 (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v)))))
            (binComp intMul (Mor.pair p v) _ _ ⟫
             binCong intMul (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p v))
               (ratDenSubst (Mor.pair p v) (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                 (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))))))
         (dProdSubst (Mor.pair p v) _ _ ⟫
          dProdCong
            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

def ratAdd : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.delayOther (fun () =>
  quotLift2 ratEquiv ratEquiv ratAddRaw ratAddResp₁ ratAddResp₂)
  (quotLift2_shape _ _ _ _ _)

private theorem ratAdd_shape : ratAdd.shape = .other :=
  Mor.delayOther_shape _ _

theorem ratAdd_isPure : ratAdd.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := intAdd_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratDenSubst_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulDistribR_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotLift2_isPure
  prove_pure

private def ratMulRaw : (ratRaw ×ₜ ratRaw) ⟶ ℚₜ := Mor.delayOther (fun () =>
  let n₁ := Mor.fst ∘ Mor.fst; let d₁' := Mor.snd ∘ Mor.fst
  let n₂ := Mor.fst ∘ Mor.snd; let d₂' := Mor.snd ∘ Mor.snd
  ratPair (n₁ *ᵢ n₂) (dProd d₁' d₂'))
  (by dsimp only [ratPair]; exact Mor.comp_shape_other _ _ ratProj_shape)

private def ratMulResp₁ :
    (ratRel ∘ Mor.fst : Pred ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw)) ⊢ₜ
      ((ratMulRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (ratMulRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ratRaw ×ₜ ratRaw) ×ₜ ratRaw
  let θ : Pred ctx := ratRel ∘ Mor.fst
  let p₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ p₁; let d₁' := Mor.snd ∘ p₁; let D₁ := ratDen d₁'
  let n₁' := Mor.fst ∘ p₂; let d₁'' := Mor.snd ∘ p₂; let D₁' := ratDen d₁''
  let n₂ := Mor.fst ∘ q; let d₂' := Mor.snd ∘ q; let D₂ := ratDen d₂'
  let hSubRel : θ ⊢ₜ ((n₁ *ᵢ D₁') =ₜ (n₁' *ᵢ D₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))))
      (entailsRefl θ)
  let pL : ((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁'' d₂')) ≅ ((n₁ *ᵢ D₁') *ᵢ (n₂ *ᵢ D₂)) :=
    binCong intMul (Protop.Proof.refl _) (ratDen_dProd_cong d₁'' d₂') ⟫
    intPoly4 n₁ n₂ D₁' D₂ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl
  let pR : ((n₁' *ᵢ D₁) *ᵢ (n₂ *ᵢ D₂)) ≅ ((n₁' *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₂')) :=
    intPoly4 n₁' n₂ D₁ D₂ (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl ⟫
    binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₁' d₂'))
  let hGoal : θ ⊢ₜ (((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁'' d₂')) =ₜ ((n₁' *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₂'))) :=
    eqTrans (entailsOfValid θ (eqOfProof pL))
      (eqTrans (eqBinCong intMul hSubRel (eqReflEntails θ (n₂ *ᵢ D₂))) (entailsOfValid θ (eqOfProof pR)))
  let hP := ratPairSound hGoal
  let compEq := fun (u : ctx ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ (Mor.pair u q) ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp _ _ (Mor.pair u q) ⟫
       Protop.Proof.pairCong
         (binComp intMul (Mor.pair u q) _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u q))
            (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u q)))
         (dProdSubst (Mor.pair u q) _ _ ⟫
          dProdCong
            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

private def ratMulResp₂ :
    (ratRel ∘ Mor.snd : Pred (ratRaw ×ₜ (ratRaw ×ₜ ratRaw))) ⊢ₜ
      ((ratMulRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (ratMulRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := ratRaw ×ₜ (ratRaw ×ₜ ratRaw)
  let θ : Pred ctx := ratRel ∘ Mor.snd
  let p  : ctx ⟶ ratRaw := Mor.fst
  let q₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.snd
  let n₁ := Mor.fst ∘ p; let d₁' := Mor.snd ∘ p; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ q₁; let d₂' := Mor.snd ∘ q₁; let D₂ := ratDen d₂'
  let n₂' := Mor.fst ∘ q₂; let d₂'' := Mor.snd ∘ q₂; let D₂' := ratDen d₂''
  let hSubRel : θ ⊢ₜ ((n₂ *ᵢ D₂') =ₜ (n₂' *ᵢ D₂)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))))
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))))
      (entailsRefl θ)
  let pL : ((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₂'')) ≅ ((n₁ *ᵢ D₁) *ᵢ (n₂ *ᵢ D₂')) :=
    binCong intMul (Protop.Proof.refl _) (ratDen_dProd_cong d₁' d₂'') ⟫
    intPoly4 n₁ n₂ D₁ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl
  let pR : ((n₁ *ᵢ D₁) *ᵢ (n₂' *ᵢ D₂)) ≅ ((n₁ *ᵢ n₂') *ᵢ ratDen (dProd d₁' d₂')) :=
    intPoly4 n₁ n₂' D₁ D₂ (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3)))
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl ⟫
    binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₁' d₂'))
  let hGoal : θ ⊢ₜ (((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₂'')) =ₜ ((n₁ *ᵢ n₂') *ᵢ ratDen (dProd d₁' d₂'))) :=
    eqTrans (entailsOfValid θ (eqOfProof pL))
      (eqTrans (eqBinCong intMul (eqReflEntails θ (n₁ *ᵢ D₁)) hSubRel) (entailsOfValid θ (eqOfProof pR)))
  let hP := ratPairSound hGoal
  let compEq := fun (v : ctx ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ (Mor.pair p v) ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp _ _ (Mor.pair p v) ⟫
       Protop.Proof.pairCong
         (binComp intMul (Mor.pair p v) _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p v))
            (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p v)))
         (dProdSubst (Mor.pair p v) _ _ ⟫
          dProdCong
            (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

def ratMul : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.delayOther (fun () =>
  quotLift2 ratEquiv ratEquiv ratMulRaw ratMulResp₁ ratMulResp₂)
  (quotLift2_shape _ _ _ _ _)

private theorem ratMul_shape : ratMul.shape = .other :=
  Mor.delayOther_shape _ _

theorem ratMul_isPure : ratMul.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratDenSubst_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := intRingOps_isPure
  have _ := @ratPairSound_isPure; have _ := @quotLift2_isPure
  prove_pure

def ratSub : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratAdd ∘ Mor.pair Mor.fst (ratNeg ∘ Mor.snd))
  (Mor.comp_shape_other _ _ ratAdd_shape)

theorem ratSub_isPure : ratSub.isPure = Bool.true := by
  have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def ratNegT {Γ : Ob} (a : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ := ratNeg ∘ a
def ratAddT {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ := ratAdd ∘ Mor.pair a b
def ratMulT {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ := ratMul ∘ Mor.pair a b
def ratSubT {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ := ratAddT a (ratNegT b)

scoped infixl:65 " +ᵣ " => ratAddT
scoped infixl:65 " -ᵣ " => ratSubT
scoped infixl:70 " *ᵣ " => ratMulT

theorem ratNegT_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratNegT a).isPure = Bool.true := by
  have _ := ratNeg_isPure; prove_pure

theorem ratAddT_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a +ᵣ b).isPure = Bool.true := by
  have _ := ratAdd_isPure; prove_pure

theorem ratMulT_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a *ᵣ b).isPure = Bool.true := by
  have _ := ratMul_isPure; prove_pure

theorem ratSubT_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a -ᵣ b).isPure = Bool.true := by
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; prove_pure

-- Beta computation rules (cached closed universal proofs)
private def ratNegBeta : (ratNeg ∘ ratProj) ≅ ratNegRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta ratEquiv ratNegRaw ratNegResp)
    (quotBeta_extEq _ _ _ rfl)

private theorem ratNegBeta_isPure : ratNegBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intNeg_isPure
  have _ := intRingOps_isPure; have _ := @rMulNegL_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotBeta_isPure
  prove_pure

private def ratAddBeta : (ratAdd ∘ (ratProj ×ₘ ratProj)) ≅ ratAddRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta2 ratEquiv ratEquiv ratAddRaw ratAddResp₁ ratAddResp₂)
    (quotBeta2_extEq _ _ _ _ _ rfl)

private theorem ratAddBeta_isPure : ratAddBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := intAdd_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratDenSubst_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulDistribR_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotBeta2_isPure
  prove_pure

private def ratMulBeta : (ratMul ∘ (ratProj ×ₘ ratProj)) ≅ ratMulRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta2 ratEquiv ratEquiv ratMulRaw ratMulResp₁ ratMulResp₂)
    (quotBeta2_extEq _ _ _ _ _ rfl)

private theorem ratMulBeta_isPure : ratMulBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratDenSubst_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := intRingOps_isPure
  have _ := @ratPairSound_isPure; have _ := @quotBeta2_isPure
  prove_pure

def ratNegPair_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    ratNegT (ratPair n d') ≅ ratPair (intNegT n) d' :=
  Protop.Proof.sym (Protop.Proof.ass ratNeg ratProj (Mor.pair n d')) ⟫
  Proof.compCongL ratNegBeta (Mor.pair n d') ⟫
  Protop.Proof.ass ratProj (Mor.pair (intNegT Mor.fst) Mor.snd) (Mor.pair n d') ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairComp (intNegT Mor.fst) Mor.snd (Mor.pair n d') ⟫
     Protop.Proof.pairCong (Protop.Proof.ass intNeg Mor.fst (Mor.pair n d') ⟫
       Proof.compCongR intNeg (Protop.Proof.pair1 n d')) (Protop.Proof.pair2 n d'))

def ratAddPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratPair n₁ d₁' +ᵣ ratPair n₂ d₂') ≅
      ratPair ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) (dProd d₁' d₂') :=
  let m : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  Proof.compCongR ratAdd (Protop.Proof.sym (Proof.prodMapPair ratProj ratProj (Mor.pair n₁ d₁') (Mor.pair n₂ d₂'))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratAdd (ratProj ×ₘ ratProj) m) ⟫
  Proof.compCongL ratAddBeta m ⟫
  Protop.Proof.ass ratProj _ m ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairComp _ _ m ⟫
     Protop.Proof.pairCong
       (binComp intAdd m _ _ ⟫
        binCong intAdd
          (binComp intMul m _ _ ⟫
           binCong intMul
             (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 n₁ d₁')
             (ratDenSubst m (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
               (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂'))))
          (binComp intMul m _ _ ⟫
           binCong intMul
             (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 n₂ d₂')
             (ratDenSubst m (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
               (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁')))))
       (dProdSubst m _ _ ⟫
        dProdCong
          (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁')
          (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂')))

def ratMulPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratPair n₁ d₁' *ᵣ ratPair n₂ d₂') ≅ ratPair (n₁ *ᵢ n₂) (dProd d₁' d₂') :=
  let m : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  Proof.compCongR ratMul (Protop.Proof.sym (Proof.prodMapPair ratProj ratProj (Mor.pair n₁ d₁') (Mor.pair n₂ d₂'))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratMul (ratProj ×ₘ ratProj) m) ⟫
  Proof.compCongL ratMulBeta m ⟫
  Protop.Proof.ass ratProj _ m ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairComp _ _ m ⟫
     Protop.Proof.pairCong
       (binComp intMul m _ _ ⟫
        binCong intMul
          (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 n₁ d₁')
          (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 n₂ d₂'))
       (dProdSubst m _ _ ⟫
        dProdCong
          (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁')
          (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂')))

theorem ratNegPair_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratNegPair_cong n d').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratNeg_isPure
  have _ := ratNegBeta_isPure
  prove_pure

theorem ratAddPair_cong_isPure {Γ : Ob} {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat}
    {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h1 : n₁.isPure = Bool.true) (h2 : d₁'.isPure = Bool.true)
    (h3 : n₂.isPure = Bool.true) (h4 : d₂'.isPure = Bool.true) :
    (ratAddPair_cong n₁ d₁' n₂ d₂').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure
  have _ := ratAddBeta_isPure; have _ := @ratDenSubst_isPure
  prove_pure

theorem ratMulPair_cong_isPure {Γ : Ob} {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat}
    {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h1 : n₁.isPure = Bool.true) (h2 : d₁'.isPure = Bool.true)
    (h3 : n₂.isPure = Bool.true) (h4 : d₂'.isPure = Bool.true) :
    (ratMulPair_cong n₁ d₁' n₂ d₂').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure
  have _ := ratMulBeta_isPure
  prove_pure

private theorem ratMulPair_cong_extEq {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratMulPair_cong n₁ d₁' n₂ d₂').extEq = false := by
  dsimp only [ratMulPair_cong]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl rfl)))

private def ratProj1Pair :
    ((ratProj ∘ (Mor.fst : (ratRaw ×ₜ ratRaw) ⟶ ratRaw))) ≅
      ratPair (Mor.fst ∘ (Mor.fst : (ratRaw ×ₜ ratRaw) ⟶ ratRaw))
              (Mor.snd ∘ (Mor.fst : (ratRaw ×ₜ ratRaw) ⟶ ratRaw)) := Protop.Proof.delay fun () =>
  Proof.compCongR ratProj (ratRawPairEta Mor.fst)

private def ratProj2Pair :
    ((ratProj ∘ (Mor.snd : (ratRaw ×ₜ ratRaw) ⟶ ratRaw))) ≅
      ratPair (Mor.fst ∘ (Mor.snd : (ratRaw ×ₜ ratRaw) ⟶ ratRaw))
              (Mor.snd ∘ (Mor.snd : (ratRaw ×ₜ ratRaw) ⟶ ratRaw)) := Protop.Proof.delay fun () =>
  Proof.compCongR ratProj (ratRawPairEta Mor.snd)

private def ratProj3₁ :
    ((Mor.fst ∘ Mor.fst) ∘ ((ratProj ×ₘ ratProj) ×ₘ ratProj)) ≅
      ratPair (Mor.fst ∘ (Mor.fst ∘ (Mor.fst : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ (ratRaw ×ₜ ratRaw))))
              (Mor.snd ∘ (Mor.fst ∘ (Mor.fst : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ (ratRaw ×ₜ ratRaw)))) := Protop.Proof.delay fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  Protop.Proof.ass Mor.fst Mor.fst m₃ ⟫
  Proof.compCongR Mor.fst (Proof.fstProdMap (ratProj ×ₘ ratProj) ratProj) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst (ratProj ×ₘ ratProj) Mor.fst) ⟫
  Proof.compCongL (Proof.fstProdMap ratProj ratProj) Mor.fst ⟫
  Protop.Proof.ass ratProj Mor.fst Mor.fst ⟫
  Proof.compCongR ratProj (ratRawPairEta x)

private def ratProj3₂ :
    ((Mor.snd ∘ Mor.fst) ∘ ((ratProj ×ₘ ratProj) ×ₘ ratProj)) ≅
      ratPair (Mor.fst ∘ (Mor.snd ∘ (Mor.fst : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ (ratRaw ×ₜ ratRaw))))
              (Mor.snd ∘ (Mor.snd ∘ (Mor.fst : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ (ratRaw ×ₜ ratRaw)))) := Protop.Proof.delay fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  Protop.Proof.ass Mor.snd Mor.fst m₃ ⟫
  Proof.compCongR Mor.snd (Proof.fstProdMap (ratProj ×ₘ ratProj) ratProj) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd (ratProj ×ₘ ratProj) Mor.fst) ⟫
  Proof.compCongL (Proof.sndProdMap ratProj ratProj) Mor.fst ⟫
  Protop.Proof.ass ratProj Mor.snd Mor.fst ⟫
  Proof.compCongR ratProj (ratRawPairEta y)

private def ratProj3₃ :
    (Mor.snd ∘ ((ratProj ×ₘ ratProj) ×ₘ ratProj)) ≅
      ratPair (Mor.fst ∘ (Mor.snd : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw))
              (Mor.snd ∘ (Mor.snd : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw)) := Protop.Proof.delay fun () =>
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  Proof.sndProdMap (ratProj ×ₘ ratProj) ratProj ⟫
  Proof.compCongR ratProj (ratRawPairEta z)

private def ratAddCommUniv : (ratAdd ∘ swap) ≅ ratAdd := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst
  let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let lhsEq : ((ratAdd ∘ swap) ∘ m) ≅
      ratPair ((n₂ *ᵢ ratDen d₁') +ᵢ (n₁ *ᵢ ratDen d₂')) (dProd d₂' d₁') :=
    Protop.Proof.ass ratAdd swap m ⟫
    Proof.compCongR ratAdd (Proof.swapPair (ratProj ∘ x) (ratProj ∘ y) ⟫
      Protop.Proof.pairCong ratProj2Pair ratProj1Pair) ⟫
    ratAddPair_cong n₂ d₂' n₁ d₁'
  let rhsEq : (ratAdd ∘ m) ≅
      ratPair ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) (dProd d₁' d₂') :=
    Proof.compCongR ratAdd (Protop.Proof.pairCong ratProj1Pair ratProj2Pair) ⟫
    ratAddPair_cong n₁ d₁' n₂ d₂'
  let pNum : ((n₂ *ᵢ ratDen d₁') +ᵢ (n₁ *ᵢ ratDen d₂')) ≅ ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) :=
    intAddComm_cong (n₂ *ᵢ ratDen d₁') (n₁ *ᵢ ratDen d₂')
  let pDen : dProd d₂' d₁' ≅ dProd d₁' d₂' :=
    binCong add (mulComm_cong d₂' d₁') (addComm_cong d₂' d₁')
  let hPair : Valid (ratPair ((n₂ *ᵢ ratDen d₁') +ᵢ (n₁ *ᵢ ratDen d₂')) (dProd d₂' d₁') =ₜ
      ratPair ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) (dProd d₁' d₂')) :=
    eqOfProof (Proof.compCongR ratProj (Protop.Proof.pairCong pNum pDen))
  let eqSub : (((ratAdd ∘ swap) =ₜ ratAdd) ∘ m) ≅
      (ratPair ((n₂ *ᵢ ratDen d₁') +ᵢ (n₁ *ᵢ ratDen d₂')) (dProd d₂' d₁') =ₜ
       ratPair ((n₁ *ᵢ ratDen d₂') +ᵢ (n₂ *ᵢ ratDen d₁')) (dProd d₁' d₂')) :=
    eqSubstMap m (ratAdd ∘ swap) ratAdd ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd2 ratEquiv ratEquiv ((ratAdd ∘ swap) =ₜ ratAdd) (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratAddAssocUniv :
    (ratAdd ∘ Mor.pair (ratAdd ∘ Mor.fst) Mor.snd) ≅
    (ratAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let lhsEq : ((ratAdd ∘ Mor.pair (ratAdd ∘ Mor.fst) Mor.snd) ∘ m₃) ≅
      ratPair ((((n₁ *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁)) *ᵢ D₃) +ᵢ (n₃ *ᵢ ratDen (dProd d₁' d₂'))) (dProd (dProd d₁' d₂') d₃') :=
    binComp ratAdd m₃ _ _ ⟫
    binCong ratAdd
      (Protop.Proof.ass ratAdd Mor.fst m₃ ⟫
       Proof.compCongR ratAdd (Proof.fstProdMap (ratProj ×ₘ ratProj) ratProj) ⟫
       Protop.Proof.sym (Protop.Proof.ass ratAdd (ratProj ×ₘ ratProj) Mor.fst) ⟫
       Proof.compCongL
         (Proof.compCongR ratAdd (Protop.Proof.pairCong ratProj1Pair ratProj2Pair) ⟫
          ratAddPair_cong (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd))
         Mor.fst ⟫
       ratPairComp Mor.fst _ _ ⟫
       Proof.compCongR ratProj
         (Protop.Proof.pairCong
           (binComp intAdd Mor.fst _ _ ⟫
            binCong intAdd
              (binComp intMul Mor.fst _ _ ⟫
               binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)
                 (ratDenSubst Mor.fst (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                   (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
              (binComp intMul Mor.fst _ _ ⟫
               binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)
                 (ratDenSubst Mor.fst (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
                   (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))))
           (dProdSubst Mor.fst _ _ ⟫
            dProdCong (Protop.Proof.ass Mor.snd Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
      ratProj3₃ ⟫
    ratAddPair_cong _ _ n₃ d₃'
  let rhsEq : ((ratAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      ratPair ((n₁ *ᵢ ratDen (dProd d₂' d₃')) +ᵢ (((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) *ᵢ D₁)) (dProd d₁' (dProd d₂' d₃')) :=
    binComp ratAdd m₃ _ _ ⟫
    binCong ratAdd ratProj3₁
      (binComp ratAdd m₃ (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong ratAdd ratProj3₂ ratProj3₃ ⟫ ratAddPair_cong n₂ d₂' n₃ d₃') ⟫
    ratAddPair_cong n₁ d₁' _ _
  let sA : ((((n₁ *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁)) *ᵢ D₃) +ᵢ (n₃ *ᵢ (D₁ *ᵢ D₂))) ≅
      ((n₁ *ᵢ (D₂ *ᵢ D₃)) +ᵢ (((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) *ᵢ D₁)) :=
    binCong intAdd (intMulDistribR_cong (n₁ *ᵢ D₂) (n₂ *ᵢ D₁) D₃) (Protop.Proof.refl _) ⟫
    binCong intAdd
      (binCong intAdd (intMulAssoc_cong n₁ D₂ D₃)
        (intPoly3 n₂ D₁ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl))
      (intPoly3 n₃ D₁ D₂ (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl) ⟫
    intAddAssoc_cong (n₁ *ᵢ (D₂ *ᵢ D₃)) ((n₂ *ᵢ D₃) *ᵢ D₁) ((n₃ *ᵢ D₂) *ᵢ D₁) ⟫
    binCong intAdd (Protop.Proof.refl _) (Protop.Proof.sym (intMulDistribR_cong (n₂ *ᵢ D₃) (n₃ *ᵢ D₂) D₁))
  let pNum : ((((n₁ *ᵢ D₂) +ᵢ (n₂ *ᵢ D₁)) *ᵢ D₃) +ᵢ (n₃ *ᵢ ratDen (dProd d₁' d₂'))) ≅
      ((n₁ *ᵢ ratDen (dProd d₂' d₃')) +ᵢ (((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) *ᵢ D₁)) :=
    binCong intAdd (Protop.Proof.refl _) (binCong intMul (Protop.Proof.refl n₃) (ratDen_dProd_cong d₁' d₂')) ⟫
    sA ⟫
    binCong intAdd (binCong intMul (Protop.Proof.refl n₁) (Protop.Proof.sym (ratDen_dProd_cong d₂' d₃'))) (Protop.Proof.refl _)
  let pDen : dProd (dProd d₁' d₂') d₃' ≅ dProd d₁' (dProd d₂' d₃') :=
    natPoly3 d₁' d₂' d₃'
      (.add (.mul (.add (.mul (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 2))
            (.add (.add (.mul (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 2)))
      (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.atom 2)) (.add (.atom 1) (.atom 2))))
            (.add (.atom 0) (.add (.mul (.atom 1) (.atom 2)) (.add (.atom 1) (.atom 2))))) rfl
  let hEq : Valid (((ratAdd ∘ Mor.pair (ratAdd ∘ Mor.fst) Mor.snd) =ₜ
      (ratAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))) ∘ m₃) :=
    validCong (Protop.Proof.sym (eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq))
      (eqOfProof (Proof.compCongR ratProj (Protop.Proof.pairCong pNum pDen)))
  proofOfEq (quotInd3 ratEquiv ratEquiv ratEquiv _ hEq))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratAddZeroLUniv : (ratAdd ∘ Mor.pair (ratZeroUniv ∘ Mor.bang ℚₜ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let eqSub : (((ratZeroT +ᵣ Mor.id) =ₜ Mor.id) ∘ ratProj) ≅
      (ratPair ((intZeroT *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen natZeroT)) (dProd natZeroT Mor.snd) =ₜ
       ratPair Mor.fst Mor.snd) :=
    eqSubstMap ratProj _ _ ⟫
    eqCongTerm
      (binComp ratAdd ratProj ratZeroT Mor.id ⟫
       binCong ratAdd (ratZeroSubst ratProj ⟫ ratZeroPair_cong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
       ratAddPair_cong intZeroT natZeroT Mor.fst Mor.snd)
      (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong)
  let pNum : ((intZeroT *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen natZeroT)) ≅ Mor.fst :=
    binCong intAdd (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl _) ratDenZero_cong) ⟫
    intAddZeroL_cong _ ⟫ intMulOneR_cong _
  let pDen : dProd natZeroT (Mor.snd (X := ℤₜ) (Y := Ob.nat)) ≅ Mor.snd :=
    natPoly1 (Mor.snd (X := ℤₜ) (Y := Ob.nat))
      (.add (.mul (.lit 0) (.atom 0)) (.add (.lit 0) (.atom 0))) (.atom 0) rfl
  let hPair : Valid (ratPair ((intZeroT *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen natZeroT)) (dProd natZeroT Mor.snd) =ₜ
      ratPair Mor.fst Mor.snd) :=
    eqOfProof (Proof.compCongR ratProj (Protop.Proof.pairCong pNum pDen))
  proofOfEq (quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratAddNegLUniv : (ratAdd ∘ Mor.pair ratNeg Mor.id) ≅ (ratZeroUniv ∘ Mor.bang ℚₜ) := Protop.Proof.delayFalse (fun () =>
  let eqSub : (((ratNeg +ᵣ Mor.id) =ₜ ratZeroT) ∘ ratProj) ≅
      (ratPair ((intNegT Mor.fst *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen Mor.snd)) (dProd Mor.snd Mor.snd) =ₜ
       ratPair intZeroT natZeroT) :=
    eqSubstMap ratProj _ _ ⟫
    eqCongTerm
      (binComp ratAdd ratProj ratNeg Mor.id ⟫
       binCong ratAdd (Proof.compCongR ratNeg ratProjIdPairCong ⟫ ratNegPair_cong Mor.fst Mor.snd)
         (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
       ratAddPair_cong _ _ Mor.fst Mor.snd)
      (ratZeroSubst ratProj ⟫ ratZeroPair_cong)
  let hNum : (tt (Γ := ratRaw)) ⊢ₜ (((intNegT Mor.fst *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen Mor.snd)) *ᵢ ratDen natZeroT =ₜ
      intZeroT *ᵢ ratDen (dProd Mor.snd Mor.snd)) :=
    entailsOfValid _ (eqOfProof
      (binCong intMul
        (intPoly2 Mor.fst (ratDen Mor.snd) (.add (.mul (.neg (.atom 0)) (.atom 1)) (.mul (.atom 0) (.atom 1))) .zero rfl)
        (Protop.Proof.refl _) ⟫
       intMulZeroL_cong _ ⟫ Protop.Proof.sym (intMulZeroL_cong _)))
  let hPair : Valid (ratPair ((intNegT Mor.fst *ᵢ ratDen Mor.snd) +ᵢ (Mor.fst *ᵢ ratDen Mor.snd)) (dProd Mor.snd Mor.snd) =ₜ
      ratPair intZeroT natZeroT) :=
    validOfTt (ratPairSound hNum)
  proofOfEq (quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratMulCommUniv : (ratMul ∘ swap) ≅ ratMul := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst
  let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let lhsEq : ((ratMul ∘ swap) ∘ m) ≅ ratPair (n₂ *ᵢ n₁) (dProd d₂' d₁') :=
    Protop.Proof.ass ratMul swap m ⟫
    Proof.compCongR ratMul (Proof.swapPair (ratProj ∘ x) (ratProj ∘ y) ⟫
      Protop.Proof.pairCong ratProj2Pair ratProj1Pair) ⟫
    ratMulPair_cong n₂ d₂' n₁ d₁'
  let rhsEq : (ratMul ∘ m) ≅ ratPair (n₁ *ᵢ n₂) (dProd d₁' d₂') :=
    Proof.compCongR ratMul (Protop.Proof.pairCong ratProj1Pair ratProj2Pair) ⟫
    ratMulPair_cong n₁ d₁' n₂ d₂'
  let pPair : ratPair (n₂ *ᵢ n₁) (dProd d₂' d₁') ≅ ratPair (n₁ *ᵢ n₂) (dProd d₁' d₂') :=
    Proof.compCongR ratProj (Protop.Proof.pairCong (intMulComm_cong n₂ n₁) (binCong add (mulComm_cong d₂' d₁') (addComm_cong d₂' d₁')))
  let eqSub : (((ratMul ∘ swap) =ₜ ratMul) ∘ m) ≅
      (ratPair (n₂ *ᵢ n₁) (dProd d₂' d₁') =ₜ ratPair (n₁ *ᵢ n₂) (dProd d₁' d₂')) :=
    eqSubstMap m (ratMul ∘ swap) ratMul ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd2 ratEquiv ratEquiv ((ratMul ∘ swap) =ₜ ratMul) (validCong (Protop.Proof.sym eqSub) (eqOfProof pPair))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratMulAssocUniv :
    (ratMul ∘ Mor.pair (ratMul ∘ Mor.fst) Mor.snd) ≅
    (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z
  let lhsEq : ((ratMul ∘ Mor.pair (ratMul ∘ Mor.fst) Mor.snd) ∘ m₃) ≅
      ratPair ((n₁ *ᵢ n₂) *ᵢ n₃) (dProd (dProd d₁' d₂') d₃') :=
    binComp ratMul m₃ _ _ ⟫
    binCong ratMul
      (Protop.Proof.ass ratMul Mor.fst m₃ ⟫
       Proof.compCongR ratMul (Proof.fstProdMap (ratProj ×ₘ ratProj) ratProj) ⟫
       Protop.Proof.sym (Protop.Proof.ass ratMul (ratProj ×ₘ ratProj) Mor.fst) ⟫
       Proof.compCongL
         (Proof.compCongR ratMul (Protop.Proof.pairCong ratProj1Pair ratProj2Pair) ⟫
          ratMulPair_cong (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd))
         Mor.fst ⟫
       ratPairComp Mor.fst _ _ ⟫
       Proof.compCongR ratProj
         (Protop.Proof.pairCong
           (binComp intMul Mor.fst _ _ ⟫
            binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) (Protop.Proof.ass Mor.fst Mor.snd Mor.fst))
           (dProdSubst Mor.fst _ _ ⟫
            dProdCong (Protop.Proof.ass Mor.snd Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
      ratProj3₃ ⟫
    ratMulPair_cong _ _ n₃ d₃'
  let rhsEq : ((ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      ratPair (n₁ *ᵢ (n₂ *ᵢ n₃)) (dProd d₁' (dProd d₂' d₃')) :=
    binComp ratMul m₃ _ _ ⟫
    binCong ratMul ratProj3₁
      (binComp ratMul m₃ (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong ratMul ratProj3₂ ratProj3₃ ⟫ ratMulPair_cong n₂ d₂' n₃ d₃') ⟫
    ratMulPair_cong n₁ d₁' _ _
  let pDen : dProd (dProd d₁' d₂') d₃' ≅ dProd d₁' (dProd d₂' d₃') :=
    natPoly3 d₁' d₂' d₃'
      (.add (.mul (.add (.mul (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 2))
            (.add (.add (.mul (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 2)))
      (.add (.mul (.atom 0) (.add (.mul (.atom 1) (.atom 2)) (.add (.atom 1) (.atom 2))))
            (.add (.atom 0) (.add (.mul (.atom 1) (.atom 2)) (.add (.atom 1) (.atom 2))))) rfl
  let pPair : ratPair ((n₁ *ᵢ n₂) *ᵢ n₃) (dProd (dProd d₁' d₂') d₃') ≅
      ratPair (n₁ *ᵢ (n₂ *ᵢ n₃)) (dProd d₁' (dProd d₂' d₃')) :=
    Proof.compCongR ratProj (Protop.Proof.pairCong (intMulAssoc_cong n₁ n₂ n₃) pDen)
  let hEq : Valid (((ratMul ∘ Mor.pair (ratMul ∘ Mor.fst) Mor.snd) =ₜ
      (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))) ∘ m₃) :=
    validCong (Protop.Proof.sym (eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq)) (eqOfProof pPair)
  proofOfEq (quotInd3 ratEquiv ratEquiv ratEquiv _ hEq))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratMulOneLUniv : (ratMul ∘ Mor.pair (ratOneUniv ∘ Mor.bang ℚₜ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let eqSub : (((ratOneT *ᵣ Mor.id) =ₜ Mor.id) ∘ ratProj) ≅
      (ratPair (intOneT *ᵢ Mor.fst) (dProd natZeroT Mor.snd) =ₜ ratPair Mor.fst Mor.snd) :=
    eqSubstMap ratProj _ _ ⟫
    eqCongTerm
      (binComp ratMul ratProj ratOneT Mor.id ⟫
       binCong ratMul (ratOneSubst ratProj ⟫ ratOnePair_cong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
       ratMulPair_cong intOneT natZeroT Mor.fst Mor.snd)
      (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong)
  let pDen : dProd natZeroT (Mor.snd (X := ℤₜ) (Y := Ob.nat)) ≅ Mor.snd :=
    natPoly1 (Mor.snd (X := ℤₜ) (Y := Ob.nat))
      (.add (.mul (.lit 0) (.atom 0)) (.add (.lit 0) (.atom 0))) (.atom 0) rfl
  let hPair : Valid (ratPair (intOneT *ᵢ Mor.fst) (dProd natZeroT Mor.snd) =ₜ ratPair Mor.fst Mor.snd) :=
    eqOfProof (Proof.compCongR ratProj (Protop.Proof.pairCong (intMulOneL_cong Mor.fst) pDen))
  proofOfEq (quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def ratMulDistribLUniv :
    (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ≅
    (ratAdd ∘ Mor.pair (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                       (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let lhsEq : ((ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      ratPair (n₁ *ᵢ ((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂))) (dProd d₁' (dProd d₂' d₃')) :=
    binComp ratMul m₃ _ _ ⟫
    binCong ratMul ratProj3₁
      (binComp ratAdd m₃ (Mor.snd ∘ Mor.fst) Mor.snd ⟫
       binCong ratAdd ratProj3₂ ratProj3₃ ⟫ ratAddPair_cong n₂ d₂' n₃ d₃') ⟫
    ratMulPair_cong n₁ d₁' _ _
  let rhsEq : ((ratAdd ∘ Mor.pair (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                         (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      ratPair (((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₃')) +ᵢ ((n₁ *ᵢ n₃) *ᵢ ratDen (dProd d₁' d₂')))
              (dProd (dProd d₁' d₂') (dProd d₁' d₃')) :=
    binComp ratAdd m₃ _ _ ⟫
    binCong ratAdd
      (binComp ratMul m₃ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
       binCong ratMul ratProj3₁ ratProj3₂ ⟫ ratMulPair_cong n₁ d₁' n₂ d₂')
      (binComp ratMul m₃ (Mor.fst ∘ Mor.fst) Mor.snd ⟫
       binCong ratMul ratProj3₁ ratProj3₃ ⟫ ratMulPair_cong n₁ d₁' n₃ d₃') ⟫
    ratAddPair_cong _ _ _ _
  let denL := dProd d₁' (dProd d₂' d₃')
  let denR := dProd (dProd d₁' d₂') (dProd d₁' d₃')
  let numL := n₁ *ᵢ ((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂))
  let numR := ((n₁ *ᵢ n₂) *ᵢ ratDen (dProd d₁' d₃')) +ᵢ ((n₁ *ᵢ n₃) *ᵢ ratDen (dProd d₁' d₂'))
  let pDenL : ratDen denL ≅ (D₁ *ᵢ (D₂ *ᵢ D₃)) :=
    ratDen_dProd_cong d₁' (dProd d₂' d₃') ⟫ binCong intMul (Protop.Proof.refl D₁) (ratDen_dProd_cong d₂' d₃')
  let pDenR : ratDen denR ≅ ((D₁ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₃)) :=
    ratDen_dProd_cong (dProd d₁' d₂') (dProd d₁' d₃') ⟫
    binCong intMul (ratDen_dProd_cong d₁' d₂') (ratDen_dProd_cong d₁' d₃')
  let pNumR : numR ≅ (D₁ *ᵢ numL) :=
    binCong intAdd
      (binCong intMul (Protop.Proof.refl (n₁ *ᵢ n₂)) (ratDen_dProd_cong d₁' d₃') ⟫
       intPoly4 n₁ n₂ D₁ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
         (.mul (.atom 2) (.mul (.atom 0) (.mul (.atom 1) (.atom 3)))) rfl)
      (binCong intMul (Protop.Proof.refl (n₁ *ᵢ n₃)) (ratDen_dProd_cong d₁' d₂') ⟫
       intPoly4 n₁ n₃ D₁ D₂ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
         (.mul (.atom 2) (.mul (.atom 0) (.mul (.atom 1) (.atom 3)))) rfl) ⟫
    Protop.Proof.sym (intMulDistribL_cong D₁ (n₁ *ᵢ (n₂ *ᵢ D₃)) (n₁ *ᵢ (n₃ *ᵢ D₂))) ⟫
    binCong intMul (Protop.Proof.refl D₁) (Protop.Proof.sym (intMulDistribL_cong n₁ (n₂ *ᵢ D₃) (n₃ *ᵢ D₂)))
  let pCross : (numL *ᵢ ratDen denR) ≅ (numR *ᵢ ratDen denL) :=
    binCong intMul (Protop.Proof.refl numL) pDenR ⟫
    intPoly4 numL D₁ D₂ D₃ (.mul (.atom 0) (.mul (.mul (.atom 1) (.atom 2)) (.mul (.atom 1) (.atom 3))))
      (.mul (.mul (.atom 1) (.atom 0)) (.mul (.atom 1) (.mul (.atom 2) (.atom 3)))) rfl ⟫
    binCong intMul (Protop.Proof.sym pNumR) (Protop.Proof.sym pDenL)
  let hPair : Valid (ratPair numL denL =ₜ ratPair numR denR) :=
    validOfTt (ratPairSound (entailsOfValid _ (eqOfProof pCross)))
  let hEq : Valid (((ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ratAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) =ₜ
      (ratAdd ∘ Mor.pair (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                         (ratMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd))) ∘ m₃) :=
    validCong (Protop.Proof.sym (eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq)) hPair
  proofOfEq (quotInd3 ratEquiv ratEquiv ratEquiv _ hEq))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratProj1Pair_isPure : ratProj1Pair.isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := @ratRawPairEta_isPure; prove_pure

private theorem ratProj2Pair_isPure : ratProj2Pair.isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := @ratRawPairEta_isPure; prove_pure

private theorem ratAddCommUniv_isPure : ratAddCommUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure
  have _ := ratProj1Pair_isPure; have _ := ratProj2Pair_isPure; have _ := @ratAddPair_cong_isPure
  have _ := intRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @quotInd2_isPure
  prove_pure

private theorem ratAddAssocUniv_isPure : ratAddAssocUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure
  have _ := @ratRawPairEta_isPure
  have _ := @ratAddPair_cong_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := intRingOps_isPure; have _ := @rAddAssoc_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @rMulDistribR_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

private theorem ratAddZeroLUniv_isPure : ratAddZeroLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratZeroPair_cong_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratAddPair_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem ratAddNegLUniv_isPure : ratAddNegLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratZeroPair_cong_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratNegPair_cong_isPure; have _ := @ratAddPair_cong_isPure
  have _ := @ratPairSound_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulNegL_cong_isPure
  have _ := @rAddNegL_cong_isPure
  have _ := @quotInd_isPure
  prove_pure

private theorem ratMulCommUniv_isPure : ratMulCommUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure
  have _ := ratProj1Pair_isPure; have _ := ratProj2Pair_isPure; have _ := @ratMulPair_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := @quotInd2_isPure
  prove_pure

private theorem ratMulAssocUniv_isPure : ratMulAssocUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratMulPair_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

private theorem ratMulOneLUniv_isPure : ratMulOneLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure
  have _ := ratOneUniv_isPure; have _ := @ratOneSubst_isPure; have _ := @ratOnePair_cong_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratMulPair_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneL_cong_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem ratMulDistribLUniv_isPure : ratMulDistribLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := @ratRawPairEta_isPure
  have _ := @ratAddPair_cong_isPure; have _ := @ratMulPair_cong_isPure
  have _ := @ratDen_dProd_cong_isPure; have _ := @ratPairSound_isPure
  have _ := intRingOps_isPure; have _ := @rMulDistribL_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

def ratRingOps : CommRingOps ℚₜ :=
  { zero := ratZeroUniv
    one := ratOneUniv
    neg := ratNeg
    add := ratAdd
    mul := ratMul
    addComm := ratAddCommUniv
    addAssoc := ratAddAssocUniv
    addZeroL := ratAddZeroLUniv
    addNegL := ratAddNegLUniv
    mulComm := ratMulCommUniv
    mulAssoc := ratMulAssocUniv
    mulOneL := ratMulOneLUniv
    mulDistribL := ratMulDistribLUniv }

theorem ratRingOps_isPure : ratRingOps.isPure = Bool.true :=
  CommRingOps.mk_isPure
    ratZeroUniv_isPure ratOneUniv_isPure ratNeg_isPure ratAdd_isPure ratMul_isPure
    ratAddCommUniv_isPure ratAddAssocUniv_isPure ratAddZeroLUniv_isPure ratAddNegLUniv_isPure
    ratMulCommUniv_isPure ratMulAssocUniv_isPure ratMulOneLUniv_isPure ratMulDistribLUniv_isPure

def ratPoly1 {Γ : Ob} (a : Γ ⟶ ℚₜ) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval ratRingOps e₁ ≅ RingPoly.eval ratRingOps e₂ :=
  ringPolyEqFalse ratRingOps rfl rfl e₁ e₂ h

def ratPoly2 {Γ : Ob} (a b : Γ ⟶ ℚₜ) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval ratRingOps e₁ ≅ RingPoly.eval ratRingOps e₂ :=
  ringPolyEqFalse ratRingOps rfl rfl e₁ e₂ h

def ratPoly3 {Γ : Ob} (a b c : Γ ⟶ ℚₜ) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval ratRingOps e₁ ≅ RingPoly.eval ratRingOps e₂ :=
  ringPolyEqFalse ratRingOps rfl rfl e₁ e₂ h

def ratPoly4 {Γ : Ob} (a b c d : Γ ⟶ ℚₜ) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : RingPoly.eval ratRingOps e₁ ≅ RingPoly.eval ratRingOps e₂ :=
  ringPolyEqFalse ratRingOps rfl rfl e₁ e₂ h

theorem ratPoly1_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} {e₁ e₂ : RingPoly [a]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) :
    (ratPoly1 a e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure ratRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha ringAtomsPure_nil) e₁ e₂ h

theorem ratPoly2_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ} {e₁ e₂ : RingPoly [a, b]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure ratRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb ringAtomsPure_nil)) e₁ e₂ h

theorem ratPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ ℚₜ} {e₁ e₂ : RingPoly [a, b, c]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (ratPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure ratRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil))) e₁ e₂ h

theorem ratPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ ℚₜ} {e₁ e₂ : RingPoly [a, b, c, d]}
    {h : ringNF e₁ = ringNF e₂}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (ratPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure ratRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd ringAtomsPure_nil)))) e₁ e₂ h

def ratAddComm_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) : (a +ᵣ b) ≅ (b +ᵣ a) := rAddComm_cong ratRingOps a b
def ratAddAssoc_cong {Γ : Ob} (a b c : Γ ⟶ ℚₜ) : ((a +ᵣ b) +ᵣ c) ≅ (a +ᵣ (b +ᵣ c)) := rAddAssoc_cong ratRingOps a b c
def ratAddZeroL_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (ratZeroT +ᵣ a) ≅ a := rAddZeroL_cong ratRingOps a
def ratAddZeroR_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (a +ᵣ ratZeroT) ≅ a := rAddZeroR_cong ratRingOps a
def ratAddNegL_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (ratNegT a +ᵣ a) ≅ ratZeroT := rAddNegL_cong ratRingOps a
def ratAddNegR_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (a +ᵣ ratNegT a) ≅ ratZeroT := rAddNegR_cong ratRingOps a
def ratNegNeg_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : ratNegT (ratNegT a) ≅ a := rNegNeg_cong ratRingOps a
def ratNegZero_cong {Γ : Ob} : ratNegT (ratZeroT (Γ := Γ)) ≅ ratZeroT := rNegZero_cong ratRingOps
def ratNegAdd_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) : ratNegT (a +ᵣ b) ≅ (ratNegT a +ᵣ ratNegT b) := rNegAdd_cong ratRingOps a b
def ratMulComm_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) : (a *ᵣ b) ≅ (b *ᵣ a) := rMulComm_cong ratRingOps a b
def ratMulAssoc_cong {Γ : Ob} (a b c : Γ ⟶ ℚₜ) : ((a *ᵣ b) *ᵣ c) ≅ (a *ᵣ (b *ᵣ c)) := rMulAssoc_cong ratRingOps a b c
def ratMulOneL_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (ratOneT *ᵣ a) ≅ a := rMulOneL_cong ratRingOps a
def ratMulOneR_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (a *ᵣ ratOneT) ≅ a := rMulOneR_cong ratRingOps a
def ratMulZeroL_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (ratZeroT *ᵣ a) ≅ ratZeroT := rMulZeroL_cong ratRingOps a
def ratMulZeroR_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) : (a *ᵣ ratZeroT) ≅ ratZeroT := rMulZeroR_cong ratRingOps a
def ratMulNegL_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) : (ratNegT a *ᵣ b) ≅ ratNegT (a *ᵣ b) := rMulNegL_cong ratRingOps a b
def ratMulNegR_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) : (a *ᵣ ratNegT b) ≅ ratNegT (a *ᵣ b) := rMulNegR_cong ratRingOps a b
def ratMulDistribL_cong {Γ : Ob} (a b c : Γ ⟶ ℚₜ) : (a *ᵣ (b +ᵣ c)) ≅ ((a *ᵣ b) +ᵣ (a *ᵣ c)) := rMulDistribL_cong ratRingOps a b c
def ratMulDistribR_cong {Γ : Ob} (a b c : Γ ⟶ ℚₜ) : ((a +ᵣ b) *ᵣ c) ≅ ((a *ᵣ c) +ᵣ (b *ᵣ c)) := rMulDistribR_cong ratRingOps a b c

-- ============================================================
-- 3. Order (`≤ᵣ`, `<ᵣ`), Ordered Field Laws, `ratInvTotal`, and `ratAbs`
-- ============================================================

def natCaseSubst {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) (z s : Γ ⟶ X) :
    (natCaseT n z s ∘ σ) ≅ natCaseT (n ∘ σ) (z ∘ σ) (s ∘ σ) :=
  Protop.Proof.ass (natCaseMor X) (Mor.pair n (Mor.pair z s)) σ ⟫
  Proof.compCongR (natCaseMor X)
    (Protop.Proof.pairComp n (Mor.pair z s) σ ⟫
     Protop.Proof.pairCong (Protop.Proof.refl (n ∘ σ)) (Protop.Proof.pairComp z s σ))

def natCaseCong {Γ X : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {z₁ z₂ s₁ s₂ : Γ ⟶ X}
    (hn : n₁ ≅ n₂) (hz : z₁ ≅ z₂) (hs : s₁ ≅ s₂) :
    natCaseT n₁ z₁ s₁ ≅ natCaseT n₂ z₂ s₂ :=
  Proof.compCongR (natCaseMor X) (Protop.Proof.pairCong hn (Protop.Proof.pairCong hz hs))

theorem natCaseSubst_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat} {z s : Γ ⟶ X}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true)
    (hz : z.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (natCaseSubst σ n z s).isPure = Bool.true := by
  have _ := natCaseMor_isPure (Ob.cod_isPure_of_mor hz)
  prove_pure

theorem natCaseCong_isPure {Γ X : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {z₁ z₂ s₁ s₂ : Γ ⟶ X}
    {hn : n₁ ≅ n₂} {hz : z₁ ≅ z₂} {hs : s₁ ≅ s₂}
    (hhn : hn.isPure = Bool.true) (hhz : hz.isPure = Bool.true) (hhs : hs.isPure = Bool.true) :
    (natCaseCong hn hz hs).isPure = Bool.true := by
  have _ := natCaseMor_isPure (Protop.Proof.cod_isPure hhz)
  prove_pure

def intMulLtCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hc : θ ⊢ₜ (intZeroT <ᵢ c)) (h : θ ⊢ₜ ((a *ᵢ c) <ᵢ (b *ᵢ c))) :
    θ ⊢ₜ (a <ᵢ b) :=
  orElimCtx (entailsOfValid θ (intLeDecidable b a))
    (let ant := θ ∧ₜ (b ≤ᵢ a)
     let hMulLe : ant ⊢ₜ ((b *ᵢ c) ≤ᵢ (a *ᵢ c)) :=
       intMulLeMonoR (andElim2 _ _) (intLeOfLt (entailsTrans (andElim1 _ _) hc))
     ffElimCtx (intLtIrrefl (intLtOfLtOfLe (entailsTrans (andElim1 _ _) h) hMulLe)) (a <ᵢ b))
    (intNotLeToLt (andElim2 _ _))

theorem intMulLtCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hc : θ ⊢ₜ (intZeroT <ᵢ c)} {h : θ ⊢ₜ ((a *ᵢ c) <ᵢ (b *ᵢ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intMulLtCancelR hc h).isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intMulLeMonoR_isPure
  have _ := @intLeOfLt_isPure; have _ := @intLtIrrefl_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intNotLeToLt_isPure
  prove_pure

def intMulNegPosLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (ha : θ ⊢ₜ (a ≤ᵢ intZeroT)) (hb : θ ⊢ₜ (intZeroT ≤ᵢ b)) :
    θ ⊢ₜ ((a *ᵢ b) ≤ᵢ intZeroT) :=
  predCong (intLeCong (Protop.Proof.refl (a *ᵢ b)) (intMulZeroL_cong b))
    (intMulLeMonoR ha hb)

def intMulNegPosLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (ha : θ ⊢ₜ (a <ᵢ intZeroT)) (hb : θ ⊢ₜ (intZeroT <ᵢ b)) :
    θ ⊢ₜ ((a *ᵢ b) <ᵢ intZeroT) :=
  predCong (intLtCong (Protop.Proof.refl (a *ᵢ b)) (intMulZeroL_cong b))
    (intMulLtMonoR ha hb)

theorem intMulNegPosLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {ha : θ ⊢ₜ (a ≤ᵢ intZeroT)} {hb : θ ⊢ₜ (intZeroT ≤ᵢ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (intMulNegPosLe ha hb).isPure = Bool.true := by
  have _ := @predCong_isPure; have _ := @intMulLeMonoR_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem intMulNegPosLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {ha : θ ⊢ₜ (a <ᵢ intZeroT)} {hb : θ ⊢ₜ (intZeroT <ᵢ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (intMulNegPosLt ha hb).isPure = Bool.true := by
  have _ := @predCong_isPure; have _ := @intMulLtMonoR_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  prove_pure

private def ratLeRaw : Pred (ratRaw ×ₜ ratRaw) := Mor.delayOther (fun () =>
  let n₁ := Mor.fst ∘ Mor.fst; let d₁' := Mor.snd ∘ Mor.fst
  let n₂ := Mor.fst ∘ Mor.snd; let d₂' := Mor.snd ∘ Mor.snd
  ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')))
  (by dsimp only [intLe]; exact Mor.comp_shape_other _ _ (by dsimp only [intLeOp]; exact Mor.delayOther_shape _ _))

private def ratLtRaw : Pred (ratRaw ×ₜ ratRaw) := Mor.delayOther (fun () =>
  let n₁ := Mor.fst ∘ Mor.fst; let d₁' := Mor.snd ∘ Mor.fst
  let n₂ := Mor.fst ∘ Mor.snd; let d₂' := Mor.snd ∘ Mor.snd
  ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁')))
  (by dsimp only [intLt]; exact Mor.comp_shape_other _ _ (by dsimp only [intLtOp]; exact Mor.delayOther_shape _ _))

private def ratLeRawPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratLeRaw ∘ Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')) ≅
      ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) :=
  let σ := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  intLeSubst σ _ _ ⟫
  intLeCong
    (binComp intMul σ _ _ ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 n₁ d₁')
       (ratDenSubst σ (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂'))))
    (binComp intMul σ _ _ ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 n₂ d₂')
       (ratDenSubst σ (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁'))))

private def ratLtRawPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratLtRaw ∘ Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')) ≅
      ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁')) :=
  let σ := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  intLtSubst σ _ _ ⟫
  intLtCong
    (binComp intMul σ _ _ ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 n₁ d₁')
       (ratDenSubst σ (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 n₂ d₂'))))
    (binComp intMul σ _ _ ⟫
     binCong intMul
       (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 n₂ d₂')
       (ratDenSubst σ (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 n₁ d₁'))))

private def ratLeTransferL {Γ : Ob} {θ : Pred Γ} {n₁ n₁' n₂ : Γ ⟶ ℤₜ} {d₁' d₁'' d₂' : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((n₁ *ᵢ ratDen d₁'') =ₜ (n₁' *ᵢ ratDen d₁')))
    (hLe  : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) :
    θ ⊢ₜ ((n₁' *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'')) :=
  let D₁ := ratDen d₁'; let D₁' := ratDen d₁''; let D₂ := ratDen d₂'
  let hScaled := intMulLeMonoR hLe (intLeOfLt (ratDenPos θ d₁''))
  let pL : ((n₁ *ᵢ D₂) *ᵢ D₁') ≅ ((n₁ *ᵢ D₁') *ᵢ D₂) :=
    intPoly3 n₁ D₂ D₁' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pR : ((n₂ *ᵢ D₁) *ᵢ D₁') ≅ ((n₂ *ᵢ D₁') *ᵢ D₁) :=
    intPoly3 n₂ D₁ D₁' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let hStep := predCong (intLeCong pL pR) hScaled
  let hRew := predEqCongL intLeOp (eqBinCong intMul hRel (eqReflEntails θ D₂)) ((n₂ *ᵢ D₁') *ᵢ D₁) hStep
  let pL2 : ((n₁' *ᵢ D₁) *ᵢ D₂) ≅ ((n₁' *ᵢ D₂) *ᵢ D₁) :=
    intPoly3 n₁' D₁ D₂ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  intMulLeCancelR (ratDenPos θ d₁') (predCong (intLeCong pL2 (Protop.Proof.refl ((n₂ *ᵢ D₁') *ᵢ D₁))) hRew)

private def ratLtTransferL {Γ : Ob} {θ : Pred Γ} {n₁ n₁' n₂ : Γ ⟶ ℤₜ} {d₁' d₁'' d₂' : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((n₁ *ᵢ ratDen d₁'') =ₜ (n₁' *ᵢ ratDen d₁')))
    (hLt  : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'))) :
    θ ⊢ₜ ((n₁' *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'')) :=
  let D₁ := ratDen d₁'; let D₁' := ratDen d₁''; let D₂ := ratDen d₂'
  let hScaled := intMulLtMonoR hLt (ratDenPos θ d₁'')
  let pL : ((n₁ *ᵢ D₂) *ᵢ D₁') ≅ ((n₁ *ᵢ D₁') *ᵢ D₂) :=
    intPoly3 n₁ D₂ D₁' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pR : ((n₂ *ᵢ D₁) *ᵢ D₁') ≅ ((n₂ *ᵢ D₁') *ᵢ D₁) :=
    intPoly3 n₂ D₁ D₁' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let hStep := predCong (intLtCong pL pR) hScaled
  let hRew := predEqCongL intLtOp (eqBinCong intMul hRel (eqReflEntails θ D₂)) ((n₂ *ᵢ D₁') *ᵢ D₁) hStep
  let pL2 : ((n₁' *ᵢ D₁) *ᵢ D₂) ≅ ((n₁' *ᵢ D₂) *ᵢ D₁) :=
    intPoly3 n₁' D₁ D₂ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  intMulLtCancelR (ratDenPos θ d₁') (predCong (intLtCong pL2 (Protop.Proof.refl ((n₂ *ᵢ D₁') *ᵢ D₁))) hRew)

private def ratLeTransferR {Γ : Ob} {θ : Pred Γ} {n₁ n₂ n₂' : Γ ⟶ ℤₜ} {d₁' d₂' d₂'' : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((n₂ *ᵢ ratDen d₂'') =ₜ (n₂' *ᵢ ratDen d₂')))
    (hLe  : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) :
    θ ⊢ₜ ((n₁ *ᵢ ratDen d₂'') ≤ᵢ (n₂' *ᵢ ratDen d₁')) :=
  let D₁ := ratDen d₁'; let D₂ := ratDen d₂'; let D₂' := ratDen d₂''
  let hScaled := intMulLeMonoR hLe (intLeOfLt (ratDenPos θ d₂''))
  let pL : ((n₁ *ᵢ D₂) *ᵢ D₂') ≅ ((n₁ *ᵢ D₂') *ᵢ D₂) :=
    intPoly3 n₁ D₂ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pR : ((n₂ *ᵢ D₁) *ᵢ D₂') ≅ ((n₂ *ᵢ D₂') *ᵢ D₁) :=
    intPoly3 n₂ D₁ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let hStep := predCong (intLeCong pL pR) hScaled
  let hRew := predEqCongR intLeOp ((n₁ *ᵢ D₂') *ᵢ D₂) (eqBinCong intMul hRel (eqReflEntails θ D₁)) hStep
  let pR2 : ((n₂' *ᵢ D₂) *ᵢ D₁) ≅ ((n₂' *ᵢ D₁) *ᵢ D₂) :=
    intPoly3 n₂' D₂ D₁ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  intMulLeCancelR (ratDenPos θ d₂') (predCong (intLeCong (Protop.Proof.refl ((n₁ *ᵢ D₂') *ᵢ D₂)) pR2) hRew)

private def ratLtTransferR {Γ : Ob} {θ : Pred Γ} {n₁ n₂ n₂' : Γ ⟶ ℤₜ} {d₁' d₂' d₂'' : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((n₂ *ᵢ ratDen d₂'') =ₜ (n₂' *ᵢ ratDen d₂')))
    (hLt  : θ ⊢ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'))) :
    θ ⊢ₜ ((n₁ *ᵢ ratDen d₂'') <ᵢ (n₂' *ᵢ ratDen d₁')) :=
  let D₁ := ratDen d₁'; let D₂ := ratDen d₂'; let D₂' := ratDen d₂''
  let hScaled := intMulLtMonoR hLt (ratDenPos θ d₂'')
  let pL : ((n₁ *ᵢ D₂) *ᵢ D₂') ≅ ((n₁ *ᵢ D₂') *ᵢ D₂) :=
    intPoly3 n₁ D₂ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pR : ((n₂ *ᵢ D₁) *ᵢ D₂') ≅ ((n₂ *ᵢ D₂') *ᵢ D₁) :=
    intPoly3 n₂ D₁ D₂' (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let hStep := predCong (intLtCong pL pR) hScaled
  let hRew := predEqCongR intLtOp ((n₁ *ᵢ D₂') *ᵢ D₂) (eqBinCong intMul hRel (eqReflEntails θ D₁)) hStep
  let pR2 : ((n₂' *ᵢ D₂) *ᵢ D₁) ≅ ((n₂' *ᵢ D₁) *ᵢ D₂) :=
    intPoly3 n₂' D₂ D₁ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  intMulLtCancelR (ratDenPos θ d₂') (predCong (intLtCong (Protop.Proof.refl ((n₁ *ᵢ D₂') *ᵢ D₂)) pR2) hRew)

private def ratLeResp₁ :
    (ratRel ∘ Mor.fst : Pred ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw)) ⊢ₜ
      ((ratLeRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (ratLeRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ratRaw ×ₜ ratRaw) ×ₜ ratRaw
  let θ : Pred ctx := ratRel ∘ Mor.fst
  let p₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ p₁; let d₁' := Mor.snd ∘ p₁
  let n₁' := Mor.fst ∘ p₂; let d₁'' := Mor.snd ∘ p₂
  let n₂ := Mor.fst ∘ q; let d₂' := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((n₁ *ᵢ ratDen d₁'') =ₜ (n₁' *ᵢ ratDen d₁')) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) ⊢ₜ ((n₁' *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'')) :=
    ratLeTransferL (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((n₁' *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁''))) ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) :=
    ratLeTransferL (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEq := iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (u : ctx ⟶ ratRaw) =>
    Proof.compCongR ratLeRaw (Protop.Proof.pairCong (ratRawPairEta u) (ratRawPairEta q)) ⟫
    ratLeRawPair_cong (Mor.fst ∘ u) (Mor.snd ∘ u) n₂ d₂'
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hEq)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def ratLeResp₂ :
    (ratRel ∘ Mor.snd : Pred (ratRaw ×ₜ (ratRaw ×ₜ ratRaw))) ⊢ₜ
      ((ratLeRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (ratLeRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := ratRaw ×ₜ (ratRaw ×ₜ ratRaw)
  let θ : Pred ctx := ratRel ∘ Mor.snd
  let p  : ctx ⟶ ratRaw := Mor.fst
  let q₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.snd
  let n₁ := Mor.fst ∘ p; let d₁' := Mor.snd ∘ p
  let n₂ := Mor.fst ∘ q₁; let d₂' := Mor.snd ∘ q₁
  let n₂' := Mor.fst ∘ q₂; let d₂'' := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((n₂ *ᵢ ratDen d₂'') =ₜ (n₂' *ᵢ ratDen d₂')) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))))
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) ⊢ₜ ((n₁ *ᵢ ratDen d₂'') ≤ᵢ (n₂' *ᵢ ratDen d₁')) :=
    ratLeTransferR (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂'') ≤ᵢ (n₂' *ᵢ ratDen d₁'))) ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) :=
    ratLeTransferR (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEq := iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (v : ctx ⟶ ratRaw) =>
    Proof.compCongR ratLeRaw (Protop.Proof.pairCong (ratRawPairEta p) (ratRawPairEta v)) ⟫
    ratLeRawPair_cong n₁ d₁' (Mor.fst ∘ v) (Mor.snd ∘ v)
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hEq)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def ratLtResp₁ :
    (ratRel ∘ Mor.fst : Pred ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw)) ⊢ₜ
      ((ratLtRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (ratLtRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ratRaw ×ₜ ratRaw) ×ₜ ratRaw
  let θ : Pred ctx := ratRel ∘ Mor.fst
  let p₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ p₁; let d₁' := Mor.snd ∘ p₁
  let n₁' := Mor.fst ∘ p₂; let d₁'' := Mor.snd ∘ p₂
  let n₂ := Mor.fst ∘ q; let d₂' := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((n₁ *ᵢ ratDen d₁'') =ₜ (n₁' *ᵢ ratDen d₁')) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))))
         (binComp intMul Mor.fst _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.fst)
            (ratDenSubst Mor.fst (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'))) ⊢ₜ ((n₁' *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'')) :=
    ratLtTransferL (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((n₁' *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁''))) ⊢ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁')) :=
    ratLtTransferL (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEq := iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (u : ctx ⟶ ratRaw) =>
    Proof.compCongR ratLtRaw (Protop.Proof.pairCong (ratRawPairEta u) (ratRawPairEta q)) ⟫
    ratLtRawPair_cong (Mor.fst ∘ u) (Mor.snd ∘ u) n₂ d₂'
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hEq)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def ratLtResp₂ :
    (ratRel ∘ Mor.snd : Pred (ratRaw ×ₜ (ratRaw ×ₜ ratRaw))) ⊢ₜ
      ((ratLtRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (ratLtRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := ratRaw ×ₜ (ratRaw ×ₜ ratRaw)
  let θ : Pred ctx := ratRel ∘ Mor.snd
  let p  : ctx ⟶ ratRaw := Mor.fst
  let q₁ : ctx ⟶ ratRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ ratRaw := Mor.snd ∘ Mor.snd
  let n₁ := Mor.fst ∘ p; let d₁' := Mor.snd ∘ p
  let n₂ := Mor.fst ∘ q₁; let d₂' := Mor.snd ∘ q₁
  let n₂' := Mor.fst ∘ q₂; let d₂'' := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((n₂ *ᵢ ratDen d₂'') =ₜ (n₂' *ᵢ ratDen d₂')) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.fst Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.snd) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))))
         (binComp intMul Mor.snd _ _ ⟫
          binCong intMul (Protop.Proof.ass Mor.fst Mor.snd Mor.snd)
            (ratDenSubst Mor.snd (Mor.snd ∘ Mor.fst) ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁'))) ⊢ₜ ((n₁ *ᵢ ratDen d₂'') <ᵢ (n₂' *ᵢ ratDen d₁')) :=
    ratLtTransferR (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((n₁ *ᵢ ratDen d₂'') <ᵢ (n₂' *ᵢ ratDen d₁'))) ⊢ₜ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁')) :=
    ratLtTransferR (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEq := iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (v : ctx ⟶ ratRaw) =>
    Proof.compCongR ratLtRaw (Protop.Proof.pairCong (ratRawPairEta p) (ratRawPairEta v)) ⟫
    ratLtRawPair_cong n₁ d₁' (Mor.fst ∘ v) (Mor.snd ∘ v)
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hEq)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

def ratLeOp : (ℚₜ ×ₜ ℚₜ) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 ratEquiv ratEquiv ratLeRaw)
  (existsₜ_shape _)

def ratLtOp : (ℚₜ ×ₜ ℚₜ) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 ratEquiv ratEquiv ratLtRaw)
  (existsₜ_shape _)

def ratLe {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Pred Γ := ratLeOp ∘ Mor.pair a b
def ratLt {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Pred Γ := ratLtOp ∘ Mor.pair a b

scoped infix:50 " ≤ᵣ " => ratLe
scoped infix:50 " <ᵣ " => ratLt

theorem ratLeOp_isPure : ratLeOp.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratRaw_isPure
  have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @quotPred2_isPure
  prove_pure

theorem ratLtOp_isPure : ratLtOp.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratRaw_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @quotPred2_isPure
  prove_pure

theorem ratLe_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a ≤ᵣ b).isPure = Bool.true := by
  have _ := ratLeOp_isPure; prove_pure

theorem ratLt_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a <ᵣ b).isPure = Bool.true := by
  have _ := ratLtOp_isPure; prove_pure

def ratLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    ((a ≤ᵣ b) ∘ σ) ≅ ((a ∘ σ) ≤ᵣ (b ∘ σ)) :=
  binComp ratLeOp σ a b

def ratLtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    ((a <ᵣ b) ∘ σ) ≅ ((a ∘ σ) <ᵣ (b ∘ σ)) :=
  binComp ratLtOp σ a b

def ratLeCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ ≤ᵣ b₁) ≅ (a₂ ≤ᵣ b₂) :=
  binCong ratLeOp ha hb

def ratLtCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ <ᵣ b₁) ≅ (a₂ <ᵣ b₂) :=
  binCong ratLtOp ha hb

private def ratLeBeta : (ratLeOp ∘ (ratProj ×ₘ ratProj)) ≅ ratLeRaw :=
  Protop.Proof.delayFalse (fun () => quotPred2Beta ratEquiv ratEquiv ratLeRaw ratLeResp₁ ratLeResp₂)
    (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

private def ratLtBeta : (ratLtOp ∘ (ratProj ×ₘ ratProj)) ≅ ratLtRaw :=
  Protop.Proof.delayFalse (fun () => quotPred2Beta ratEquiv ratEquiv ratLtRaw ratLtResp₁ ratLtResp₂)
    (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

private theorem ratLeBeta_isPure : ratLeBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratRaw_isPure
  have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratDenSubst_isPure; have _ := @ratDenPos_isPure
  have _ := @intLeOfLt_isPure; have _ := @intMulLeMonoR_isPure; have _ := @intMulLeCancelR_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := intRingOps_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @iffIntro_isPure; have _ := @iffToEqEntails_isPure; have _ := @quotPred2Beta_isPure
  prove_pure

private theorem ratLtBeta_isPure : ratLtBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratRaw_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratDenSubst_isPure; have _ := @ratDenPos_isPure
  have _ := @intMulLtMonoR_isPure; have _ := @intMulLtCancelR_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := intRingOps_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @iffIntro_isPure; have _ := @iffToEqEntails_isPure; have _ := @quotPred2Beta_isPure
  prove_pure

def ratLePair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratPair n₁ d₁' ≤ᵣ ratPair n₂ d₂') ≅ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) :=
  let m : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  Proof.compCongR ratLeOp (Protop.Proof.sym (Proof.prodMapPair ratProj ratProj (Mor.pair n₁ d₁') (Mor.pair n₂ d₂'))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratLeOp (ratProj ×ₘ ratProj) m) ⟫
  Proof.compCongL ratLeBeta m ⟫
  ratLeRawPair_cong n₁ d₁' n₂ d₂'

def ratLtPair_cong {Γ : Ob} (n₁ : Γ ⟶ ℤₜ) (d₁' : Γ ⟶ Ob.nat)
    (n₂ : Γ ⟶ ℤₜ) (d₂' : Γ ⟶ Ob.nat) :
    (ratPair n₁ d₁' <ᵣ ratPair n₂ d₂') ≅ ((n₁ *ᵢ ratDen d₂') <ᵢ (n₂ *ᵢ ratDen d₁')) :=
  let m : Γ ⟶ (ratRaw ×ₜ ratRaw) := Mor.pair (Mor.pair n₁ d₁') (Mor.pair n₂ d₂')
  Proof.compCongR ratLtOp (Protop.Proof.sym (Proof.prodMapPair ratProj ratProj (Mor.pair n₁ d₁') (Mor.pair n₂ d₂'))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratLtOp (ratProj ×ₘ ratProj) m) ⟫
  Proof.compCongL ratLtBeta m ⟫
  ratLtRawPair_cong n₁ d₁' n₂ d₂'

theorem ratLePair_cong_isPure {Γ : Ob} {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat}
    {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h1 : n₁.isPure = Bool.true) (h2 : d₁'.isPure = Bool.true)
    (h3 : n₂.isPure = Bool.true) (h4 : d₂'.isPure = Bool.true) :
    (ratLePair_cong n₁ d₁' n₂ d₂').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := ratLeOp_isPure; have _ := @ratDenSubst_isPure; have _ := ratLeBeta_isPure
  prove_pure

theorem ratLtPair_cong_isPure {Γ : Ob} {n₁ : Γ ⟶ ℤₜ} {d₁' : Γ ⟶ Ob.nat}
    {n₂ : Γ ⟶ ℤₜ} {d₂' : Γ ⟶ Ob.nat}
    (h1 : n₁.isPure = Bool.true) (h2 : d₁'.isPure = Bool.true)
    (h3 : n₂.isPure = Bool.true) (h4 : d₂'.isPure = Bool.true) :
    (ratLtPair_cong n₁ d₁' n₂ d₂').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure
  have _ := ratLtOp_isPure; have _ := @ratDenSubst_isPure; have _ := ratLtBeta_isPure
  prove_pure

private def ratLeReflUniv : Valid ((Mor.id (X := ℚₜ)) ≤ᵣ Mor.id) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let eqSub : (((Mor.id (X := ℚₜ)) ≤ᵣ Mor.id) ∘ ratProj) ≅ ((n *ᵢ ratDen d') ≤ᵢ (n *ᵢ ratDen d')) :=
    ratLeSubst ratProj Mor.id Mor.id ⟫
    ratLeCong (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
    ratLePair_cong n d' n d'
  quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) (validOfTt (intLeRefl (tt (Γ := ratRaw)) (n *ᵢ ratDen d')))))
  (by dsimp only; exact quotInd_extEq _ _ _)

def ratLeRefl {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℚₜ) : θ ⊢ₜ (a ≤ᵣ a) :=
  let eqSub : (((Mor.id (X := ℚₜ)) ≤ᵣ Mor.id) ∘ a) ≅ (a ≤ᵣ a) :=
    ratLeSubst a Mor.id Mor.id ⟫ ratLeCong (Protop.Proof.leftId a) (Protop.Proof.leftId a)
  entailsOfValid θ (validCong eqSub (validSubst a ratLeReflUniv))

private def ratLeDecidableUniv :
    Valid ((Mor.fst ≤ᵣ Mor.snd) ∨ₜ (¬ₜ (Mor.fst (X := ℚₜ) (Y := ℚₜ) ≤ᵣ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let eqLe : ((Mor.fst ≤ᵣ Mor.snd) ∘ m) ≅ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) :=
    ratLeSubst m Mor.fst Mor.snd ⟫
    ratLeCong (Proof.fstProdMap ratProj ratProj ⟫ Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd)
      (Proof.sndProdMap ratProj ratProj ⟫ Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd) ⟫
    ratLePair_cong n₁ d₁' n₂ d₂'
  let eqSub := orSubst m _ _ ⟫ orCong eqLe (notSubst m _ ⟫ notCong eqLe)
  quotInd2 ratEquiv ratEquiv _ (validCong (Protop.Proof.sym eqSub) (intLeDecidable (n₁ *ᵢ ratDen d₂') (n₂ *ᵢ ratDen d₁'))))
  (by dsimp only; exact quotInd2_extEq _ _ _ _)

def ratLeDecidable {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a ≤ᵣ b) ∨ₜ (¬ₜ (a ≤ᵣ b))) :=
  let p := Mor.pair a b
  let eqLe : ((Mor.fst ≤ᵣ Mor.snd) ∘ p) ≅ (a ≤ᵣ b) :=
    ratLeSubst p Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  validCong (orSubst p _ _ ⟫ orCong eqLe (notSubst p _ ⟫ notCong eqLe)) (validSubst p ratLeDecidableUniv)

private def ratNotLeToLtUniv :
    (¬ₜ (Mor.fst (X := ℚₜ) (Y := ℚₜ) ≤ᵣ Mor.snd)) ⊢ₜ (Mor.snd <ᵣ Mor.fst) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eqNot : ((¬ₜ (Mor.fst ≤ᵣ Mor.snd)) ∘ m) ≅ (¬ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) :=
    notSubst m _ ⟫ notCong (ratLeSubst m Mor.fst Mor.snd ⟫
      ratLeCong (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
      ratLePair_cong n₁ d₁' n₂ d₂')
  let eqLt : ((Mor.snd <ᵣ Mor.fst) ∘ m) ≅ ((n₂ *ᵢ ratDen d₁') <ᵢ (n₁ *ᵢ ratDen d₂')) :=
    ratLtSubst m Mor.snd Mor.fst ⟫
    ratLtCong (Proof.sndProdMap ratProj ratProj ⟫ hP2) (Proof.fstProdMap ratProj ratProj ⟫ hP1) ⟫
    ratLtPair_cong n₂ d₂' n₁ d₁'
  let hRaw : Valid ((¬ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) ⇒ₜ ((n₂ *ᵢ ratDen d₁') <ᵢ (n₁ *ᵢ ratDen d₂'))) :=
    impIntroValid (intNotLeToLt (entailsRefl _))
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqNot eqLt)) hRaw)))
  (by dsimp only; exact entailsOfImpValid_extEq _)

private def ratLtToNotLeUniv :
    (Mor.snd (X := ℚₜ) (Y := ℚₜ) <ᵣ Mor.fst) ⊢ₜ (¬ₜ (Mor.fst ≤ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eqNot : ((¬ₜ (Mor.fst ≤ᵣ Mor.snd)) ∘ m) ≅ (¬ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁'))) :=
    notSubst m _ ⟫ notCong (ratLeSubst m Mor.fst Mor.snd ⟫
      ratLeCong (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
      ratLePair_cong n₁ d₁' n₂ d₂')
  let eqLt : ((Mor.snd <ᵣ Mor.fst) ∘ m) ≅ ((n₂ *ᵢ ratDen d₁') <ᵢ (n₁ *ᵢ ratDen d₂')) :=
    ratLtSubst m Mor.snd Mor.fst ⟫
    ratLtCong (Proof.sndProdMap ratProj ratProj ⟫ hP2) (Proof.fstProdMap ratProj ratProj ⟫ hP1) ⟫
    ratLtPair_cong n₂ d₂' n₁ d₁'
  let hRaw : Valid (((n₂ *ᵢ ratDen d₁') <ᵢ (n₁ *ᵢ ratDen d₂')) ⇒ₜ (¬ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')))) :=
    impIntroValid (intLtToNotLe (entailsRefl _))
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqLt eqNot)) hRaw)))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratNotLeToLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (¬ₜ (a ≤ᵣ b))) : θ ⊢ₜ (b <ᵣ a) :=
  let p := Mor.pair a b
  let eqAnt : ((¬ₜ (Mor.fst ≤ᵣ Mor.snd)) ∘ p) ≅ (¬ₜ (a ≤ᵣ b)) :=
    notSubst p _ ⟫ notCong (ratLeSubst p Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  let eqCon : ((Mor.snd <ᵣ Mor.fst) ∘ p) ≅ (b <ᵣ a) :=
    ratLtSubst p Mor.snd Mor.fst ⟫ ratLtCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b)
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst p ratNotLeToLtUniv))

theorem ratNotLeToLt_extEq {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (¬ₜ (a ≤ᵣ b))) : (ratNotLeToLt h).extEq = false :=
  entailsTrans_extEq_of_h2 _ _
    (entailsCong_extEq_of_h _ _ _ (entailsSubst_extEq _ _ (Protop.Proof.delayFalse_extEq _ _)))

def ratLtToNotLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (b <ᵣ a)) : θ ⊢ₜ (¬ₜ (a ≤ᵣ b)) :=
  let p := Mor.pair a b
  let eqAnt : ((Mor.snd <ᵣ Mor.fst) ∘ p) ≅ (b <ᵣ a) :=
    ratLtSubst p Mor.snd Mor.fst ⟫ ratLtCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b)
  let eqCon : ((¬ₜ (Mor.fst ≤ᵣ Mor.snd)) ∘ p) ≅ (¬ₜ (a ≤ᵣ b)) :=
    notSubst p _ ⟫ notCong (ratLeSubst p Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst p ratLtToNotLeUniv))

private def ratLtDecidableUniv :
    Valid ((Mor.fst (X := ℚₜ) (Y := ℚₜ) <ᵣ Mor.snd) ∨ₜ (¬ₜ (Mor.fst <ᵣ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  orElimValid (ratLeDecidable Mor.snd (Mor.fst (X := ℚₜ) (Y := ℚₜ)))
    (orIntro2Ctx (notIntro (notElim (ratLtToNotLe (andElim2 _ _)) (andElim1 _ _) ff)))
    (orIntro1Ctx (ratNotLeToLt (entailsRefl _))))
  (by dsimp only; exact orElimValid_extEq _ _ _)

def ratLtDecidable {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a <ᵣ b) ∨ₜ (¬ₜ (a <ᵣ b))) :=
  let p := Mor.pair a b
  let eqLt : ((Mor.fst <ᵣ Mor.snd) ∘ p) ≅ (a <ᵣ b) :=
    ratLtSubst p Mor.fst Mor.snd ⟫ ratLtCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  validCong (orSubst p _ _ ⟫ orCong eqLt (notSubst p _ ⟫ notCong eqLt)) (validSubst p ratLtDecidableUniv)

private def ratLeTransUniv :
    (((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ≤ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ
     ((Mor.snd ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ≤ᵣ Mor.snd)) ⊢ₜ
    ((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ≤ᵣ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let eq12 := ratLeSubst m₃ _ _ ⟫ ratLeCong ratProj3₁ ratProj3₂ ⟫ ratLePair_cong n₁ d₁' n₂ d₂'
  let eq23 := ratLeSubst m₃ _ _ ⟫ ratLeCong ratProj3₂ ratProj3₃ ⟫ ratLePair_cong n₂ d₂' n₃ d₃'
  let eq13 := ratLeSubst m₃ _ _ ⟫ ratLeCong ratProj3₁ ratProj3₃ ⟫ ratLePair_cong n₁ d₁' n₃ d₃'
  let rawPrem := ((n₁ *ᵢ D₂) ≤ᵢ (n₂ *ᵢ D₁)) ∧ₜ ((n₂ *ᵢ D₃) ≤ᵢ (n₃ *ᵢ D₂))
  let h12 : rawPrem ⊢ₜ ((n₁ *ᵢ D₂) *ᵢ D₃ ≤ᵢ (n₂ *ᵢ D₁) *ᵢ D₃) :=
    intMulLeMonoR (andElim1 _ _) (intLeOfLt (ratDenPos _ d₃'))
  let h23 : rawPrem ⊢ₜ ((n₂ *ᵢ D₃) *ᵢ D₁ ≤ᵢ (n₃ *ᵢ D₂) *ᵢ D₁) :=
    intMulLeMonoR (andElim2 _ _) (intLeOfLt (ratDenPos _ d₁'))
  let pMid : ((n₂ *ᵢ D₁) *ᵢ D₃) ≅ ((n₂ *ᵢ D₃) *ᵢ D₁) :=
    intPoly3 n₂ D₁ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pL : ((n₁ *ᵢ D₂) *ᵢ D₃) ≅ ((n₁ *ᵢ D₃) *ᵢ D₂) :=
    intPoly3 n₁ D₂ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let pR : ((n₃ *ᵢ D₂) *ᵢ D₁) ≅ ((n₃ *ᵢ D₁) *ᵢ D₂) :=
    intPoly3 n₃ D₁ D₂ (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hRaw : rawPrem ⊢ₜ ((n₁ *ᵢ D₃) ≤ᵢ (n₃ *ᵢ D₁)) :=
    intMulLeCancelR (ratDenPos _ d₂')
      (predCong (intLeCong pL pR) (intLeTrans h12 (intLeTrans (predCong (intLeCong (Protop.Proof.refl _) pMid) (intLeRefl _ _)) h23)))
  let hImp := quotInd3 ratEquiv ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong (andSubst m₃ _ _ ⟫ andCong eq12 eq23) eq13))
      (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratLeTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵣ b)) (h₂ : θ ⊢ₜ (b ≤ᵣ c)) : θ ⊢ₜ (a ≤ᵣ c) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem := andSubst σ _ _ ⟫ andCong (ratLeSubst σ _ _ ⟫ ratLeCong eq1 eq2) (ratLeSubst σ _ _ ⟫ ratLeCong eq2 eq3)
  let eqCon := ratLeSubst σ _ _ ⟫ ratLeCong eq1 eq3
  entailsTrans (andIntro h₁ h₂) (entailsCong eqPrem eqCon (entailsSubst σ ratLeTransUniv))

private def ratLeAntisymUniv :
    ((Mor.fst (X := ℚₜ) (Y := ℚₜ) ≤ᵣ Mor.snd) ∧ₜ (Mor.snd ≤ᵣ Mor.fst)) ⊢ₜ (Mor.fst =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eq1 := ratLeSubst m Mor.fst Mor.snd ⟫ ratLeCong (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫ ratLePair_cong n₁ d₁' n₂ d₂'
  let eq2 := ratLeSubst m Mor.snd Mor.fst ⟫ ratLeCong (Proof.sndProdMap ratProj ratProj ⟫ hP2) (Proof.fstProdMap ratProj ratProj ⟫ hP1) ⟫ ratLePair_cong n₂ d₂' n₁ d₁'
  let eqEq := eqSubstMap m Mor.fst Mor.snd ⟫ eqCongTerm (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2)
  let hRaw : (((n₁ *ᵢ ratDen d₂') ≤ᵢ (n₂ *ᵢ ratDen d₁')) ∧ₜ ((n₂ *ᵢ ratDen d₁') ≤ᵢ (n₁ *ᵢ ratDen d₂'))) ⊢ₜ
      (ratPair n₁ d₁' =ₜ ratPair n₂ d₂') :=
    ratPairSound (intLeAntisym (andElim1 _ _) (andElim2 _ _))
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqEq)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratLeAntisym {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵣ b)) (h₂ : θ ⊢ₜ (b ≤ᵣ a)) : θ ⊢ₜ (a =ₜ b) :=
  let p := Mor.pair a b
  let eqPrem := andSubst p _ _ ⟫
    andCong (ratLeSubst p Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
      (ratLeSubst p Mor.snd Mor.fst ⟫ ratLeCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b))
  let eqCon := eqSubstMap p Mor.fst Mor.snd ⟫ eqCongTerm (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  entailsTrans (andIntro h₁ h₂) (entailsCong eqPrem eqCon (entailsSubst p ratLeAntisymUniv))

private def ratLeOfLtUniv :
    (Mor.fst (X := ℚₜ) (Y := ℚₜ) <ᵣ Mor.snd) ⊢ₜ (Mor.fst ≤ᵣ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eqLt := ratLtSubst m Mor.fst Mor.snd ⟫ ratLtCong (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫ ratLtPair_cong n₁ d₁' n₂ d₂'
  let eqLe := ratLeSubst m Mor.fst Mor.snd ⟫ ratLeCong (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫ ratLePair_cong n₁ d₁' n₂ d₂'
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqLt eqLe)) (impIntroValid (intLeOfLt (entailsRefl _))))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratLeOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ b)) : θ ⊢ₜ (a ≤ᵣ b) :=
  let p := Mor.pair a b
  let eq1 := ratLtSubst p Mor.fst Mor.snd ⟫ ratLtCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  let eq2 := ratLeSubst p Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  entailsTrans h (entailsCong eq1 eq2 (entailsSubst p ratLeOfLtUniv))

def ratLtIrrefl {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ a)) : θ ⊢ₜ ff :=
  notElim (ratLtToNotLe h) (ratLeRefl θ a) ff

def ratLeTotality {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a ≤ᵣ b) ∨ₜ (b ≤ᵣ a)) :=
  orElimValid (ratLeDecidable a b) (orIntro1Ctx (entailsRefl _))
    (orIntro2Ctx (ratLeOfLt (ratNotLeToLt (entailsRefl _))))

def ratEqDecidable {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a =ₜ b) ∨ₜ (¬ₜ (a =ₜ b))) :=
  orElimValid (ratLeDecidable a b)
    (orElimCtx (entailsOfValid _ (ratLeDecidable b a))
      (orIntro1Ctx (ratLeAntisym (andElim1 _ _) (andElim2 _ _)))
      (orIntro2Ctx (notIntro (notElim (entailsTrans (andElim1 _ _) (andElim2 _ _))
        (predEqCongL ratLeOp (andElim2 _ _) a (ratLeRefl _ a)) ff))))
    (orIntro2Ctx (notIntro (notElim (andElim1 _ _)
      (predEqCongL ratLeOp (eqSymm (andElim2 _ _)) b (ratLeRefl _ b)) ff)))

def ratLtOfLeOfLt {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵣ b)) (h₂ : θ ⊢ₜ (b <ᵣ c)) : θ ⊢ₜ (a <ᵣ c) :=
  ratNotLeToLt (notIntro
    (notElim (entailsTrans (andElim1 _ _) (ratLtToNotLe h₂))
      (ratLeTrans (andElim2 θ (c ≤ᵣ a)) (entailsTrans (andElim1 _ _) h₁)) ff))

def ratLtOfLtOfLe {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a <ᵣ b)) (h₂ : θ ⊢ₜ (b ≤ᵣ c)) : θ ⊢ₜ (a <ᵣ c) :=
  ratNotLeToLt (notIntro
    (notElim (entailsTrans (andElim1 _ _) (ratLtToNotLe h₁))
      (ratLeTrans (entailsTrans (andElim1 _ _) h₂) (andElim2 θ (c ≤ᵣ a))) ff))

def ratLtTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a <ᵣ b)) (h₂ : θ ⊢ₜ (b <ᵣ c)) : θ ⊢ₜ (a <ᵣ c) :=
  ratLtOfLeOfLt (ratLeOfLt h₁) h₂

def ratTrichotomy {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a <ᵣ b) ∨ₜ ((a =ₜ b) ∨ₜ (b <ᵣ a))) :=
  orElimValid (ratLeDecidable a b)
    (orElimCtx (entailsOfValid _ (ratLeDecidable b a))
      (orIntro2Ctx (orIntro1Ctx (ratLeAntisym (andElim1 _ _) (andElim2 _ _))))
      (orIntro1Ctx (ratNotLeToLt (andElim2 _ _))))
    (orIntro2Ctx (orIntro2Ctx (ratNotLeToLt (entailsRefl _))))

private def ratZeroLtOneUniv : Valid (ratZeroT (Γ := Ob.top) <ᵣ ratOneT) := Protop.Proof.delayFalse (fun () =>
  let pRaw : (intZeroT *ᵢ ratDen (natZeroT (Γ := Ob.top))) ≅ intZeroT := intMulZeroL_cong _
  let pRaw2 : (intOneT *ᵢ ratDen (natZeroT (Γ := Ob.top))) ≅ intOneT :=
    binCong intMul (Protop.Proof.refl intOneT) ratDenZero_cong ⟫ intMulOneL_cong intOneT
  let eqPred := ratLtCong (ratZeroPair_cong (Γ := Ob.top)) (ratOnePair_cong (Γ := Ob.top)) ⟫
    ratLtPair_cong intZeroT natZeroT intOneT natZeroT ⟫
    intLtCong pRaw pRaw2
  validOfTtEntails (predCong (Protop.Proof.sym eqPred) (intZeroLtOne (tt (Γ := Ob.top)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (predCong_extEq _ _ (intZeroLtOne_extEq _)))

def ratZeroLtOne {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (ratZeroT <ᵣ ratOneT) :=
  let eqSub : ((ratZeroT (Γ := Ob.top) <ᵣ ratOneT) ∘ Mor.bang Γ) ≅ (ratZeroT <ᵣ ratOneT) :=
    ratLtSubst (Mor.bang Γ) ratZeroT ratOneT ⟫ ratLtCong (ratZeroSubst (Mor.bang Γ)) (ratOneSubst (Mor.bang Γ))
  entailsOfValid θ (validCong eqSub (validSubst (Mor.bang Γ) ratZeroLtOneUniv))

private def ratAddLeLUniv :
    (((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ≤ᵣ (Mor.snd ∘ Mor.fst))) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) +ᵣ Mor.snd) ≤ᵣ ((Mor.snd ∘ Mor.fst) +ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let eqPrem := ratLeSubst m₃ _ _ ⟫ ratLeCong ratProj3₁ ratProj3₂ ⟫ ratLePair_cong n₁ d₁' n₂ d₂'
  let eqCon := ratLeSubst m₃ _ _ ⟫
    ratLeCong (binComp ratAdd m₃ _ _ ⟫ binCong ratAdd ratProj3₁ ratProj3₃ ⟫ ratAddPair_cong n₁ d₁' n₃ d₃')
      (binComp ratAdd m₃ _ _ ⟫ binCong ratAdd ratProj3₂ ratProj3₃ ⟫ ratAddPair_cong n₂ d₂' n₃ d₃') ⟫
    ratLePair_cong ((n₁ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₁)) (dProd d₁' d₃') ((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) (dProd d₂' d₃')
  let ant := (n₁ *ᵢ D₂) ≤ᵢ (n₂ *ᵢ D₁)
  let hProd := intMulLeMonoR (entailsRefl ant) (intLeOfLt (intMulPos (ratDenPos ant d₃') (ratDenPos ant d₃')))
  let cTerm := ((n₃ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₃))
  let hSum := intAddLeMonoL hProd cTerm
  let pL : (((n₁ *ᵢ D₂) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₁ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₁)) *ᵢ ratDen (dProd d₂' d₃')) :=
    intPoly4 (n₁ *ᵢ D₃) (n₃ *ᵢ D₁) D₂ D₃
      (.add (.mul (.atom 0) (.mul (.atom 2) (.atom 3))) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl |> fun p1 =>
    let q0 : (((n₁ *ᵢ D₂) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₁ *ᵢ D₃) *ᵢ (D₂ *ᵢ D₃)) +ᵢ ((n₃ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₃))) :=
      binCong intAdd
        (intPoly3 n₁ D₂ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 2)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl)
        (Protop.Proof.refl cTerm)
    q0 ⟫ p1 ⟫ binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₂' d₃'))
  let pR : (((n₂ *ᵢ D₁) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) *ᵢ ratDen (dProd d₁' d₃')) :=
    intPoly4 (n₂ *ᵢ D₃) (n₃ *ᵢ D₂) D₁ D₃
      (.add (.mul (.atom 0) (.mul (.atom 2) (.atom 3))) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl |> fun p1 =>
    let q0 : (((n₂ *ᵢ D₁) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₂ *ᵢ D₃) *ᵢ (D₁ *ᵢ D₃)) +ᵢ ((n₃ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₃))) :=
      binCong intAdd
        (intPoly3 n₂ D₁ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 2)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl)
        (intPoly4 n₃ D₁ D₂ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl)
    q0 ⟫ p1 ⟫ binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₁' d₃'))
  let hRaw := predCong (intLeCong pL pR) hSum
  entailsOfImpValid (quotInd3 ratEquiv ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong eqPrem eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratAddLeMonoL {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a ≤ᵣ b)) (c : Γ ⟶ ℚₜ) : θ ⊢ₜ ((a +ᵣ c) ≤ᵣ (b +ᵣ c)) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem := ratLeSubst σ _ _ ⟫ ratLeCong eq1 eq2
  let eqCon := ratLeSubst σ _ _ ⟫
    ratLeCong (binComp ratAdd σ _ _ ⟫ binCong ratAdd eq1 eq3) (binComp ratAdd σ _ _ ⟫ binCong ratAdd eq2 eq3)
  entailsTrans h (entailsCong eqPrem eqCon (entailsSubst σ ratAddLeLUniv))

def ratAddLeMonoR {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℚₜ) {b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (b ≤ᵣ c)) : θ ⊢ₜ ((a +ᵣ b) ≤ᵣ (a +ᵣ c)) :=
  predCong (ratLeCong (ratAddComm_cong b a) (ratAddComm_cong c a)) (ratAddLeMonoL h a)

def ratAddLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵣ b)) (h₂ : θ ⊢ₜ (c ≤ᵣ d)) : θ ⊢ₜ ((a +ᵣ c) ≤ᵣ (b +ᵣ d)) :=
  ratLeTrans (ratAddLeMonoL h₁ c) (ratAddLeMonoR b h₂)

private def ratAddLtLUniv :
    (((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) <ᵣ (Mor.snd ∘ Mor.fst))) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) +ᵣ Mor.snd) <ᵣ ((Mor.snd ∘ Mor.fst) +ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (ratProj ×ₘ ratProj) ×ₘ ratProj
  let x : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.fst ∘ Mor.fst
  let y : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd ∘ Mor.fst
  let z : ((ratRaw ×ₜ ratRaw) ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let D₁ := ratDen d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let D₂ := ratDen d₂'
  let n₃ := Mor.fst ∘ z; let d₃' := Mor.snd ∘ z; let D₃ := ratDen d₃'
  let eqPrem := ratLtSubst m₃ _ _ ⟫ ratLtCong ratProj3₁ ratProj3₂ ⟫ ratLtPair_cong n₁ d₁' n₂ d₂'
  let eqCon := ratLtSubst m₃ _ _ ⟫
    ratLtCong (binComp ratAdd m₃ _ _ ⟫ binCong ratAdd ratProj3₁ ratProj3₃ ⟫ ratAddPair_cong n₁ d₁' n₃ d₃')
      (binComp ratAdd m₃ _ _ ⟫ binCong ratAdd ratProj3₂ ratProj3₃ ⟫ ratAddPair_cong n₂ d₂' n₃ d₃') ⟫
    ratLtPair_cong ((n₁ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₁)) (dProd d₁' d₃') ((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) (dProd d₂' d₃')
  let ant := (n₁ *ᵢ D₂) <ᵢ (n₂ *ᵢ D₁)
  let hProd := intMulLtMonoR (entailsRefl ant) (intMulPos (ratDenPos ant d₃') (ratDenPos ant d₃'))
  let cTerm := ((n₃ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₃))
  let hSum := intAddLtMonoL hProd cTerm
  let pL : (((n₁ *ᵢ D₂) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₁ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₁)) *ᵢ ratDen (dProd d₂' d₃')) :=
    intPoly4 (n₁ *ᵢ D₃) (n₃ *ᵢ D₁) D₂ D₃
      (.add (.mul (.atom 0) (.mul (.atom 2) (.atom 3))) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl |> fun p1 =>
    let q0 : (((n₁ *ᵢ D₂) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₁ *ᵢ D₃) *ᵢ (D₂ *ᵢ D₃)) +ᵢ ((n₃ *ᵢ D₁) *ᵢ (D₂ *ᵢ D₃))) :=
      binCong intAdd
        (intPoly3 n₁ D₂ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 2)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl)
        (Protop.Proof.refl cTerm)
    q0 ⟫ p1 ⟫ binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₂' d₃'))
  let pR : (((n₂ *ᵢ D₁) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₂ *ᵢ D₃) +ᵢ (n₃ *ᵢ D₂)) *ᵢ ratDen (dProd d₁' d₃')) :=
    intPoly4 (n₂ *ᵢ D₃) (n₃ *ᵢ D₂) D₁ D₃
      (.add (.mul (.atom 0) (.mul (.atom 2) (.atom 3))) (.mul (.atom 1) (.mul (.atom 2) (.atom 3))))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl |> fun p1 =>
    let q0 : (((n₂ *ᵢ D₁) *ᵢ (D₃ *ᵢ D₃)) +ᵢ cTerm) ≅ (((n₂ *ᵢ D₃) *ᵢ (D₁ *ᵢ D₃)) +ᵢ ((n₃ *ᵢ D₂) *ᵢ (D₁ *ᵢ D₃))) :=
      binCong intAdd
        (intPoly3 n₂ D₁ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 2)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl)
        (intPoly4 n₃ D₁ D₂ D₃ (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
          (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl)
    q0 ⟫ p1 ⟫ binCong intMul (Protop.Proof.refl _) (Protop.Proof.sym (ratDen_dProd_cong d₁' d₃'))
  let hRaw := predCong (intLtCong pL pR) hSum
  entailsOfImpValid (quotInd3 ratEquiv ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong eqPrem eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratAddLtMonoL {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ b)) (c : Γ ⟶ ℚₜ) : θ ⊢ₜ ((a +ᵣ c) <ᵣ (b +ᵣ c)) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem := ratLtSubst σ _ _ ⟫ ratLtCong eq1 eq2
  let eqCon := ratLtSubst σ _ _ ⟫
    ratLtCong (binComp ratAdd σ _ _ ⟫ binCong ratAdd eq1 eq3) (binComp ratAdd σ _ _ ⟫ binCong ratAdd eq2 eq3)
  entailsTrans h (entailsCong eqPrem eqCon (entailsSubst σ ratAddLtLUniv))

def ratAddLtMonoR {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℚₜ) {b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (b <ᵣ c)) : θ ⊢ₜ ((a +ᵣ b) <ᵣ (a +ᵣ c)) :=
  predCong (ratLtCong (ratAddComm_cong b a) (ratAddComm_cong c a)) (ratAddLtMonoL h a)

theorem ratAddLtMonoR_extEq {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℚₜ) {b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (b <ᵣ c)) : (ratAddLtMonoR a h).extEq = false :=
  predCong_extEq _ _
    (entailsTrans_extEq_of_h2 _ _
      (entailsCong_extEq_of_h _ _ _ (entailsSubst_extEq _ _ (Protop.Proof.delayFalse_extEq _ _))))

def ratAddLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((a +ᵣ c) ≤ᵣ (b +ᵣ c))) : θ ⊢ₜ (a ≤ᵣ b) :=
  let pa : ((a +ᵣ c) -ᵣ c) ≅ a := ratPoly2 a c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let pb : ((b +ᵣ c) -ᵣ c) ≅ b := ratPoly2 b c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  predCong (ratLeCong pa pb) (ratAddLeMonoL h (ratNegT c))

def ratAddLeCancelL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((a +ᵣ b) ≤ᵣ (a +ᵣ c))) : θ ⊢ₜ (b ≤ᵣ c) :=
  ratAddLeCancelR (predCong (ratLeCong (ratAddComm_cong a b) (ratAddComm_cong a c)) h)

def ratAddCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((a +ᵣ c) =ₜ (b +ᵣ c))) : θ ⊢ₜ (a =ₜ b) :=
  let pa : a ≅ ((a +ᵣ c) -ᵣ c) := ratPoly2 a c (.atom 0) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) rfl
  let pb : ((b +ᵣ c) -ᵣ c) ≅ b := ratPoly2 b c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  eqTrans (entailsOfValid θ (eqOfProof pa))
    (eqTrans (eqBinCong ratAdd h (eqReflEntails θ (ratNegT c))) (entailsOfValid θ (eqOfProof pb)))

private def qProj3_1 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.fst ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ a :=
  Protop.Proof.ass Mor.fst Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair1 a b

private def qProj3_2 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.snd ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ b :=
  Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair2 a b

private def qProj3_3 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    (Mor.snd ∘ Mor.pair (Mor.pair a b) c) ≅ c :=
  Protop.Proof.pair2 (Mor.pair a b) c

private def ratSubNonnegIffUniv :
    Valid (((Mor.fst (X := ℚₜ) (Y := ℚₜ)) ≤ᵣ Mor.snd) ⇔ₜ (ratZeroT ≤ᵣ (Mor.snd -ᵣ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let pz : (ratZeroT (Γ := ℚₜ ×ₜ ℚₜ)) ≅ (a -ᵣ a) := ratPoly1 a .zero (.sub (.atom 0) (.atom 0)) rfl
  let pzz : ((ratZeroT (Γ := ℚₜ ×ₜ ℚₜ)) +ᵣ a) ≅ a := ratPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl
  let pba : ((b -ᵣ a) +ᵣ a) ≅ b := ratPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  iffIntroValid
    (predCong (ratLeCong (Protop.Proof.sym pz) (Protop.Proof.refl (b -ᵣ a)))
      (ratAddLeMonoL (entailsRefl (a ≤ᵣ b)) (ratNegT a)))
    (predCong (ratLeCong pzz pba) (ratAddLeMonoL (entailsRefl (ratZeroT ≤ᵣ (b -ᵣ a))) a)))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratSubNonnegIff {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a ≤ᵣ b) ⇔ₜ (ratZeroT ≤ᵣ (b -ᵣ a))) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqL := ratLeSubst m Mor.fst Mor.snd ⟫ ratLeCong pa pb
  let eqSub := binComp ratAdd m Mor.snd (ratNegT Mor.fst) ⟫
    binCong ratAdd pb (Protop.Proof.ass ratNeg Mor.fst m ⟫ Proof.compCongR ratNeg pa)
  let eqR := ratLeSubst m ratZeroT (Mor.snd -ᵣ Mor.fst) ⟫ ratLeCong (ratZeroSubst m) eqSub
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratSubNonnegIffUniv)

private def ratSubPosIffUniv :
    Valid (((Mor.fst (X := ℚₜ) (Y := ℚₜ)) <ᵣ Mor.snd) ⇔ₜ (ratZeroT <ᵣ (Mor.snd -ᵣ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let pz : (ratZeroT (Γ := ℚₜ ×ₜ ℚₜ)) ≅ (a -ᵣ a) := ratPoly1 a .zero (.sub (.atom 0) (.atom 0)) rfl
  let pzz : ((ratZeroT (Γ := ℚₜ ×ₜ ℚₜ)) +ᵣ a) ≅ a := ratPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl
  let pba : ((b -ᵣ a) +ᵣ a) ≅ b := ratPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  iffIntroValid
    (predCong (ratLtCong (Protop.Proof.sym pz) (Protop.Proof.refl (b -ᵣ a)))
      (ratAddLtMonoL (entailsRefl (a <ᵣ b)) (ratNegT a)))
    (predCong (ratLtCong pzz pba) (ratAddLtMonoL (entailsRefl (ratZeroT <ᵣ (b -ᵣ a))) a)))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratSubPosIff {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a <ᵣ b) ⇔ₜ (ratZeroT <ᵣ (b -ᵣ a))) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqL := ratLtSubst m Mor.fst Mor.snd ⟫ ratLtCong pa pb
  let eqSub := binComp ratAdd m Mor.snd (ratNegT Mor.fst) ⟫
    binCong ratAdd pb (Protop.Proof.ass ratNeg Mor.fst m ⟫ Proof.compCongR ratNeg pa)
  let eqR := ratLtSubst m ratZeroT (Mor.snd -ᵣ Mor.fst) ⟫ ratLtCong (ratZeroSubst m) eqSub
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratSubPosIffUniv)

private def ratNegLeIffUniv :
    Valid (((Mor.fst (X := ℚₜ) (Y := ℚₜ)) ≤ᵣ Mor.snd) ⇔ₜ (ratNegT Mor.snd ≤ᵣ ratNegT Mor.fst)) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let pf1 : (a +ᵣ (ratNegT a -ᵣ b)) ≅ ratNegT b :=
    ratPoly2 a b (.add (.atom 0) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 1)) rfl
  let pf2 : (b +ᵣ (ratNegT a -ᵣ b)) ≅ ratNegT a :=
    ratPoly2 a b (.add (.atom 1) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 0)) rfl
  let pb1 : (ratNegT b +ᵣ (a +ᵣ b)) ≅ a :=
    ratPoly2 a b (.add (.neg (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 0) rfl
  let pb2 : (ratNegT a +ᵣ (a +ᵣ b)) ≅ b :=
    ratPoly2 a b (.add (.neg (.atom 0)) (.add (.atom 0) (.atom 1))) (.atom 1) rfl
  iffIntroValid
    (predCong (ratLeCong pf1 pf2) (ratAddLeMonoL (entailsRefl (a ≤ᵣ b)) (ratNegT a -ᵣ b)))
    (predCong (ratLeCong pb1 pb2) (ratAddLeMonoL (entailsRefl (ratNegT b ≤ᵣ ratNegT a)) (a +ᵣ b))))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratNegLeIff {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a ≤ᵣ b) ⇔ₜ (ratNegT b ≤ᵣ ratNegT a)) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqL := ratLeSubst m Mor.fst Mor.snd ⟫ ratLeCong pa pb
  let eqR := ratLeSubst m (ratNegT Mor.snd) (ratNegT Mor.fst) ⟫
    ratLeCong (Protop.Proof.ass ratNeg Mor.snd m ⟫ Proof.compCongR ratNeg pb)
      (Protop.Proof.ass ratNeg Mor.fst m ⟫ Proof.compCongR ratNeg pa)
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratNegLeIffUniv)

private def ratNegLtIffUniv :
    Valid (((Mor.fst (X := ℚₜ) (Y := ℚₜ)) <ᵣ Mor.snd) ⇔ₜ (ratNegT Mor.snd <ᵣ ratNegT Mor.fst)) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let pf1 : (a +ᵣ (ratNegT a -ᵣ b)) ≅ ratNegT b :=
    ratPoly2 a b (.add (.atom 0) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 1)) rfl
  let pf2 : (b +ᵣ (ratNegT a -ᵣ b)) ≅ ratNegT a :=
    ratPoly2 a b (.add (.atom 1) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 0)) rfl
  let pb1 : (ratNegT b +ᵣ (a +ᵣ b)) ≅ a :=
    ratPoly2 a b (.add (.neg (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 0) rfl
  let pb2 : (ratNegT a +ᵣ (a +ᵣ b)) ≅ b :=
    ratPoly2 a b (.add (.neg (.atom 0)) (.add (.atom 0) (.atom 1))) (.atom 1) rfl
  iffIntroValid
    (predCong (ratLtCong pf1 pf2) (ratAddLtMonoL (entailsRefl (a <ᵣ b)) (ratNegT a -ᵣ b)))
    (predCong (ratLtCong pb1 pb2) (ratAddLtMonoL (entailsRefl (ratNegT b <ᵣ ratNegT a)) (a +ᵣ b))))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratNegLtIff {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((a <ᵣ b) ⇔ₜ (ratNegT b <ᵣ ratNegT a)) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqL := ratLtSubst m Mor.fst Mor.snd ⟫ ratLtCong pa pb
  let eqR := ratLtSubst m (ratNegT Mor.snd) (ratNegT Mor.fst) ⟫
    ratLtCong (Protop.Proof.ass ratNeg Mor.snd m ⟫ Proof.compCongR ratNeg pb)
      (Protop.Proof.ass ratNeg Mor.fst m ⟫ Proof.compCongR ratNeg pa)
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratNegLtIffUniv)

private def ratMulNonnegUniv :
    ((ratZeroT ≤ᵣ (Mor.fst (X := ℚₜ) (Y := ℚₜ))) ∧ₜ (ratZeroT ≤ᵣ Mor.snd)) ⊢ₜ
    (ratZeroT ≤ᵣ (Mor.fst *ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eq1 : ((ratZeroT ≤ᵣ Mor.fst) ∘ m) ≅ (intZeroT ≤ᵢ n₁) :=
    ratLeSubst m _ _ ⟫ ratLeCong (ratZeroSubst m ⟫ ratZeroPair_cong) (Proof.fstProdMap ratProj ratProj ⟫ hP1) ⟫
    ratLePair_cong intZeroT natZeroT n₁ d₁' ⟫
    intLeCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n₁) ratDenZero_cong ⟫ intMulOneR_cong n₁)
  let eq2 : ((ratZeroT ≤ᵣ Mor.snd) ∘ m) ≅ (intZeroT ≤ᵢ n₂) :=
    ratLeSubst m _ _ ⟫ ratLeCong (ratZeroSubst m ⟫ ratZeroPair_cong) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
    ratLePair_cong intZeroT natZeroT n₂ d₂' ⟫
    intLeCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n₂) ratDenZero_cong ⟫ intMulOneR_cong n₂)
  let eqCon : ((ratZeroT ≤ᵣ (Mor.fst *ᵣ Mor.snd)) ∘ m) ≅ (intZeroT ≤ᵢ (n₁ *ᵢ n₂)) :=
    ratLeSubst m _ _ ⟫
    ratLeCong (ratZeroSubst m ⟫ ratZeroPair_cong)
      (binComp ratMul m _ _ ⟫ binCong ratMul (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
       ratMulPair_cong n₁ d₁' n₂ d₂') ⟫
    ratLePair_cong intZeroT natZeroT (n₁ *ᵢ n₂) (dProd d₁' d₂') ⟫
    intLeCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl _) ratDenZero_cong ⟫ intMulOneR_cong _)
  let hRaw : ((intZeroT ≤ᵢ n₁) ∧ₜ (intZeroT ≤ᵢ n₂)) ⊢ₜ (intZeroT ≤ᵢ (n₁ *ᵢ n₂)) :=
    intMulNonneg (andElim1 _ _) (andElim2 _ _)
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

private def ratMulPosUniv :
    ((ratZeroT <ᵣ (Mor.fst (X := ℚₜ) (Y := ℚₜ))) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
    (ratZeroT <ᵣ (Mor.fst *ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := ratProj ×ₘ ratProj
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst; let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
  let hP1 := Proof.compCongL ratProjIdPairCong x ⟫ ratPairComp x Mor.fst Mor.snd
  let hP2 := Proof.compCongL ratProjIdPairCong y ⟫ ratPairComp y Mor.fst Mor.snd
  let eq1 : ((ratZeroT <ᵣ Mor.fst) ∘ m) ≅ (intZeroT <ᵢ n₁) :=
    ratLtSubst m _ _ ⟫ ratLtCong (ratZeroSubst m ⟫ ratZeroPair_cong) (Proof.fstProdMap ratProj ratProj ⟫ hP1) ⟫
    ratLtPair_cong intZeroT natZeroT n₁ d₁' ⟫
    intLtCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n₁) ratDenZero_cong ⟫ intMulOneR_cong n₁)
  let eq2 : ((ratZeroT <ᵣ Mor.snd) ∘ m) ≅ (intZeroT <ᵢ n₂) :=
    ratLtSubst m _ _ ⟫ ratLtCong (ratZeroSubst m ⟫ ratZeroPair_cong) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
    ratLtPair_cong intZeroT natZeroT n₂ d₂' ⟫
    intLtCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n₂) ratDenZero_cong ⟫ intMulOneR_cong n₂)
  let eqCon : ((ratZeroT <ᵣ (Mor.fst *ᵣ Mor.snd)) ∘ m) ≅ (intZeroT <ᵢ (n₁ *ᵢ n₂)) :=
    ratLtSubst m _ _ ⟫
    ratLtCong (ratZeroSubst m ⟫ ratZeroPair_cong)
      (binComp ratMul m _ _ ⟫ binCong ratMul (Proof.fstProdMap ratProj ratProj ⟫ hP1) (Proof.sndProdMap ratProj ratProj ⟫ hP2) ⟫
       ratMulPair_cong n₁ d₁' n₂ d₂') ⟫
    ratLtPair_cong intZeroT natZeroT (n₁ *ᵢ n₂) (dProd d₁' d₂') ⟫
    intLtCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl _) ratDenZero_cong ⟫ intMulOneR_cong _)
  let hRaw : ((intZeroT <ᵢ n₁) ∧ₜ (intZeroT <ᵢ n₂)) ⊢ₜ (intZeroT <ᵢ (n₁ *ᵢ n₂)) :=
    intMulPos (andElim1 _ _) (andElim2 _ _)
  entailsOfImpValid (quotInd2 ratEquiv ratEquiv _
    (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratMulNonneg {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (hb : θ ⊢ₜ (ratZeroT ≤ᵣ b)) :
    θ ⊢ₜ (ratZeroT ≤ᵣ (a *ᵣ b)) :=
  let p := Mor.pair a b
  let eq1 := ratLeSubst p ratZeroT Mor.fst ⟫ ratLeCong (ratZeroSubst p) (Protop.Proof.pair1 a b)
  let eq2 := ratLeSubst p ratZeroT Mor.snd ⟫ ratLeCong (ratZeroSubst p) (Protop.Proof.pair2 a b)
  let eqCon := ratLeSubst p ratZeroT (Mor.fst *ᵣ Mor.snd) ⟫
    ratLeCong (ratZeroSubst p) (binComp ratMul p Mor.fst Mor.snd ⟫ binCong ratMul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans (andIntro ha hb) (entailsCong (andSubst p _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst p ratMulNonnegUniv))

def ratMulPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ (a *ᵣ b)) :=
  let p := Mor.pair a b
  let eq1 := ratLtSubst p ratZeroT Mor.fst ⟫ ratLtCong (ratZeroSubst p) (Protop.Proof.pair1 a b)
  let eq2 := ratLtSubst p ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst p) (Protop.Proof.pair2 a b)
  let eqCon := ratLtSubst p ratZeroT (Mor.fst *ᵣ Mor.snd) ⟫
    ratLtCong (ratZeroSubst p) (binComp ratMul p Mor.fst Mor.snd ⟫ binCong ratMul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans (andIntro ha hb) (entailsCong (andSubst p _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst p ratMulPosUniv))

private def ratMulLeMonoRUniv :
    (((Mor.fst ∘ Mor.fst : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ) ≤ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (ratZeroT ≤ᵣ Mor.snd)) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ≤ᵣ ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  let c : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let hDiff := iffValidFwd (ratSubNonnegIff a b) (andElim1 _ _)
  let hProd := ratMulNonneg hDiff (andElim2 _ _)
  let pDist : ((b -ᵣ a) *ᵣ c) ≅ ((b *ᵣ c) -ᵣ (a *ᵣ c)) :=
    ratPoly3 a b c (.mul (.sub (.atom 1) (.atom 0)) (.atom 2))
      (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2))) rfl
  iffValidBwd (ratSubNonnegIff (a *ᵣ c) (b *ᵣ c))
    (predCong (ratLeCong (Protop.Proof.refl ratZeroT) pDist) hProd))
  (by dsimp only [iffValidBwd, entailsOfImpValid]; exact entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))

def ratMulLeMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (hab : θ ⊢ₜ (a ≤ᵣ b)) (hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)) :
    θ ⊢ₜ ((a *ᵣ c) ≤ᵣ (b *ᵣ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := qProj3_1 a b c; let pb := qProj3_2 a b c; let pc := qProj3_3 a b c
  let eq1 := ratLeSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ ratLeCong pa pb
  let eq2 := ratLeSubst m ratZeroT Mor.snd ⟫ ratLeCong (ratZeroSubst m) pc
  let eqCon := ratLeSubst m ((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd) ⟫
    ratLeCong (binComp ratMul m _ _ ⟫ binCong ratMul pa pc) (binComp ratMul m _ _ ⟫ binCong ratMul pb pc)
  entailsTrans (andIntro hab hc) (entailsCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst m ratMulLeMonoRUniv))

private def ratMulLtMonoRUniv :
    (((Mor.fst ∘ Mor.fst : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ) <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (ratZeroT <ᵣ Mor.snd)) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) <ᵣ ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  let c : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let hDiff := iffValidFwd (ratSubPosIff a b) (andElim1 _ _)
  let hProd := ratMulPos hDiff (andElim2 _ _)
  let pDist : ((b -ᵣ a) *ᵣ c) ≅ ((b *ᵣ c) -ᵣ (a *ᵣ c)) :=
    ratPoly3 a b c (.mul (.sub (.atom 1) (.atom 0)) (.atom 2))
      (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2))) rfl
  iffValidBwd (ratSubPosIff (a *ᵣ c) (b *ᵣ c))
    (predCong (ratLtCong (Protop.Proof.refl ratZeroT) pDist) hProd))
  (by dsimp only [iffValidBwd, entailsOfImpValid]; exact entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))

def ratMulLtMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (hab : θ ⊢ₜ (a <ᵣ b)) (hc : θ ⊢ₜ (ratZeroT <ᵣ c)) :
    θ ⊢ₜ ((a *ᵣ c) <ᵣ (b *ᵣ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := qProj3_1 a b c; let pb := qProj3_2 a b c; let pc := qProj3_3 a b c
  let eq1 := ratLtSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ ratLtCong pa pb
  let eq2 := ratLtSubst m ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst m) pc
  let eqCon := ratLtSubst m ((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd) ⟫
    ratLtCong (binComp ratMul m _ _ ⟫ binCong ratMul pa pc) (binComp ratMul m _ _ ⟫ binCong ratMul pb pc)
  entailsTrans (andIntro hab hc) (entailsCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst m ratMulLtMonoRUniv))

private def ratMulLeCancelRUniv :
    ((ratZeroT <ᵣ (Mor.snd : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ)) ∧ₜ
     (((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ≤ᵣ ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd))) ⊢ₜ
    ((Mor.fst ∘ Mor.fst) ≤ᵣ (Mor.snd ∘ Mor.fst)) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  orElimCtx (entailsOfValid _ (ratLeDecidable a b)) (andElim2 _ _)
    (let hMulLt := ratMulLtMonoR (ratNotLeToLt (andElim2 _ _)) (entailsTrans (andElim1 _ _) (andElim1 _ _))
     ffElimCtx (ratLtIrrefl (ratLtOfLeOfLt (entailsTrans (andElim1 _ _) (andElim2 _ _)) hMulLt)) (a ≤ᵣ b)))
  (orElimCtx_extEq _ _ _)

def ratMulLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (hc : θ ⊢ₜ (ratZeroT <ᵣ c)) (h : θ ⊢ₜ ((a *ᵣ c) ≤ᵣ (b *ᵣ c))) :
    θ ⊢ₜ (a ≤ᵣ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := qProj3_1 a b c; let pb := qProj3_2 a b c; let pc := qProj3_3 a b c
  let eq1 := ratLtSubst m ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst m) pc
  let eq2 := ratLeSubst m ((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd) ⟫
    ratLeCong (binComp ratMul m _ _ ⟫ binCong ratMul pa pc) (binComp ratMul m _ _ ⟫ binCong ratMul pb pc)
  let eqCon := ratLeSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ ratLeCong pa pb
  entailsTrans (andIntro hc h) (entailsCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst m ratMulLeCancelRUniv))

private def ratMulLtCancelRUniv :
    ((ratZeroT <ᵣ (Mor.snd : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ)) ∧ₜ
     (((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) <ᵣ ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd))) ⊢ₜ
    ((Mor.fst ∘ Mor.fst) <ᵣ (Mor.snd ∘ Mor.fst)) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  orElimCtx (entailsOfValid _ (ratLeDecidable b a))
    (let hMulLe := ratMulLeMonoR (andElim2 _ _) (ratLeOfLt (entailsTrans (andElim1 _ _) (andElim1 _ _)))
     ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) (andElim2 _ _)) hMulLe)) (a <ᵣ b))
    (ratNotLeToLt (andElim2 _ _)))
  (orElimCtx_extEq _ _ _)

def ratMulLtCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (hc : θ ⊢ₜ (ratZeroT <ᵣ c)) (h : θ ⊢ₜ ((a *ᵣ c) <ᵣ (b *ᵣ c))) :
    θ ⊢ₜ (a <ᵣ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := qProj3_1 a b c; let pb := qProj3_2 a b c; let pc := qProj3_3 a b c
  let eq1 := ratLtSubst m ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst m) pc
  let eq2 := ratLtSubst m ((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd) ⟫
    ratLtCong (binComp ratMul m _ _ ⟫ binCong ratMul pa pc) (binComp ratMul m _ _ ⟫ binCong ratMul pb pc)
  let eqCon := ratLtSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ ratLtCong pa pb
  entailsTrans (andIntro hc h) (entailsCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst m ratMulLtCancelRUniv))

private def ratMulCancelRUniv :
    ((ratZeroT <ᵣ (Mor.snd : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ)) ∧ₜ
     (((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) =ₜ ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd))) ⊢ₜ
    ((Mor.fst ∘ Mor.fst) =ₜ (Mor.snd ∘ Mor.fst)) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  let c : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let ant := (ratZeroT <ᵣ c) ∧ₜ ((a *ᵣ c) =ₜ (b *ᵣ c))
  let h1 := predEqCongL ratLeOp (eqSymm (andElim2 _ _)) (b *ᵣ c) (ratLeRefl ant (b *ᵣ c))
  let h2 := predEqCongL ratLeOp (andElim2 _ _) (a *ᵣ c) (ratLeRefl ant (a *ᵣ c))
  ratLeAntisym (ratMulLeCancelR (andElim1 _ _) h1) (ratMulLeCancelR (andElim1 _ _) h2))
  (by dsimp only [ratLeAntisym]; exact entailsTrans_extEq_of_h2 _ _ (entailsCong_extEq_of_h _ _ _ (entailsSubst_extEq _ _ rfl)))

def ratMulCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (hc : θ ⊢ₜ (ratZeroT <ᵣ c)) (h : θ ⊢ₜ ((a *ᵣ c) =ₜ (b *ᵣ c))) :
    θ ⊢ₜ (a =ₜ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := qProj3_1 a b c; let pb := qProj3_2 a b c; let pc := qProj3_3 a b c
  let eq1 := ratLtSubst m ratZeroT Mor.snd ⟫ ratLtCong (ratZeroSubst m) pc
  let eq2 := eqSubstMap m ((Mor.fst ∘ Mor.fst) *ᵣ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵣ Mor.snd) ⟫
    eqCongTerm (binComp ratMul m _ _ ⟫ binCong ratMul pa pc) (binComp ratMul m _ _ ⟫ binCong ratMul pb pc)
  let eqCon := eqSubstMap m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ eqCongTerm pa pb
  entailsTrans (andIntro hc h) (entailsCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst m ratMulCancelRUniv))

def ratOfIntAdd_cong {Γ : Ob} (m n : Γ ⟶ ℤₜ) :
    (ratOfInt m +ᵣ ratOfInt n) ≅ ratOfInt (m +ᵢ n) :=
  binCong ratAdd (ratOfIntPair_cong m) (ratOfIntPair_cong n) ⟫
  ratAddPair_cong m natZeroT n natZeroT ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairCong
      (binCong intAdd (binCong intMul (Protop.Proof.refl m) ratDenZero_cong ⟫ intMulOneR_cong m)
        (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n))
      (natPoly1 (natZeroT (Γ := Γ)) (.add (.mul (.lit 0) (.lit 0)) (.add (.lit 0) (.lit 0))) (.lit 0) rfl)) ⟫
  Protop.Proof.sym (ratOfIntPair_cong (m +ᵢ n))

private def ratOfIntMulUniv :
    (ratOfInt (Mor.fst (X := ℤₜ) (Y := ℤₜ)) *ᵣ ratOfInt Mor.snd) ≅
    ratOfInt (Mor.fst *ᵢ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let a : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.fst; let b : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.snd
    binCong ratMul (ratOfIntPair_cong a) (ratOfIntPair_cong b) ⟫
    ratMulPair_cong a natZeroT b natZeroT ⟫
    Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.refl (a *ᵢ b))
      (natPoly1 (natZeroT (Γ := ℤₜ ×ₜ ℤₜ)) (.add (.mul (.lit 0) (.lit 0)) (.add (.lit 0) (.lit 0))) (.lit 0) rfl)) ⟫
    Protop.Proof.sym (ratOfIntPair_cong (a *ᵢ b)))
    (by
      dsimp only
      exact Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (ratMulPair_cong_extEq _ _ _ _)))

private theorem ratOfIntMulUniv_isPure : ratOfIntMulUniv.isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := ratMul_isPure; have _ := ratProj_isPure
  have _ := @ratOfIntPair_cong_isPure; have _ := @ratMulPair_cong_isPure
  prove_pure

def ratOfIntMul_cong {Γ : Ob} (m n : Γ ⟶ ℤₜ) :
    (ratOfInt m *ᵣ ratOfInt n) ≅ ratOfInt (m *ᵢ n) :=
  let σ : Γ ⟶ (ℤₜ ×ₜ ℤₜ) := Mor.pair m n
  let eqL : (ratOfInt m *ᵣ ratOfInt n) ≅
      ((ratOfInt (Mor.fst (X := ℤₜ) (Y := ℤₜ)) *ᵣ ratOfInt Mor.snd) ∘ σ) :=
    Protop.Proof.sym
      (binComp ratMul σ (ratOfInt (Mor.fst (X := ℤₜ) (Y := ℤₜ))) (ratOfInt Mor.snd) ⟫
       binCong ratMul
         (ratOfIntSubst σ Mor.fst ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair1 m n))
         (ratOfIntSubst σ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 m n)))
  let eqR : (ratOfInt (Mor.fst *ᵢ Mor.snd) ∘ σ) ≅ ratOfInt (m *ᵢ n) :=
    ratOfIntSubst σ (Mor.fst *ᵢ Mor.snd) ⟫
    Proof.compCongR ratOfIntMor
      (binComp intMul σ Mor.fst Mor.snd ⟫ binCong intMul (Protop.Proof.pair1 m n) (Protop.Proof.pair2 m n))
  eqL ⟫ Proof.compCongL ratOfIntMulUniv σ ⟫ eqR

private theorem ratOfIntMul_cong_extEq {Γ : Ob} (m n : Γ ⟶ ℤₜ) :
    (ratOfIntMul_cong m n).extEq = false := by
  dsimp only [ratOfIntMul_cong]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl rfl))

private def ratOfIntLeIffUniv :
    Valid ((ratOfInt (Mor.fst (X := ℤₜ) (Y := ℤₜ)) ≤ᵣ ratOfInt Mor.snd) ⇔ₜ (Mor.fst ≤ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.fst; let n : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.snd
  let eq := ratLeCong (ratOfIntPair_cong m) (ratOfIntPair_cong n) ⟫
    ratLePair_cong m natZeroT n natZeroT ⟫
    intLeCong (binCong intMul (Protop.Proof.refl m) ratDenZero_cong ⟫ intMulOneR_cong m)
      (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)
  iffIntroValid (entailsCong (Protop.Proof.refl _) eq (entailsRefl _))
    (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq) (entailsRefl _)))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratOfIntLeIff {Γ : Ob} (m n : Γ ⟶ ℤₜ) :
    Valid ((ratOfInt m ≤ᵣ ratOfInt n) ⇔ₜ (m ≤ᵢ n)) :=
  let p := Mor.pair m n
  let pm := Protop.Proof.pair1 m n; let pn := Protop.Proof.pair2 m n
  let eqL := ratLeSubst p (ratOfInt Mor.fst) (ratOfInt Mor.snd) ⟫
    ratLeCong (ratOfIntSubst p Mor.fst ⟫ Proof.compCongR ratOfIntMor pm)
      (ratOfIntSubst p Mor.snd ⟫ Proof.compCongR ratOfIntMor pn)
  let eqR := intLeSubst p Mor.fst Mor.snd ⟫ intLeCong pm pn
  validCong (iffSubst p _ _ ⟫ iffCong eqL eqR) (validSubst p ratOfIntLeIffUniv)

private def ratOfIntLtIffUniv :
    Valid ((ratOfInt (Mor.fst (X := ℤₜ) (Y := ℤₜ)) <ᵣ ratOfInt Mor.snd) ⇔ₜ (Mor.fst <ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.fst; let n : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.snd
  let eq := ratLtCong (ratOfIntPair_cong m) (ratOfIntPair_cong n) ⟫
    ratLtPair_cong m natZeroT n natZeroT ⟫
    intLtCong (binCong intMul (Protop.Proof.refl m) ratDenZero_cong ⟫ intMulOneR_cong m)
      (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)
  iffIntroValid (entailsCong (Protop.Proof.refl _) eq (entailsRefl _))
    (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq) (entailsRefl _)))
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratOfIntLtIff {Γ : Ob} (m n : Γ ⟶ ℤₜ) :
    Valid ((ratOfInt m <ᵣ ratOfInt n) ⇔ₜ (m <ᵢ n)) :=
  let p := Mor.pair m n
  let pm := Protop.Proof.pair1 m n; let pn := Protop.Proof.pair2 m n
  let eqL := ratLtSubst p (ratOfInt Mor.fst) (ratOfInt Mor.snd) ⟫
    ratLtCong (ratOfIntSubst p Mor.fst ⟫ Proof.compCongR ratOfIntMor pm)
      (ratOfIntSubst p Mor.snd ⟫ Proof.compCongR ratOfIntMor pn)
  let eqR := intLtSubst p Mor.fst Mor.snd ⟫ intLtCong pm pn
  validCong (iffSubst p _ _ ⟫ iffCong eqL eqR) (validSubst p ratOfIntLtIffUniv)

def ratOfNatAdd_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (ratOfNat m +ᵣ ratOfNat n) ≅ ratOfNat (m +ₙ n) :=
  binCong ratAdd (Protop.Proof.ass ratOfIntMor intOfNatMor m) (Protop.Proof.ass ratOfIntMor intOfNatMor n) ⟫
  ratOfIntAdd_cong (intOfNat m) (intOfNat n) ⟫
  Proof.compCongR ratOfIntMor (intOfNatAdd_cong m n) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor (m +ₙ n))

private def ratOfNatMulUniv :
    (ratOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵣ ratOfNat Mor.snd) ≅
    ratOfNat (Mor.fst *ₙ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let a : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst; let b : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    binCong ratMul (Protop.Proof.ass ratOfIntMor intOfNatMor a) (Protop.Proof.ass ratOfIntMor intOfNatMor b) ⟫
    ratOfIntMul_cong (intOfNat a) (intOfNat b) ⟫
    Proof.compCongR ratOfIntMor (intOfNatMul_cong a b) ⟫
    Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor (a *ₙ b)))
    (by
      dsimp only
      exact Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (ratOfIntMul_cong_extEq _ _)))

private theorem ratOfNatMulUniv_isPure : ratOfNatMulUniv.isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := ratMul_isPure
  have _ := ratOfIntMulUniv_isPure; have _ := @ratOfIntSubst_isPure; have _ := @intOfNatMul_cong_isPure
  prove_pure

def ratOfNatMul_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (ratOfNat m *ᵣ ratOfNat n) ≅ ratOfNat (m *ₙ n) :=
  let σ : Γ ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair m n
  let eqL : (ratOfNat m *ᵣ ratOfNat n) ≅
      ((ratOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵣ ratOfNat Mor.snd) ∘ σ) :=
    Protop.Proof.sym
      (binComp ratMul σ (ratOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat))) (ratOfNat Mor.snd) ⟫
       binCong ratMul
         (ratOfNatSubst σ Mor.fst ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.pair1 m n))
         (ratOfNatSubst σ Mor.snd ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.pair2 m n)))
  let eqR : (ratOfNat (Mor.fst *ₙ Mor.snd) ∘ σ) ≅ ratOfNat (m *ₙ n) :=
    ratOfNatSubst σ (Mor.fst *ₙ Mor.snd) ⟫
    Proof.compCongR ratOfNatMor
      (binComp mul σ Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 m n) (Protop.Proof.pair2 m n))
  eqL ⟫ Proof.compCongL ratOfNatMulUniv σ ⟫ eqR

def ratOfNatLeIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((ratOfNat m ≤ᵣ ratOfNat n) ⇔ₜ (m ≤ₙ n)) :=
  let h1 := ratOfIntLeIff (intOfNat m) (intOfNat n)
  let h2 := intOfNatLeIff m n
  let hF := iffValidFwd h2 (iffValidFwd h1 (entailsCong (Protop.Proof.refl _)
    (ratLeCong (Protop.Proof.ass ratOfIntMor intOfNatMor m) (Protop.Proof.ass ratOfIntMor intOfNatMor n)) (entailsRefl _)))
  let hB := entailsCong (Protop.Proof.refl _)
    (Protop.Proof.sym (ratLeCong (Protop.Proof.ass ratOfIntMor intOfNatMor m) (Protop.Proof.ass ratOfIntMor intOfNatMor n)))
    (iffValidBwd h1 (iffValidBwd h2 (entailsRefl _)))
  iffIntroValid hF hB

def ratOfNatLtIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((ratOfNat m <ᵣ ratOfNat n) ⇔ₜ (m <ₙ n)) :=
  let h1 := ratOfIntLtIff (intOfNat m) (intOfNat n)
  let h2 := intOfNatLtIff m n
  let hF := iffValidFwd h2 (iffValidFwd h1 (entailsCong (Protop.Proof.refl _)
    (ratLtCong (Protop.Proof.ass ratOfIntMor intOfNatMor m) (Protop.Proof.ass ratOfIntMor intOfNatMor n)) (entailsRefl _)))
  let hB := entailsCong (Protop.Proof.refl _)
    (Protop.Proof.sym (ratLtCong (Protop.Proof.ass ratOfIntMor intOfNatMor m) (Protop.Proof.ass ratOfIntMor intOfNatMor n)))
    (iffValidBwd h1 (iffValidBwd h2 (entailsRefl _)))
  iffIntroValid hF hB

def ratOfNatInj {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (ratOfNat m =ₜ ratOfNat n)) : θ ⊢ₜ (m =ₜ n) :=
  natLeAntisym
    (iffValidFwd (ratOfNatLeIff m n) (predEqCongL ratLeOp (eqSymm h) (ratOfNat n) (ratLeRefl θ (ratOfNat n))))
    (iffValidFwd (ratOfNatLeIff n m) (predEqCongL ratLeOp h (ratOfNat m) (ratLeRefl θ (ratOfNat m))))

def ratOfNatNonneg {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratZeroT ≤ᵣ ratOfNat n) :=
  let eqZ : ratZeroT (Γ := Γ) ≅ ratOfNat natZeroT :=
    Protop.Proof.ass ratOfIntMor (intOfNatMor ∘ Mor.zero) (Mor.bang Γ) ⟫
    Proof.compCongR ratOfIntMor (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor natZeroT)
  predCong (ratLeCong (Protop.Proof.sym eqZ) (Protop.Proof.refl _))
    (iffValidBwd (ratOfNatLeIff natZeroT n) (natZeroLe θ n))

def ratOfNatPosOfPos {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natZeroT <ₙ n)) : θ ⊢ₜ (ratZeroT <ᵣ ratOfNat n) :=
  let eqZ : ratZeroT (Γ := Γ) ≅ ratOfNat natZeroT :=
    Protop.Proof.ass ratOfIntMor (intOfNatMor ∘ Mor.zero) (Mor.bang Γ) ⟫
    Proof.compCongR ratOfIntMor (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ)) ⟫
    Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor natZeroT)
  predCong (ratLtCong (Protop.Proof.sym eqZ) (Protop.Proof.refl _))
    (iffValidBwd (ratOfNatLtIff natZeroT n) h)

-- Totalized multiplicative inverse ratInvTotal : ℚₜ ⟶ ℚₜ
private def ratInvBranchExpr {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  let p := intPosGapT n
  let q := intNegGapT n
  let posBr := ratPair (ratDen d') (natPredT p)
  let negBr := ratPair (intNegT (ratDen d')) (natPredT q)
  natCaseT p (natCaseT q ratZeroT negBr) posBr

private def ratInvRaw : ratRaw ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratInvBranchExpr Mor.fst Mor.snd)
  (by dsimp only [ratInvBranchExpr, natCaseT, natCaseMor]; exact Mor.comp_comp_shape_other _ _ _)

private def ratInvRawSubst {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    (ratInvRaw ∘ Mor.pair n d') ≅ ratInvBranchExpr n d' :=
  let σ := Mor.pair n d'
  let eqP : (intPosGapT (Mor.fst (X := ℤₜ) (Y := Ob.nat)) ∘ σ) ≅ intPosGapT n :=
    Protop.Proof.ass intPosGap Mor.fst σ ⟫ Proof.compCongR intPosGap (Protop.Proof.pair1 n d')
  let eqQ : (intNegGapT (Mor.fst (X := ℤₜ) (Y := Ob.nat)) ∘ σ) ≅ intNegGapT n :=
    Protop.Proof.ass intNegGap Mor.fst σ ⟫ Proof.compCongR intNegGap (Protop.Proof.pair1 n d')
  let eqD : (ratDen (Mor.snd (X := ℤₜ) (Y := Ob.nat)) ∘ σ) ≅ ratDen d' :=
    ratDenSubst σ Mor.snd ⟫ Proof.compCongR intOfNatMor (Proof.compCongR Mor.suc (Protop.Proof.pair2 n d'))
  let eqPos : (ratPair (ratDen Mor.snd) (natPredT (intPosGapT Mor.fst)) ∘ σ) ≅
      ratPair (ratDen d') (natPredT (intPosGapT n)) :=
    ratPairComp σ _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong eqD
      (Protop.Proof.ass predRaw (intPosGapT Mor.fst) σ ⟫ Proof.compCongR predRaw eqP))
  let eqNeg : (ratPair (intNegT (ratDen Mor.snd)) (natPredT (intNegGapT Mor.fst)) ∘ σ) ≅
      ratPair (intNegT (ratDen d')) (natPredT (intNegGapT n)) :=
    ratPairComp σ _ _ ⟫ Proof.compCongR ratProj
      (Protop.Proof.pairCong (Protop.Proof.ass intNeg (ratDen Mor.snd) σ ⟫ Proof.compCongR intNeg eqD)
        (Protop.Proof.ass predRaw (intNegGapT Mor.fst) σ ⟫ Proof.compCongR predRaw eqQ))
  natCaseSubst σ _ _ _ ⟫
  natCaseCong eqP
    (natCaseSubst σ _ _ _ ⟫ natCaseCong eqQ (ratZeroSubst σ) eqNeg)
    eqPos

private def ratInvPosBranchSpec {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ ℤₜ} (d' : Γ ⟶ Ob.nat)
    (hn : θ ⊢ₜ (intZeroT <ᵢ n)) :
    θ ⊢ₜ ((ratInvBranchExpr n d' =ₜ ratPair (ratDen d') (natPredT (intPosGapT n))) ∧ₜ
          (ratDen (natPredT (intPosGapT n)) =ₜ n)) :=
  let p := intPosGapT n
  let hPos : θ ⊢ₜ (natZeroT <ₙ p) := intPosGapPosOfPos hn
  let hpSuc : θ ⊢ₜ (natSucT (natPredT p) =ₜ p) := natPosToSucPred hPos
  let hBr : θ ⊢ₜ (ratInvBranchExpr n d' =ₜ ratPair (ratDen d') (natPredT p)) :=
    eqTrans
      (eqCong (natCaseMor ℚₜ) (eqPairIntro (eqSymm hpSuc) (eqReflEntails θ _)))
      (entailsOfValid θ (eqOfProof (natCaseSuc_cong (natPredT p) _ _)))
  let hNN := intNonnegToNat (intLeOfLt hn)
  let hDen : θ ⊢ₜ (ratDen (natPredT p) =ₜ n) :=
    eqTrans (eqCong intOfNatMor hpSuc) (andElim1Ctx hNN)
  andIntro hBr hDen

private def ratInvNegBranchSpec {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ ℤₜ} (d' : Γ ⟶ Ob.nat)
    (hn : θ ⊢ₜ (n <ᵢ intZeroT)) :
    θ ⊢ₜ ((ratInvBranchExpr n d' =ₜ ratPair (intNegT (ratDen d')) (natPredT (intNegGapT n))) ∧ₜ
          (ratDen (natPredT (intNegGapT n)) =ₜ intNegT n)) :=
  let q := intNegGapT n
  let hNP := intNonposToNegGap (intLeOfLt hn)
  let hPos : θ ⊢ₜ (natZeroT <ₙ q) := intNegGapPosOfNeg hn
  let hqSuc : θ ⊢ₜ (natSucT (natPredT q) =ₜ q) := natPosToSucPred hPos
  let hInner : θ ⊢ₜ (natCaseT q ratZeroT (ratPair (intNegT (ratDen d')) (natPredT q)) =ₜ
      ratPair (intNegT (ratDen d')) (natPredT q)) :=
    eqTrans
      (eqCong (natCaseMor ℚₜ) (eqPairIntro (eqSymm hqSuc) (eqReflEntails θ _)))
      (entailsOfValid θ (eqOfProof (natCaseSuc_cong (natPredT q) _ _)))
  let hOuter : θ ⊢ₜ (ratInvBranchExpr n d' =ₜ natCaseT q ratZeroT (ratPair (intNegT (ratDen d')) (natPredT q))) :=
    eqTrans
      (eqCong (natCaseMor ℚₜ) (eqPairIntro (andElim2Ctx hNP) (eqReflEntails θ _)))
      (entailsOfValid θ (eqOfProof (natCaseZero_cong _ _)))
  let hDen : θ ⊢ₜ (ratDen (natPredT q) =ₜ intNegT n) :=
    eqTrans (eqCong intOfNatMor hqSuc) (andElim1Ctx hNP)
  andIntro (eqTrans hOuter hInner) hDen

private def ratInvZeroBranchSpec {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ ℤₜ} (d' : Γ ⟶ Ob.nat)
    (hn : θ ⊢ₜ (n =ₜ intZeroT)) :
    θ ⊢ₜ (ratInvBranchExpr n d' =ₜ ratZeroT) :=
  let hPos := andElim2Ctx (intNonposToNegGap (predEqCongL intLeOp (eqSymm hn) intZeroT (intLeRefl θ intZeroT)))
  let hNeg := andElim2Ctx (intNonnegToNat (predEqCongR intLeOp intZeroT (eqSymm hn) (intLeRefl θ intZeroT)))
  let hOuter := eqTrans (eqCong (natCaseMor ℚₜ) (eqPairIntro hPos (eqReflEntails θ _)))
    (entailsOfValid θ (eqOfProof (natCaseZero_cong _ _)))
  let hInner := eqTrans (eqCong (natCaseMor ℚₜ) (eqPairIntro hNeg (eqReflEntails θ _)))
    (entailsOfValid θ (eqOfProof (natCaseZero_cong _ _)))
  eqTrans hOuter hInner

private def ratInvResp : ratRel ⊢ₜ ((ratInvRaw ∘ Mor.fst) =ₜ (ratInvRaw ∘ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let n₁ := Mor.fst ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let d₁' := Mor.snd ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let n₂ := Mor.fst ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let d₂' := Mor.snd ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let hRel : ratRel ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) := entailsRefl ratRel
  let hSub1 : (ratInvRaw ∘ Mor.fst) ≅ ratInvBranchExpr n₁ d₁' :=
    Proof.compCongR ratInvRaw (ratRawPairEta Mor.fst) ⟫ ratInvRawSubst n₁ d₁'
  let hSub2 : (ratInvRaw ∘ Mor.snd) ≅ ratInvBranchExpr n₂ d₂' :=
    Proof.compCongR ratInvRaw (ratRawPairEta Mor.snd) ⟫ ratInvRawSubst n₂ d₂'
  let hMain : ratRel ⊢ₜ (ratInvBranchExpr n₁ d₁' =ₜ ratInvBranchExpr n₂ d₂') :=
    orElimCtx (entailsOfValid ratRel (intTrichotomy intZeroT n₁))
      (let C1 := ratRel ∧ₜ (intZeroT <ᵢ n₁)
       let hRel1 := entailsTrans (andElim1 _ _) hRel
       let hn2Pos : C1 ⊢ₜ (intZeroT <ᵢ n₂) :=
         orElimCtx (entailsOfValid C1 (intLeDecidable n₂ intZeroT))
           (let Cbot := C1 ∧ₜ (n₂ ≤ᵢ intZeroT)
            let hProdNeg := intMulNegPosLe (andElim2 _ _) (intLeOfLt (ratDenPos Cbot d₁'))
            let hProdPos : Cbot ⊢ₜ (intZeroT <ᵢ (n₁ *ᵢ ratDen d₂')) :=
              intMulPos (entailsTrans (andElim1 _ _) (andElim2 _ _)) (ratDenPos Cbot d₂')
            let hContra : Cbot ⊢ₜ (intZeroT <ᵢ (n₂ *ᵢ ratDen d₁')) :=
              predEqCongR intLtOp intZeroT (entailsTrans (andElim1 _ _) hRel1) hProdPos
            ffElimCtx (intLtIrrefl (intLtOfLtOfLe hContra hProdNeg)) (intZeroT <ᵢ n₂))
           (intNotLeToLt (andElim2 _ _))
       let sp1 := ratInvPosBranchSpec d₁' (andElim2 _ _)
       let sp2 := ratInvPosBranchSpec d₂' hn2Pos
       let hPairEq := ratPairSound (eqTrans (eqBinCong intMul (eqReflEntails C1 (ratDen d₁')) (andElim2Ctx sp2))
         (eqTrans (eqSymm (eqTrans hRel1 (entailsOfValid C1 (eqOfProof (intMulComm_cong n₂ (ratDen d₁'))))))
           (eqTrans (entailsOfValid C1 (eqOfProof (intMulComm_cong n₁ (ratDen d₂'))))
             (eqBinCong intMul (eqReflEntails C1 (ratDen d₂')) (eqSymm (andElim2Ctx sp1))))))
       eqTrans (andElim1Ctx sp1) (eqTrans hPairEq (eqSymm (andElim1Ctx sp2))))
      (orElimCtx (andElim2 ratRel _)
        (let C2 := (ratRel ∧ₜ ((intZeroT =ₜ n₁) ∨ₜ (n₁ <ᵢ intZeroT))) ∧ₜ (intZeroT =ₜ n₁)
         let hRel2 := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
         let hn1Z : C2 ⊢ₜ (n₁ =ₜ intZeroT) := eqSymm (andElim2 _ _)
         let hn2MulZ : C2 ⊢ₜ ((n₂ *ᵢ ratDen d₁') =ₜ (intZeroT *ᵢ ratDen d₁')) :=
           eqTrans (eqSymm hRel2) (eqTrans (eqBinCong intMul hn1Z (eqReflEntails C2 _))
             (entailsOfValid C2 (eqOfProof (intMulZeroL_cong _ ⟫ Protop.Proof.sym (intMulZeroL_cong _)))))
         let hn2Z : C2 ⊢ₜ (n₂ =ₜ intZeroT) := intMulCancelR (ratDenPos C2 d₁') hn2MulZ
         eqTrans (ratInvZeroBranchSpec d₁' hn1Z) (eqSymm (ratInvZeroBranchSpec d₂' hn2Z)))
        (let C3 := (ratRel ∧ₜ ((intZeroT =ₜ n₁) ∨ₜ (n₁ <ᵢ intZeroT))) ∧ₜ (n₁ <ᵢ intZeroT)
         let hRel3 := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
         let hn2Neg : C3 ⊢ₜ (n₂ <ᵢ intZeroT) :=
           orElimCtx (entailsOfValid C3 (intLeDecidable intZeroT n₂))
             (let Cbot := C3 ∧ₜ (intZeroT ≤ᵢ n₂)
              let hProdNN := intMulNonneg (andElim2 _ _) (intLeOfLt (ratDenPos Cbot d₁'))
              let hProdNeg := intMulNegPosLt (entailsTrans (andElim1 _ _) (andElim2 _ _)) (ratDenPos Cbot d₂')
              let hContra := predEqCongL intLtOp (entailsTrans (andElim1 _ _) hRel3) intZeroT hProdNeg
              ffElimCtx (intLtIrrefl (intLtOfLeOfLt hProdNN hContra)) (n₂ <ᵢ intZeroT))
             (intNotLeToLt (andElim2 _ _))
         let sp1 := ratInvNegBranchSpec d₁' (andElim2 _ _)
         let sp2 := ratInvNegBranchSpec d₂' hn2Neg
         let hCross : C3 ⊢ₜ ((intNegT (ratDen d₁') *ᵢ ratDen (natPredT (intNegGapT n₂))) =ₜ
                            (intNegT (ratDen d₂') *ᵢ ratDen (natPredT (intNegGapT n₁)))) :=
           eqTrans (eqBinCong intMul (eqReflEntails C3 _) (andElim2Ctx sp2))
             (eqTrans (entailsOfValid C3 (eqOfProof (intPoly2 (ratDen d₁') n₂
                 (.mul (.neg (.atom 0)) (.neg (.atom 1))) (.mul (.atom 1) (.atom 0)) rfl)))
               (eqTrans (eqSymm hRel3)
                 (eqTrans (entailsOfValid C3 (eqOfProof (intPoly2 n₁ (ratDen d₂')
                     (.mul (.atom 0) (.atom 1)) (.mul (.neg (.atom 1)) (.neg (.atom 0))) rfl)))
                   (eqBinCong intMul (eqReflEntails C3 _) (eqSymm (andElim2Ctx sp1))))))
         eqTrans (andElim1Ctx sp1) (eqTrans (ratPairSound hCross) (eqSymm (andElim1Ctx sp2)))))
  entailsCong (Protop.Proof.refl ratRel) (eqCongTerm (Protop.Proof.sym hSub1) (Protop.Proof.sym hSub2)) hMain)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (orElimCtx_extEq _ _ _))

def ratInvTotal : ℚₜ ⟶ ℚₜ := Mor.delayOther (fun () =>
  quotLift ratEquiv ratInvRaw ratInvResp)
  (quotLift_shape _ _ _)

def ratInvTotalT {Γ : Ob} (a : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratInvTotal ∘ a

theorem ratInvTotal_isPure : ratInvTotal.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratDenSubst_isPure
  have _ := natCaseMor_isPure ratOb_isPure
  have _ := @natCaseSubst_isPure; have _ := @natCaseCong_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := @ratPairComp_isPure; have _ := @ratRawPairEta_isPure; have _ := @ratDenPos_isPure
  have _ := @intPosGapPosOfPos_isPure; have _ := @intNegGapPosOfNeg_isPure
  have _ := @natPosToSucPred_isPure; have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure
  have _ := @intLeOfLt_isPure; have _ := @intTrichotomy_isPure; have _ := @intLeDecidable_isPure
  have _ := @intNotLeToLt_isPure; have _ := @intLtIrrefl_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intLtOfLeOfLt_isPure; have _ := @intMulNonneg_isPure; have _ := @intMulPos_isPure
  have _ := @intMulNegPosLe_isPure; have _ := @intMulNegPosLt_isPure
  have _ := @intMulCancelR_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @rMulNegL_cong_isPure; have _ := @rMulNegR_cong_isPure; have _ := @rNegNeg_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotLift_isPure
  prove_pure

theorem ratInvTotalT_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratInvTotalT a).isPure = Bool.true := by
  have _ := ratInvTotal_isPure; prove_pure

private def ratInvBeta : (ratInvTotal ∘ ratProj) ≅ ratInvRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta ratEquiv ratInvRaw ratInvResp)
    (quotBeta_extEq _ _ _ rfl)

private def ratMulInvRUniv :
    (¬ₜ ((Mor.id (X := ℚₜ)) =ₜ ratZeroT)) ⊢ₜ ((Mor.id *ᵣ ratInvTotal) =ₜ ratOneT) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let hNeIff : Valid ((ratPair n d' =ₜ ratPair intZeroT natZeroT) ⇔ₜ (n =ₜ intZeroT)) :=
    let h1 : (ratPair n d' =ₜ ratPair intZeroT natZeroT) ⊢ₜ (n =ₜ intZeroT) :=
      let hCross := ratRelOfPairEq (entailsRefl _)
      let hScaled : _ ⊢ₜ ((n *ᵢ intOneT) =ₜ (intZeroT *ᵢ intOneT)) :=
        eqTrans (eqBinCong intMul (eqReflEntails _ n) (eqSymm (entailsOfValid _ (eqOfProof ratDenZero_cong))))
          (eqTrans hCross (entailsOfValid _ (eqOfProof (intMulZeroL_cong _ ⟫ Protop.Proof.sym (intMulZeroL_cong _)))))
      eqTrans (entailsOfValid _ (eqOfProof (Protop.Proof.sym (intMulOneR_cong n))))
        (eqTrans hScaled (entailsOfValid _ (eqOfProof (intMulZeroL_cong intOneT))))
    let h2 : (n =ₜ intZeroT) ⊢ₜ (ratPair n d' =ₜ ratPair intZeroT natZeroT) :=
      ratPairSound (eqTrans (eqBinCong intMul (entailsRefl _) (eqReflEntails _ _))
        (entailsOfValid _ (eqOfProof (intMulZeroL_cong _ ⟫ Protop.Proof.sym (intMulZeroL_cong _)))))
    iffIntroValid h1 h2
  let eqAntClean : ((¬ₜ ((Mor.id (X := ℚₜ)) =ₜ ratZeroT)) ∘ ratProj) ≅ (¬ₜ (ratPair n d' =ₜ ratPair intZeroT natZeroT)) :=
    notSubst ratProj _ ⟫ notCong (eqSubstMap ratProj Mor.id ratZeroT ⟫
      eqCongTerm (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) (ratZeroSubst ratProj ⟫ ratZeroPair_cong))
  let hBetaInv : (ratInvTotal ∘ ratProj) ≅ ratInvBranchExpr n d' :=
    ratInvBeta
  let eqCon : (((Mor.id *ᵣ ratInvTotal) =ₜ ratOneT) ∘ ratProj) ≅
      ((ratPair n d' *ᵣ ratInvBranchExpr n d') =ₜ ratPair intOneT natZeroT) :=
    eqSubstMap ratProj _ _ ⟫
    eqCongTerm
      (binComp ratMul ratProj Mor.id ratInvTotal ⟫ binCong ratMul (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) hBetaInv)
      (ratOneSubst ratProj ⟫ ratOnePair_cong)
  let hRaw : (¬ₜ (ratPair n d' =ₜ ratPair intZeroT natZeroT)) ⊢ₜ
      ((ratPair n d' *ᵣ ratInvBranchExpr n d') =ₜ ratPair intOneT natZeroT) :=
    let C := ¬ₜ (ratPair n d' =ₜ ratPair intZeroT natZeroT)
    let hnNeZ : C ⊢ₜ (¬ₜ (n =ₜ intZeroT)) :=
      notIntro (notElim (andElim1 _ _) (entailsTrans (andElim2 _ _) (entailsOfImpValid (andElim2Valid hNeIff))) ff)
    orElimCtx (entailsOfValid C (intTrichotomy intZeroT n))
      (let C1 := C ∧ₜ (intZeroT <ᵢ n)
       let sp := ratInvPosBranchSpec d' (andElim2 _ _)
       let hMul := eqBinCong ratMul (eqReflEntails C1 (ratPair n d')) (andElim1Ctx sp)
       let hProd := entailsOfValid C1 (eqOfProof (ratMulPair_cong n d' (ratDen d') (natPredT (intPosGapT n))))
       let hEq1 : C1 ⊢ₜ (((n *ᵢ ratDen d') *ᵢ ratDen (natZeroT (Γ := ratRaw))) =ₜ
                         (intOneT *ᵢ ratDen (dProd d' (natPredT (intPosGapT n))))) :=
         eqTrans (eqBinCong intMul (eqReflEntails C1 _) (entailsOfValid C1 (eqOfProof ratDenZero_cong)))
           (eqTrans (entailsOfValid C1 (eqOfProof (intMulOneR_cong (n *ᵢ ratDen d') ⟫ Protop.Proof.sym (intMulOneL_cong (n *ᵢ ratDen d')))))
             (eqBinCong intMul (eqReflEntails C1 intOneT)
               (eqTrans (eqBinCong intMul (eqSymm (andElim2Ctx sp)) (eqReflEntails C1 (ratDen d')))
                 (eqTrans (entailsOfValid C1 (eqOfProof (intMulComm_cong (ratDen (natPredT (intPosGapT n))) (ratDen d'))))
                   (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (ratDen_dProd_cong d' (natPredT (intPosGapT n))))))))))
       eqTrans hMul (eqTrans hProd (ratPairSound hEq1)))
      (orElimCtx (andElim2 C _)
        (ffElimCtx (notElim (entailsTrans (entailsTrans (andElim1 _ _) (andElim1 _ _)) hnNeZ) (eqSymm (andElim2 _ _)) ff)
          ((ratPair n d' *ᵣ ratInvBranchExpr n d') =ₜ ratPair intOneT natZeroT))
        (let C3 := (C ∧ₜ ((intZeroT =ₜ n) ∨ₜ (n <ᵢ intZeroT))) ∧ₜ (n <ᵢ intZeroT)
         let sp := ratInvNegBranchSpec d' (andElim2 _ _)
         let hMul := eqBinCong ratMul (eqReflEntails C3 (ratPair n d')) (andElim1Ctx sp)
         let hProd := entailsOfValid C3 (eqOfProof (ratMulPair_cong n d' (intNegT (ratDen d')) (natPredT (intNegGapT n))))
         let hEq1 : C3 ⊢ₜ (((n *ᵢ intNegT (ratDen d')) *ᵢ ratDen (natZeroT (Γ := ratRaw))) =ₜ
                           (intOneT *ᵢ ratDen (dProd d' (natPredT (intNegGapT n))))) :=
           eqTrans (eqBinCong intMul (eqReflEntails C3 _) (entailsOfValid C3 (eqOfProof ratDenZero_cong)))
             (eqTrans (entailsOfValid C3 (eqOfProof (intMulOneR_cong _ ⟫ intMulNegR_cong n (ratDen d') ⟫
                 Protop.Proof.sym (intMulOneL_cong (intNegT (n *ᵢ ratDen d'))))))
               (eqBinCong intMul (eqReflEntails C3 intOneT)
                 (eqTrans (entailsOfValid C3 (eqOfProof (intPoly2 n (ratDen d') (.neg (.mul (.atom 0) (.atom 1)))
                     (.mul (.neg (.atom 0)) (.atom 1)) rfl)))
                   (eqTrans (eqBinCong intMul (eqSymm (andElim2Ctx sp)) (eqReflEntails C3 (ratDen d')))
                     (eqTrans (entailsOfValid C3 (eqOfProof (intMulComm_cong (ratDen (natPredT (intNegGapT n))) (ratDen d'))))
                       (entailsOfValid C3 (eqOfProof (Protop.Proof.sym (ratDen_dProd_cong d' (natPredT (intNegGapT n)))))))))))
         eqTrans hMul (eqTrans hProd (ratPairSound hEq1))))
  entailsOfImpValid (quotInd ratEquiv _
    (validCong (Protop.Proof.sym (impSubst ratProj _ _ ⟫ impCong eqAntClean eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratMulInvR {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))) : θ ⊢ₜ ((a *ᵣ ratInvTotalT a) =ₜ ratOneT) :=
  let eqAnt : ((¬ₜ ((Mor.id (X := ℚₜ)) =ₜ ratZeroT)) ∘ a) ≅ (¬ₜ (a =ₜ ratZeroT)) :=
    notSubst a _ ⟫ notCong (eqSubstMap a Mor.id ratZeroT ⟫ eqCongTerm (Protop.Proof.leftId a) (ratZeroSubst a))
  let eqCon : (((Mor.id *ᵣ ratInvTotal) =ₜ ratOneT) ∘ a) ≅ ((a *ᵣ ratInvTotalT a) =ₜ ratOneT) :=
    eqSubstMap a _ _ ⟫
    eqCongTerm (binComp ratMul a Mor.id ratInvTotal ⟫ binCong ratMul (Protop.Proof.leftId a) (Protop.Proof.refl (ratInvTotalT a)))
      (ratOneSubst a)
  entailsTrans ha (entailsCong eqAnt eqCon (entailsSubst a ratMulInvRUniv))

def ratInvPos {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) : θ ⊢ₜ (ratZeroT <ᵣ ratInvTotalT a) :=
  let hNe : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) ha)))
  let hProd : θ ⊢ₜ ((a *ᵣ ratInvTotalT a) =ₜ ratOneT) := ratMulInvR hNe
  orElimCtx (entailsOfValid θ (ratLeDecidable (ratInvTotalT a) ratZeroT))
    (let ant := θ ∧ₜ (ratInvTotalT a ≤ᵣ ratZeroT)
     let hNegLe : ant ⊢ₜ (ratZeroT ≤ᵣ ratNegT (ratInvTotalT a)) :=
       predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLeIff (ratInvTotalT a) ratZeroT) (andElim2 _ _))
     let hProdNonneg : ant ⊢ₜ (ratZeroT ≤ᵣ (a *ᵣ ratNegT (ratInvTotalT a))) :=
       ratMulNonneg (ratLeOfLt (entailsTrans (andElim1 _ _) ha)) hNegLe
     let hProdNeg : ant ⊢ₜ (ratZeroT ≤ᵣ ratNegT (ratOneT (Γ := Γ))) :=
       predEqCongR ratLeOp ratZeroT
         (eqTrans (entailsOfValid ant (eqOfProof (ratMulNegR_cong a (ratInvTotalT a))))
           (eqCong ratNeg (entailsTrans (andElim1 _ _) hProd)))
         hProdNonneg
     let hOneLeZero : ant ⊢ₜ (ratOneT ≤ᵣ ratZeroT) :=
       iffValidBwd (ratNegLeIff ratOneT ratZeroT)
         (predCong (ratLeCong (Protop.Proof.sym ratNegZero_cong) (Protop.Proof.refl _)) hProdNeg)
     ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (ratZeroLtOne ant) hOneLeZero)) (ratZeroT <ᵣ ratInvTotalT a))
    (ratNotLeToLt (andElim2 _ _))

-- Absolute value ratAbs : ℚₜ ⟶ ℚₜ
private def ratAbsRaw : ratRaw ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratPair (intOfNat (intAbsT Mor.fst)) Mor.snd)
  (by dsimp only [ratPair]; exact Mor.comp_shape_other _ _ ratProj_shape)

private def ratAbsResp : ratRel ⊢ₜ ((ratAbsRaw ∘ Mor.fst) =ₜ (ratAbsRaw ∘ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let n₁ := Mor.fst ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let d₁' := Mor.snd ∘ (Mor.fst (X := ratRaw) (Y := ratRaw))
  let n₂ := Mor.fst ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let d₂' := Mor.snd ∘ (Mor.snd (X := ratRaw) (Y := ratRaw))
  let hRel : ratRel ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) := entailsRefl ratRel
  let hMain : ratRel ⊢ₜ ((intOfNat (intAbsT n₁) *ᵢ ratDen d₂') =ₜ (intOfNat (intAbsT n₂) *ᵢ ratDen d₁')) :=
    orElimCtx (entailsOfValid ratRel (intLeTotality intZeroT n₁))
      (let C1 := ratRel ∧ₜ (intZeroT ≤ᵢ n₁)
       let hRel1 := entailsTrans (andElim1 _ _) hRel
       let hn2NN : C1 ⊢ₜ (intZeroT ≤ᵢ n₂) :=
         orElimCtx (entailsOfValid C1 (intLeDecidable intZeroT n₂)) (andElim2 _ _)
           (let Cbot := C1 ∧ₜ (¬ₜ (intZeroT ≤ᵢ n₂))
            let hProdNN := intMulNonneg (entailsTrans (andElim1 _ _) (andElim2 _ _)) (intLeOfLt (ratDenPos Cbot d₂'))
            let hProdNeg := intMulNegPosLt (intNotLeToLt (andElim2 _ _)) (ratDenPos Cbot d₁')
            let hContra := predEqCongL intLtOp (eqSymm (entailsTrans (andElim1 _ _) hRel1)) intZeroT hProdNeg
            ffElimCtx (intLtIrrefl (intLtOfLeOfLt hProdNN hContra)) (intZeroT ≤ᵢ n₂))
       let h1 := impElim (andElim1Ctx (intAbsSpec C1 n₁)) (andElim2 _ _)
       let h2 := impElim (andElim1Ctx (intAbsSpec C1 n₂)) hn2NN
       eqTrans (eqBinCong intMul h1 (eqReflEntails C1 _))
         (eqTrans hRel1 (eqBinCong intMul (eqSymm h2) (eqReflEntails C1 _))))
      (let C2 := ratRel ∧ₜ (n₁ ≤ᵢ intZeroT)
       let hRel2 := entailsTrans (andElim1 _ _) hRel
       let hn2NP : C2 ⊢ₜ (n₂ ≤ᵢ intZeroT) :=
         orElimCtx (entailsOfValid C2 (intLeDecidable n₂ intZeroT)) (andElim2 _ _)
           (let Cbot := C2 ∧ₜ (¬ₜ (n₂ ≤ᵢ intZeroT))
            let hProdNP := intMulNegPosLe (entailsTrans (andElim1 _ _) (andElim2 _ _)) (intLeOfLt (ratDenPos Cbot d₂'))
            let hProdPos := intMulPos (intNotLeToLt (andElim2 _ _)) (ratDenPos Cbot d₁')
            let hContra := predEqCongR intLtOp intZeroT (eqSymm (entailsTrans (andElim1 _ _) hRel2)) hProdPos
            ffElimCtx (intLtIrrefl (intLtOfLtOfLe hContra hProdNP)) (n₂ ≤ᵢ intZeroT))
       let h1 := impElim (andElim2Ctx (intAbsSpec C2 n₁)) (andElim2 _ _)
       let h2 := impElim (andElim2Ctx (intAbsSpec C2 n₂)) hn2NP
       eqTrans (eqBinCong intMul h1 (eqReflEntails C2 _))
         (eqTrans (entailsOfValid C2 (eqOfProof (intMulNegL_cong n₁ (ratDen d₂'))))
           (eqTrans (eqCong intNeg hRel2)
             (eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym (intMulNegL_cong n₂ (ratDen d₁')))))
               (eqBinCong intMul (eqSymm h2) (eqReflEntails C2 _))))))
  let hP := ratPairSound hMain
  let compEq := fun (u : (ratRaw ×ₜ ratRaw) ⟶ ratRaw) =>
    Protop.Proof.ass ratProj _ u ⟫
    Proof.compCongR ratProj
      (Protop.Proof.pairComp _ _ u ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass intOfNatMor (intAbsT Mor.fst) u ⟫
          Proof.compCongR intOfNatMor (Protop.Proof.ass intAbs Mor.fst u))
         (Protop.Proof.refl (Mor.snd ∘ u)))
  entailsCong (Protop.Proof.refl ratRel)
    (eqCongTerm (Protop.Proof.sym (compEq Mor.fst)) (Protop.Proof.sym (compEq Mor.snd)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (ratPairSound_extEq _))

def ratAbs : ℚₜ ⟶ ℚₜ := Mor.delayOther (fun () =>
  quotLift ratEquiv ratAbsRaw ratAbsResp)
  (quotLift_shape _ _ _)

def ratAbsT {Γ : Ob} (a : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ := ratAbs ∘ a

theorem ratAbs_isPure : ratAbs.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intOfNatMor_isPure; have _ := intAbs_isPure
  have _ := @intLeTotality_isPure; have _ := @intLeDecidable_isPure; have _ := @intLeOfLt_isPure
  have _ := @ratDenPos_isPure; have _ := @intMulNonneg_isPure; have _ := @intMulNegPosLt_isPure
  have _ := @intMulNegPosLe_isPure; have _ := @intMulPos_isPure; have _ := @intNotLeToLt_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := @intLtIrrefl_isPure; have _ := @intLtOfLeOfLt_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intAbsSpec_isPure; have _ := intRingOps_isPure; have _ := @rMulNegL_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotLift_isPure
  prove_pure

theorem ratAbsT_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratAbsT a).isPure = Bool.true := by
  have _ := ratAbs_isPure; prove_pure

private def ratAbsBeta : (ratAbs ∘ ratProj) ≅ ratAbsRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta ratEquiv ratAbsRaw ratAbsResp)
    (quotBeta_extEq _ _ _ rfl)

private theorem ratAbsBeta_isPure : ratAbsBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intOfNatMor_isPure; have _ := intAbs_isPure
  have _ := @intLeTotality_isPure; have _ := @intLeDecidable_isPure; have _ := @intLeOfLt_isPure
  have _ := @ratDenPos_isPure; have _ := @intMulNonneg_isPure; have _ := @intMulNegPosLt_isPure
  have _ := @intMulNegPosLe_isPure; have _ := @intMulPos_isPure; have _ := @intNotLeToLt_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := @intLtIrrefl_isPure; have _ := @intLtOfLeOfLt_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intAbsSpec_isPure; have _ := intRingOps_isPure; have _ := @rMulNegL_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotBeta_isPure
  prove_pure

def ratAbsPair_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    ratAbsT (ratPair n d') ≅ ratPair (intOfNat (intAbsT n)) d' :=
  Protop.Proof.sym (Protop.Proof.ass ratAbs ratProj (Mor.pair n d')) ⟫
  Proof.compCongL ratAbsBeta (Mor.pair n d') ⟫
  Protop.Proof.ass ratProj _ (Mor.pair n d') ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairComp _ _ (Mor.pair n d') ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass intOfNatMor (intAbsT Mor.fst) (Mor.pair n d') ⟫
        Proof.compCongR intOfNatMor (Protop.Proof.ass intAbs Mor.fst (Mor.pair n d') ⟫
          Proof.compCongR intAbs (Protop.Proof.pair1 n d')))
       (Protop.Proof.pair2 n d'))

theorem ratAbsPair_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratAbsPair_cong n d').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAbs_isPure
  have _ := intOfNatMor_isPure; have _ := intAbs_isPure; have _ := ratAbsBeta_isPure
  prove_pure

private def ratAbsSpecUniv :
    Valid (((ratZeroT ≤ᵣ Mor.id) ⇒ₜ (ratAbs =ₜ (Mor.id (X := ℚₜ)))) ∧ₜ
           ((Mor.id ≤ᵣ ratZeroT) ⇒ₜ (ratAbs =ₜ ratNeg))) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let eqZLe : ((ratZeroT ≤ᵣ Mor.id) ∘ ratProj) ≅ (intZeroT ≤ᵢ n) :=
    ratLeSubst ratProj ratZeroT Mor.id ⟫
    ratLeCong (ratZeroSubst ratProj ⟫ ratZeroPair_cong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
    ratLePair_cong intZeroT natZeroT n d' ⟫
    intLeCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)
  let eqLeZ : ((Mor.id ≤ᵣ ratZeroT) ∘ ratProj) ≅ (n ≤ᵢ intZeroT) :=
    ratLeSubst ratProj Mor.id ratZeroT ⟫
    ratLeCong (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) (ratZeroSubst ratProj ⟫ ratZeroPair_cong) ⟫
    ratLePair_cong n d' intZeroT natZeroT ⟫
    intLeCong (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n) (intMulZeroL_cong _)
  let eqAbs : (ratAbs ∘ ratProj) ≅ ratPair (intOfNat (intAbsT n)) d' :=
    Proof.compCongR ratAbs ratProjIdPairCong ⟫ ratAbsPair_cong n d'
  let eqNeg : (ratNeg ∘ ratProj) ≅ ratPair (intNegT n) d' :=
    Proof.compCongR ratNeg ratProjIdPairCong ⟫ ratNegPair_cong n d'
  let eqSub := andSubst ratProj _ _ ⟫
    andCong
      (impSubst ratProj _ _ ⟫ impCong eqZLe (eqSubstMap ratProj _ _ ⟫ eqCongTerm eqAbs (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong)))
      (impSubst ratProj _ _ ⟫ impCong eqLeZ (eqSubstMap ratProj _ _ ⟫ eqCongTerm eqAbs eqNeg))
  let hSp := intAbsSpec (tt (Γ := ratRaw)) n
  let h1 : (intZeroT ≤ᵢ n) ⊢ₜ (ratPair (intOfNat (intAbsT n)) d' =ₜ ratPair n d') :=
    let hEqN := impElim (entailsTrans (entailsOfValid _ (Protop.Proof.refl _)) (andElim1Ctx hSp)) (entailsRefl _)
    ratPairSound (eqBinCong intMul hEqN (eqReflEntails _ (ratDen d')))
  let h2 : (n ≤ᵢ intZeroT) ⊢ₜ (ratPair (intOfNat (intAbsT n)) d' =ₜ ratPair (intNegT n) d') :=
    let hEqN := impElim (entailsTrans (entailsOfValid _ (Protop.Proof.refl _)) (andElim2Ctx hSp)) (entailsRefl _)
    ratPairSound (eqBinCong intMul hEqN (eqReflEntails _ (ratDen d')))
  let hRaw := andIntroValid (impIntroValid h1) (impIntroValid h2)
  quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) hRaw))
  (by dsimp only; exact quotInd_extEq _ _ _)

def ratAbsSpec {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (((ratZeroT ≤ᵣ a) ⇒ₜ (ratAbsT a =ₜ a)) ∧ₜ
          ((a ≤ᵣ ratZeroT) ⇒ₜ (ratAbsT a =ₜ ratNegT a))) :=
  let eqSub := andSubst a _ _ ⟫
    andCong
      (impSubst a _ _ ⟫ impCong (ratLeSubst a _ _ ⟫ ratLeCong (ratZeroSubst a) (Protop.Proof.leftId a))
        (eqSubstMap a _ _ ⟫ eqCongTerm (Protop.Proof.refl (ratAbsT a)) (Protop.Proof.leftId a)))
      (impSubst a _ _ ⟫ impCong (ratLeSubst a _ _ ⟫ ratLeCong (Protop.Proof.leftId a) (ratZeroSubst a))
        (eqSubstMap a _ _ ⟫ eqCongTerm (Protop.Proof.refl (ratAbsT a)) (Protop.Proof.refl (ratNegT a))))
  entailsOfValid θ (validCong eqSub (validSubst a ratAbsSpecUniv))

private def ratAbsNegUniv : (ratAbs ∘ ratNeg) ≅ ratAbs := Protop.Proof.delayFalse (fun () =>
  let eqSub : (((ratAbs ∘ ratNeg) =ₜ ratAbs) ∘ ratProj) ≅
      (ratPair (intOfNat (intAbsT (intNegT Mor.fst))) Mor.snd =ₜ ratPair (intOfNat (intAbsT Mor.fst)) Mor.snd) :=
    eqSubstMap ratProj (ratAbs ∘ ratNeg) ratAbs ⟫
    eqCongTerm
      (Protop.Proof.ass ratAbs ratNeg ratProj ⟫
       Proof.compCongR ratAbs (Proof.compCongR ratNeg ratProjIdPairCong ⟫ ratNegPair_cong Mor.fst Mor.snd) ⟫
       ratAbsPair_cong (intNegT Mor.fst) Mor.snd)
      (Proof.compCongR ratAbs ratProjIdPairCong ⟫ ratAbsPair_cong Mor.fst Mor.snd)
  let hPair : Valid (ratPair (intOfNat (intAbsT (intNegT Mor.fst))) Mor.snd =ₜ ratPair (intOfNat (intAbsT Mor.fst)) Mor.snd) :=
    eqOfProof (Proof.compCongR ratProj (Protop.Proof.pairCong (Proof.compCongR intOfNatMor (intAbsNeg_cong Mor.fst)) (Protop.Proof.refl Mor.snd)))
  proofOfEq (quotInd ratEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

def ratAbsNeg_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) :
    ratAbsT (ratNegT a) ≅ ratAbsT a :=
  Protop.Proof.sym (Protop.Proof.ass ratAbs ratNeg a) ⟫ Proof.compCongL ratAbsNegUniv a

def ratAbsBound {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℚₜ) :
    θ ⊢ₜ ((a ≤ᵣ ratAbsT a) ∧ₜ (ratNegT a ≤ᵣ ratAbsT a)) :=
  let hSpec := ratAbsSpec θ a
  let hNN : θ ⊢ₜ (ratZeroT ≤ᵣ ratAbsT a) :=
    orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT a))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
       predEqCongR ratLeOp ratZeroT (eqSymm hEq) (andElim2 _ _))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpec)) (andElim2 _ _)
       let hNegNN := predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLeIff a ratZeroT) (andElim2 _ _))
       predEqCongR ratLeOp ratZeroT (eqSymm hEq) hNegNN)
  let hGe := orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT a))
    (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
     predEqCongR ratLeOp a (eqSymm hEq) (ratLeRefl _ a))
    (ratLeTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) hNN))
  let hSpecNeg := ratAbsSpec θ (ratNegT a)
  let hNegGe := orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT (ratNegT a)))
    (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpecNeg)) (andElim2 _ _)
     let hAbsEq := eqTrans (entailsOfValid _ (eqOfProof (Protop.Proof.sym (ratAbsNeg_cong a)))) hEq
     predEqCongR ratLeOp (ratNegT a) (eqSymm hAbsEq) (ratLeRefl _ (ratNegT a)))
    (ratLeTrans (andElim2 _ _) (entailsTrans (andElim1 _ _) hNN))
  andIntro hGe hNegGe

private def ratAbsNonnegUniv : Valid (ratZeroT (Γ := ℚₜ) ≤ᵣ ratAbsT Mor.id) := Protop.Proof.delayFalse (fun () =>
  let a : ℚₜ ⟶ ℚₜ := Mor.id
  let θ := tt (Γ := ℚₜ)
  let hSpec := ratAbsSpec θ a
  validOfTtEntails
    (orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT a))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
       predEqCongR ratLeOp ratZeroT (eqSymm hEq) (andElim2 _ _))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpec)) (andElim2 _ _)
       let hNegNN := predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _))
         (iffValidFwd (ratNegLeIff a ratZeroT) (andElim2 _ _))
       predEqCongR ratLeOp ratZeroT (eqSymm hEq) hNegNN)))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

def ratAbsNonneg {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (ratZeroT ≤ᵣ ratAbsT a) :=
  let eqSub : ((ratZeroT (Γ := ℚₜ) ≤ᵣ ratAbsT Mor.id) ∘ a) ≅ (ratZeroT ≤ᵣ ratAbsT a) :=
    ratLeSubst a ratZeroT (ratAbsT (Mor.id (X := ℚₜ))) ⟫
    ratLeCong (ratZeroSubst a) (Protop.Proof.ass ratAbs (Mor.id (X := ℚₜ)) a ⟫ Proof.compCongR ratAbs (Protop.Proof.leftId a))
  entailsOfValid θ (validCong eqSub (validSubst a ratAbsNonnegUniv))

def ratAbsAddLe {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (ratAbsT (a +ᵣ b) ≤ᵣ (ratAbsT a +ᵣ ratAbsT b)) :=
  let ha := andElim1Ctx (ratAbsBound θ a); let hb := andElim1Ctx (ratAbsBound θ b)
  let hna := andElim2Ctx (ratAbsBound θ a); let hnb := andElim2Ctx (ratAbsBound θ b)
  let hSumPos := ratAddLeMono ha hb
  let hSumNeg := predCong (ratLeCong (Protop.Proof.sym (ratNegAdd_cong a b)) (Protop.Proof.refl _)) (ratAddLeMono hna hnb)
  let hSpec := ratAbsSpec θ (a +ᵣ b)
  orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT (a +ᵣ b)))
    (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
     predEqCongL ratLeOp (eqSymm hEq) (ratAbsT a +ᵣ ratAbsT b) (entailsTrans (andElim1 _ _) hSumPos))
    (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpec)) (andElim2 _ _)
     predEqCongL ratLeOp (eqSymm hEq) (ratAbsT a +ᵣ ratAbsT b) (entailsTrans (andElim1 _ _) hSumNeg))

def ratAbsSubSymm_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    ratAbsT (a -ᵣ b) ≅ ratAbsT (b -ᵣ a) :=
  let hNeg : ratNegT (b -ᵣ a) ≅ (a -ᵣ b) :=
    ratPoly2 a b (.neg (.sub (.atom 1) (.atom 0))) (.sub (.atom 0) (.atom 1)) rfl
  Proof.compCongR ratAbs (Protop.Proof.sym hNeg) ⟫ ratAbsNeg_cong (b -ᵣ a)

private def ratAbsMulNonnegL {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (b : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (ratAbsT (a *ᵣ b) =ₜ (ratAbsT a *ᵣ ratAbsT b)) :=
  let hSpecA := ratAbsSpec θ a
  let hSpecB := ratAbsSpec θ b
  let hSpecAB := ratAbsSpec θ (a *ᵣ b)
  let haEq : θ ⊢ₜ (ratAbsT a =ₜ a) := impElim (andElim1Ctx hSpecA) ha
  orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT b))
    (let hbEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpecB)) (andElim2 _ _)
     let hMulNN := ratMulNonneg (entailsTrans (andElim1 _ _) ha) (andElim2 _ _)
     let habEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpecAB)) hMulNN
     eqTrans habEq (eqBinCong ratMul (eqSymm (entailsTrans (andElim1 _ _) haEq)) (eqSymm hbEq)))
    (let C2 := θ ∧ₜ (b ≤ᵣ ratZeroT)
     let hbEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpecB)) (andElim2 _ _)
     let hNegBNN : C2 ⊢ₜ (ratZeroT ≤ᵣ ratNegT b) :=
       predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _))
         (iffValidFwd (ratNegLeIff b ratZeroT) (andElim2 _ _))
     let hProdNN : C2 ⊢ₜ (ratZeroT ≤ᵣ ratNegT (a *ᵣ b)) :=
       predCong (ratLeCong (Protop.Proof.refl _) (ratMulNegR_cong a b))
         (ratMulNonneg (entailsTrans (andElim1 _ _) ha) hNegBNN)
     let hProdNP : C2 ⊢ₜ ((a *ᵣ b) ≤ᵣ ratZeroT) :=
       iffValidBwd (ratNegLeIff (a *ᵣ b) ratZeroT)
         (predCong (ratLeCong (Protop.Proof.sym ratNegZero_cong) (Protop.Proof.refl _)) hProdNN)
     let habEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpecAB)) hProdNP
     eqTrans habEq (eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym (ratMulNegR_cong a b))))
       (eqBinCong ratMul (eqSymm (entailsTrans (andElim1 _ _) haEq)) (eqSymm hbEq))))

def ratAbsMul_cong {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    ratAbsT (a *ᵣ b) ≅ (ratAbsT a *ᵣ ratAbsT b) :=
  let hValid : Valid (ratAbsT (a *ᵣ b) =ₜ (ratAbsT a *ᵣ ratAbsT b)) :=
    orElimValid (ratLeTotality ratZeroT a)
      (ratAbsMulNonnegL (entailsRefl _) b)
      (let C2 := a ≤ᵣ ratZeroT
       let hNegANN : C2 ⊢ₜ (ratZeroT ≤ᵣ ratNegT a) :=
         predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLeIff a ratZeroT) (entailsRefl C2))
       let hSub := ratAbsMulNonnegL hNegANN b
       let pL : ratAbsT (ratNegT a *ᵣ b) ≅ ratAbsT (a *ᵣ b) :=
         Proof.compCongR ratAbs (ratMulNegL_cong a b) ⟫ ratAbsNeg_cong (a *ᵣ b)
       let pR : (ratAbsT (ratNegT a) *ᵣ ratAbsT b) ≅ (ratAbsT a *ᵣ ratAbsT b) :=
         binCong ratMul (ratAbsNeg_cong a) (Protop.Proof.refl (ratAbsT b))
       eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym pL)))
         (eqTrans hSub (entailsOfValid C2 (eqOfProof pR))))
  proofOfEq hValid

private def ratAbsLeIffUniv :
    Valid ((ratAbsT (Mor.fst (X := ℚₜ) (Y := ℚₜ)) ≤ᵣ Mor.snd) ⇔ₜ
           ((Mor.fst ≤ᵣ Mor.snd) ∧ₜ (ratNegT Mor.fst ≤ᵣ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let hFwd : (ratAbsT a ≤ᵣ b) ⊢ₜ ((a ≤ᵣ b) ∧ₜ (ratNegT a ≤ᵣ b)) :=
    let hB := ratAbsBound (ratAbsT a ≤ᵣ b) a
    andIntro (ratLeTrans (andElim1Ctx hB) (entailsRefl _)) (ratLeTrans (andElim2Ctx hB) (entailsRefl _))
  let hBwd : ((a ≤ᵣ b) ∧ₜ (ratNegT a ≤ᵣ b)) ⊢ₜ (ratAbsT a ≤ᵣ b) :=
    let C := (a ≤ᵣ b) ∧ₜ (ratNegT a ≤ᵣ b)
    let hSpec := ratAbsSpec C a
    orElimCtx (entailsOfValid C (ratLeTotality ratZeroT a))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
       predEqCongL ratLeOp (eqSymm hEq) b (entailsTrans (andElim1 _ _) (andElim1 _ _)))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpec)) (andElim2 _ _)
       predEqCongL ratLeOp (eqSymm hEq) b (entailsTrans (andElim1 _ _) (andElim2 _ _)))
  iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratAbsLeIff {Γ : Ob} (a b : Γ ⟶ ℚₜ) :
    Valid ((ratAbsT a ≤ᵣ b) ⇔ₜ ((a ≤ᵣ b) ∧ₜ (ratNegT a ≤ᵣ b))) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqL := ratLeSubst m (ratAbsT Mor.fst) Mor.snd ⟫
    ratLeCong (Protop.Proof.ass ratAbs Mor.fst m ⟫ Proof.compCongR ratAbs pa) pb
  let eqR1 := ratLeSubst m Mor.fst Mor.snd ⟫ ratLeCong pa pb
  let eqR2 := ratLeSubst m (ratNegT Mor.fst) Mor.snd ⟫
    ratLeCong (Protop.Proof.ass ratNeg Mor.fst m ⟫ Proof.compCongR ratNeg pa) pb
  validCong (iffSubst m _ _ ⟫ iffCong eqL (andSubst m _ _ ⟫ andCong eqR1 eqR2)) (validSubst m ratAbsLeIffUniv)

private def ratAbsSubLeIffUniv :
    Valid ((ratAbsT ((Mor.fst ∘ Mor.fst : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ) -ᵣ (Mor.snd ∘ Mor.fst)) ≤ᵣ Mor.snd) ⇔ₜ
           (((Mor.fst ∘ Mor.fst) ≤ᵣ ((Mor.snd ∘ Mor.fst) +ᵣ Mor.snd)) ∧ₜ
            ((Mor.snd ∘ Mor.fst) ≤ᵣ ((Mor.fst ∘ Mor.fst) +ᵣ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst ∘ Mor.fst
  let b : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd ∘ Mor.fst
  let ε : ((ℚₜ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let p1F : ((a -ᵣ b) +ᵣ b) ≅ a := ratPoly2 a b (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let p1R : (ε +ᵣ b) ≅ (b +ᵣ ε) := ratAddComm_cong ε b
  let p2F : (ratNegT (a -ᵣ b) +ᵣ a) ≅ b := ratPoly2 a b (.add (.neg (.sub (.atom 0) (.atom 1))) (.atom 0)) (.atom 1) rfl
  let p2R : (ε +ᵣ a) ≅ (a +ᵣ ε) := ratAddComm_cong ε a
  let hF1 : ((a -ᵣ b) ≤ᵣ ε) ⊢ₜ (a ≤ᵣ (b +ᵣ ε)) :=
    predCong (ratLeCong p1F p1R) (ratAddLeMonoL (entailsRefl _) b)
  let hF2 : (ratNegT (a -ᵣ b) ≤ᵣ ε) ⊢ₜ (b ≤ᵣ (a +ᵣ ε)) :=
    predCong (ratLeCong p2F p2R) (ratAddLeMonoL (entailsRefl _) a)
  let p1B : (a -ᵣ b) ≅ (a -ᵣ b) := Protop.Proof.refl _
  let p1BR : ((b +ᵣ ε) -ᵣ b) ≅ ε := ratPoly2 b ε (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) (.atom 1) rfl
  let p2BL : (b -ᵣ a) ≅ ratNegT (a -ᵣ b) := ratPoly2 a b (.sub (.atom 1) (.atom 0)) (.neg (.sub (.atom 0) (.atom 1))) rfl
  let p2BR : ((a +ᵣ ε) -ᵣ a) ≅ ε := ratPoly2 a ε (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) (.atom 1) rfl
  let hB1 : (a ≤ᵣ (b +ᵣ ε)) ⊢ₜ ((a -ᵣ b) ≤ᵣ ε) :=
    predCong (ratLeCong p1B p1BR) (ratAddLeMonoL (entailsRefl _) (ratNegT b))
  let hB2 : (b ≤ᵣ (a +ᵣ ε)) ⊢ₜ (ratNegT (a -ᵣ b) ≤ᵣ ε) :=
    predCong (ratLeCong p2BL p2BR) (ratAddLeMonoL (entailsRefl _) (ratNegT a))
  let hFwd := entailsTrans (entailsOfImpValid (andElim1Valid (ratAbsLeIff (a -ᵣ b) ε)))
    (andIntro (entailsTrans (andElim1 _ _) hF1) (entailsTrans (andElim2 _ _) hF2))
  let hBwd := entailsTrans (andIntro (entailsTrans (andElim1 _ _) hB1) (entailsTrans (andElim2 _ _) hB2))
    (entailsOfImpValid (andElim2Valid (ratAbsLeIff (a -ᵣ b) ε)))
  iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratAbsSubLeIff {Γ : Ob} (a b ε : Γ ⟶ ℚₜ) :
    Valid ((ratAbsT (a -ᵣ b) ≤ᵣ ε) ⇔ₜ ((a ≤ᵣ (b +ᵣ ε)) ∧ₜ (b ≤ᵣ (a +ᵣ ε)))) :=
  let m := Mor.pair (Mor.pair a b) ε
  let pa := qProj3_1 a b ε; let pb := qProj3_2 a b ε; let pε := qProj3_3 a b ε
  let eqSub := binComp ratAdd m (Mor.fst ∘ Mor.fst) (ratNegT (Mor.snd ∘ Mor.fst)) ⟫
    binCong ratAdd pa (Protop.Proof.ass ratNeg (Mor.snd ∘ Mor.fst) m ⟫ Proof.compCongR ratNeg pb)
  let eqL := ratLeSubst m (ratAbsT ((Mor.fst ∘ Mor.fst) -ᵣ (Mor.snd ∘ Mor.fst))) Mor.snd ⟫
    ratLeCong (Protop.Proof.ass ratAbs ((Mor.fst ∘ Mor.fst) -ᵣ (Mor.snd ∘ Mor.fst)) m ⟫ Proof.compCongR ratAbs eqSub) pε
  let eqR1 := ratLeSubst m (Mor.fst ∘ Mor.fst) ((Mor.snd ∘ Mor.fst) +ᵣ Mor.snd) ⟫
    ratLeCong pa (binComp ratAdd m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong ratAdd pb pε)
  let eqR2 := ratLeSubst m (Mor.snd ∘ Mor.fst) ((Mor.fst ∘ Mor.fst) +ᵣ Mor.snd) ⟫
    ratLeCong pb (binComp ratAdd m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong ratAdd pa pε)
  validCong (iffSubst m _ _ ⟫ iffCong eqL (andSubst m _ _ ⟫ andCong eqR1 eqR2)) (validSubst m ratAbsSubLeIffUniv)

-- Purity theorems for Section 3
private theorem ratLeReflUniv_isPure : ratLeReflUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @intLeRefl_isPure; have _ := @quotInd_isPure
  prove_pure

theorem ratLeRefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratLeRefl θ a).isPure = Bool.true := by
  have _ := ratLeReflUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem ratLeDecidableUniv_isPure : ratLeDecidableUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @intLeDecidable_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem ratLeDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratLeDecidable a b).isPure = Bool.true := by
  have _ := ratLeDecidableUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem ratNotLeToLtUniv_isPure : ratNotLeToLtUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @intNotLeToLt_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem ratLtToNotLeUniv_isPure : ratLtToNotLeUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @intLtToNotLe_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem ratNotLeToLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (¬ₜ (a ≤ᵣ b))} (hh : h.isPure = Bool.true) :
    (ratNotLeToLt h).isPure = Bool.true := by
  have _ := ratNotLeToLtUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratLtToNotLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (b <ᵣ a)} (hh : h.isPure = Bool.true) :
    (ratLtToNotLe h).isPure = Bool.true := by
  have _ := ratLtToNotLeUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

private theorem ratLtDecidableUniv_isPure : ratLtDecidableUniv.isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLtToNotLe_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratLtDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratLtDecidable a b).isPure = Bool.true := by
  have _ := ratLtDecidableUniv_isPure
  have _ := ratLtOp_isPure
  prove_pure

private theorem ratLeTransUniv_isPure : ratLeTransUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratDenPos_isPure
  have _ := @intLeOfLt_isPure; have _ := @intMulLeMonoR_isPure; have _ := @intMulLeCancelR_isPure
  have _ := @intLeTrans_isPure; have _ := @intLeRefl_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

theorem ratLeTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵣ b)} {h₂ : θ ⊢ₜ (b ≤ᵣ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratLeTrans h₁ h₂).isPure = Bool.true := by
  have _ := ratLeTransUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem ratLeAntisymUniv_isPure : ratLeAntisymUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @intLeAntisym_isPure; have _ := @ratPairSound_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem ratLeAntisym_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵣ b)} {h₂ : θ ⊢ₜ (b ≤ᵣ a)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratLeAntisym h₁ h₂).isPure = Bool.true := by
  have _ := ratLeAntisymUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem ratLeOfLtUniv_isPure : ratLeOfLtUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @intLeOfLt_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem ratLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a <ᵣ b)} (hh : h.isPure = Bool.true) :
    (ratLeOfLt h).isPure = Bool.true := by
  have _ := ratLeOfLtUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratLtIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a <ᵣ a)} (hh : h.isPure = Bool.true) :
    (ratLtIrrefl h).isPure = Bool.true := by
  have _ := @ratLtToNotLe_isPure; have _ := @ratLeRefl_isPure
  prove_pure

theorem ratLeTotality_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratLeTotality a b).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLeOfLt_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratEqDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratEqDecidable a b).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratLeAntisym_isPure; have _ := @ratLeRefl_isPure
  have _ := @predEqCongL_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratLtOfLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵣ b)} {h₂ : θ ⊢ₜ (b <ᵣ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratLtOfLeOfLt h₁ h₂).isPure = Bool.true := by
  have _ := @ratNotLeToLt_isPure; have _ := @ratLtToNotLe_isPure; have _ := @ratLeTrans_isPure
  have _ := ratLeOp_isPure
  prove_pure

theorem ratLtOfLtOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a <ᵣ b)} {h₂ : θ ⊢ₜ (b ≤ᵣ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratLtOfLtOfLe h₁ h₂).isPure = Bool.true := by
  have _ := @ratNotLeToLt_isPure; have _ := @ratLtToNotLe_isPure; have _ := @ratLeTrans_isPure
  have _ := ratLeOp_isPure
  prove_pure

theorem ratLtTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a <ᵣ b)} {h₂ : θ ⊢ₜ (b <ᵣ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratLtTrans h₁ h₂).isPure = Bool.true := by
  have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure
  prove_pure

theorem ratTrichotomy_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratTrichotomy a b).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratLeAntisym_isPure; have _ := @ratNotLeToLt_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  prove_pure

private theorem ratZeroLtOneUniv_isPure : ratZeroLtOneUniv.isPure = Bool.true := by
  have _ := @ratZeroPair_cong_isPure; have _ := @ratOnePair_cong_isPure
  have _ := @ratLtPair_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := @intZeroLtOne_gen_isPure; have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure
  prove_pure

theorem ratZeroLtOne_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (ratZeroLtOne θ).isPure = Bool.true := by
  have _ := ratZeroLtOneUniv_isPure
  have _ := @ratZeroSubst_isPure; have _ := @ratOneSubst_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private theorem ratAddLeLUniv_isPure : ratAddLeLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratAddPair_cong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @ratDenPos_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := @intLeOfLt_isPure; have _ := @intMulPos_isPure; have _ := @intMulLeMonoR_isPure; have _ := @intAddLeMonoL_isPure
  have _ := @predCong_isPure; have _ := intRingOps_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure; have _ := @rMulDistribR_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

theorem ratAddLeMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a ≤ᵣ b)} (c : Γ ⟶ ℚₜ) (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (ratAddLeMonoL h c).isPure = Bool.true := by
  have _ := ratAddLeLUniv_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratAddLeMonoR_isPure {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℚₜ) {b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (b ≤ᵣ c)} (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratAddLeMonoR a h).isPure = Bool.true := by
  have _ := @ratAddLeMonoL_isPure; have _ := ratRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratAddLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵣ b)} {h₂ : θ ⊢ₜ (c ≤ᵣ d)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (ratAddLeMono h₁ h₂).isPure = Bool.true := by
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  prove_pure

private theorem ratAddLtLUniv_isPure : ratAddLtLUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  have _ := @ratRawPairEta_isPure; have _ := @ratAddPair_cong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @ratDenPos_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := @intMulPos_isPure; have _ := @intMulLtMonoR_isPure; have _ := @intAddLtMonoL_isPure
  have _ := @predCong_isPure; have _ := intRingOps_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulAssoc_cong_isPure; have _ := @rMulDistribR_cong_isPure
  have _ := @quotInd3_isPure
  prove_pure

theorem ratAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a <ᵣ b)} (c : Γ ⟶ ℚₜ) (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (ratAddLtMonoL h c).isPure = Bool.true := by
  have _ := ratAddLtLUniv_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℚₜ) {b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (b <ᵣ c)} (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratAddLtMonoR a h).isPure = Bool.true := by
  have _ := @ratAddLtMonoL_isPure; have _ := ratRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratAddLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((a +ᵣ c) ≤ᵣ (b +ᵣ c))} (hh : h.isPure = Bool.true) :
    (ratAddLeCancelR h).isPure = Bool.true := by
  have _ := @ratAddLeMonoL_isPure; have _ := ratRingOps_isPure; have _ := ratNeg_isPure
  have _ := @predCong_isPure; have _ := ratLeOp_isPure; have _ := ratAdd_isPure
  prove_pure

theorem ratAddLeCancelL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((a +ᵣ b) ≤ᵣ (a +ᵣ c))} (hh : h.isPure = Bool.true) :
    (ratAddLeCancelL h).isPure = Bool.true := by
  have _ := @ratAddLeCancelR_isPure; have _ := ratRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := ratLeOp_isPure; have _ := ratAdd_isPure
  prove_pure

theorem ratAddCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((a +ᵣ c) =ₜ (b +ᵣ c))} (hh : h.isPure = Bool.true) :
    (ratAddCancelR h).isPure = Bool.true := by
  have _ := ratRingOps_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

private theorem ratSubNonnegIffUniv_isPure : ratSubNonnegIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratZeroUniv_isPure; have _ := ratNeg_isPure
  have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratSubNonnegIff_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratSubNonnegIff a b).isPure = Bool.true := by
  have _ := ratSubNonnegIffUniv_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  have _ := @ratZeroSubst_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratSubPosIffUniv_isPure : ratSubPosIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratZeroUniv_isPure; have _ := ratNeg_isPure
  have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratSubPosIff_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratSubPosIff a b).isPure = Bool.true := by
  have _ := ratSubPosIffUniv_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  have _ := @ratZeroSubst_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratNegLeIffUniv_isPure : ratNegLeIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratNeg_isPure; have _ := ratAdd_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratNegLeIff_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratNegLeIff a b).isPure = Bool.true := by
  have _ := ratNegLeIffUniv_isPure; have _ := ratLeOp_isPure; have _ := ratNeg_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratNegLtIffUniv_isPure : ratNegLtIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratNeg_isPure; have _ := ratAdd_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratNegLtIff_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratNegLtIff a b).isPure = Bool.true := by
  have _ := ratNegLtIffUniv_isPure; have _ := ratLtOp_isPure; have _ := ratNeg_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratMulNonnegUniv_isPure : ratMulNonnegUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure; have _ := ratLeOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratZeroPair_cong_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratMulPair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := intRingOps_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @intMulNonneg_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem ratMulPosUniv_isPure : ratMulPosUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratZeroPair_cong_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratLtPair_cong_isPure; have _ := @ratMulPair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := intRingOps_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @intMulPos_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem ratMulNonneg_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {hb : θ ⊢ₜ (ratZeroT ≤ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMulNonneg ha hb).isPure = Bool.true := by
  have _ := ratMulNonnegUniv_isPure; have _ := ratMul_isPure; have _ := ratLeOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

theorem ratMulPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMulPos ha hb).isPure = Bool.true := by
  have _ := ratMulPosUniv_isPure; have _ := ratMul_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

private theorem ratMulLeMonoRUniv_isPure : ratMulLeMonoRUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratSubNonnegIff_isPure; have _ := @ratMulNonneg_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratLeOp_isPure; have _ := ratMul_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratMulLeMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {hab : θ ⊢ₜ (a ≤ᵣ b)} {hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (ratMulLeMonoR hab hc).isPure = Bool.true := by
  have _ := ratMulLeMonoRUniv_isPure; have _ := ratLeOp_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @andSubst_isPure
  prove_pure

private theorem ratMulLtMonoRUniv_isPure : ratMulLtMonoRUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMulPos_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratMulLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {hab : θ ⊢ₜ (a <ᵣ b)} {hc : θ ⊢ₜ (ratZeroT <ᵣ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (ratMulLtMonoR hab hc).isPure = Bool.true := by
  have _ := ratMulLtMonoRUniv_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @andSubst_isPure
  prove_pure

private theorem ratMulLeCancelRUniv_isPure : ratMulLeCancelRUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratMulLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {hc : θ ⊢ₜ (ratZeroT <ᵣ c)} {h : θ ⊢ₜ ((a *ᵣ c) ≤ᵣ (b *ᵣ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratMulLeCancelR hc h).isPure = Bool.true := by
  have _ := ratMulLeCancelRUniv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @andSubst_isPure
  prove_pure

private theorem ratMulLtCancelRUniv_isPure : ratMulLtCancelRUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratNotLeToLt_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratMulLtCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {hc : θ ⊢ₜ (ratZeroT <ᵣ c)} {h : θ ⊢ₜ ((a *ᵣ c) <ᵣ (b *ᵣ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratMulLtCancelR hc h).isPure = Bool.true := by
  have _ := ratMulLtCancelRUniv_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @andSubst_isPure
  prove_pure

private theorem ratMulCancelRUniv_isPure : ratMulCancelRUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratLeAntisym_isPure; have _ := @ratMulLeCancelR_isPure; have _ := @ratLeRefl_isPure
  have _ := @predEqCongL_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratMulCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {hc : θ ⊢ₜ (ratZeroT <ᵣ c)} {h : θ ⊢ₜ ((a *ᵣ c) =ₜ (b *ᵣ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (ratMulCancelR hc h).isPure = Bool.true := by
  have _ := ratMulCancelRUniv_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @andSubst_isPure
  prove_pure

theorem ratOfIntAdd_cong_isPure {Γ : Ob} {m n : Γ ⟶ ℤₜ}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfIntAdd_cong m n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := ratAdd_isPure; have _ := ratProj_isPure
  have _ := @ratOfIntPair_cong_isPure; have _ := @ratAddPair_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneR_cong_isPure
  prove_pure

theorem ratOfIntMul_cong_isPure {Γ : Ob} {m n : Γ ⟶ ℤₜ}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfIntMul_cong m n).isPure = Bool.true := by
  have _ := ratOfIntMulUniv_isPure
  have _ := ratOfIntMor_isPure; have _ := ratMul_isPure
  have _ := @ratOfIntSubst_isPure
  prove_pure

private theorem ratOfIntLeIffUniv_isPure : ratOfIntLeIffUniv.isPure = Bool.true := by
  have _ := intOb_isPure
  have _ := ratOfIntMor_isPure; have _ := ratLeOp_isPure; have _ := @ratOfIntPair_cong_isPure
  have _ := @ratLePair_cong_isPure; have _ := @ratDenZero_cong_isPure; have _ := intRingOps_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem ratOfIntLeIff_isPure {Γ : Ob} {m n : Γ ⟶ ℤₜ}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfIntLeIff m n).isPure = Bool.true := by
  have _ := ratOfIntLeIffUniv_isPure; have _ := ratOfIntMor_isPure; have _ := ratLeOp_isPure
  have _ := intLeOp_isPure; have _ := @ratOfIntSubst_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratOfIntLtIffUniv_isPure : ratOfIntLtIffUniv.isPure = Bool.true := by
  have _ := intOb_isPure
  have _ := ratOfIntMor_isPure; have _ := ratLtOp_isPure; have _ := @ratOfIntPair_cong_isPure
  have _ := @ratLtPair_cong_isPure; have _ := @ratDenZero_cong_isPure; have _ := intRingOps_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem ratOfIntLtIff_isPure {Γ : Ob} {m n : Γ ⟶ ℤₜ}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfIntLtIff m n).isPure = Bool.true := by
  have _ := ratOfIntLtIffUniv_isPure; have _ := ratOfIntMor_isPure; have _ := ratLtOp_isPure
  have _ := intLtOp_isPure; have _ := @ratOfIntSubst_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

theorem ratOfNatAdd_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatAdd_cong m n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := ratAdd_isPure
  have _ := @ratOfIntAdd_cong_isPure; have _ := @intOfNatAdd_cong_isPure
  prove_pure

theorem ratOfNatMul_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatMul_cong m n).isPure = Bool.true := by
  have _ := ratOfNatMulUniv_isPure
  have _ := ratOfNatMor_isPure; have _ := ratMul_isPure
  have _ := @ratOfNatSubst_isPure
  prove_pure

theorem ratOfNatLeIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatLeIff m n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := ratLeOp_isPure
  have _ := @ratOfIntLeIff_isPure; have _ := @intOfNatLeIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem ratOfNatLtIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatLtIff m n).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := ratLtOp_isPure
  have _ := @ratOfIntLtIff_isPure; have _ := @intOfNatLtIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem ratOfNatInj_isPure {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (ratOfNat m =ₜ ratOfNat n)} (hh : h.isPure = Bool.true) :
    (ratOfNatInj h).isPure = Bool.true := by
  have _ := @ratLeAntisym_isPure; have _ := @iffValidFwd_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @predEqCongL_isPure; have _ := @ratLeRefl_isPure; have _ := ratLeOp_isPure; have _ := ratOfNatMor_isPure
  prove_pure

theorem ratOfNatNonneg_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratOfNatNonneg θ n).isPure = Bool.true := by
  have _ := @predCong_isPure; have _ := @iffValidBwd_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @natZeroLe_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure
  prove_pure

theorem ratOfNatPosOfPos_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natZeroT <ₙ n)} (hh : h.isPure = Bool.true) :
    (ratOfNatPosOfPos h).isPure = Bool.true := by
  have _ := @predCong_isPure; have _ := @iffValidBwd_isPure; have _ := @ratOfNatLtIff_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure
  prove_pure

private theorem ratInvBeta_isPure : ratInvBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratDenSubst_isPure
  have _ := natCaseMor_isPure ratOb_isPure
  have _ := @natCaseSubst_isPure; have _ := @natCaseCong_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := @ratPairComp_isPure; have _ := @ratRawPairEta_isPure; have _ := @ratDenPos_isPure
  have _ := @intPosGapPosOfPos_isPure; have _ := @intNegGapPosOfNeg_isPure
  have _ := @natPosToSucPred_isPure; have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure
  have _ := @intLeOfLt_isPure; have _ := @intTrichotomy_isPure; have _ := @intLeDecidable_isPure
  have _ := @intNotLeToLt_isPure; have _ := @intLtIrrefl_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intLtOfLeOfLt_isPure; have _ := @intMulNonneg_isPure; have _ := @intMulPos_isPure
  have _ := @intMulNegPosLe_isPure; have _ := @intMulNegPosLt_isPure
  have _ := @intMulCancelR_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @rMulNegL_cong_isPure; have _ := @rMulNegR_cong_isPure; have _ := @rNegNeg_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @quotBeta_isPure
  prove_pure

private theorem ratMulInvRUniv_isPure : ratMulInvRUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratOneSubst_isPure
  have _ := @ratZeroPair_cong_isPure; have _ := @ratOnePair_cong_isPure; have _ := ratProjIdPairCong_isPure
  have _ := @ratMulPair_cong_isPure; have _ := @ratDenZero_cong_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := @ratRelOfPairEq_isPure; have _ := @ratPairSound_isPure; have _ := @iffIntroValid_isPure
  have _ := @intTrichotomy_isPure; have _ := @intPosGapPosOfPos_isPure; have _ := @intNegGapPosOfNeg_isPure
  have _ := @natPosToSucPred_isPure; have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure
  have _ := @intLeOfLt_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulNegR_cong_isPure
  have _ := @rMulNegL_cong_isPure; have _ := ratInvBeta_isPure; have _ := @quotInd_isPure
  have _ := intOfNatMor_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intNeg_isPure
  have _ := natCaseMor_isPure ratOb_isPure
  prove_pure

theorem ratMulInvR_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT))} (hh : ha.isPure = Bool.true) :
    (ratMulInvR ha).isPure = Bool.true := by
  have _ := ratMulInvRUniv_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := @ratZeroSubst_isPure; have _ := @ratOneSubst_isPure
  prove_pure

theorem ratInvPos_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hh : ha.isPure = Bool.true) :
    (ratInvPos ha).isPure = Bool.true := by
  have _ := @ratMulInvR_isPure; have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratNegLeIff_isPure; have _ := @ratMulNonneg_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure; have _ := @predEqCongL_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := ratRingOps_isPure; have _ := @rNegZero_cong_isPure; have _ := @rMulNegR_cong_isPure
  have _ := @rMulZeroR_cong_isPure; have _ := ratInvTotal_isPure; have _ := ratLtOp_isPure
  have _ := ratLeOp_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private theorem ratAbsSpecUniv_isPure : ratAbsSpecUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAbs_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  have _ := @ratZeroPair_cong_isPure; have _ := ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @ratAbsPair_cong_isPure; have _ := @ratNegPair_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @intAbsSpec_isPure; have _ := @ratPairSound_isPure; have _ := @quotInd_isPure
  have _ := intOfNatMor_isPure; have _ := intAbs_isPure; have _ := intNeg_isPure
  prove_pure

theorem ratAbsSpec_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratAbsSpec θ a).isPure = Bool.true := by
  have _ := ratAbsSpecUniv_isPure; have _ := ratAbs_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

private theorem ratAbsNegUniv_isPure : ratAbsNegUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratAbs_isPure; have _ := ratNeg_isPure
  have _ := ratProjIdPairCong_isPure; have _ := @ratNegPair_cong_isPure; have _ := @ratAbsPair_cong_isPure
  have _ := @intAbsNeg_cong_isPure; have _ := @quotInd_isPure
  have _ := intOfNatMor_isPure; have _ := intAbs_isPure; have _ := intNeg_isPure
  prove_pure

theorem ratAbsNeg_cong_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratAbsNeg_cong a).isPure = Bool.true := by
  have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratAbsNegUniv_isPure
  prove_pure

theorem ratAbsBound_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratAbsBound θ a).isPure = Bool.true := by
  have _ := @ratAbsSpec_isPure; have _ := @ratLeTotality_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratNegLeIff_isPure; have _ := @ratAbsNeg_cong_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure; have _ := @iffValidFwd_isPure
  have _ := ratRingOps_isPure; have _ := @rNegZero_cong_isPure
  have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private theorem ratAbsNonnegUniv_isPure : ratAbsNonnegUniv.isPure = Bool.true := by
  have _ := @ratAbsSpec_isPure; have _ := @ratLeTotality_isPure; have _ := @ratNegLeIff_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure; have _ := @iffValidFwd_isPure
  have _ := @validOfTtEntails_isPure
  have _ := ratRingOps_isPure; have _ := @rNegZero_cong_isPure
  have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratAbsNonneg_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (ratAbsNonneg θ a).isPure = Bool.true := by
  have _ := ratAbsNonnegUniv_isPure
  have _ := @ratZeroSubst_isPure
  have _ := ratAbs_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratAbsAddLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratAbsAddLe θ a b).isPure = Bool.true := by
  have _ := @ratAbsBound_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratAbsSpec_isPure
  have _ := @ratLeTotality_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := ratRingOps_isPure; have _ := @rNegAdd_cong_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratAbsSubSymm_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratAbsSubSymm_cong a b).isPure = Bool.true := by
  have _ := ratAbs_isPure; have _ := ratRingOps_isPure; have _ := @ratAbsNeg_cong_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

private theorem ratAbsMulNonnegL_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} (b : Γ ⟶ ℚₜ) (hha : ha.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratAbsMulNonnegL ha b).isPure = Bool.true := by
  have _ := @ratAbsSpec_isPure; have _ := @ratLeTotality_isPure; have _ := @ratMulNonneg_isPure
  have _ := @ratNegLeIff_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := ratRingOps_isPure; have _ := @rNegZero_cong_isPure; have _ := @rMulNegR_cong_isPure; have _ := @rMulZeroR_cong_isPure
  have _ := ratAbs_isPure; have _ := ratMul_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratAbsMul_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratAbsMul_cong a b).isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratAbsMulNonnegL_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratAbsNeg_cong_isPure; have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := ratRingOps_isPure; have _ := @rNegZero_cong_isPure; have _ := @rMulNegL_cong_isPure
  have _ := ratAbs_isPure; have _ := ratMul_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private theorem ratAbsLeIffUniv_isPure : ratAbsLeIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAbsBound_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAbsSpec_isPure
  have _ := @ratLeTotality_isPure; have _ := @predEqCongL_isPure; have _ := @iffIntroValid_isPure
  have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratAbsLeIff_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratAbsLeIff a b).isPure = Bool.true := by
  have _ := ratAbsLeIffUniv_isPure; have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure; have _ := @andSubst_isPure
  prove_pure

private theorem ratAbsSubLeIffUniv_isPure : ratAbsSubLeIffUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratAbsLeIff_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @predCong_isPure
  have _ := @iffIntroValid_isPure; have _ := ratRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratAbsSubLeIff_isPure {Γ : Ob} {a b ε : Γ ⟶ ℚₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (ratAbsSubLeIff a b ε).isPure = Bool.true := by
  have _ := ratAbsSubLeIffUniv_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratLeOp_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure; have _ := @andSubst_isPure
  prove_pure

-- ============================================================
-- 4. O(log n) `expBound`, `ratFloorNat`, Dyadics, Density, and Archimedean
-- ============================================================

def natCondSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c t e : Γ ⟶ Ob.nat) :
    (natCondT c t e ∘ σ) ≅ natCondT (c ∘ σ) (t ∘ σ) (e ∘ σ) :=
  Protop.Proof.ass condNat (Mor.pair c (Mor.pair t e)) σ ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp c (Mor.pair t e) σ ⟫
     Protop.Proof.pairCong (Protop.Proof.refl (c ∘ σ)) (Protop.Proof.pairComp t e σ))

def natCondCong {Γ : Ob} {c₁ c₂ t₁ t₂ e₁ e₂ : Γ ⟶ Ob.nat}
    (hc : c₁ ≅ c₂) (ht : t₁ ≅ t₂) (he : e₁ ≅ e₂) :
    natCondT c₁ t₁ e₁ ≅ natCondT c₂ t₂ e₂ :=
  Proof.compCongR condNat (Protop.Proof.pairCong hc (Protop.Proof.pairCong ht he))

theorem natCondSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {c t e : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (natCondSubst σ c t e).isPure = Bool.true := by
  have _ := condNat_isPure
  prove_pure

theorem natCondCong_isPure {Γ : Ob} {c₁ c₂ t₁ t₂ e₁ e₂ : Γ ⟶ Ob.nat}
    {hc : c₁ ≅ c₂} {ht : t₁ ≅ t₂} {he : e₁ ≅ e₂}
    (hhc : hc.isPure = Bool.true) (hht : ht.isPure = Bool.true) (hhe : he.isPure = Bool.true) :
    (natCondCong hc ht he).isPure = Bool.true := by
  have _ := condNat_isPure
  prove_pure

def natZeroLtOfNeZero {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (¬ₜ (c =ₜ natZeroT))) : θ ⊢ₜ (natZeroT <ₙ c) :=
  orElimCtx (entailsOfValid θ (natLeDecidable c natZeroT))
    (ffElimCtx
      (notElim (entailsTrans (andElim1 _ _) h)
        (natLeAntisym (andElim2 _ _) (natZeroLe _ c)) ff)
      (natZeroT <ₙ c))
    (natNotLeToLt (andElim2 _ _))

theorem natZeroLtOfNeZero_isPure {Γ : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (¬ₜ (c =ₜ natZeroT))} (hh : h.isPure = Bool.true) :
    (natZeroLtOfNeZero h).isPure = Bool.true := by
  have _ := @natLeDecidable_isPure; have _ := @natLeAntisym_isPure
  have _ := @natZeroLe_isPure; have _ := @natNotLeToLt_isPure
  prove_pure

def natDivZeroL {Γ : Ob} {θ : Pred Γ} {b : Γ ⟶ Ob.nat}
    (hb : θ ⊢ₜ (natZeroT <ₙ b)) : θ ⊢ₜ (natDivT natZeroT b =ₜ natZeroT) :=
  let hSpec := natDivModSpec (natZeroT (Γ := Γ)) b hb
  let hZeroEq : ((natZeroT (Γ := Γ) *ₙ b) +ₙ natZeroT) ≅ natZeroT :=
    binCong add (mulZeroL_cong b) (Protop.Proof.refl _) ⟫ addZeroL_cong natZeroT
  let hEq := eqTrans (eqSymm (andElim1Ctx hSpec)) (entailsOfValid θ (eqOfProof (Protop.Proof.sym hZeroEq)))
  andElim1Ctx (divModUnique hEq (andElim2Ctx hSpec) hb)

theorem natDivZeroL_isPure {Γ : Ob} {θ : Pred Γ} {b : Γ ⟶ Ob.nat}
    {hb : θ ⊢ₜ (natZeroT <ₙ b)} (hhb : hb.isPure = Bool.true) :
    (natDivZeroL hb).isPure = Bool.true := by
  have _ := @natDivModSpec_isPure; have _ := @divModUnique_isPure
  have _ := @mulZeroL_cong_isPure; have _ := @addZeroL_cong_isPure
  have _ := natDiv_isPure; have _ := natMod_isPure
  prove_pure

def expBoundLin : Ob.nat ⟶ Ob.nat :=
  Protop.expBoundLin

def expBoundLinT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  expBoundLin ∘ n

def expBoundLinSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (expBoundLinT n ∘ σ) ≅ expBoundLinT (n ∘ σ) :=
  Protop.Proof.ass expBoundLin n σ

def expBoundLinCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (h : n₁ ≅ n₂) :
    expBoundLinT n₁ ≅ expBoundLinT n₂ :=
  Proof.compCongR expBoundLin h

theorem expBoundLin_isPure : expBoundLin.isPure = Bool.true :=
  Protop.expBoundLin_isPure

theorem expBoundLinT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (expBoundLinT n).isPure = Bool.true := by
  have _ := expBoundLin_isPure
  prove_pure

theorem expBoundLinSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundLinSubst σ n).isPure = Bool.true := by
  have _ := expBoundLin_isPure
  prove_pure

theorem expBoundLinCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {h : n₁ ≅ n₂}
    (hh : h.isPure = Bool.true) :
    (expBoundLinCong h).isPure = Bool.true := by
  have _ := expBoundLin_isPure
  prove_pure

private def expBoundLinUniv : Valid (natSucT (Mor.id (X := Ob.nat)) ≤ₙ natPow2T expBoundLin) := Protop.Proof.delay fun () =>
  let k : Ob.nat ⟶ Ob.nat := Mor.fst ∘ Protop.expBoundTrip
  let i : Ob.nat ⟶ Ob.nat := (Mor.fst ∘ Mor.snd) ∘ Protop.expBoundTrip
  let p : Ob.nat ⟶ Ob.nat := (Mor.snd ∘ Mor.snd) ∘ Protop.expBoundTrip
  let P : Pred Ob.nat := ((i =ₜ Mor.id) ∧ₜ (p =ₜ natPow2T k)) ∧ₜ (natSucT i ≤ₙ p)
  let z := Mor.pair (Mor.zero : Ob.top ⟶ Ob.nat) (Mor.pair (Mor.zero : Ob.top ⟶ Ob.nat) (Mor.numeral 1))
  let eqTripZ : (Protop.expBoundTrip ∘ Mor.zero) ≅ z := Protop.Proof.recZ z Protop.expBoundStep
  let eqKZ : (k ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass Mor.fst Protop.expBoundTrip Mor.zero ⟫ Proof.compCongR Mor.fst eqTripZ ⟫
    Protop.Proof.pair1 Mor.zero (Mor.pair Mor.zero (Mor.numeral 1))
  let eqIZ : (i ∘ Mor.zero) ≅ Mor.zero :=
    Protop.Proof.ass (Mor.fst ∘ Mor.snd) Protop.expBoundTrip Mor.zero ⟫ Proof.compCongR _ eqTripZ ⟫
    Protop.Proof.ass Mor.fst Mor.snd z ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫
    Protop.Proof.pair1 Mor.zero (Mor.numeral 1)
  let eqPZ : (p ∘ Mor.zero) ≅ Mor.numeral 1 :=
    Protop.Proof.ass (Mor.snd ∘ Mor.snd) Protop.expBoundTrip Mor.zero ⟫ Proof.compCongR _ eqTripZ ⟫
    Protop.Proof.ass Mor.snd Mor.snd z ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫
    Protop.Proof.pair2 Mor.zero (Mor.numeral 1)
  let eqPow0 : natPow2T (Mor.zero : Ob.top ⟶ Ob.nat) ≅ Mor.numeral 1 :=
    Proof.compCongR pow2
      (Protop.Proof.sym (Protop.Proof.rightId (Mor.zero : Ob.top ⟶ Ob.nat)) ⟫
       Proof.compCongR Mor.zero (Protop.Proof.term (Mor.id (X := Ob.top)) (Mor.bang Ob.top))) ⟫
    pow2Zero_cong ⟫
    Proof.compCongR (Mor.numeral 1) (Protop.Proof.term (Mor.bang Ob.top) (Mor.id (X := Ob.top))) ⟫
    Protop.Proof.rightId (Mor.numeral 1)
  let hZ1 : Valid ((i ∘ Mor.zero) =ₜ Mor.zero) := eqOfProof eqIZ
  let hZ2 : Valid ((p ∘ Mor.zero) =ₜ natPow2T (k ∘ Mor.zero)) :=
    eqOfProof (eqPZ ⟫ Protop.Proof.sym (Proof.compCongR pow2 eqKZ ⟫ eqPow0))
  let hZ3 : Valid (natSucT (i ∘ Mor.zero) ≤ₙ (p ∘ Mor.zero)) :=
    eqOfProof (binCong monus (Proof.compCongR Mor.suc eqIZ) eqPZ ⟫ monusSelf_cong (Mor.numeral 1))
  let eqSubZ : (P ∘ Mor.zero) ≅
      ((((i ∘ Mor.zero) =ₜ Mor.zero) ∧ₜ ((p ∘ Mor.zero) =ₜ natPow2T (k ∘ Mor.zero))) ∧ₜ
       (natSucT (i ∘ Mor.zero) ≤ₙ (p ∘ Mor.zero))) :=
    andSubst Mor.zero _ _ ⟫
    andCong
      (andSubst Mor.zero _ _ ⟫
       andCong (eqSubstMap Mor.zero i Mor.id ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.leftId Mor.zero))
         (eqSubstMap Mor.zero p (natPow2T k) ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.ass pow2 k Mor.zero)))
      (natLeSubst Mor.zero (natSucT i) p ⟫ natLeCong (Protop.Proof.ass Mor.suc i Mor.zero) (Protop.Proof.refl _))
  let h0 : Valid (P ∘ Mor.zero) :=
    validCong (Protop.Proof.sym eqSubZ) (andIntroValid (andIntroValid hZ1 hZ2) hZ3)
  let eqTripS : (Protop.expBoundTrip ∘ Mor.suc) ≅ (Protop.expBoundStep ∘ Protop.expBoundTrip) :=
    Protop.Proof.recS z Protop.expBoundStep
  let c : Ob.nat ⟶ Ob.nat := (natSucT (natSucT i)) -ₙ p
  let eqIS : (i ∘ Mor.suc) ≅ natSucT i :=
    Protop.Proof.ass (Mor.fst ∘ Mor.snd) Protop.expBoundTrip Mor.suc ⟫ Proof.compCongR _ eqTripS ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.snd) Protop.expBoundStep Protop.expBoundTrip) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.snd Protop.expBoundStep ⟫
      Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _) Protop.expBoundTrip ⟫
    Protop.Proof.ass Mor.suc (Mor.fst ∘ Mor.snd) Protop.expBoundTrip
  let eqKS : (k ∘ Mor.suc) ≅ natCondT c k (natSucT k) :=
    Protop.Proof.ass Mor.fst Protop.expBoundTrip Mor.suc ⟫ Proof.compCongR Mor.fst eqTripS ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst Protop.expBoundStep Protop.expBoundTrip) ⟫
    Proof.compCongL (Protop.Proof.pair1 _ _) Protop.expBoundTrip ⟫
    natCondSubst Protop.expBoundTrip _ _ _ ⟫
    natCondCong
      (binComp monus Protop.expBoundTrip _ _ ⟫
       binCong monus
         (Protop.Proof.ass Mor.suc _ Protop.expBoundTrip ⟫
          Proof.compCongR Mor.suc (Protop.Proof.ass Mor.suc _ Protop.expBoundTrip))
         (Protop.Proof.refl p))
      (Protop.Proof.refl k) (Protop.Proof.ass Mor.suc _ Protop.expBoundTrip)
  let eqPS : (p ∘ Mor.suc) ≅ natCondT c p (p +ₙ p) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.snd) Protop.expBoundTrip Mor.suc ⟫ Proof.compCongR _ eqTripS ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.snd) Protop.expBoundStep Protop.expBoundTrip) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd Mor.snd Protop.expBoundStep ⟫
      Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _) Protop.expBoundTrip ⟫
    natCondSubst Protop.expBoundTrip _ _ _ ⟫
    natCondCong
      (binComp monus Protop.expBoundTrip _ _ ⟫
       binCong monus
         (Protop.Proof.ass Mor.suc _ Protop.expBoundTrip ⟫
          Proof.compCongR Mor.suc (Protop.Proof.ass Mor.suc _ Protop.expBoundTrip))
         (Protop.Proof.refl p))
      (Protop.Proof.refl p) (binComp add Protop.expBoundTrip _ _)
  let hI : P ⊢ₜ (i =ₜ Mor.id) := andElim1Ctx (andElim1Ctx (entailsRefl P))
  let hP2 : P ⊢ₜ (p =ₜ natPow2T k) := andElim2Ctx (andElim1Ctx (entailsRefl P))
  let hLe : P ⊢ₜ (natSucT i ≤ₙ p) := andElim2Ctx (entailsRefl P)
  let hS1 : P ⊢ₜ ((i ∘ Mor.suc) =ₜ natSucT Mor.id) :=
    eqTrans (entailsOfValid P (eqOfProof eqIS)) (eqCong Mor.suc hI)
  let hS23 : P ⊢ₜ (((p ∘ Mor.suc) =ₜ natPow2T (k ∘ Mor.suc)) ∧ₜ (natSucT (i ∘ Mor.suc) ≤ₙ (p ∘ Mor.suc))) :=
    orElimCtx (entailsOfValid P (natLeDecidable (natSucT (natSucT i)) p))
      (let C1 := P ∧ₜ (natSucT (natSucT i) ≤ₙ p)
       let hc0 : C1 ⊢ₜ (c =ₜ natZeroT) := andElim2 _ _
       let hk : C1 ⊢ₜ ((k ∘ Mor.suc) =ₜ k) :=
         eqTrans (entailsOfValid C1 (eqOfProof eqKS))
           (eqTrans (eqCong condNat (eqPairIntro hc0 (eqReflEntails C1 _)))
             (entailsOfValid C1 (eqOfProof (condNatZero_cong k (natSucT k)))))
       let hp : C1 ⊢ₜ ((p ∘ Mor.suc) =ₜ p) :=
         eqTrans (entailsOfValid C1 (eqOfProof eqPS))
           (eqTrans (eqCong condNat (eqPairIntro hc0 (eqReflEntails C1 _)))
             (entailsOfValid C1 (eqOfProof (condNatZero_cong p (p +ₙ p)))))
       let hPow : C1 ⊢ₜ ((p ∘ Mor.suc) =ₜ natPow2T (k ∘ Mor.suc)) :=
         eqTrans hp (eqTrans (entailsTrans (andElim1 _ _) hP2) (eqCong pow2 (eqSymm hk)))
       let hBd : C1 ⊢ₜ (natSucT (i ∘ Mor.suc) ≤ₙ (p ∘ Mor.suc)) :=
         eqTrans (eqBinCong monus (eqCong Mor.suc (entailsOfValid C1 (eqOfProof eqIS))) hp)
           (andElim2 _ _)
       andIntro hPow hBd)
      (let C2 := P ∧ₜ (¬ₜ (natSucT (natSucT i) ≤ₙ p))
       let hcPos : C2 ⊢ₜ (natZeroT <ₙ c) := natZeroLtOfNeZero (andElim2 _ _)
       let hcSuc : C2 ⊢ₜ (natSucT (natPredT c) =ₜ c) := natPosToSucPred hcPos
       let hk : C2 ⊢ₜ ((k ∘ Mor.suc) =ₜ natSucT k) :=
         eqTrans (entailsOfValid C2 (eqOfProof eqKS))
           (eqTrans (eqCong condNat (eqPairIntro (eqSymm hcSuc) (eqReflEntails C2 _)))
             (entailsOfValid C2 (eqOfProof (condNatSuc_cong (natPredT c) k (natSucT k)))))
       let hp : C2 ⊢ₜ ((p ∘ Mor.suc) =ₜ (p +ₙ p)) :=
         eqTrans (entailsOfValid C2 (eqOfProof eqPS))
           (eqTrans (eqCong condNat (eqPairIntro (eqSymm hcSuc) (eqReflEntails C2 _)))
             (entailsOfValid C2 (eqOfProof (condNatSuc_cong (natPredT c) p (p +ₙ p)))))
       let hPow : C2 ⊢ₜ ((p ∘ Mor.suc) =ₜ natPow2T (k ∘ Mor.suc)) :=
         eqTrans hp
           (eqTrans (eqBinCong add (entailsTrans (andElim1 _ _) hP2) (entailsTrans (andElim1 _ _) hP2))
             (eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym (pow2Suc_cong k))))
               (eqCong pow2 (eqSymm hk))))
       let h1LeSuc : C2 ⊢ₜ (natNumT 1 ≤ₙ natSucT i) :=
         entailsCong (Protop.Proof.refl C2)
           (natLeCong (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Ob.nat))) (Protop.Proof.refl _))
           (natZeroLtSuc C2 i)
       let h1LeP : C2 ⊢ₜ (natNumT 1 ≤ₙ p) := natLeTrans h1LeSuc (entailsTrans (andElim1 _ _) hLe)
       let hSucILeSucP : C2 ⊢ₜ (natSucT (natSucT i) ≤ₙ natSucT p) :=
         eqTrans (entailsOfValid C2 (eqOfProof (monusSucSuc_cong (natSucT i) p)))
           (entailsTrans (andElim1 _ _) hLe)
       let eqSucPAdd : natSucT p ≅ (p +ₙ natNumT 1) :=
         natPoly1 p (.suc (.atom 0)) (.add (.atom 0) (.num 1))
       let hSucPLe2P : C2 ⊢ₜ (natSucT p ≤ₙ (p +ₙ p)) :=
         predCong (natLeCong (Protop.Proof.sym eqSucPAdd) (Protop.Proof.refl _))
           (natAddLeMono (natLeRefl C2 p) h1LeP)
       let hBd : C2 ⊢ₜ (natSucT (i ∘ Mor.suc) ≤ₙ (p ∘ Mor.suc)) :=
         eqTrans (eqBinCong monus (eqCong Mor.suc (entailsOfValid C2 (eqOfProof eqIS))) hp)
           (natLeTrans hSucILeSucP hSucPLe2P)
       andIntro hPow hBd)
  let eqSubS : (P ∘ Mor.suc) ≅
      ((((i ∘ Mor.suc) =ₜ natSucT Mor.id) ∧ₜ ((p ∘ Mor.suc) =ₜ natPow2T (k ∘ Mor.suc))) ∧ₜ
       (natSucT (i ∘ Mor.suc) ≤ₙ (p ∘ Mor.suc))) :=
    andSubst Mor.suc _ _ ⟫
    andCong
      (andSubst Mor.suc _ _ ⟫
       andCong (eqSubstMap Mor.suc i Mor.id ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)))
         (eqSubstMap Mor.suc p (natPow2T k) ⟫ eqCongTerm (Protop.Proof.refl _) (Protop.Proof.ass pow2 k Mor.suc)))
      (natLeSubst Mor.suc (natSucT i) p ⟫ natLeCong (Protop.Proof.ass Mor.suc i Mor.suc) (Protop.Proof.refl _))
  let hS : P ⊢ₜ (P ∘ Mor.suc) :=
    entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqSubS) (andIntro (andIntro hS1 (andElim1Ctx hS23)) (andElim2Ctx hS23))
  let hPValid := natIndClosed h0 hS
  let hP : (tt (Γ := Ob.nat)) ⊢ₜ (((i =ₜ Mor.id) ∧ₜ (p =ₜ natPow2T k)) ∧ₜ (natSucT i ≤ₙ p)) :=
    entailsOfValid (tt (Γ := Ob.nat)) hPValid
  let hI0 := andElim1Ctx (andElim1Ctx hP)
  let hP0 := andElim2Ctx (andElim1Ctx hP)
  let hLe0 := andElim2Ctx hP
  validOfTtEntails (eqTrans (eqBinCong monus (eqCong Mor.suc (eqSymm hI0)) (eqSymm hP0)) hLe0)

private theorem expBoundLinUniv_isPure : expBoundLinUniv.isPure = Bool.true := by
  have _ := Protop.expBoundTrip_isPure; have _ := Protop.expBoundStep_isPure
  have _ := condNat_isPure; have _ := pow2_isPure
  have _ := @natCondSubst_isPure; have _ := @natCondCong_isPure
  have _ := @natZeroLtOfNeZero_isPure; have _ := @natIndClosed_isPure
  have _ := @natLeDecidable_isPure; have _ := @natLeAntisym_isPure; have _ := @natLeTrans_isPure
  have _ := @natLeRefl_isPure; have _ := @natAddLeMono_isPure; have _ := @natZeroLtSuc_isPure
  have _ := @natPosToSucPred_isPure; have _ := @monusSucSuc_cong_isPure
  have _ := @condNatZero_cong_isPure; have _ := @condNatSuc_cong_isPure
  have _ := @pow2Zero_cong_isPure; have _ := @pow2Suc_cong_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := @validOfTtEntails_isPure; have _ := @natPoly1_isPure
  prove_pure

def expBoundLinSpec {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (natSucT n ≤ₙ natPow2T (expBoundLinT n)) :=
  natEqEraseDelay fun () =>
    let eqP : ((natSucT (Mor.id (X := Ob.nat)) ≤ₙ natPow2T expBoundLin) ∘ n) ≅
        (natSucT n ≤ₙ natPow2T (expBoundLinT n)) :=
      natLeSubst n (natSucT Mor.id) (natPow2T expBoundLin) ⟫
      natLeCong (Protop.Proof.ass Mor.suc Mor.id n ⟫ Proof.compCongR Mor.suc (Protop.Proof.leftId n))
        (Protop.Proof.ass pow2 expBoundLin n)
    entailsOfValid θ (validCong eqP (validSubst n expBoundLinUniv))

def expBoundLinGe {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natPow2T (expBoundLinT n)) :=
  natLeTrans (natLeSelfSuc θ n) (expBoundLinSpec θ n)

theorem expBoundLinSpec_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundLinSpec θ n).isPure = Bool.true := by
  have _ := expBoundLinUniv_isPure; have _ := expBoundLin_isPure; have _ := pow2_isPure
  have _ := @natEqEraseDelay_isPure
  prove_pure

theorem expBoundLinGe_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundLinGe θ n).isPure = Bool.true := by
  have _ := @expBoundLinSpec_isPure; have _ := @natLeSelfSuc_isPure; have _ := @natLeTrans_isPure
  prove_pure

def expBound : Ob.nat ⟶ Ob.nat :=
  Protop.expBoundLin

def expBoundT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  expBoundLinT n

def expBoundSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (expBoundT n ∘ σ) ≅ expBoundT (n ∘ σ) :=
  expBoundLinSubst σ n

def expBoundCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (h : n₁ ≅ n₂) :
    expBoundT n₁ ≅ expBoundT n₂ :=
  expBoundLinCong h

theorem expBound_isPure : expBound.isPure = Bool.true :=
  Protop.expBoundLin_isPure

theorem expBoundT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (expBoundT n).isPure = Bool.true :=
  expBoundLinT_isPure hn

theorem expBoundSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundSubst σ n).isPure = Bool.true :=
  expBoundLinSubst_isPure hσ hn

theorem expBoundCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {h : n₁ ≅ n₂}
    (hh : h.isPure = Bool.true) :
    (expBoundCong h).isPure = Bool.true :=
  expBoundLinCong_isPure hh

def expBoundSpec {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (natSucT n ≤ₙ natPow2T (expBoundT n)) :=
  expBoundLinSpec θ n

def expBoundGe {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natPow2T (expBoundT n)) :=
  expBoundLinGe θ n

theorem expBoundSpec_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundSpec θ n).isPure = Bool.true :=
  expBoundLinSpec_isPure hθ hn

theorem expBoundGe_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundGe θ n).isPure = Bool.true :=
  expBoundLinGe_isPure hθ hn

-- Floor function ratFloorNat : ℚₜ ⟶ Ob.nat
private def ratFloorNatRaw : ratRaw ⟶ Ob.nat := Mor.delayOther (fun () =>
  natDivT (intPosGapT Mor.fst) (natSucT Mor.snd))
  (by dsimp only [natDivT, Protop.natDiv]; exact Mor.comp_comp_shape_other _ _ _)

private theorem ratFloorNatRaw_isPure : ratFloorNatRaw.isPure = Bool.true := by
  have _ := intPosGap_isPure; have _ := natDiv_isPure
  prove_pure

private def ratFloorNatResp :
    ratRel ⊢ₜ ((ratFloorNatRaw ∘ Mor.fst) =ₜ (ratFloorNatRaw ∘ Mor.snd)) := Protop.Proof.delay fun () =>
  let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst
  let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
  let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x; let b₁ := natSucT d₁'
  let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y; let b₂ := natSucT d₂'
  let hSub1 : (ratFloorNatRaw ∘ x) ≅ natDivT (intPosGapT n₁) b₁ :=
    binComp natDiv x (intPosGapT Mor.fst) (natSucT Mor.snd) ⟫
    binCong natDiv (Protop.Proof.ass intPosGap Mor.fst x) (Protop.Proof.ass Mor.suc Mor.snd x)
  let hSub2 : (ratFloorNatRaw ∘ y) ≅ natDivT (intPosGapT n₂) b₂ :=
    binComp natDiv y (intPosGapT Mor.fst) (natSucT Mor.snd) ⟫
    binCong natDiv (Protop.Proof.ass intPosGap Mor.fst y) (Protop.Proof.ass Mor.suc Mor.snd y)
  let hRel : ratRel ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) := entailsRefl ratRel
  let hMain : ratRel ⊢ₜ (natDivT (intPosGapT n₁) b₁ =ₜ natDivT (intPosGapT n₂) b₂) :=
    orElimCtx (entailsOfValid ratRel (intLeTotality intZeroT n₁))
      (let C1 := ratRel ∧ₜ (intZeroT ≤ᵢ n₁)
       let hN2NN : C1 ⊢ₜ (intZeroT ≤ᵢ n₂) :=
         orElimCtx (entailsOfValid C1 (intLeDecidable intZeroT n₂)) (andElim2 _ _)
           (let C1b := C1 ∧ₜ (¬ₜ (intZeroT ≤ᵢ n₂))
            let hProdNN : C1b ⊢ₜ (intZeroT ≤ᵢ (n₁ *ᵢ ratDen d₂')) :=
              intMulNonneg (entailsTrans (andElim1 _ _) (andElim2 _ _)) (intLeOfLt (ratDenPos C1b d₂'))
            let hProdNeg : C1b ⊢ₜ ((n₂ *ᵢ ratDen d₁') <ᵢ intZeroT) :=
              intMulNegPosLt (intNotLeToLt (andElim2 _ _)) (ratDenPos C1b d₁')
            let hRelB := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
            ffElimCtx (intLtIrrefl (intLtOfLeOfLt hProdNN (predEqCongL intLtOp (eqSymm hRelB) intZeroT hProdNeg))) (intZeroT ≤ᵢ n₂))
       let sp1 := intNonnegToNat (andElim2 _ _)
       let sp2 := intNonnegToNat hN2NN
       let p₁ := intPosGapT n₁; let p₂ := intPosGapT n₂
       let hProdInt : C1 ⊢ₜ (intOfNat (p₁ *ₙ b₂) =ₜ intOfNat (p₂ *ₙ b₁)) :=
         eqTrans (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (intOfNatMul_cong p₁ b₂))))
           (eqTrans (eqBinCong intMul (andElim1Ctx sp1) (eqReflEntails C1 (ratDen d₂')))
             (eqTrans (entailsTrans (andElim1 _ _) hRel)
               (eqTrans (eqBinCong intMul (eqSymm (andElim1Ctx sp2)) (eqReflEntails C1 (ratDen d₁')))
                 (entailsOfValid C1 (eqOfProof (intOfNatMul_cong p₂ b₁))))))
       let hProdNat : C1 ⊢ₜ ((p₁ *ₙ b₂) =ₜ (p₂ *ₙ b₁)) := intOfNatInj hProdInt
       let hDm1 := natDivModSpec p₁ b₁ (natZeroLtSuc C1 d₁')
       let hDm2 := natDivModSpec p₂ b₂ (natZeroLtSuc C1 d₂')
       let q₁ := natDivT p₁ b₁; let r₁ := natModT p₁ b₁
       let q₂ := natDivT p₂ b₂; let r₂ := natModT p₂ b₂
       let hEq1 : C1 ⊢ₜ ((p₁ *ₙ b₂) =ₜ ((q₁ *ₙ (b₁ *ₙ b₂)) +ₙ (r₁ *ₙ b₂))) :=
         eqTrans (eqBinCong mul (andElim1Ctx hDm1) (eqReflEntails C1 b₂))
           (entailsOfValid C1 (eqOfProof (natPoly4 q₁ b₁ r₁ b₂
             (.mul (.add (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
             (.add (.mul (.atom 0) (.mul (.atom 1) (.atom 3))) (.mul (.atom 2) (.atom 3))))))
       let hEq2 : C1 ⊢ₜ ((p₂ *ₙ b₁) =ₜ ((q₂ *ₙ (b₁ *ₙ b₂)) +ₙ (r₂ *ₙ b₁))) :=
         eqTrans (eqBinCong mul (andElim1Ctx hDm2) (eqReflEntails C1 b₁))
           (entailsOfValid C1 (eqOfProof (natPoly4 q₂ b₂ r₂ b₁
             (.mul (.add (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
             (.add (.mul (.atom 0) (.mul (.atom 3) (.atom 1))) (.mul (.atom 2) (.atom 3))))))
       let hr1Lt : C1 ⊢ₜ ((r₁ *ₙ b₂) <ₙ (b₁ *ₙ b₂)) :=
         natMulLtMono (andElim2Ctx hDm1) (natZeroLtSuc C1 d₂')
       let hr2Lt : C1 ⊢ₜ ((r₂ *ₙ b₁) <ₙ (b₁ *ₙ b₂)) :=
         predCong (natLtCong (Protop.Proof.refl (r₂ *ₙ b₁)) (mulComm_cong b₂ b₁))
           (natMulLtMono (andElim2Ctx hDm2) (natZeroLtSuc C1 d₁'))
       let hDecomp : C1 ⊢ₜ (((q₁ *ₙ (b₁ *ₙ b₂)) +ₙ (r₁ *ₙ b₂)) =ₜ ((q₂ *ₙ (b₁ *ₙ b₂)) +ₙ (r₂ *ₙ b₁))) :=
         eqTrans (eqSymm hEq1) (eqTrans hProdNat hEq2)
       andElim1Ctx (divModUnique hDecomp hr1Lt hr2Lt))
      (let C2 := ratRel ∧ₜ (n₁ ≤ᵢ intZeroT)
       let hN2NP : C2 ⊢ₜ (n₂ ≤ᵢ intZeroT) :=
         orElimCtx (entailsOfValid C2 (intLeDecidable n₂ intZeroT)) (andElim2 _ _)
           (let C2b := C2 ∧ₜ (¬ₜ (n₂ ≤ᵢ intZeroT))
            let hProdNP : C2b ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ intZeroT) :=
              intMulNegPosLe (entailsTrans (andElim1 _ _) (andElim2 _ _)) (intLeOfLt (ratDenPos C2b d₂'))
            let hProdPos : C2b ⊢ₜ (intZeroT <ᵢ (n₂ *ᵢ ratDen d₁')) :=
              intMulPos (intNotLeToLt (andElim2 _ _)) (ratDenPos C2b d₁')
            let hRelB := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
            ffElimCtx (intLtIrrefl (intLtOfLtOfLe (predEqCongR intLtOp intZeroT (eqSymm hRelB) hProdPos) hProdNP)) (n₂ ≤ᵢ intZeroT))
       let sp1 := intNonposToNegGap (andElim2 _ _)
       let sp2 := intNonposToNegGap hN2NP
       let hQ1 : C2 ⊢ₜ (natDivT (intPosGapT n₁) b₁ =ₜ natZeroT) :=
         eqTrans (eqBinCong natDiv (andElim2Ctx sp1) (eqReflEntails C2 b₁)) (natDivZeroL (natZeroLtSuc C2 d₁'))
       let hQ2 : C2 ⊢ₜ (natDivT (intPosGapT n₂) b₂ =ₜ natZeroT) :=
         eqTrans (eqBinCong natDiv (andElim2Ctx sp2) (eqReflEntails C2 b₂)) (natDivZeroL (natZeroLtSuc C2 d₂'))
       eqTrans hQ1 (eqSymm hQ2))
  entailsCong (Protop.Proof.refl ratRel) (eqCongTerm (Protop.Proof.sym hSub1) (Protop.Proof.sym hSub2)) hMain

private theorem ratFloorNatResp_isPure : ratFloorNatResp.isPure = Bool.true := by
  have _ := ratFloorNatRaw_isPure; have _ := ratRel_isPure; have _ := intPosGap_isPure
  have _ := natDiv_isPure; have _ := natMod_isPure; have _ := intOfNatMor_isPure
  have _ := @ratDenPos_isPure; have _ := @intLeTotality_isPure; have _ := @intLeDecidable_isPure
  have _ := @intNotLeToLt_isPure; have _ := @intLeOfLt_isPure; have _ := @intLtIrrefl_isPure
  have _ := @intLtOfLeOfLt_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intMulNonneg_isPure; have _ := @intMulPos_isPure; have _ := @intMulNegPosLe_isPure
  have _ := @intMulNegPosLt_isPure; have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure
  have _ := @intOfNatMul_cong_isPure; have _ := @intOfNatInj_isPure
  have _ := @natDivModSpec_isPure; have _ := @natDivZeroL_isPure; have _ := @divModUnique_isPure
  have _ := @natMulLtMono_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natPoly4_isPure
  have _ := @mulComm_cong_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @predEqCongR_isPure
  prove_pure

def ratFloorNat : ℚₜ ⟶ Ob.nat := Mor.delayOther (fun () =>
  quotLift ratEquiv ratFloorNatRaw ratFloorNatResp)
  (quotLift_shape _ _ _)

def ratFloorNatT {Γ : Ob} (q : Γ ⟶ ℚₜ) : Γ ⟶ Ob.nat :=
  ratFloorNat ∘ q

def ratFloorNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (q : Γ ⟶ ℚₜ) :
    (ratFloorNatT q ∘ σ) ≅ ratFloorNatT (q ∘ σ) :=
  Protop.Proof.ass ratFloorNat q σ

def ratFloorNatCong {Γ : Ob} {q₁ q₂ : Γ ⟶ ℚₜ} (h : q₁ ≅ q₂) :
    ratFloorNatT q₁ ≅ ratFloorNatT q₂ :=
  Proof.compCongR ratFloorNat h

private def ratFloorNatBeta : (ratFloorNat ∘ ratProj) ≅ ratFloorNatRaw :=
  Protop.Proof.delay fun () => quotBeta ratEquiv ratFloorNatRaw ratFloorNatResp

private theorem ratFloorNatBeta_isPure : ratFloorNatBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratFloorNatRaw_isPure
  have _ := ratFloorNatResp_isPure; have _ := @quotBeta_isPure
  prove_pure

def ratFloorNatPair_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    ratFloorNatT (ratPair n d') ≅ natDivT (intPosGapT n) (natSucT d') :=
  Protop.Proof.sym (Protop.Proof.ass ratFloorNat ratProj (Mor.pair n d')) ⟫
  Proof.compCongL ratFloorNatBeta (Mor.pair n d') ⟫
  binComp natDiv (Mor.pair n d') (intPosGapT Mor.fst) (natSucT Mor.snd) ⟫
  binCong natDiv
    (Protop.Proof.ass intPosGap Mor.fst (Mor.pair n d') ⟫ Proof.compCongR intPosGap (Protop.Proof.pair1 n d'))
    (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair n d') ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 n d'))

theorem ratFloorNat_isPure : ratFloorNat.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratFloorNatRaw_isPure
  have _ := ratFloorNatResp_isPure; have _ := @quotLift_isPure
  prove_pure

theorem ratFloorNatT_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (ratFloorNatT q).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; prove_pure

theorem ratFloorNatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {q : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (ratFloorNatSubst σ q).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; prove_pure

theorem ratFloorNatCong_isPure {Γ : Ob} {q₁ q₂ : Γ ⟶ ℚₜ} {h : q₁ ≅ q₂}
    (hh : h.isPure = Bool.true) :
    (ratFloorNatCong h).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; prove_pure

theorem ratFloorNatPair_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratFloorNatPair_cong n d').isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratFloorNatRaw_isPure
  have _ := ratFloorNatResp_isPure; have _ := intPosGap_isPure; have _ := natDiv_isPure
  have _ := ratFloorNatBeta_isPure
  prove_pure

private def ratFloorNatNonposZeroUniv :
    ((Mor.id (X := ℚₜ)) ≤ᵣ ratZeroT) ⊢ₜ (ratFloorNat =ₜ natZeroT) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let eqAnt : ((Mor.id ≤ᵣ ratZeroT) ∘ ratProj) ≅ (n ≤ᵢ intZeroT) :=
    ratLeSubst ratProj Mor.id ratZeroT ⟫
    ratLeCong (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) (ratZeroSubst ratProj ⟫ ratZeroPair_cong) ⟫
    ratLePair_cong n d' intZeroT natZeroT ⟫
    intLeCong (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n) (intMulZeroL_cong _)
  let eqCon : ((ratFloorNat =ₜ natZeroT) ∘ ratProj) ≅ (natDivT (intPosGapT n) (natSucT d') =ₜ natZeroT) :=
    eqSubstMap ratProj ratFloorNat natZeroT ⟫
    eqCongTerm (Proof.compCongR ratFloorNat ratProjIdPairCong ⟫ ratFloorNatPair_cong n d') (natZeroSubst ratProj)
  let hRaw : (n ≤ᵢ intZeroT) ⊢ₜ (natDivT (intPosGapT n) (natSucT d') =ₜ natZeroT) :=
    let sp := intNonposToNegGap (entailsRefl (n ≤ᵢ intZeroT))
    eqTrans (eqBinCong natDiv (andElim2Ctx sp) (eqReflEntails _ (natSucT d'))) (natDivZeroL (natZeroLtSuc _ d'))
  entailsOfImpValid (quotInd ratEquiv _
    (validCong (Protop.Proof.sym (impSubst ratProj _ _ ⟫ impCong eqAnt eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

def ratFloorNatNonposZero {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (q ≤ᵣ ratZeroT)) : θ ⊢ₜ (ratFloorNatT q =ₜ natZeroT) :=
  let eqAnt := ratLeSubst q Mor.id ratZeroT ⟫ ratLeCong (Protop.Proof.leftId q) (ratZeroSubst q)
  let eqCon := eqSubstMap q ratFloorNat natZeroT ⟫ eqCongTerm (Protop.Proof.refl _) (natZeroSubst q)
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst q ratFloorNatNonposZeroUniv))

private theorem ratFloorNatNonposZeroUniv_isPure : ratFloorNatNonposZeroUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratFloorNat_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratProjIdPairCong_isPure
  have _ := @ratZeroSubst_isPure; have _ := @ratZeroPair_cong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := @ratFloorNatPair_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @intNonposToNegGap_isPure; have _ := @natDivZeroL_isPure; have _ := @natZeroLtSuc_isPure
  have _ := @quotInd_isPure; have _ := intPosGap_isPure; have _ := natDiv_isPure
  prove_pure

theorem ratFloorNatNonposZero_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (q ≤ᵣ ratZeroT)} (hh : h.isPure = Bool.true) :
    (ratFloorNatNonposZero h).isPure = Bool.true := by
  have _ := ratFloorNatNonposZeroUniv_isPure; have _ := ratFloorNat_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  prove_pure

private def ratFloorNatSpecUniv :
    (ratZeroT ≤ᵣ (Mor.id (X := ℚₜ))) ⊢ₜ
      ((ratOfNat ratFloorNat ≤ᵣ Mor.id) ∧ₜ (Mor.id <ᵣ ratOfNat (natSucT ratFloorNat))) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let kRaw := natDivT (intPosGapT n) (natSucT d')
  let eqAnt : ((ratZeroT ≤ᵣ Mor.id) ∘ ratProj) ≅ (intZeroT ≤ᵢ n) :=
    ratLeSubst ratProj ratZeroT Mor.id ⟫
    ratLeCong (ratZeroSubst ratProj ⟫ ratZeroPair_cong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
    ratLePair_cong intZeroT natZeroT n d' ⟫
    intLeCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)
  let eqFl := Proof.compCongR ratFloorNat ratProjIdPairCong ⟫ ratFloorNatPair_cong n d'
  let eqCon : (((ratOfNat ratFloorNat ≤ᵣ Mor.id) ∧ₜ (Mor.id <ᵣ ratOfNat (natSucT ratFloorNat))) ∘ ratProj) ≅
      ((ratOfNat kRaw ≤ᵣ ratPair n d') ∧ₜ (ratPair n d' <ᵣ ratOfNat (natSucT kRaw))) :=
    andSubst ratProj _ _ ⟫
    andCong
      (ratLeSubst ratProj (ratOfNat ratFloorNat) Mor.id ⟫
       ratLeCong (ratOfNatSubst ratProj ratFloorNat ⟫ Proof.compCongR ratOfNatMor eqFl)
         (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong))
      (ratLtSubst ratProj Mor.id (ratOfNat (natSucT ratFloorNat)) ⟫
       ratLtCong (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong)
         (ratOfNatSubst ratProj (natSucT ratFloorNat) ⟫
          Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.suc ratFloorNat ratProj ⟫ Proof.compCongR Mor.suc eqFl)))
  let hRaw : (intZeroT ≤ᵢ n) ⊢ₜ
      ((ratOfNat kRaw ≤ᵣ ratPair n d') ∧ₜ (ratPair n d' <ᵣ ratOfNat (natSucT kRaw))) :=
    let C := intZeroT ≤ᵢ n
    let p := intPosGapT n; let b := natSucT d'; let r := natModT p b
    let sp := intNonnegToNat (entailsRefl C)
    let hDm := natDivModSpec p b (natZeroLtSuc C d')
    let hKLe : C ⊢ₜ ((kRaw *ₙ b) ≤ₙ p) := natLeOfAdd (kRaw *ₙ b) p r (eqSymm (andElim1Ctx hDm))
    let h1 : C ⊢ₜ (ratOfNat kRaw ≤ᵣ ratPair n d') :=
      let hInt : C ⊢ₜ ((intOfNat kRaw *ᵢ ratDen d') ≤ᵢ (n *ᵢ ratDen (natZeroT (Γ := ratRaw)))) :=
        predCong
          (intLeCong (Protop.Proof.sym (intOfNatMul_cong kRaw b))
            (Protop.Proof.sym (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)))
          (predEqCongR intLeOp (intOfNat (kRaw *ₙ b)) (andElim1Ctx sp)
             (iffValidBwd (intOfNatLeIff (kRaw *ₙ b) p) hKLe))
      predCong (Protop.Proof.sym (ratLeCong (ratOfNatPair_cong kRaw) (Protop.Proof.refl _) ⟫
          ratLePair_cong (intOfNat kRaw) natZeroT n d')) hInt
    let hAddLt : C ⊢ₜ (p <ₙ ((kRaw *ₙ b) +ₙ b)) :=
      eqTrans (eqBinCong monus (eqCong Mor.suc (andElim1Ctx hDm)) (eqReflEntails C ((kRaw *ₙ b) +ₙ b)))
        (natAddLtMonoR (natLeRefl C (kRaw *ₙ b)) (andElim2Ctx hDm))
    let eqSucMul : ((kRaw *ₙ b) +ₙ b) ≅ (natSucT kRaw *ₙ b) :=
      natPoly2 kRaw b (.add (.mul (.atom 0) (.atom 1)) (.atom 1)) (.mul (.suc (.atom 0)) (.atom 1))
    let hPLt : C ⊢ₜ (p <ₙ (natSucT kRaw *ₙ b)) :=
      predCong (natLtCong (Protop.Proof.refl p) eqSucMul) hAddLt
    let h2 : C ⊢ₜ (ratPair n d' <ᵣ ratOfNat (natSucT kRaw)) :=
      let hInt : C ⊢ₜ ((n *ᵢ ratDen (natZeroT (Γ := ratRaw))) <ᵢ (intOfNat (natSucT kRaw) *ᵢ ratDen d')) :=
        predCong
          (intLtCong
            (Protop.Proof.sym (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n))
            (Protop.Proof.sym (intOfNatMul_cong (natSucT kRaw) b)))
          (predEqCongL intLtOp (andElim1Ctx sp) (intOfNat (natSucT kRaw *ₙ b))
            (iffValidBwd (intOfNatLtIff p (natSucT kRaw *ₙ b)) hPLt))
      predCong (Protop.Proof.sym (ratLtCong (Protop.Proof.refl _) (ratOfNatPair_cong (natSucT kRaw)) ⟫
          ratLtPair_cong n d' (intOfNat (natSucT kRaw)) natZeroT)) hInt
    andIntro h1 h2
  entailsOfImpValid (quotInd ratEquiv _
    (validCong (Protop.Proof.sym (impSubst ratProj _ _ ⟫ impCong eqAnt eqCon)) (impIntroValid hRaw))))
  (by dsimp only; exact entailsOfImpValid_extEq _)

private theorem ratFloorNatSpecUniv_isPure : ratFloorNatSpecUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratFloorNat_isPure
  have _ := ratOfNatMor_isPure; have _ := intOfNatMor_isPure; have _ := intPosGap_isPure
  have _ := natDiv_isPure; have _ := natMod_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := ratProjIdPairCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := @ratZeroPair_cong_isPure; have _ := @ratLePair_cong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := @ratFloorNatPair_cong_isPure; have _ := @ratOfNatSubst_isPure
  have _ := @ratOfNatPair_cong_isPure; have _ := @intNonnegToNat_isPure; have _ := @natDivModSpec_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @natLeOfAdd_isPure; have _ := @intOfNatMul_cong_isPure
  have _ := @intOfNatLeIff_isPure; have _ := @intOfNatLtIff_isPure; have _ := @natAddLtMonoR_isPure
  have _ := @natLeRefl_isPure; have _ := @natPoly2_isPure; have _ := @predCong_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @iffValidBwd_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @quotInd_isPure
  prove_pure

def ratFloorNatSpec {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT ≤ᵣ q)) :
    θ ⊢ₜ ((ratOfNat (ratFloorNatT q) ≤ᵣ q) ∧ₜ (q <ᵣ ratOfNat (natSucT (ratFloorNatT q)))) :=
  let eqAnt := ratLeSubst q ratZeroT Mor.id ⟫ ratLeCong (ratZeroSubst q) (Protop.Proof.leftId q)
  let eqCon := andSubst q _ _ ⟫
    andCong
      (ratLeSubst q (ratOfNat ratFloorNat) Mor.id ⟫
       ratLeCong (ratOfNatSubst q ratFloorNat) (Protop.Proof.leftId q))
      (ratLtSubst q Mor.id (ratOfNat (natSucT ratFloorNat)) ⟫
       ratLtCong (Protop.Proof.leftId q)
         (ratOfNatSubst q (natSucT ratFloorNat) ⟫
          Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.suc ratFloorNat q)))
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst q ratFloorNatSpecUniv))

def ratFloorNatUnique {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    (h1 : θ ⊢ₜ (ratOfNat k ≤ᵣ q)) (h2 : θ ⊢ₜ (q <ᵣ ratOfNat (natSucT k))) :
    θ ⊢ₜ (k =ₜ ratFloorNatT q) :=
  natEqEraseDelay fun () =>
    let hNN : θ ⊢ₜ (ratZeroT ≤ᵣ q) := ratLeTrans (ratOfNatNonneg θ k) h1
    let hSp := ratFloorNatSpec hNN
    let hLt1 : θ ⊢ₜ (ratOfNat k <ᵣ ratOfNat (natSucT (ratFloorNatT q))) :=
      ratLtOfLeOfLt h1 (andElim2Ctx hSp)
    let hLt2 : θ ⊢ₜ (ratOfNat (ratFloorNatT q) <ᵣ ratOfNat (natSucT k)) :=
      ratLtOfLeOfLt (andElim1Ctx hSp) h2
    let hKLe : θ ⊢ₜ (k ≤ₙ ratFloorNatT q) :=
      predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.refl _))
        (eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusSucSuc_cong k (ratFloorNatT q)))))
          (iffValidFwd (ratOfNatLtIff k (natSucT (ratFloorNatT q))) hLt1))
    let hFLe : θ ⊢ₜ (ratFloorNatT q ≤ₙ k) :=
      eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusSucSuc_cong (ratFloorNatT q) k))))
        (iffValidFwd (ratOfNatLtIff (ratFloorNatT q) (natSucT k)) hLt2)
    natLeAntisym hKLe hFLe

theorem ratFloorNatSpec_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (ratZeroT ≤ᵣ q)} (hh : h.isPure = Bool.true) :
    (ratFloorNatSpec h).isPure = Bool.true := by
  have _ := ratFloorNatSpecUniv_isPure; have _ := ratFloorNat_isPure
  have _ := ratOfNatMor_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure; have _ := @ratOfNatSubst_isPure
  prove_pure

theorem ratFloorNatUnique_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    {h1 : θ ⊢ₜ (ratOfNat k ≤ᵣ q)} {h2 : θ ⊢ₜ (q <ᵣ ratOfNat (natSucT k))}
    (hh1 : h1.isPure = Bool.true) (hh2 : h2.isPure = Bool.true) :
    (ratFloorNatUnique h1 h2).isPure = Bool.true := by
  have _ := @ratFloorNatSpec_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratOfNatLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @monusSucSuc_cong_isPure; have _ := @natLeAntisym_isPure; have _ := @predCong_isPure
  have _ := @natEqEraseDelay_isPure
  have _ := ratFloorNat_isPure; have _ := ratOfNatMor_isPure
  prove_pure

-- Dyadic rationals and ratPow2Inv : Ob.nat ⟶ ℚₜ
def ratPow2Inv : Ob.nat ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratPair intOneT (natPredT pow2))
  (by dsimp only [ratPair]; exact Mor.comp_shape_other _ _ ratProj_shape)

def ratPow2InvT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratPow2Inv ∘ n

def ratPow2InvSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (ratPow2InvT n ∘ σ) ≅ ratPow2InvT (n ∘ σ) :=
  Protop.Proof.ass ratPow2Inv n σ

def ratPow2InvCong {Γ : Ob} {m n : Γ ⟶ Ob.nat} (h : m ≅ n) :
    ratPow2InvT m ≅ ratPow2InvT n :=
  Proof.compCongR ratPow2Inv h

def ratPow2InvPair_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    ratPow2InvT n ≅ ratPair intOneT (natPredT (natPow2T n)) :=
  ratPairComp n intOneT (natPredT pow2) ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairCong (intOneSubst n) (Protop.Proof.ass predRaw pow2 n))

theorem ratPow2Inv_isPure : ratPow2Inv.isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := intOneUniv_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  prove_pure

theorem ratPow2InvT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratPow2InvT n).isPure = Bool.true := by
  have _ := ratPow2Inv_isPure; prove_pure

theorem ratPow2InvSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratPow2InvSubst σ n).isPure = Bool.true := by
  have _ := ratPow2Inv_isPure; prove_pure

theorem ratPow2InvCong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat} {h : m ≅ n}
    (hh : h.isPure = Bool.true) :
    (ratPow2InvCong h).isPure = Bool.true := by
  have _ := ratPow2Inv_isPure; prove_pure

theorem ratPow2InvPair_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratPow2InvPair_cong n).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := intOneUniv_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := @ratPairComp_isPure; have _ := @intOneSubst_isPure
  prove_pure

def ratPow2InvZero_cong {Γ : Ob} : ratPow2InvT (natZeroT (Γ := Γ)) ≅ ratOneT :=
  ratPow2InvPair_cong natZeroT ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairCong (Protop.Proof.refl intOneT)
      (Proof.compCongR predRaw (pow2Zero_cong ⟫ Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)) ⟫
       predSuc_cong natZeroT)) ⟫
  Protop.Proof.sym ratOnePair_cong

private def ratPow2InvPosUniv : Valid (ratZeroT (Γ := Ob.nat) <ᵣ ratPow2InvT Mor.id) := Protop.Proof.delayFalse (fun () =>
  let n := Mor.id (X := Ob.nat)
  let d' := natPredT (natPow2T n)
  let eqP : (intZeroT <ᵢ intOneT) ≅ (ratZeroT (Γ := Ob.nat) <ᵣ ratPow2InvT n) :=
    intLtCong (Protop.Proof.sym (intMulZeroL_cong (ratDen d')))
      (Protop.Proof.sym (binCong intMul (Protop.Proof.refl intOneT) ratDenZero_cong ⟫ intMulOneR_cong intOneT)) ⟫
    Protop.Proof.sym (ratLtCong ratZeroPair_cong (ratPow2InvPair_cong n) ⟫
      ratLtPair_cong intZeroT natZeroT intOneT d')
  validOfTtEntails (predCong eqP (intZeroLtOne (tt (Γ := Ob.nat)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (predCong_extEq _ _ (intZeroLtOne_extEq _)))

def ratPow2InvPos {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratZeroT <ᵣ ratPow2InvT n) :=
  let eqSub : ((ratZeroT (Γ := Ob.nat) <ᵣ ratPow2InvT Mor.id) ∘ n) ≅ (ratZeroT <ᵣ ratPow2InvT n) :=
    ratLtSubst n ratZeroT (ratPow2InvT (Mor.id (X := Ob.nat))) ⟫
    ratLtCong (ratZeroSubst n) (ratPow2InvSubst n (Mor.id (X := Ob.nat)) ⟫ ratPow2InvCong (Protop.Proof.leftId n))
  entailsOfValid θ (validCong eqSub (validSubst n ratPow2InvPosUniv))

private def ratPow2InvMulPow2Univ :
    (ratPow2InvT (Mor.id (X := Ob.nat)) *ᵣ ratOfNat (natPow2T Mor.id)) ≅ ratOneT :=
  Protop.Proof.delayFalse (fun () =>
    let n := Mor.id (X := Ob.nat)
    let d' := natPredT (natPow2T n)
    let hSuc : (tt (Γ := Ob.nat)) ⊢ₜ (natSucT d' =ₜ natPow2T n) := natPosToSucPred (pow2Pos (tt (Γ := Ob.nat)) n)
    let hDenEq : (tt (Γ := Ob.nat)) ⊢ₜ (ratDen d' =ₜ intOfNat (natPow2T n)) := eqCong intOfNatMor hSuc
    let hCross : (tt (Γ := Ob.nat)) ⊢ₜ (((intOneT *ᵢ intOfNat (natPow2T n)) *ᵢ ratDen (natZeroT (Γ := Ob.nat))) =ₜ
                        (intOneT *ᵢ ratDen (dProd d' natZeroT))) :=
      eqTrans
        (entailsOfValid (tt (Γ := Ob.nat)) (eqOfProof (binCong intMul (intMulOneL_cong _) ratDenZero_cong ⟫ intMulOneR_cong _)))
        (eqSymm
          (eqTrans (entailsOfValid (tt (Γ := Ob.nat)) (eqOfProof (binCong intMul (Protop.Proof.refl intOneT)
              (ratDen_dProd_cong d' natZeroT ⟫ binCong intMul (Protop.Proof.refl _) ratDenZero_cong ⟫ intMulOneR_cong _) ⟫
              intMulOneL_cong _)))
            hDenEq))
    let hEq : Valid ((ratPow2InvT n *ᵣ ratOfNat (natPow2T n)) =ₜ ratOneT) :=
      validOfTtEntails (predCong (Protop.Proof.sym (eqCongTerm (binCong ratMul (ratPow2InvPair_cong n) (ratOfNatPair_cong (natPow2T n)) ⟫
          ratMulPair_cong intOneT d' (intOfNat (natPow2T n)) natZeroT)
        ratOnePair_cong))
        (ratPairSound hCross))
    proofOfEq hEq)
    (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratPow2InvMulPow2Univ_isPure : ratPow2InvMulPow2Univ.isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := ratOneUniv_isPure; have _ := intOfNatMor_isPure; have _ := intOneUniv_isPure; have _ := ratProj_isPure
  have _ := @natPosToSucPred_isPure; have _ := @pow2Pos_isPure; have _ := @ratDenZero_cong_isPure
  have _ := @ratDen_dProd_cong_isPure; have _ := @ratPow2InvPair_cong_isPure; have _ := @ratOfNatPair_cong_isPure
  have _ := @ratMulPair_cong_isPure; have _ := @ratOnePair_cong_isPure; have _ := @ratPairSound_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @predCong_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

def ratPow2InvMulPow2_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    (ratPow2InvT n *ᵣ ratOfNat (natPow2T n)) ≅ ratOneT :=
  let eqL : (ratPow2InvT n *ᵣ ratOfNat (natPow2T n)) ≅
      ((ratPow2InvT (Mor.id (X := Ob.nat)) *ᵣ ratOfNat (natPow2T Mor.id)) ∘ n) :=
    Protop.Proof.sym
      (binComp ratMul n (ratPow2InvT (Mor.id (X := Ob.nat))) (ratOfNat (natPow2T Mor.id)) ⟫
       binCong ratMul
         (ratPow2InvSubst n Mor.id ⟫ Proof.compCongR ratPow2Inv (Protop.Proof.leftId n))
         (ratOfNatSubst n (natPow2T Mor.id) ⟫
          Proof.compCongR ratOfNatMor (Protop.Proof.ass pow2 Mor.id n ⟫ Proof.compCongR pow2 (Protop.Proof.leftId n))))
  let eqR : ((ratOneT (Γ := Ob.nat)) ∘ n) ≅ ratOneT := ratOneSubst n
  eqL ⟫ Proof.compCongL ratPow2InvMulPow2Univ n ⟫ eqR

private def ratPow2InvAddUniv :
    (ratPow2InvT (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵣ ratPow2InvT Mor.snd) ≅
    ratPow2InvT (Mor.fst +ₙ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let a : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst; let b : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let P2 := ratOfNat (natPow2T a *ₙ natPow2T b)
    let hP2Pos : (tt (Γ := Ob.nat ×ₜ Ob.nat)) ⊢ₜ (ratZeroT <ᵣ P2) :=
      ratOfNatPosOfPos (natMulPosOfPos (pow2Pos (tt (Γ := Ob.nat ×ₜ Ob.nat)) a) (pow2Pos (tt (Γ := Ob.nat ×ₜ Ob.nat)) b))
    let pL : ((ratPow2InvT a *ᵣ ratPow2InvT b) *ᵣ P2) ≅
        ((ratPow2InvT a *ᵣ ratOfNat (natPow2T a)) *ᵣ (ratPow2InvT b *ᵣ ratOfNat (natPow2T b))) :=
      binCong ratMul (Protop.Proof.refl _) (Protop.Proof.sym (ratOfNatMul_cong (natPow2T a) (natPow2T b))) ⟫
      ratPoly4 (ratPow2InvT a) (ratPow2InvT b) (ratOfNat (natPow2T a)) (ratOfNat (natPow2T b))
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
        (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl
    let pR : (ratPow2InvT (a +ₙ b) *ᵣ P2) ≅ (ratPow2InvT (a +ₙ b) *ᵣ ratOfNat (natPow2T (a +ₙ b))) :=
      binCong ratMul (Protop.Proof.refl _) (Proof.compCongR ratOfNatMor (Protop.Proof.sym (pow2Add_cong a b)))
    let hEqProd : (tt (Γ := Ob.nat ×ₜ Ob.nat)) ⊢ₜ
        (((ratPow2InvT a *ᵣ ratPow2InvT b) *ᵣ P2) =ₜ (ratPow2InvT (a +ₙ b) *ᵣ P2)) :=
      entailsOfValid (tt (Γ := Ob.nat ×ₜ Ob.nat)) (eqOfProof (pL ⟫ binCong ratMul (ratPow2InvMulPow2_cong a) (ratPow2InvMulPow2_cong b) ⟫
        ratMulOneR_cong ratOneT ⟫ Protop.Proof.sym (pR ⟫ ratPow2InvMulPow2_cong (a +ₙ b))))
    proofOfEq (validOfTtEntails (ratMulCancelR hP2Pos hEqProd)))
    (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratPow2InvAddUniv_isPure : ratPow2InvAddUniv.isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := ratOneUniv_isPure; have _ := @ratOfNatPosOfPos_isPure; have _ := @natMulPosOfPos_isPure
  have _ := @pow2Pos_isPure; have _ := @ratOfNatMul_cong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly4_isPure; have _ := @pow2Add_cong_isPure; have _ := ratPow2InvMulPow2Univ_isPure
  have _ := @rMulOneR_cong_isPure; have _ := @ratMulCancelR_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratOfNatSubst_isPure; have _ := @ratOneSubst_isPure
  prove_pure

def ratPow2InvAdd_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (ratPow2InvT m *ᵣ ratPow2InvT n) ≅ ratPow2InvT (m +ₙ n) :=
  let σ : Γ ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair m n
  let eqL : (ratPow2InvT m *ᵣ ratPow2InvT n) ≅
      ((ratPow2InvT (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵣ ratPow2InvT Mor.snd) ∘ σ) :=
    Protop.Proof.sym
      (binComp ratMul σ (ratPow2InvT (Mor.fst (X := Ob.nat) (Y := Ob.nat))) (ratPow2InvT Mor.snd) ⟫
       binCong ratMul
         (ratPow2InvSubst σ Mor.fst ⟫ Proof.compCongR ratPow2Inv (Protop.Proof.pair1 m n))
         (ratPow2InvSubst σ Mor.snd ⟫ Proof.compCongR ratPow2Inv (Protop.Proof.pair2 m n)))
  let eqR : (ratPow2InvT (Mor.fst +ₙ Mor.snd) ∘ σ) ≅ ratPow2InvT (m +ₙ n) :=
    ratPow2InvSubst σ (Mor.fst +ₙ Mor.snd) ⟫
    Proof.compCongR ratPow2Inv
      (binComp add σ Mor.fst Mor.snd ⟫ binCong add (Protop.Proof.pair1 m n) (Protop.Proof.pair2 m n))
  eqL ⟫ Proof.compCongL ratPow2InvAddUniv σ ⟫ eqR

private def ratPow2InvHalfUniv :
    (ratPow2InvT (natSucT (Mor.id (X := Ob.nat))) +ᵣ ratPow2InvT (natSucT Mor.id)) ≅
    ratPow2InvT Mor.id :=
  Protop.Proof.delayFalse (fun () =>
    let a := Mor.id (X := Ob.nat)
    let P2n := ratOfNat (natPow2T a)
    let hPos : (tt (Γ := Ob.nat)) ⊢ₜ (ratZeroT <ᵣ P2n) := ratOfNatPosOfPos (pow2Pos (tt (Γ := Ob.nat)) a)
    let eqP2S : (P2n +ᵣ P2n) ≅ ratOfNat (natPow2T (natSucT a)) :=
      ratOfNatAdd_cong (natPow2T a) (natPow2T a) ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.sym (pow2Suc_cong a))
    let pL : ((ratPow2InvT (natSucT a) +ᵣ ratPow2InvT (natSucT a)) *ᵣ P2n) ≅
        (ratPow2InvT (natSucT a) *ᵣ ratOfNat (natPow2T (natSucT a))) :=
      ratPoly2 (ratPow2InvT (natSucT a)) P2n
        (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) (.mul (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
      binCong ratMul (Protop.Proof.refl _) eqP2S
    let hEq : (tt (Γ := Ob.nat)) ⊢ₜ (((ratPow2InvT (natSucT a) +ᵣ ratPow2InvT (natSucT a)) *ᵣ P2n) =ₜ (ratPow2InvT a *ᵣ P2n)) :=
      entailsOfValid (tt (Γ := Ob.nat)) (eqOfProof (pL ⟫ ratPow2InvMulPow2_cong (natSucT a) ⟫ Protop.Proof.sym (ratPow2InvMulPow2_cong a)))
    proofOfEq (validOfTtEntails (ratMulCancelR hPos hEq)))
    (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratPow2InvHalfUniv_isPure : ratPow2InvHalfUniv.isPure = Bool.true := by
  have _ := ratAdd_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @pow2Pos_isPure; have _ := @pow2Suc_cong_isPure
  have _ := @ratOfNatAdd_cong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := ratPow2InvMulPow2Univ_isPure; have _ := @ratMulCancelR_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratOneUniv_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratOfNatSubst_isPure; have _ := @ratOneSubst_isPure
  prove_pure

def ratPow2InvHalf_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    (ratPow2InvT (natSucT n) +ᵣ ratPow2InvT (natSucT n)) ≅ ratPow2InvT n :=
  let s1 := ratPow2InvSubst n (natSucT (Mor.id (X := Ob.nat))) ⟫
    Proof.compCongR ratPow2Inv (Protop.Proof.ass Mor.suc Mor.id n ⟫ Proof.compCongR Mor.suc (Protop.Proof.leftId n))
  let eqL : (ratPow2InvT (natSucT n) +ᵣ ratPow2InvT (natSucT n)) ≅
      ((ratPow2InvT (natSucT (Mor.id (X := Ob.nat))) +ᵣ ratPow2InvT (natSucT Mor.id)) ∘ n) :=
    Protop.Proof.sym (binComp ratAdd n _ _ ⟫ binCong ratAdd s1 s1)
  let eqR : (ratPow2InvT (Mor.id (X := Ob.nat)) ∘ n) ≅ ratPow2InvT n :=
    ratPow2InvSubst n Mor.id ⟫ Proof.compCongR ratPow2Inv (Protop.Proof.leftId n)
  eqL ⟫ Proof.compCongL ratPow2InvHalfUniv n ⟫ eqR

def ratPow2InvAnti {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (m ≤ₙ n)) : θ ⊢ₜ (ratPow2InvT n ≤ᵣ ratPow2InvT m) :=
  let Pm := ratOfNat (natPow2T m)
  let Pn := ratOfNat (natPow2T n)
  let hPmPos : θ ⊢ₜ (ratZeroT <ᵣ Pm) := ratOfNatPosOfPos (pow2Pos θ m)
  let hPmLePn : θ ⊢ₜ (Pm ≤ᵣ Pn) := iffValidBwd (ratOfNatLeIff (natPow2T m) (natPow2T n)) (pow2Mono h)
  let hMul : θ ⊢ₜ ((ratPow2InvT n *ᵣ Pm) ≤ᵣ (ratPow2InvT n *ᵣ Pn)) :=
    predCong (ratLeCong (ratMulComm_cong Pm (ratPow2InvT n)) (ratMulComm_cong Pn (ratPow2InvT n)))
      (ratMulLeMonoR hPmLePn (ratLeOfLt (ratPow2InvPos θ n)))
  let hLe1 : θ ⊢ₜ ((ratPow2InvT n *ᵣ Pm) ≤ᵣ (ratPow2InvT m *ᵣ Pm)) :=
    predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvMulPow2_cong n ⟫ Protop.Proof.sym (ratPow2InvMulPow2_cong m))) hMul
  ratMulLeCancelR hPmPos hLe1

def ratPow2InvLeOne {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratPow2InvT n ≤ᵣ ratOneT) :=
  predCong (ratLeCong (Protop.Proof.refl _) ratPow2InvZero_cong) (ratPow2InvAnti (natZeroLe θ n))

theorem ratPow2InvZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratPow2InvZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := intOneUniv_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := @ratPow2InvPair_cong_isPure; have _ := @pow2Zero_cong_isPure
  have _ := @predSuc_cong_isPure; have _ := @ratOnePair_cong_isPure
  prove_pure

private theorem ratPow2InvPosUniv_isPure : ratPow2InvPosUniv.isPure = Bool.true := by
  have _ := ratLtOp_isPure; have _ := intLtOp_isPure; have _ := ratZeroUniv_isPure
  have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratPow2InvPair_cong_isPure; have _ := @ratZeroPair_cong_isPure
  have _ := @ratLtPair_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @intZeroLtOne_isPure; have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := pow2_isPure
  prove_pure

theorem ratPow2InvPos_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratPow2InvPos θ n).isPure = Bool.true := by
  have _ := ratPow2InvPosUniv_isPure
  have _ := @ratZeroSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem ratPow2InvMulPow2_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratPow2InvMulPow2_cong n).isPure = Bool.true := by
  have _ := ratPow2InvMulPow2Univ_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure; have _ := pow2_isPure
  have _ := ratOneUniv_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratOfNatSubst_isPure; have _ := @ratOneSubst_isPure
  prove_pure

theorem ratPow2InvAdd_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratPow2InvAdd_cong m n).isPure = Bool.true := by
  have _ := ratPow2InvAddUniv_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := @ratPow2InvSubst_isPure
  prove_pure

theorem ratPow2InvHalf_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (ratPow2InvHalf_cong n).isPure = Bool.true := by
  have _ := ratPow2InvHalfUniv_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := @ratPow2InvSubst_isPure
  prove_pure

theorem ratPow2InvAnti_isPure {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (m ≤ₙ n)} (hh : h.isPure = Bool.true) :
    (ratPow2InvAnti h).isPure = Bool.true := by
  have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @pow2Pos_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @pow2Mono_isPure; have _ := @iffValidBwd_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure; have _ := ratRingOps_isPure
  have _ := @rMulComm_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @ratMulLeCancelR_isPure; have _ := @predCong_isPure
  prove_pure

theorem ratPow2InvLeOne_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratPow2InvLeOne θ n).isPure = Bool.true := by
  have _ := @ratPow2InvAnti_isPure; have _ := @natZeroLe_isPure; have _ := @ratPow2InvZero_cong_isPure
  have _ := @predCong_isPure; have _ := ratPow2Inv_isPure; have _ := ratOneUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

def ratDyadic {Γ : Ob} (m : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  ratPair m (natPredT (natPow2T k))

def ratDyadicSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (m : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    (ratDyadic m k ∘ σ) ≅ ratDyadic (m ∘ σ) (k ∘ σ) :=
  ratPairComp σ m (natPredT (natPow2T k)) ⟫
  Proof.compCongR ratProj
    (Protop.Proof.pairCong (Protop.Proof.refl _)
      (Protop.Proof.ass predRaw (natPow2T k) σ ⟫ Proof.compCongR predRaw (Protop.Proof.ass pow2 k σ)))

def ratDyadicCong {Γ : Ob} {m₁ m₂ : Γ ⟶ ℤₜ} {k₁ k₂ : Γ ⟶ Ob.nat}
    (hm : m₁ ≅ m₂) (hk : k₁ ≅ k₂) :
    ratDyadic m₁ k₁ ≅ ratDyadic m₂ k₂ :=
  Proof.compCongR ratProj (Protop.Proof.pairCong hm (Proof.compCongR predRaw (Proof.compCongR pow2 hk)))

def ratDyadicMulPow2Inv_cong {Γ : Ob} (m : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    ratDyadic m k ≅ (ratOfInt m *ᵣ ratPow2InvT k) :=
  let d' := natPredT (natPow2T k)
  let hDenEq : ratDen (dProd natZeroT d') ≅ ratDen d' :=
    ratDen_dProd_cong natZeroT d' ⟫
    binCong intMul ratDenZero_cong (Protop.Proof.refl _) ⟫
    intMulOneL_cong (ratDen d')
  let hCross : (tt (Γ := Γ)) ⊢ₜ ((m *ᵢ ratDen (dProd natZeroT d')) =ₜ ((m *ᵢ intOneT) *ᵢ ratDen d')) :=
    entailsOfValid (tt (Γ := Γ)) (eqOfProof (binCong intMul (Protop.Proof.refl m) hDenEq ⟫
      Protop.Proof.sym (binCong intMul (intMulOneR_cong m) (Protop.Proof.refl (ratDen d')))))
  let hEq : Valid (ratDyadic m k =ₜ (ratOfInt m *ᵣ ratPow2InvT k)) :=
    validOfTtEntails (predCong
      (Protop.Proof.sym (eqCongTerm (Protop.Proof.refl (ratDyadic m k))
        (binCong ratMul (ratOfIntPair_cong m) (ratPow2InvPair_cong k) ⟫
         ratMulPair_cong m natZeroT intOneT d')))
      (ratPairSound hCross))
  proofOfEq hEq

def ratOfIntNeg_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) :
    ratOfInt (intNegT n) ≅ ratNegT (ratOfInt n) :=
  ratOfIntPair_cong (intNegT n) ⟫
  Protop.Proof.sym (Proof.compCongR ratNeg (ratOfIntPair_cong n) ⟫ ratNegPair_cong n natZeroT)

theorem ratOfIntNeg_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} (hn : n.isPure = Bool.true) :
    (ratOfIntNeg_cong n).isPure = Bool.true := by
  have _ := @ratOfIntPair_cong_isPure; have _ := @ratNegPair_cong_isPure
  have _ := ratNeg_isPure; have _ := intNeg_isPure; have _ := ratOfIntMor_isPure
  prove_pure

def ratDyadicAdd_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    (ratDyadic a k +ᵣ ratDyadic b k) ≅ ratDyadic (a +ᵢ b) k :=
  binCong ratAdd (ratDyadicMulPow2Inv_cong a k) (ratDyadicMulPow2Inv_cong b k) ⟫
  ratPoly3 (ratOfInt a) (ratOfInt b) (ratPow2InvT k)
    (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
    (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
  binCong ratMul (ratOfIntAdd_cong a b) (Protop.Proof.refl (ratPow2InvT k)) ⟫
  Protop.Proof.sym (ratDyadicMulPow2Inv_cong (a +ᵢ b) k)

def ratDyadicSub_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    (ratDyadic a k -ᵣ ratDyadic b k) ≅ ratDyadic (a -ᵢ b) k :=
  binCong ratAdd (ratDyadicMulPow2Inv_cong a k) (Proof.compCongR ratNeg (ratDyadicMulPow2Inv_cong b k)) ⟫
  ratPoly3 (ratOfInt a) (ratOfInt b) (ratPow2InvT k)
    (.sub (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
    (.mul (.sub (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
  binCong ratMul (binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym (ratOfIntNeg_cong b)) ⟫
    ratOfIntAdd_cong a (intNegT b)) (Protop.Proof.refl (ratPow2InvT k)) ⟫
  Protop.Proof.sym (ratDyadicMulPow2Inv_cong (a -ᵢ b) k)

private def ratDyadicLeIffUniv :
    Valid ((ratDyadic (Mor.fst ∘ Mor.fst : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ) Mor.snd ≤ᵣ
            ratDyadic (Mor.snd ∘ Mor.fst) Mor.snd) ⇔ₜ
           ((Mor.fst ∘ Mor.fst) ≤ᵢ (Mor.snd ∘ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let k : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let eqP := ratLeCong (ratDyadicMulPow2Inv_cong a k) (ratDyadicMulPow2Inv_cong b k)
  let hFwd : (ratDyadic a k ≤ᵣ ratDyadic b k) ⊢ₜ (a ≤ᵢ b) :=
    let hMul := predCong eqP (entailsRefl _)
    iffValidFwd (ratOfIntLeIff a b) (ratMulLeCancelR (ratPow2InvPos _ k) hMul)
  let hBwd : (a ≤ᵢ b) ⊢ₜ (ratDyadic a k ≤ᵣ ratDyadic b k) :=
    let hMul := ratMulLeMonoR (iffValidBwd (ratOfIntLeIff a b) (entailsRefl _)) (ratLeOfLt (ratPow2InvPos _ k))
    predCong (Protop.Proof.sym eqP) hMul
  iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratDyadicLeIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    Valid ((ratDyadic a k ≤ᵣ ratDyadic b k) ⇔ₜ (a ≤ᵢ b)) :=
  let m := Mor.pair (Mor.pair a b) k
  let pa := qProj3_1 a b k; let pb := qProj3_2 a b k; let pk := qProj3_3 a b k
  let eqL := ratLeSubst m _ _ ⟫
    ratLeCong (ratDyadicSubst m _ _ ⟫ ratDyadicCong pa pk) (ratDyadicSubst m _ _ ⟫ ratDyadicCong pb pk)
  let eqR := intLeSubst m _ _ ⟫ intLeCong pa pb
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratDyadicLeIffUniv)

private def ratDyadicLtIffUniv :
    Valid ((ratDyadic (Mor.fst ∘ Mor.fst : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ) Mor.snd <ᵣ
            ratDyadic (Mor.snd ∘ Mor.fst) Mor.snd) ⇔ₜ
           ((Mor.fst ∘ Mor.fst) <ᵢ (Mor.snd ∘ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let a : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let k : ((ℤₜ ×ₜ ℤₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let eqP := ratLtCong (ratDyadicMulPow2Inv_cong a k) (ratDyadicMulPow2Inv_cong b k)
  let hFwd : (ratDyadic a k <ᵣ ratDyadic b k) ⊢ₜ (a <ᵢ b) :=
    let hMul := predCong eqP (entailsRefl _)
    iffValidFwd (ratOfIntLtIff a b) (ratMulLtCancelR (ratPow2InvPos _ k) hMul)
  let hBwd : (a <ᵢ b) ⊢ₜ (ratDyadic a k <ᵣ ratDyadic b k) :=
    let hMul := ratMulLtMonoR (iffValidBwd (ratOfIntLtIff a b) (entailsRefl _)) (ratPow2InvPos _ k)
    predCong (Protop.Proof.sym eqP) hMul
  iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def ratDyadicLtIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    Valid ((ratDyadic a k <ᵣ ratDyadic b k) ⇔ₜ (a <ᵢ b)) :=
  let m := Mor.pair (Mor.pair a b) k
  let pa := qProj3_1 a b k; let pb := qProj3_2 a b k; let pk := qProj3_3 a b k
  let eqL := ratLtSubst m _ _ ⟫
    ratLtCong (ratDyadicSubst m _ _ ⟫ ratDyadicCong pa pk) (ratDyadicSubst m _ _ ⟫ ratDyadicCong pb pk)
  let eqR := intLtSubst m _ _ ⟫ intLtCong pa pb
  validCong (iffSubst m _ _ ⟫ iffCong eqL eqR) (validSubst m ratDyadicLtIffUniv)

theorem ratDyadic_isPure {Γ : Ob} {m : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadic m k).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  prove_pure

theorem ratDyadicSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {m : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hm : m.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicSubst σ m k).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := @ratPairComp_isPure
  prove_pure

theorem ratDyadicCong_isPure {Γ : Ob} {m₁ m₂ : Γ ⟶ ℤₜ} {k₁ k₂ : Γ ⟶ Ob.nat}
    {hm : m₁ ≅ m₂} {hk : k₁ ≅ k₂}
    (hhm : hm.isPure = Bool.true) (hhk : hk.isPure = Bool.true) :
    (ratDyadicCong hm hk).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  prove_pure

theorem ratDyadicMulPow2Inv_cong_isPure {Γ : Ob} {m : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicMulPow2Inv_cong m k).isPure = Bool.true := by
  have _ := ratProj_isPure; have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure
  have _ := ratMul_isPure; have _ := predRaw_isPure; have _ := pow2_isPure; have _ := intOneUniv_isPure
  have _ := @ratDen_dProd_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := intRingOps_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratOfIntPair_cong_isPure; have _ := @ratPow2InvPair_cong_isPure
  have _ := @ratMulPair_cong_isPure; have _ := @ratPairSound_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

theorem ratDyadicAdd_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicAdd_cong a b k).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @ratOfIntAdd_cong_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := intAdd_isPure
  prove_pure

theorem ratDyadicSub_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicSub_cong a b k).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @rMulNegL_cong_isPure; have _ := @ratOfIntNeg_cong_isPure; have _ := @ratOfIntAdd_cong_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  prove_pure

private theorem ratDyadicLeIffUniv_isPure : ratDyadicLeIffUniv.isPure = Bool.true := by
  have _ := intOb_isPure
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := @ratOfIntLeIff_isPure
  have _ := @ratMulLeCancelR_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := @iffValidBwd_isPure; have _ := @iffIntroValid_isPure
  have _ := ratLeOp_isPure; have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  prove_pure

theorem ratDyadicLeIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicLeIff a b k).isPure = Bool.true := by
  have _ := ratDyadicLeIffUniv_isPure; have _ := @ratDyadicSubst_isPure; have _ := @ratDyadicCong_isPure
  have _ := ratLeOp_isPure; have _ := intLeOp_isPure
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

private theorem ratDyadicLtIffUniv_isPure : ratDyadicLtIffUniv.isPure = Bool.true := by
  have _ := intOb_isPure
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := @ratOfIntLtIff_isPure
  have _ := @ratMulLtCancelR_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := @iffValidBwd_isPure; have _ := @iffIntroValid_isPure
  have _ := ratLtOp_isPure; have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  prove_pure

theorem ratDyadicLtIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDyadicLtIff a b k).isPure = Bool.true := by
  have _ := ratDyadicLtIffUniv_isPure; have _ := @ratDyadicSubst_isPure; have _ := @ratDyadicCong_isPure
  have _ := ratLtOp_isPure; have _ := intLtOp_isPure
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := @iffSubst_isPure; have _ := @iffCong_isPure
  prove_pure

-- ratMin, ratMax, and ratLtOfSqLt
def ratHalf {Γ : Ob} (a : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  a *ᵣ ratPow2InvT (natSucT natZeroT)

def ratHalfAddSelf_cong {Γ : Ob} (a : Γ ⟶ ℚₜ) :
    (ratHalf a +ᵣ ratHalf a) ≅ a :=
  let hHalf := ratPow2InvHalf_cong (natZeroT (Γ := Γ)) ⟫ ratPow2InvZero_cong
  ratPoly2 a (ratPow2InvT (natSucT natZeroT))
    (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
    (.mul (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
  binCong ratMul (Protop.Proof.refl a) hHalf ⟫
  ratMulOneR_cong a

private def ratPosBitRaw : ratRaw ⟶ Ob.nat :=
  natToBool ∘ intPosGapT Mor.fst

private theorem ratPosBitRaw_isPure : ratPosBitRaw.isPure = Bool.true := by
  have _ := natToBool_isPure; have _ := intPosGap_isPure
  prove_pure

private def ratPosBitResp :
    ratRel ⊢ₜ ((ratPosBitRaw ∘ Mor.fst) =ₜ (ratPosBitRaw ∘ Mor.snd)) :=
  natEqEraseDelay fun () =>
    let x : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.fst
    let y : (ratRaw ×ₜ ratRaw) ⟶ ratRaw := Mor.snd
    let n₁ := Mor.fst ∘ x; let d₁' := Mor.snd ∘ x
    let n₂ := Mor.fst ∘ y; let d₂' := Mor.snd ∘ y
    let hSub1 : (ratPosBitRaw ∘ x) ≅ (natToBool ∘ intPosGapT n₁) :=
      Protop.Proof.ass natToBool (intPosGapT Mor.fst) x ⟫
      Proof.compCongR natToBool (Protop.Proof.ass intPosGap Mor.fst x)
    let hSub2 : (ratPosBitRaw ∘ y) ≅ (natToBool ∘ intPosGapT n₂) :=
      Protop.Proof.ass natToBool (intPosGapT Mor.fst) y ⟫
      Proof.compCongR natToBool (Protop.Proof.ass intPosGap Mor.fst y)
    let hRel : ratRel ⊢ₜ ((n₁ *ᵢ ratDen d₂') =ₜ (n₂ *ᵢ ratDen d₁')) := entailsRefl ratRel
    let hMain : ratRel ⊢ₜ ((natToBool ∘ intPosGapT n₁) =ₜ (natToBool ∘ intPosGapT n₂)) :=
      orElimCtx (entailsOfValid ratRel (intLeDecidable n₁ intZeroT))
        (let C1 := ratRel ∧ₜ (n₁ ≤ᵢ intZeroT)
         let hN2NP : C1 ⊢ₜ (n₂ ≤ᵢ intZeroT) :=
           orElimCtx (entailsOfValid C1 (intLeDecidable n₂ intZeroT)) (andElim2 _ _)
             (let C1b := C1 ∧ₜ (¬ₜ (n₂ ≤ᵢ intZeroT))
              let hProdNP : C1b ⊢ₜ ((n₁ *ᵢ ratDen d₂') ≤ᵢ intZeroT) :=
                intMulNegPosLe (entailsTrans (andElim1 _ _) (andElim2 _ _)) (intLeOfLt (ratDenPos C1b d₂'))
              let hProdPos : C1b ⊢ₜ (intZeroT <ᵢ (n₂ *ᵢ ratDen d₁')) :=
                intMulPos (intNotLeToLt (andElim2 _ _)) (ratDenPos C1b d₁')
              let hRelB := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
              ffElimCtx (intLtIrrefl (intLtOfLtOfLe (predEqCongR intLtOp intZeroT (eqSymm hRelB) hProdPos) hProdNP)) (n₂ ≤ᵢ intZeroT))
         let sp1 := intNonposToNegGap (andElim2 _ _)
         let sp2 := intNonposToNegGap hN2NP
         let hB1 : C1 ⊢ₜ ((natToBool ∘ intPosGapT n₁) =ₜ natZeroT) :=
           eqTrans (eqCong natToBool (andElim2Ctx sp1)) (entailsOfValid C1 (eqOfProof natToBoolZero_cong))
         let hB2 : C1 ⊢ₜ ((natToBool ∘ intPosGapT n₂) =ₜ natZeroT) :=
           eqTrans (eqCong natToBool (andElim2Ctx sp2)) (entailsOfValid C1 (eqOfProof natToBoolZero_cong))
         eqTrans hB1 (eqSymm hB2))
        (let C2 := ratRel ∧ₜ (¬ₜ (n₁ ≤ᵢ intZeroT))
         let hN1Pos : C2 ⊢ₜ (intZeroT <ᵢ n₁) := intNotLeToLt (andElim2 _ _)
         let hN2Pos : C2 ⊢ₜ (intZeroT <ᵢ n₂) :=
           orElimCtx (entailsOfValid C2 (intLeDecidable n₂ intZeroT))
             (let C2a := C2 ∧ₜ (n₂ ≤ᵢ intZeroT)
              let hProdPos : C2a ⊢ₜ (intZeroT <ᵢ (n₁ *ᵢ ratDen d₂')) :=
                intMulPos (entailsTrans (andElim1 _ _) hN1Pos) (ratDenPos C2a d₂')
              let hProdNP : C2a ⊢ₜ ((n₂ *ᵢ ratDen d₁') ≤ᵢ intZeroT) :=
                intMulNegPosLe (andElim2 _ _) (intLeOfLt (ratDenPos C2a d₁'))
              let hRelA := entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hRel)
              ffElimCtx (intLtIrrefl (intLtOfLtOfLe hProdPos (predEqCongL intLeOp (eqSymm hRelA) intZeroT hProdNP)))
                (intZeroT <ᵢ n₂))
             (intNotLeToLt (andElim2 _ _))
         let eqG1 := natPosToSucPred (intPosGapPosOfPos hN1Pos)
         let eqG2 := natPosToSucPred (intPosGapPosOfPos hN2Pos)
         let hB1 : C2 ⊢ₜ ((natToBool ∘ intPosGapT n₁) =ₜ natNumT 1) :=
           eqTrans (eqCong natToBool (eqSymm eqG1))
             (entailsOfValid C2 (eqOfProof (natToBoolSuc_cong (natPredT (intPosGapT n₁)))))
         let hB2 : C2 ⊢ₜ ((natToBool ∘ intPosGapT n₂) =ₜ natNumT 1) :=
           eqTrans (eqCong natToBool (eqSymm eqG2))
             (entailsOfValid C2 (eqOfProof (natToBoolSuc_cong (natPredT (intPosGapT n₂)))))
         eqTrans hB1 (eqSymm hB2))
    entailsCong (Protop.Proof.refl ratRel) (eqCongTerm (Protop.Proof.sym hSub1) (Protop.Proof.sym hSub2)) hMain

private theorem ratPosBitResp_isPure : ratPosBitResp.isPure = Bool.true := by
  have _ := ratPosBitRaw_isPure; have _ := ratRel_isPure; have _ := intPosGap_isPure; have _ := natToBool_isPure
  have _ := @ratDenPos_isPure; have _ := @intLeDecidable_isPure; have _ := @intNotLeToLt_isPure
  have _ := @intLeOfLt_isPure; have _ := @intLtIrrefl_isPure; have _ := @intLtOfLtOfLe_isPure
  have _ := @intMulPos_isPure; have _ := @intMulNegPosLe_isPure; have _ := @intNonposToNegGap_isPure
  have _ := @intPosGapPosOfPos_isPure; have _ := @natPosToSucPred_isPure
  have _ := @natToBoolZero_cong_isPure; have _ := @natToBoolSuc_cong_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @natEqEraseDelay_isPure
  prove_pure

def ratPosBit : ℚₜ ⟶ Ob.nat := Mor.delayOther (fun () =>
  quotLift ratEquiv ratPosBitRaw ratPosBitResp)
  (quotLift_shape _ _ _)

theorem ratPosBit_isPure : ratPosBit.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratPosBitRaw_isPure; have _ := ratPosBitResp_isPure
  have _ := @quotLift_isPure
  prove_pure

private def ratPosBitBeta : (ratPosBit ∘ ratProj) ≅ ratPosBitRaw :=
  Protop.Proof.delay fun () => quotBeta ratEquiv ratPosBitRaw ratPosBitResp

private theorem ratPosBitBeta_isPure : ratPosBitBeta.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratPosBitRaw_isPure; have _ := ratPosBitResp_isPure
  have _ := @quotBeta_isPure
  prove_pure

def ratPosBitPair_cong {Γ : Ob} (n : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    (ratPosBit ∘ ratPair n d') ≅ (natToBool ∘ intPosGapT n) :=
  Protop.Proof.sym (Protop.Proof.ass ratPosBit ratProj (Mor.pair n d')) ⟫
  Proof.compCongL ratPosBitBeta (Mor.pair n d') ⟫
  Protop.Proof.ass natToBool (intPosGapT Mor.fst) (Mor.pair n d') ⟫
  Proof.compCongR natToBool
    (Protop.Proof.ass intPosGap Mor.fst (Mor.pair n d') ⟫ Proof.compCongR intPosGap (Protop.Proof.pair1 n d'))

theorem ratPosBitPair_cong_isPure {Γ : Ob} {n : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratPosBitPair_cong n d').isPure = Bool.true := by
  have _ := ratPosBit_isPure; have _ := ratPosBitBeta_isPure; have _ := natToBool_isPure
  have _ := intPosGap_isPure; have _ := ratProj_isPure
  prove_pure

private def ratPosBitPosUniv :
    Valid ((ratZeroT (Γ := ℚₜ) <ᵣ Mor.id) ⇒ₜ ((ratPosBit ∘ Mor.id) =ₜ natNumT 1)) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let eqAnt : ((ratZeroT (Γ := ℚₜ) <ᵣ Mor.id) ∘ ratProj) ≅ (intZeroT <ᵢ n) :=
    ratLtSubst ratProj ratZeroT Mor.id ⟫
    ratLtCong (ratZeroSubst ratProj ⟫ ratZeroPair_cong) (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
    ratLtPair_cong intZeroT natZeroT n d' ⟫
    intLtCong (intMulZeroL_cong _) (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n)
  let eqCon : (((ratPosBit ∘ Mor.id) =ₜ natNumT 1) ∘ ratProj) ≅ ((natToBool ∘ intPosGapT n) =ₜ natNumT 1) :=
    eqSubstMap ratProj (ratPosBit ∘ Mor.id) (natNumT 1) ⟫
    eqCongTerm
      (Protop.Proof.ass ratPosBit Mor.id ratProj ⟫
       Proof.compCongR ratPosBit (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
       ratPosBitPair_cong n d')
      (natNumSubst 1 ratProj)
  let hRaw : Valid ((intZeroT <ᵢ n) ⇒ₜ ((natToBool ∘ intPosGapT n) =ₜ natNumT 1)) :=
    let θ : Pred ratRaw := intZeroT <ᵢ n
    let eqG := natPosToSucPred (intPosGapPosOfPos (entailsRefl θ))
    impIntroValid
      (eqTrans (eqCong natToBool (eqSymm eqG))
        (entailsOfValid θ (eqOfProof (natToBoolSuc_cong (natPredT (intPosGapT n))))))
  quotInd ratEquiv _ (validCong (Protop.Proof.sym (impSubst ratProj _ _ ⟫ impCong eqAnt eqCon)) hRaw))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem ratPosBitPosUniv_isPure : ratPosBitPosUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  have _ := ratPosBit_isPure; have _ := intPosGap_isPure; have _ := natToBool_isPure; have _ := intRingOps_isPure
  have _ := @ratZeroPair_cong_isPure; have _ := @ratProjIdPairCong_isPure; have _ := @ratLtPair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratZeroSubst_isPure; have _ := @natNumSubst_isPure
  have _ := @ratPosBitPair_cong_isPure; have _ := @intPosGapPosOfPos_isPure; have _ := @natPosToSucPred_isPure
  have _ := @natToBoolSuc_cong_isPure
  prove_pure

def ratPosBitPos {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} (hq : θ ⊢ₜ (ratZeroT <ᵣ q)) :
    θ ⊢ₜ ((ratPosBit ∘ q) =ₜ natNumT 1) :=
  natEqEraseDelay fun () =>
    let eqAnt : ((ratZeroT (Γ := ℚₜ) <ᵣ Mor.id) ∘ q) ≅ (ratZeroT <ᵣ q) :=
      ratLtSubst q ratZeroT Mor.id ⟫ ratLtCong (ratZeroSubst q) (Protop.Proof.leftId q)
    let eqCon : (((ratPosBit ∘ Mor.id) =ₜ natNumT 1) ∘ q) ≅ ((ratPosBit ∘ q) =ₜ natNumT 1) :=
      eqSubstMap q (ratPosBit ∘ Mor.id) (natNumT 1) ⟫
      eqCongTerm (Protop.Proof.ass ratPosBit Mor.id q ⟫ Proof.compCongR ratPosBit (Protop.Proof.leftId q)) (natNumSubst 1 q)
    let hImp := entailsOfValid θ (validCong (impSubst q _ _ ⟫ impCong eqAnt eqCon) (validSubst q ratPosBitPosUniv))
    impElim hImp hq

theorem ratPosBitPos_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    {hq : θ ⊢ₜ (ratZeroT <ᵣ q)} (hhq : hq.isPure = Bool.true) :
    (ratPosBitPos hq).isPure = Bool.true := by
  have _ := ratPosBitPosUniv_isPure; have _ := ratPosBit_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @natEqEraseDelay_isPure
  prove_pure

private def ratPosBitNonposUniv :
    Valid ((Mor.id ≤ᵣ ratZeroT (Γ := ℚₜ)) ⇒ₜ ((ratPosBit ∘ Mor.id) =ₜ natZeroT)) := Protop.Proof.delayFalse (fun () =>
  let n : ratRaw ⟶ ℤₜ := Mor.fst; let d' : ratRaw ⟶ Ob.nat := Mor.snd
  let eqAnt : ((Mor.id ≤ᵣ ratZeroT (Γ := ℚₜ)) ∘ ratProj) ≅ (n ≤ᵢ intZeroT) :=
    ratLeSubst ratProj Mor.id ratZeroT ⟫
    ratLeCong (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) (ratZeroSubst ratProj ⟫ ratZeroPair_cong) ⟫
    ratLePair_cong n d' intZeroT natZeroT ⟫
    intLeCong (binCong intMul (Protop.Proof.refl n) ratDenZero_cong ⟫ intMulOneR_cong n) (intMulZeroL_cong _)
  let eqCon : (((ratPosBit ∘ Mor.id) =ₜ natZeroT) ∘ ratProj) ≅ ((natToBool ∘ intPosGapT n) =ₜ natZeroT) :=
    eqSubstMap ratProj (ratPosBit ∘ Mor.id) natZeroT ⟫
    eqCongTerm
      (Protop.Proof.ass ratPosBit Mor.id ratProj ⟫
       Proof.compCongR ratPosBit (Protop.Proof.leftId ratProj ⟫ ratProjIdPairCong) ⟫
       ratPosBitPair_cong n d')
      (natZeroSubst ratProj)
  let hRaw : Valid ((n ≤ᵢ intZeroT) ⇒ₜ ((natToBool ∘ intPosGapT n) =ₜ natZeroT)) :=
    let θ : Pred ratRaw := n ≤ᵢ intZeroT
    let sp := intNonposToNegGap (entailsRefl θ)
    impIntroValid
      (eqTrans (eqCong natToBool (andElim2Ctx sp))
        (entailsOfValid θ (eqOfProof natToBoolZero_cong)))
  quotInd ratEquiv _ (validCong (Protop.Proof.sym (impSubst ratProj _ _ ⟫ impCong eqAnt eqCon)) hRaw))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem ratPosBitNonposUniv_isPure : ratPosBitNonposUniv.isPure = Bool.true := by
  have _ := ratEquiv_isPure; have _ := ratProj_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  have _ := ratPosBit_isPure; have _ := intPosGap_isPure; have _ := natToBool_isPure; have _ := intRingOps_isPure
  have _ := @ratZeroPair_cong_isPure; have _ := @ratProjIdPairCong_isPure; have _ := @ratLePair_cong_isPure
  have _ := @ratDenZero_cong_isPure; have _ := @rMulZeroL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratZeroSubst_isPure; have _ := @natZeroSubst_isPure
  have _ := @ratPosBitPair_cong_isPure; have _ := @intNonposToNegGap_isPure; have _ := @natToBoolZero_cong_isPure
  prove_pure

def ratPosBitNonpos {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ} (hq : θ ⊢ₜ (q ≤ᵣ ratZeroT)) :
    θ ⊢ₜ ((ratPosBit ∘ q) =ₜ natZeroT) :=
  natEqEraseDelay fun () =>
    let eqAnt : ((Mor.id ≤ᵣ ratZeroT (Γ := ℚₜ)) ∘ q) ≅ (q ≤ᵣ ratZeroT) :=
      ratLeSubst q Mor.id ratZeroT ⟫ ratLeCong (Protop.Proof.leftId q) (ratZeroSubst q)
    let eqCon : (((ratPosBit ∘ Mor.id) =ₜ natZeroT) ∘ q) ≅ ((ratPosBit ∘ q) =ₜ natZeroT) :=
      eqSubstMap q (ratPosBit ∘ Mor.id) natZeroT ⟫
      eqCongTerm (Protop.Proof.ass ratPosBit Mor.id q ⟫ Proof.compCongR ratPosBit (Protop.Proof.leftId q)) (natZeroSubst q)
    let hImp := entailsOfValid θ (validCong (impSubst q _ _ ⟫ impCong eqAnt eqCon) (validSubst q ratPosBitNonposUniv))
    impElim hImp hq

theorem ratPosBitNonpos_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    {hq : θ ⊢ₜ (q ≤ᵣ ratZeroT)} (hhq : hq.isPure = Bool.true) :
    (ratPosBitNonpos hq).isPure = Bool.true := by
  have _ := ratPosBitNonposUniv_isPure; have _ := ratPosBit_isPure; have _ := ratLeOp_isPure
  have _ := ratZeroUniv_isPure; have _ := @natEqEraseDelay_isPure
  prove_pure

def ratMaxOp : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ :=
  natCaseT (ratPosBit ∘ (Mor.fst -ᵣ Mor.snd)) Mor.snd Mor.fst

def ratMinOp : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ :=
  natCaseT (ratPosBit ∘ (Mor.fst -ᵣ Mor.snd)) Mor.fst Mor.snd

def ratMax {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratMaxOp ∘ Mor.pair a b

def ratMin {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratMinOp ∘ Mor.pair a b

def ratMaxSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    (ratMax a b ∘ σ) ≅ ratMax (a ∘ σ) (b ∘ σ) :=
  Protop.Proof.ass ratMaxOp (Mor.pair a b) σ ⟫ Proof.compCongR ratMaxOp (Protop.Proof.pairComp a b σ)

def ratMinSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    (ratMin a b ∘ σ) ≅ ratMin (a ∘ σ) (b ∘ σ) :=
  Protop.Proof.ass ratMinOp (Mor.pair a b) σ ⟫ Proof.compCongR ratMinOp (Protop.Proof.pairComp a b σ)

def ratMaxCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    ratMax a₁ b₁ ≅ ratMax a₂ b₂ :=
  Proof.compCongR ratMaxOp (Protop.Proof.pairCong ha hb)

def ratMinCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    ratMin a₁ b₁ ≅ ratMin a₂ b₂ :=
  Proof.compCongR ratMinOp (Protop.Proof.pairCong ha hb)

private def ratMaxSpecUniv :
    Valid (Γ := ℚₜ ×ₜ ℚₜ)
      (((Mor.fst ≤ᵣ ratMaxOp) ∧ₜ (Mor.snd ≤ᵣ ratMaxOp)) ∧ₜ
       (forallₜ ((((Mor.fst ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((Mor.snd ∘ Mor.fst) ≤ᵣ Mor.snd)) ⇒ₜ
         ((ratMaxOp ∘ Mor.fst) ≤ᵣ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := ℚₜ ×ₜ ℚₜ
  let a : Γ₀ ⟶ ℚₜ := Mor.fst
  let b : Γ₀ ⟶ ℚₜ := Mor.snd
  let diff := a -ᵣ b
  orElimValid (ratLeDecidable diff ratZeroT)
    (let C1 : Pred Γ₀ := diff ≤ᵣ ratZeroT
     let hALeB : C1 ⊢ₜ (a ≤ᵣ b) := iffValidBwd (ratSubNonnegIff a b)
       (predCong (ratLeCong ratNegZero_cong (ratPoly2 a b (.neg (.sub (.atom 0) (.atom 1))) (.sub (.atom 1) (.atom 0)) rfl))
         (iffValidFwd (ratNegLeIff diff ratZeroT) (entailsRefl C1)))
     let hBit : C1 ⊢ₜ ((ratPosBit ∘ diff) =ₜ natZeroT) := ratPosBitNonpos (entailsRefl C1)
     let hMaxEq : C1 ⊢ₜ (ratMaxOp =ₜ b) :=
       eqTrans
         (eqCong (natCaseMor ℚₜ) (eqPairIntro hBit (eqReflEntails C1 (Mor.pair b a))))
         (entailsOfValid C1 (eqOfProof (natCaseZero_cong b a)))
     let hLe1 : C1 ⊢ₜ ((a ≤ᵣ ratMaxOp) ∧ₜ (b ≤ᵣ ratMaxOp)) :=
       andIntro (predEqCongR ratLeOp a (eqSymm hMaxEq) hALeB)
         (predEqCongR ratLeOp b (eqSymm hMaxEq) (ratLeRefl C1 b))
     let hLub1 : C1 ⊢ₜ forallₜ ((((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd)) ⇒ₜ
         ((ratMaxOp ∘ Mor.fst) ≤ᵣ Mor.snd)) :=
       forallIntro (impIntro
         (let ctxF := (C1 ∘ Mor.fst) ∧ₜ (((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd))
          let hMaxEqF : ctxF ⊢ₜ ((ratMaxOp ∘ Mor.fst) =ₜ (b ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _)
              (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst ratMaxOp b) (entailsSubst Mor.fst hMaxEq))
          predEqCongL ratLeOp (eqSymm hMaxEqF) Mor.snd (andElim2Ctx (andElim2Ctx (entailsRefl ctxF)))))
     andIntro hLe1 hLub1)
    (let C2 : Pred Γ₀ := ¬ₜ (diff ≤ᵣ ratZeroT)
     let hPos : C2 ⊢ₜ (ratZeroT <ᵣ diff) := ratNotLeToLt (entailsRefl C2)
     let hBLeA : C2 ⊢ₜ (b ≤ᵣ a) := ratLeOfLt (iffValidBwd (ratSubPosIff b a) hPos)
     let eqNum1 : natNumT (Γ := Γ₀) 1 ≅ natSucT (natZeroT (Γ := Γ₀)) :=
       Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ₀)
     let hBit : C2 ⊢ₜ ((ratPosBit ∘ diff) =ₜ natSucT natZeroT) :=
       eqTrans (ratPosBitPos hPos) (entailsOfValid C2 (eqOfProof eqNum1))
     let hMaxEq : C2 ⊢ₜ (ratMaxOp =ₜ a) :=
       eqTrans
         (eqCong (natCaseMor ℚₜ) (eqPairIntro hBit (eqReflEntails C2 (Mor.pair b a))))
         (entailsOfValid C2 (eqOfProof (natCaseSuc_cong natZeroT b a)))
     let hLe2 : C2 ⊢ₜ ((a ≤ᵣ ratMaxOp) ∧ₜ (b ≤ᵣ ratMaxOp)) :=
       andIntro (predEqCongR ratLeOp a (eqSymm hMaxEq) (ratLeRefl C2 a))
         (predEqCongR ratLeOp b (eqSymm hMaxEq) hBLeA)
     let hLub2 : C2 ⊢ₜ forallₜ ((((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd)) ⇒ₜ
         ((ratMaxOp ∘ Mor.fst) ≤ᵣ Mor.snd)) :=
       forallIntro (impIntro
         (let ctxF := (C2 ∘ Mor.fst) ∧ₜ (((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd))
          let hMaxEqF : ctxF ⊢ₜ ((ratMaxOp ∘ Mor.fst) =ₜ (a ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _)
              (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst ratMaxOp a) (entailsSubst Mor.fst hMaxEq))
          predEqCongL ratLeOp (eqSymm hMaxEqF) Mor.snd (andElim1Ctx (andElim2Ctx (entailsRefl ctxF)))))
     andIntro hLe2 hLub2))
  (by dsimp only; exact orElimValid_extEq _ _ _)

private theorem ratMaxSpecUniv_isPure : ratMaxSpecUniv.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratPosBit_isPure; have _ := @natCaseMor_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := @ratPosBitNonpos_isPure; have _ := @ratPosBitPos_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratSubNonnegIff_isPure; have _ := @ratSubPosIff_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratLeRefl_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := @rNegZero_cong_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @predEqCongR_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratMinSpecUniv :
    Valid (Γ := ℚₜ ×ₜ ℚₜ)
      (((ratMinOp ≤ᵣ Mor.fst) ∧ₜ (ratMinOp ≤ᵣ Mor.snd)) ∧ₜ
       (forallₜ (((Mor.snd ≤ᵣ (Mor.fst ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (Mor.snd ∘ Mor.fst))) ⇒ₜ
         (Mor.snd ≤ᵣ (ratMinOp ∘ Mor.fst))))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := ℚₜ ×ₜ ℚₜ
  let a : Γ₀ ⟶ ℚₜ := Mor.fst
  let b : Γ₀ ⟶ ℚₜ := Mor.snd
  let diff := a -ᵣ b
  orElimValid (ratLeDecidable diff ratZeroT)
    (let C1 : Pred Γ₀ := diff ≤ᵣ ratZeroT
     let hALeB : C1 ⊢ₜ (a ≤ᵣ b) := iffValidBwd (ratSubNonnegIff a b)
       (predCong (ratLeCong ratNegZero_cong (ratPoly2 a b (.neg (.sub (.atom 0) (.atom 1))) (.sub (.atom 1) (.atom 0)) rfl))
         (iffValidFwd (ratNegLeIff diff ratZeroT) (entailsRefl C1)))
     let hBit : C1 ⊢ₜ ((ratPosBit ∘ diff) =ₜ natZeroT) := ratPosBitNonpos (entailsRefl C1)
     let hMinEq : C1 ⊢ₜ (ratMinOp =ₜ a) :=
       eqTrans
         (eqCong (natCaseMor ℚₜ) (eqPairIntro hBit (eqReflEntails C1 (Mor.pair a b))))
         (entailsOfValid C1 (eqOfProof (natCaseZero_cong a b)))
     let hLe1 : C1 ⊢ₜ ((ratMinOp ≤ᵣ a) ∧ₜ (ratMinOp ≤ᵣ b)) :=
       andIntro (predEqCongL ratLeOp (eqSymm hMinEq) a (ratLeRefl C1 a))
         (predEqCongL ratLeOp (eqSymm hMinEq) b hALeB)
     let hGlb1 : C1 ⊢ₜ forallₜ (((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst))) ⇒ₜ
         (Mor.snd ≤ᵣ (ratMinOp ∘ Mor.fst))) :=
       forallIntro (impIntro
         (let ctxF := (C1 ∘ Mor.fst) ∧ₜ ((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst)))
          let hMinEqF : ctxF ⊢ₜ ((ratMinOp ∘ Mor.fst) =ₜ (a ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _)
              (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst ratMinOp a) (entailsSubst Mor.fst hMinEq))
          predEqCongR ratLeOp Mor.snd (eqSymm hMinEqF) (andElim1Ctx (andElim2Ctx (entailsRefl ctxF)))))
     andIntro hLe1 hGlb1)
    (let C2 : Pred Γ₀ := ¬ₜ (diff ≤ᵣ ratZeroT)
     let hPos : C2 ⊢ₜ (ratZeroT <ᵣ diff) := ratNotLeToLt (entailsRefl C2)
     let hBLeA : C2 ⊢ₜ (b ≤ᵣ a) := ratLeOfLt (iffValidBwd (ratSubPosIff b a) hPos)
     let eqNum1 : natNumT (Γ := Γ₀) 1 ≅ natSucT (natZeroT (Γ := Γ₀)) :=
       Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ₀)
     let hBit : C2 ⊢ₜ ((ratPosBit ∘ diff) =ₜ natSucT natZeroT) :=
       eqTrans (ratPosBitPos hPos) (entailsOfValid C2 (eqOfProof eqNum1))
     let hMinEq : C2 ⊢ₜ (ratMinOp =ₜ b) :=
       eqTrans
         (eqCong (natCaseMor ℚₜ) (eqPairIntro hBit (eqReflEntails C2 (Mor.pair a b))))
         (entailsOfValid C2 (eqOfProof (natCaseSuc_cong natZeroT a b)))
     let hLe2 : C2 ⊢ₜ ((ratMinOp ≤ᵣ a) ∧ₜ (ratMinOp ≤ᵣ b)) :=
       andIntro (predEqCongL ratLeOp (eqSymm hMinEq) a hBLeA)
         (predEqCongL ratLeOp (eqSymm hMinEq) b (ratLeRefl C2 b))
     let hGlb2 : C2 ⊢ₜ forallₜ (((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst))) ⇒ₜ
         (Mor.snd ≤ᵣ (ratMinOp ∘ Mor.fst))) :=
       forallIntro (impIntro
         (let ctxF := (C2 ∘ Mor.fst) ∧ₜ ((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst)))
          let hMinEqF : ctxF ⊢ₜ ((ratMinOp ∘ Mor.fst) =ₜ (b ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _)
              (entailsCong (Protop.Proof.refl _) (eqSubstMap Mor.fst ratMinOp b) (entailsSubst Mor.fst hMinEq))
          predEqCongR ratLeOp Mor.snd (eqSymm hMinEqF) (andElim2Ctx (andElim2Ctx (entailsRefl ctxF)))))
     andIntro hLe2 hGlb2))
  (by dsimp only; exact orElimValid_extEq _ _ _)

private theorem ratMinSpecUniv_isPure : ratMinSpecUniv.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratPosBit_isPure; have _ := @natCaseMor_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := @ratPosBitNonpos_isPure; have _ := @ratPosBitPos_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratSubNonnegIff_isPure; have _ := @ratSubPosIff_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratLeRefl_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := @rNegZero_cong_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @predEqCongR_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def ratMaxSpec {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (((a ≤ᵣ ratMax a b) ∧ₜ (b ≤ᵣ ratMax a b)) ∧ₜ
          (forallₜ ((((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd)) ⇒ₜ
            ((ratMax a b ∘ Mor.fst) ≤ᵣ Mor.snd)))) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqLe : (((Mor.fst ≤ᵣ ratMaxOp) ∧ₜ (Mor.snd ≤ᵣ ratMaxOp)) ∘ m) ≅ ((a ≤ᵣ ratMax a b) ∧ₜ (b ≤ᵣ ratMax a b)) :=
    andSubst m _ _ ⟫ andCong
      (ratLeSubst m Mor.fst ratMaxOp ⟫ ratLeCong pa (Protop.Proof.refl (ratMax a b)))
      (ratLeSubst m Mor.snd ratMaxOp ⟫ ratLeCong pb (Protop.Proof.refl (ratMax a b)))
  let mF := m ×ₘ Mor.id (X := ℚₜ)
  let eqA1 : ((Mor.fst ∘ Mor.fst) ∘ mF) ≅ (a ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst mF ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst m Mor.fst) ⟫ Proof.compCongL pa Mor.fst
  let eqB1 : ((Mor.snd ∘ Mor.fst) ∘ mF) ≅ (b ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst mF ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫ Proof.compCongL pb Mor.fst
  let eqMax1 : ((ratMaxOp ∘ Mor.fst) ∘ mF) ≅ (ratMax a b ∘ Mor.fst) :=
    Protop.Proof.ass ratMaxOp Mor.fst mF ⟫ Proof.compCongR ratMaxOp (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass ratMaxOp m Mor.fst)
  let eqSnd : (Mor.snd ∘ mF) ≅ Mor.snd := Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqLub := forallSubst m _ ⟫ forallCong
    (impSubst mF _ _ ⟫ impCong
      (andSubst mF _ _ ⟫ andCong (ratLeSubst mF _ _ ⟫ ratLeCong eqA1 eqSnd) (ratLeSubst mF _ _ ⟫ ratLeCong eqB1 eqSnd))
      (ratLeSubst mF _ _ ⟫ ratLeCong eqMax1 eqSnd))
  entailsOfValid θ (validCong (andSubst m _ _ ⟫ andCong eqLe eqLub) (validSubst m ratMaxSpecUniv))

def ratMinSpec {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (((ratMin a b ≤ᵣ a) ∧ₜ (ratMin a b ≤ᵣ b)) ∧ₜ
          (forallₜ (((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst))) ⇒ₜ
            (Mor.snd ≤ᵣ (ratMin a b ∘ Mor.fst))))) :=
  let m := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eqLe : (((ratMinOp ≤ᵣ Mor.fst) ∧ₜ (ratMinOp ≤ᵣ Mor.snd)) ∘ m) ≅ ((ratMin a b ≤ᵣ a) ∧ₜ (ratMin a b ≤ᵣ b)) :=
    andSubst m _ _ ⟫ andCong
      (ratLeSubst m ratMinOp Mor.fst ⟫ ratLeCong (Protop.Proof.refl (ratMin a b)) pa)
      (ratLeSubst m ratMinOp Mor.snd ⟫ ratLeCong (Protop.Proof.refl (ratMin a b)) pb)
  let mF := m ×ₘ Mor.id (X := ℚₜ)
  let eqA1 : ((Mor.fst ∘ Mor.fst) ∘ mF) ≅ (a ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst mF ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst m Mor.fst) ⟫ Proof.compCongL pa Mor.fst
  let eqB1 : ((Mor.snd ∘ Mor.fst) ∘ mF) ≅ (b ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst mF ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd m Mor.fst) ⟫ Proof.compCongL pb Mor.fst
  let eqMin1 : ((ratMinOp ∘ Mor.fst) ∘ mF) ≅ (ratMin a b ∘ Mor.fst) :=
    Protop.Proof.ass ratMinOp Mor.fst mF ⟫ Proof.compCongR ratMinOp (Proof.fstProdMap m Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass ratMinOp m Mor.fst)
  let eqSnd : (Mor.snd ∘ mF) ≅ Mor.snd := Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqGlb := forallSubst m _ ⟫ forallCong
    (impSubst mF _ _ ⟫ impCong
      (andSubst mF _ _ ⟫ andCong (ratLeSubst mF _ _ ⟫ ratLeCong eqSnd eqA1) (ratLeSubst mF _ _ ⟫ ratLeCong eqSnd eqB1))
      (ratLeSubst mF _ _ ⟫ ratLeCong eqSnd eqMin1))
  entailsOfValid θ (validCong (andSubst m _ _ ⟫ andCong eqLe eqGlb) (validSubst m ratMinSpecUniv))

private def ratLtOfSqLtUniv :
    (((ratZeroT ≤ᵣ (Mor.fst (X := ℚₜ) (Y := ℚₜ))) ∧ₜ (ratZeroT ≤ᵣ Mor.snd)) ∧ₜ
     ((Mor.fst *ᵣ Mor.fst) <ᵣ (Mor.snd *ᵣ Mor.snd))) ⊢ₜ
    (Mor.fst <ᵣ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let a : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let b : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let ant := ((ratZeroT ≤ᵣ a) ∧ₜ (ratZeroT ≤ᵣ b)) ∧ₜ ((a *ᵣ a) <ᵣ (b *ᵣ b))
  let ha : ant ⊢ₜ (ratZeroT ≤ᵣ a) := entailsTrans (andElim1 _ _) (andElim1 _ _)
  let hb : ant ⊢ₜ (ratZeroT ≤ᵣ b) := entailsTrans (andElim1 _ _) (andElim2 _ _)
  let hsq : ant ⊢ₜ ((a *ᵣ a) <ᵣ (b *ᵣ b)) := andElim2 _ _
  orElimCtx (entailsOfValid ant (ratLeDecidable b a))
    (let C1 := ant ∧ₜ (b ≤ᵣ a)
     let hBLeA := andElim2 _ _
     let hBbLeAb : C1 ⊢ₜ ((b *ᵣ b) ≤ᵣ (a *ᵣ b)) :=
       ratMulLeMonoR hBLeA (entailsTrans (andElim1 _ _) hb)
     let hAbLeAa : C1 ⊢ₜ ((a *ᵣ b) ≤ᵣ (a *ᵣ a)) :=
       predCong (ratLeCong (ratMulComm_cong b a) (ratMulComm_cong a a))
         (ratMulLeMonoR hBLeA (entailsTrans (andElim1 _ _) ha))
     let hSqLe := ratLeTrans hBbLeAb hAbLeAa
     ffElimCtx (ratLtIrrefl (ratLtOfLtOfLe (entailsTrans (andElim1 _ _) hsq) hSqLe)) (a <ᵣ b))
    (ratNotLeToLt (andElim2 _ _)))
  (orElimCtx_extEq _ _ _)

def ratLtOfSqLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (hb : θ ⊢ₜ (ratZeroT ≤ᵣ b))
    (hsq : θ ⊢ₜ ((a *ᵣ a) <ᵣ (b *ᵣ b))) :
    θ ⊢ₜ (a <ᵣ b) :=
  let p := Mor.pair a b
  let pa := Protop.Proof.pair1 a b; let pb := Protop.Proof.pair2 a b
  let eq1 := ratLeSubst p ratZeroT Mor.fst ⟫ ratLeCong (ratZeroSubst p) pa
  let eq2 := ratLeSubst p ratZeroT Mor.snd ⟫ ratLeCong (ratZeroSubst p) pb
  let eq3 := ratLtSubst p (Mor.fst *ᵣ Mor.fst) (Mor.snd *ᵣ Mor.snd) ⟫
    ratLtCong (binComp ratMul p Mor.fst Mor.fst ⟫ binCong ratMul pa pa)
      (binComp ratMul p Mor.snd Mor.snd ⟫ binCong ratMul pb pb)
  let eqCon := ratLtSubst p Mor.fst Mor.snd ⟫ ratLtCong pa pb
  entailsTrans (andIntro (andIntro ha hb) hsq)
    (entailsCong (andSubst p _ _ ⟫ andCong (andSubst p _ _ ⟫ andCong eq1 eq2) eq3) eqCon (entailsSubst p ratLtOfSqLtUniv))

theorem ratHalf_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratHalf a).isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; prove_pure

theorem ratHalfAddSelf_cong_isPure {Γ : Ob} {a : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) :
    (ratHalfAddSelf_cong a).isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvZero_cong_isPure
  prove_pure

theorem ratMaxOp_isPure : ratMaxOp.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratPosBit_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := @natCaseT_isPure
  prove_pure

theorem ratMinOp_isPure : ratMinOp.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratPosBit_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := @natCaseT_isPure
  prove_pure

theorem ratMax_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMax a b).isPure = Bool.true := by
  have _ := ratMaxOp_isPure; prove_pure

theorem ratMin_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMin a b).isPure = Bool.true := by
  have _ := ratMinOp_isPure; prove_pure

theorem ratMaxSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMaxSubst σ a b).isPure = Bool.true := by
  have _ := ratMaxOp_isPure; prove_pure

theorem ratMinSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMinSubst σ a b).isPure = Bool.true := by
  have _ := ratMinOp_isPure; prove_pure

theorem ratMaxCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂} (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratMaxCong ha hb).isPure = Bool.true := by
  have _ := ratMaxOp_isPure; prove_pure

theorem ratMinCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂} (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratMinCong ha hb).isPure = Bool.true := by
  have _ := ratMinOp_isPure; prove_pure

theorem ratMaxSpec_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMaxSpec θ a b).isPure = Bool.true := by
  have _ := ratMaxSpecUniv_isPure; have _ := ratMaxOp_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem ratMinSpec_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMinSpec θ a b).isPure = Bool.true := by
  have _ := ratMinSpecUniv_isPure; have _ := ratMinOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem ratLtOfSqLtUniv_isPure : ratLtOfSqLtUniv.isPure = Bool.true := by
  have _ := ratOb_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := ratMul_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratLtOfSqLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {hb : θ ⊢ₜ (ratZeroT ≤ᵣ b)} {hsq : θ ⊢ₜ ((a *ᵣ a) <ᵣ (b *ᵣ b))}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) (hhsq : hsq.isPure = Bool.true) :
    (ratLtOfSqLt ha hb hsq).isPure = Bool.true := by
  have _ := ratLtOfSqLtUniv_isPure; have _ := ratMul_isPure; have _ := ratLeOp_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  have _ := @andSubst_isPure
  prove_pure

-- Midpoint, density, Archimedean property, and ratLeOfForallAddPow2
def ratMid {Γ : Ob} (a b : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratHalf (a +ᵣ b)

def ratMidSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℚₜ) :
    (ratMid a b ∘ σ) ≅ ratMid (a ∘ σ) (b ∘ σ) :=
  binComp ratMul σ (a +ᵣ b) _ ⟫
  binCong ratMul (binComp ratAdd σ a b)
    (ratPow2InvSubst σ (natSucT natZeroT) ⟫
     ratPow2InvCong (Protop.Proof.ass Mor.suc natZeroT σ ⟫ Proof.compCongR Mor.suc (natZeroSubst σ)))

def ratMidCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    ratMid a₁ b₁ ≅ ratMid a₂ b₂ :=
  binCong ratMul (binCong ratAdd ha hb) (Protop.Proof.refl _)

def ratMidSpec {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ b)) :
    θ ⊢ₜ ((a <ᵣ ratMid a b) ∧ₜ (ratMid a b <ᵣ b)) :=
  let hHalfPos := ratPow2InvPos θ (natSucT natZeroT)
  let eqAA : ratHalf (a +ᵣ a) ≅ a :=
    ratPoly2 a (ratPow2InvT (natSucT natZeroT))
      (.mul (.add (.atom 0) (.atom 0)) (.atom 1))
      (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
    ratHalfAddSelf_cong a
  let eqBB : ratHalf (b +ᵣ b) ≅ b :=
    ratPoly2 b (ratPow2InvT (natSucT natZeroT))
      (.mul (.add (.atom 0) (.atom 0)) (.atom 1))
      (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
    ratHalfAddSelf_cong b
  let h1 : θ ⊢ₜ (a <ᵣ ratMid a b) :=
    predCong (ratLtCong eqAA (Protop.Proof.refl _)) (ratMulLtMonoR (ratAddLtMonoR a h) hHalfPos)
  let h2 : θ ⊢ₜ (ratMid a b <ᵣ b) :=
    predCong (ratLtCong (Protop.Proof.refl _) eqBB) (ratMulLtMonoR (ratAddLtMonoL h b) hHalfPos)
  andIntro h1 h2

def ratDense {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (a <ᵣ b)) :
    θ ⊢ₜ existsₜ (((a ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (Mor.snd <ᵣ (b ∘ Mor.fst))) :=
  let t := ratMid a b
  let eqSub : ((((a ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (Mor.snd <ᵣ (b ∘ Mor.fst))) ∘ Mor.pair Mor.id t) ≅
      ((a <ᵣ t) ∧ₜ (t <ᵣ b)) :=
    andSubst (Mor.pair Mor.id t) _ _ ⟫
    andCong
      (ratLtSubst _ _ _ ⟫ ratLtCong (Protop.Proof.ass a Mor.fst _ ⟫ Proof.compCongR a (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId a) (Protop.Proof.pair2 _ _))
      (ratLtSubst _ _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass b Mor.fst _ ⟫ Proof.compCongR b (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId b))
  existsIntroCtx t (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (ratMidSpec h))

private def ratUpperBoundUniv : Valid (Mor.id (X := ℚₜ) <ᵣ ratOfNat (natSucT (ratFloorNatT Mor.id))) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := ℚₜ); let q : ℚₜ ⟶ ℚₜ := Mor.id
    validOfTtEntails
      (orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT q))
        (andElim2Ctx (ratFloorNatSpec (andElim2 _ _)))
        (let C2 := θ ∧ₜ (q ≤ᵣ ratZeroT)
         let hFl0 : C2 ⊢ₜ (ratFloorNatT q =ₜ natZeroT) := ratFloorNatNonposZero (andElim2 _ _)
         let hZeroLtOne : C2 ⊢ₜ (ratZeroT <ᵣ ratOfNat (natSucT (ratFloorNatT q))) :=
           predEqCongR ratLtOp ratZeroT (eqCong ratOfNatMor (eqCong Mor.suc (eqSymm hFl0)))
             (ratOfNatPosOfPos (natZeroLtSuc C2 natZeroT))
         ratLtOfLeOfLt (andElim2 _ _) hZeroLtOne)))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

def ratUpperBound {Γ : Ob} (θ : Pred Γ) (q : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (q <ᵣ ratOfNat (natSucT (ratFloorNatT q))) :=
  let eqSub : ((Mor.id (X := ℚₜ) <ᵣ ratOfNat (natSucT (ratFloorNatT Mor.id))) ∘ q) ≅
      (q <ᵣ ratOfNat (natSucT (ratFloorNatT q))) :=
    ratLtSubst q (Mor.id (X := ℚₜ)) (ratOfNat (natSucT (ratFloorNatT (Mor.id (X := ℚₜ))))) ⟫
    ratLtCong (Protop.Proof.leftId q)
      (ratOfNatSubst q _ ⟫ Proof.compCongR ratOfNatMor
        (Protop.Proof.ass Mor.suc (ratFloorNatT Mor.id) q ⟫ Proof.compCongR Mor.suc
          (ratFloorNatSubst q (Mor.id (X := ℚₜ)) ⟫ ratFloorNatCong (Protop.Proof.leftId q))))
  entailsOfValid θ (validCong eqSub (validSubst q ratUpperBoundUniv))

def ratArchimedean {Γ : Ob} (θ : Pred Γ) (q : Γ ⟶ ℚₜ) :
    θ ⊢ₜ existsₜ ((q ∘ Mor.fst) <ᵣ ratOfNat Mor.snd) :=
  let t := natSucT (ratFloorNatT q)
  let eqSub : (((q ∘ Mor.fst) <ᵣ ratOfNat Mor.snd) ∘ Mor.pair Mor.id t) ≅ (q <ᵣ ratOfNat t) :=
    ratLtSubst (Mor.pair Mor.id t) (q ∘ Mor.fst) (ratOfNat Mor.snd) ⟫
    ratLtCong (Protop.Proof.ass q Mor.fst _ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q)
      (ratOfNatSubst _ Mor.snd ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.pair2 _ _))
  existsIntroCtx t (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (ratUpperBound θ q))

def ratPow2InvWitness {Γ : Ob} (ε : Γ ⟶ ℚₜ) : Γ ⟶ Ob.nat :=
  expBoundT (natSucT (ratFloorNatT (ratInvTotalT ε)))

def ratPow2InvWitnessSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (ε : Γ ⟶ ℚₜ) :
    (ratPow2InvWitness ε ∘ σ) ≅ ratPow2InvWitness (ε ∘ σ) :=
  expBoundSubst σ _ ⟫
  expBoundCong (Protop.Proof.ass Mor.suc _ σ ⟫
    Proof.compCongR Mor.suc (ratFloorNatSubst σ _ ⟫ ratFloorNatCong (Protop.Proof.ass ratInvTotal ε σ)))

def ratPow2InvWitnessCong {Γ : Ob} {ε₁ ε₂ : Γ ⟶ ℚₜ} (h : ε₁ ≅ ε₂) :
    ratPow2InvWitness ε₁ ≅ ratPow2InvWitness ε₂ :=
  expBoundCong (Proof.compCongR Mor.suc (ratFloorNatCong (Proof.compCongR ratInvTotal h)))

private def ratPow2InvLtUniv :
    (ratZeroT (Γ := ℚₜ) <ᵣ Mor.id) ⊢ₜ (ratPow2InvT (ratPow2InvWitness Mor.id) <ᵣ Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let ε := Mor.id (X := ℚₜ)
    let θ : Pred ℚₜ := ratZeroT <ᵣ ε
    let h := entailsRefl θ
    let k := ratPow2InvWitness ε
    let n := natSucT (ratFloorNatT (ratInvTotalT ε))
    let hNe : θ ⊢ₜ (¬ₜ (ε =ₜ ratZeroT)) :=
      notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) h)))
    let hInvProd : θ ⊢ₜ ((ε *ᵣ ratInvTotalT ε) =ₜ ratOneT) := ratMulInvR hNe
    let hInvPos : θ ⊢ₜ (ratZeroT <ᵣ ratInvTotalT ε) := ratInvPos h
    let _ := hInvPos
    let hInvLtN : θ ⊢ₜ (ratInvTotalT ε <ᵣ ratOfNat n) := ratUpperBound θ (ratInvTotalT ε)
    let hNLePow : θ ⊢ₜ (ratOfNat n ≤ᵣ ratOfNat (natPow2T k)) :=
      iffValidBwd (ratOfNatLeIff n (natPow2T k)) (expBoundGe θ n)
    let hInvLtPow : θ ⊢ₜ (ratInvTotalT ε <ᵣ ratOfNat (natPow2T k)) :=
      ratLtOfLtOfLe hInvLtN hNLePow
    let hPosProd : θ ⊢ₜ (ratZeroT <ᵣ (ε *ᵣ ratPow2InvT k)) :=
      ratMulPos h (ratPow2InvPos θ k)
    let hScaled := ratMulLtMonoR hInvLtPow hPosProd
    let pL : (ratInvTotalT ε *ᵣ (ε *ᵣ ratPow2InvT k)) ≅ ((ε *ᵣ ratInvTotalT ε) *ᵣ ratPow2InvT k) :=
      ratPoly3 ε (ratInvTotalT ε) (ratPow2InvT k)
        (.mul (.atom 1) (.mul (.atom 0) (.atom 2)))
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
    let pR : (ratOfNat (natPow2T k) *ᵣ (ε *ᵣ ratPow2InvT k)) ≅ ((ratPow2InvT k *ᵣ ratOfNat (natPow2T k)) *ᵣ ε) :=
      ratPoly3 (ratPow2InvT k) (ratOfNat (natPow2T k)) ε
        (.mul (.atom 1) (.mul (.atom 2) (.atom 0)))
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
    let hRew1 := predCong (ratLtCong pL pR) hScaled
    let hRew2 := predEqCongL ratLtOp (eqBinCong ratMul hInvProd (eqReflEntails θ (ratPow2InvT k))) _ hRew1
    predCong (ratLtCong (ratMulOneL_cong (ratPow2InvT k))
      (binCong ratMul (ratPow2InvMulPow2_cong k) (Protop.Proof.refl ε) ⟫ ratMulOneL_cong ε)) hRew2)
  (by dsimp only; exact predCong_extEq _ _ (predEqCongL_extEq _ _ _ _))

def ratPow2InvLt {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT <ᵣ ε)) :
    θ ⊢ₜ (ratPow2InvT (ratPow2InvWitness ε) <ᵣ ε) :=
  let eqAnt : ((ratZeroT (Γ := ℚₜ) <ᵣ Mor.id) ∘ ε) ≅ (ratZeroT <ᵣ ε) :=
    ratLtSubst ε ratZeroT (Mor.id (X := ℚₜ)) ⟫ ratLtCong (ratZeroSubst ε) (Protop.Proof.leftId ε)
  let eqCon : ((ratPow2InvT (ratPow2InvWitness (Mor.id (X := ℚₜ))) <ᵣ Mor.id) ∘ ε) ≅
      (ratPow2InvT (ratPow2InvWitness ε) <ᵣ ε) :=
    ratLtSubst ε _ _ ⟫
    ratLtCong
      (ratPow2InvSubst ε (ratPow2InvWitness Mor.id) ⟫
       ratPow2InvCong (ratPow2InvWitnessSubst ε (Mor.id (X := ℚₜ)) ⟫ ratPow2InvWitnessCong (Protop.Proof.leftId ε)))
      (Protop.Proof.leftId ε)
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst ε ratPow2InvLtUniv))

def ratPow2InvLtEx {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT <ᵣ ε)) :
    θ ⊢ₜ existsₜ (ratPow2InvT Mor.snd <ᵣ (ε ∘ Mor.fst)) :=
  let k := ratPow2InvWitness ε
  let eqSub : ((ratPow2InvT Mor.snd <ᵣ (ε ∘ Mor.fst)) ∘ Mor.pair Mor.id k) ≅ (ratPow2InvT k <ᵣ ε) :=
    ratLtSubst (Mor.pair Mor.id k) (ratPow2InvT Mor.snd) (ε ∘ Mor.fst) ⟫
    ratLtCong (ratPow2InvSubst _ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id k))
      (Protop.Proof.ass ε Mor.fst _ ⟫ Proof.compCongR ε (Protop.Proof.pair1 Mor.id k) ⟫ Protop.Proof.rightId ε)
  existsIntroCtx k (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (ratPow2InvLt h))

def ratLeOfForallAddPow2 {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ forallₜ ((a ∘ Mor.fst) ≤ᵣ ((b ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))) :
    θ ⊢ₜ (a ≤ᵣ b) := Protop.Proof.delayFalse (fun () =>
  orElimCtx (entailsOfValid θ (ratLeDecidable a b)) (andElim2 _ _)
    (let ant := θ ∧ₜ (¬ₜ (a ≤ᵣ b))
     let hBLtA : ant ⊢ₜ (b <ᵣ a) := ratNotLeToLt (andElim2 _ _)
     let hEpsPos : ant ⊢ₜ (ratZeroT <ᵣ (a -ᵣ b)) := iffValidFwd (ratSubPosIff b a) hBLtA
     let k := ratPow2InvWitness (a -ᵣ b)
     let hPowLt : ant ⊢ₜ (ratPow2InvT k <ᵣ (a -ᵣ b)) := ratPow2InvLt hEpsPos
     let hAddLt : ant ⊢ₜ ((b +ᵣ ratPow2InvT k) <ᵣ a) :=
       predCong (ratLtCong (ratAddComm_cong (ratPow2InvT k) b)
         (ratPoly2 a b (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
         (ratAddLtMonoL hPowLt b)
     let hInst := forallElim (entailsTrans (andElim1 _ _) h) k
     let eqSub : (((a ∘ Mor.fst) ≤ᵣ ((b ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)) ∘ Mor.pair Mor.id k) ≅
         (a ≤ᵣ (b +ᵣ ratPow2InvT k)) :=
       ratLeSubst (Mor.pair Mor.id k) _ _ ⟫
       ratLeCong
         (Protop.Proof.ass a Mor.fst _ ⟫ Proof.compCongR a (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId a)
         (binComp ratAdd _ _ _ ⟫ binCong ratAdd
           (Protop.Proof.ass b Mor.fst _ ⟫ Proof.compCongR b (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId b)
           (ratPow2InvSubst _ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)))
     let hALe : ant ⊢ₜ (a ≤ᵣ (b +ᵣ ratPow2InvT k)) := entailsCong (Protop.Proof.refl ant) eqSub hInst
     ffElimCtx (ratLtIrrefl (ratLtOfLeOfLt hALe hAddLt)) (a ≤ᵣ b)))
  (by dsimp only; exact orElimCtx_extEq _ _ _)

theorem ratMid_isPure {Γ : Ob} {a b : Γ ⟶ ℚₜ} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMid a b).isPure = Bool.true := by
  have _ := @ratHalf_isPure; have _ := ratAdd_isPure; prove_pure

theorem ratMidSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMidSubst σ a b).isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  prove_pure

theorem ratMidCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂} (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratMidCong ha hb).isPure = Bool.true := by
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem ratMidSpec_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a <ᵣ b)} (hh : h.isPure = Bool.true) :
    (ratMidSpec h).isPure = Bool.true := by
  have _ := @ratPow2InvPos_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratDense_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (a <ᵣ b)} (hh : h.isPure = Bool.true) :
    (ratDense h).isPure = Bool.true := by
  have _ := @ratMidSpec_isPure; have _ := @ratMid_isPure; have _ := @existsIntroCtx_isPure
  have _ := ratLtOp_isPure; have _ := ratOb_isPure
  prove_pure

private theorem ratUpperBoundUniv_isPure : ratUpperBoundUniv.isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratFloorNatSpec_isPure; have _ := @ratFloorNatNonposZero_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @natZeroLtSuc_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @predEqCongR_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratFloorNat_isPure; have _ := ratOfNatMor_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratUpperBound_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (ratUpperBound θ q).isPure = Bool.true := by
  have _ := ratUpperBoundUniv_isPure
  have _ := @ratOfNatSubst_isPure; have _ := @ratFloorNatSubst_isPure; have _ := @ratFloorNatCong_isPure
  have _ := ratFloorNat_isPure; have _ := ratOfNatMor_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratArchimedean_isPure {Γ : Ob} {θ : Pred Γ} {q : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (ratArchimedean θ q).isPure = Bool.true := by
  have _ := @ratUpperBound_isPure; have _ := @existsIntroCtx_isPure; have _ := @ratOfNatSubst_isPure
  have _ := ratFloorNat_isPure; have _ := ratOfNatMor_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratPow2InvWitness_isPure {Γ : Ob} {ε : Γ ⟶ ℚₜ} (hε : ε.isPure = Bool.true) :
    (ratPow2InvWitness ε).isPure = Bool.true := by
  have _ := @expBoundT_isPure; have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  prove_pure

theorem ratPow2InvWitnessSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {ε : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (ratPow2InvWitnessSubst σ ε).isPure = Bool.true := by
  have _ := @expBoundSubst_isPure; have _ := @expBoundCong_isPure
  have _ := @ratFloorNatSubst_isPure; have _ := @ratFloorNatCong_isPure
  have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  prove_pure

theorem ratPow2InvWitnessCong_isPure {Γ : Ob} {ε₁ ε₂ : Γ ⟶ ℚₜ} {h : ε₁ ≅ ε₂}
    (hh : h.isPure = Bool.true) :
    (ratPow2InvWitnessCong h).isPure = Bool.true := by
  have _ := @expBoundCong_isPure; have _ := @ratFloorNatCong_isPure
  have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  prove_pure

private theorem ratPow2InvLtUniv_isPure : ratPow2InvLtUniv.isPure = Bool.true := by
  have _ := @ratPow2InvWitness_isPure; have _ := @ratLtIrrefl_isPure; have _ := @ratMulInvR_isPure
  have _ := @ratInvPos_isPure; have _ := @ratUpperBound_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @expBoundGe_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratMulPos_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratMulLtMonoR_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly3_isPure; have _ := @rMulOneL_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := @iffValidBwd_isPure
  have _ := ratInvTotal_isPure; have _ := ratFloorNat_isPure; have _ := expBound_isPure
  have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := ratMul_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratPow2InvLt_isPure {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (ratZeroT <ᵣ ε)} (hh : h.isPure = Bool.true) :
    (ratPow2InvLt h).isPure = Bool.true := by
  have _ := ratPow2InvLtUniv_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvWitnessSubst_isPure; have _ := @ratPow2InvWitnessCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratPow2InvLtEx_isPure {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (ratZeroT <ᵣ ε)} (hh : h.isPure = Bool.true) :
    (ratPow2InvLtEx h).isPure = Bool.true := by
  have _ := @ratPow2InvLt_isPure; have _ := @ratPow2InvWitness_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @existsIntroCtx_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem ratLeOfForallAddPow2_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ forallₜ ((a ∘ Mor.fst) ≤ᵣ ((b ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (ratLeOfForallAddPow2 h).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratSubPosIff_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvLt_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := ratRingOps_isPure; have _ := @rAddComm_cong_isPure; have _ := @ratPoly2_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

end Protop.Analysis
