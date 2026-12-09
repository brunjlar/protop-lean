/-
  Protop/Analysis/RealsAC.lean

  Equivalence of Dedekind and Cauchy reals and sequential Cauchy completeness
  of ℝ_C using the opt-in countable choice axiom extension AC_ℕ (`Protop.AC`):
  - `dedekindToCauchyRel`, `dedekindToCauchyUniq`, `dedekindToCauchyEx`
  - `dedekindToCauchy : ℝ_D ⟶ ℝ_C` and mutual inverses (`ℝ_C ≅ ℝ_D`)
  - Preservation of constants, arithmetic, scaling, order, and distance
  - `CSeq`, `CauchyCSeq`, `mapCSeqToDSeq`, `realCLim`, `realCLimSpec`
  - O(1) structural impurity proofs (`*_not_pure`, zero axioms)
-/
import Protop.AC
import Protop.Analysis.DedekindReal

namespace Protop.Analysis

open Protop.Internal

-- ============================================================
-- 1. Inverse Relation `dedekindToCauchyRel` and Uniqueness
-- ============================================================

def dedekindToCauchyRel : Pred (ℝ_D ×ₜ ℝ_C) := Mor.delayOther (fun () =>
  (cauchyToDedekind ∘ Mor.snd) =ₜ Mor.fst)
  (by dsimp only [Internal.eq, eqOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

theorem dedekindToCauchyRel_isPure : dedekindToCauchyRel.isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure
  have _ := realDOb_isPure
  have _ := realCOb_isPure
  prove_pure

def dedekindToCauchyUniq :
    ((dedekindToCauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (dedekindToCauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd ∘ Mor.fst) =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let Γ := (ℝ_D ×ₜ ℝ_C) ×ₜ ℝ_C
  let x : Γ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let y₁ : Γ ⟶ ℝ_C := Mor.snd ∘ Mor.fst
  let y₂ : Γ ⟶ ℝ_C := Mor.snd
  let eqSub (y : Γ ⟶ ℝ_C) :
      (dedekindToCauchyRel ∘ Mor.pair x y) ≅ ((cauchyToDedekind ∘ y) =ₜ x) :=
    eqSubstMap (Mor.pair x y) (cauchyToDedekind ∘ Mor.snd) Mor.fst ⟫
    eqCongTerm
      (Protop.Proof.ass cauchyToDedekind Mor.snd (Mor.pair x y) ⟫
       Proof.compCongR cauchyToDedekind (Protop.Proof.pair2 x y))
      (Protop.Proof.pair1 x y)
  let C := (dedekindToCauchyRel ∘ Mor.pair x y₁) ∧ₜ (dedekindToCauchyRel ∘ Mor.pair x y₂)
  let h₁ : C ⊢ₜ ((cauchyToDedekind ∘ y₁) =ₜ x) :=
    entailsCong (Protop.Proof.refl C) (eqSub y₁) (andElim1 _ _)
  let h₂ : C ⊢ₜ ((cauchyToDedekind ∘ y₂) =ₜ x) :=
    entailsCong (Protop.Proof.refl C) (eqSub y₂) (andElim2 _ _)
  cauchyToDedekind_mono (eqTrans h₁ (eqSymm h₂)))
  (by dsimp only [cauchyToDedekind_mono, realCLeAntisym]; exact impElim_extEq _ _)

theorem dedekindToCauchyUniq_isPure : dedekindToCauchyUniq.isPure = Bool.true := by
  have _ := dedekindToCauchyRel_isPure
  have _ := cauchyToDedekind_isPure
  have _ := @cauchyToDedekind_mono_isPure
  have _ := realDOb_isPure
  have _ := realCOb_isPure
  prove_pure

-- ============================================================
-- 2. Existence via AC_ℕ (`dedekindToCauchyEx`)
-- ============================================================

private def brRel : Pred ((ℝ_D ×ₜ Ob.nat) ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.delayOther (fun () =>
  bracketTarget (Mor.fst (X := ℝ_D) (Y := Ob.nat)) Mor.snd)
  (by dsimp only [bracketTarget, Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private theorem brRel_isPure : brRel.isPure = Bool.true := by
  have _ := @bracketTarget_isPure
  have _ := realDOb_isPure
  have _ := ratOb_isPure
  prove_pure

private def brTot : Valid (forallₜ (Γ := ℝ_D) (X := Ob.nat) (existsₜ (X := ℚₜ ×ₜ ℚₜ) brRel)) := Protop.Proof.delayFalse (fun () =>
  forallIntroValid (validOfTtEntails (dedekindBracketEx (tt (Γ := ℝ_D ×ₜ Ob.nat)) Mor.fst Mor.snd)))
  (by dsimp only; exact forallIntroValid_extEq _)

private def acΔ : Ob := ℝ_D ×ₜ ((ℚₜ ×ₜ ℚₜ) ^ₜ Ob.nat)
private def acΘ : Ob := Comp (Protop.AC.acNatBody brRel)
private def acInc : acΘ ⟶ acΔ := compInc (Protop.AC.acNatBody brRel)
private def acX : acΘ ⟶ ℝ_D := Mor.delay fun () => Mor.fst ∘ acInc
private def acF : acΘ ⟶ ((ℚₜ ×ₜ ℚₜ) ^ₜ Ob.nat) := Mor.delay fun () => Mor.snd ∘ acInc

private def acPairAt {Ξ : Ob} (σ : Ξ ⟶ acΘ) (k : Ξ ⟶ Ob.nat) : Ξ ⟶ (ℚₜ ×ₜ ℚₜ) :=
  Mor.eval ∘ Mor.pair (acF ∘ σ) k

private def acQAt {Ξ : Ob} (σ : Ξ ⟶ acΘ) (k : Ξ ⟶ Ob.nat) : Ξ ⟶ ℚₜ :=
  Mor.fst ∘ acPairAt σ k

private def acRAt {Ξ : Ob} (σ : Ξ ⟶ acΘ) (k : Ξ ⟶ Ob.nat) : Ξ ⟶ ℚₜ :=
  Mor.snd ∘ acPairAt σ k

private def acBracketAtValid {Ξ : Ob} (σ : Ξ ⟶ acΘ) (k : Ξ ⟶ Ob.nat) :
    Valid (cutL (acX ∘ σ) (acQAt σ k) ∧ₜ
           cutU (acX ∘ σ) (acRAt σ k) ∧ₜ
           ((acRAt σ k -ᵣ acQAt σ k) ≤ᵣ ratPow2InvT k)) :=
  let hValid : Valid (Protop.AC.acNatBody brRel ∘ acInc) := compIncValid (Protop.AC.acNatBody brRel)
  let hSub : Valid (forallₜ (Γ := Ξ) (X := Ob.nat)
      ((brRel ∘ Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘
       ((acInc ∘ σ) ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass (Protop.AC.acNatBody brRel) acInc σ ⟫ forallSubst (acInc ∘ σ) _)
      (validSubst σ hValid)
  let hElim := forallElimValid hSub k
  let τ : Ξ ⟶ (acΔ ×ₜ Ob.nat) := ((acInc ∘ σ) ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id k
  let pTau : τ ≅ Mor.pair (acInc ∘ σ) k :=
    Proof.prodMapPair (acInc ∘ σ) (Mor.id (X := Ob.nat)) Mor.id k ⟫
    Protop.Proof.pairCong (Protop.Proof.rightId (acInc ∘ σ)) (Protop.Proof.leftId k)
  let pFst : ((Mor.fst (X := ℝ_D) (Y := (ℚₜ ×ₜ ℚₜ) ^ₜ Ob.nat) ∘ Mor.fst) ∘ τ) ≅ (acX ∘ σ) :=
    Protop.Proof.ass Mor.fst Mor.fst τ ⟫
    Proof.compCongR Mor.fst (Proof.compCongR Mor.fst pTau ⟫ Protop.Proof.pair1 (acInc ∘ σ) k) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst acInc σ)
  let pEval : ((Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ τ) ≅ acPairAt σ k :=
    Protop.Proof.ass Mor.eval _ τ ⟫
    Proof.compCongR Mor.eval
      (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd τ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.snd Mor.fst τ ⟫
          Proof.compCongR Mor.snd (Proof.compCongR Mor.fst pTau ⟫ Protop.Proof.pair1 (acInc ∘ σ) k) ⟫
          Protop.Proof.sym (Protop.Proof.ass Mor.snd acInc σ))
         (Proof.compCongR Mor.snd pTau ⟫ Protop.Proof.pair2 (acInc ∘ σ) k))
  let pArg : (Mor.pair (Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) (Mor.eval ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ τ) ≅
      Mor.pair (Mor.pair (acX ∘ σ) k) (acPairAt σ k) :=
    Protop.Proof.pairComp _ _ τ ⟫
    Protop.Proof.pairCong
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd τ ⟫
       Protop.Proof.pairCong pFst (Proof.compCongR Mor.snd pTau ⟫ Protop.Proof.pair2 (acInc ∘ σ) k))
      pEval
  let ζ := Mor.pair (Mor.pair (acX ∘ σ) k) (acPairAt σ k)
  let zX : ((Mor.fst (X := ℝ_D) (Y := Ob.nat) ∘ Mor.fst) ∘ ζ) ≅ (acX ∘ σ) :=
    Protop.Proof.ass Mor.fst Mor.fst ζ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫
    Protop.Proof.pair1 (acX ∘ σ) k
  let zK : ((Mor.snd (X := ℝ_D) (Y := Ob.nat) ∘ Mor.fst) ∘ ζ) ≅ k :=
    Protop.Proof.ass Mor.snd Mor.fst ζ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫
    Protop.Proof.pair2 (acX ∘ σ) k
  let zQ : ((Mor.fst (X := ℚₜ) (Y := ℚₜ) ∘ Mor.snd) ∘ ζ) ≅ acQAt σ k :=
    Protop.Proof.ass Mor.fst Mor.snd ζ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _)
  let zR : ((Mor.snd (X := ℚₜ) (Y := ℚₜ) ∘ Mor.snd) ∘ ζ) ≅ acRAt σ k :=
    Protop.Proof.ass Mor.snd Mor.snd ζ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _)
  let eqBr : (brRel ∘ ζ) ≅
      (cutL (acX ∘ σ) (acQAt σ k) ∧ₜ
       cutU (acX ∘ σ) (acRAt σ k) ∧ₜ
       ((acRAt σ k -ᵣ acQAt σ k) ≤ᵣ ratPow2InvT k)) :=
    andSubst ζ _ _ ⟫
    andCong (cutLSubst ζ _ _ ⟫ cutLCong zX zQ)
      (andSubst ζ _ _ ⟫ andCong (cutUSubst ζ _ _ ⟫ cutUCong zX zR)
        (ratLeSubst ζ _ _ ⟫ ratLeCong
          (binComp ratAdd ζ _ _ ⟫ binCong ratAdd zR (Protop.Proof.ass ratNeg _ ζ ⟫ Proof.compCongR ratNeg zQ))
          (ratPow2InvSubst ζ _ ⟫ ratPow2InvCong zK)))
  let eqFull :=
    Protop.Proof.ass _ ((acInc ∘ σ) ×ₘ Mor.id) (Mor.pair Mor.id k) ⟫
    Protop.Proof.ass brRel _ τ ⟫
    Proof.compCongR brRel pArg ⟫
    eqBr
  validCong eqFull hElim

private def acU : (acΘ ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delay fun () =>
  acQAt Mor.fst Mor.snd

private def acUH : Valid (isCauchyPred ∘ Mor.curry acU) := Protop.Proof.delayFalse (fun () =>
  let ctx := (acΘ ×ₜ Ob.nat) ×ₜ Ob.nat
  let θ := tt (Γ := ctx)
  let σ : ctx ⟶ acΘ := Mor.fst ∘ Mor.fst
  let m : ctx ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let n : ctx ⟶ Ob.nat := Mor.snd
  let hm := acBracketAtValid σ m
  let hn := acBracketAtValid σ n
  let qm := acQAt σ m; let rm := acRAt σ m
  let qn := acQAt σ n; let rn := acRAt σ n
  let hQm : θ ⊢ₜ cutL (acX ∘ σ) qm := andElim1Ctx (entailsOfValid θ hm)
  let hRm : θ ⊢ₜ cutU (acX ∘ σ) rm := andElim1Ctx (andElim2Ctx (entailsOfValid θ hm))
  let hWm : θ ⊢ₜ ((rm -ᵣ qm) ≤ᵣ ratPow2InvT m) := andElim2Ctx (andElim2Ctx (entailsOfValid θ hm))
  let hQn : θ ⊢ₜ cutL (acX ∘ σ) qn := andElim1Ctx (entailsOfValid θ hn)
  let hRn : θ ⊢ₜ cutU (acX ∘ σ) rn := andElim1Ctx (andElim2Ctx (entailsOfValid θ hn))
  let hWn : θ ⊢ₜ ((rn -ᵣ qn) ≤ᵣ ratPow2InvT n) := andElim2Ctx (andElim2Ctx (entailsOfValid θ hn))
  let hQmLtRn : θ ⊢ₜ (qm <ᵣ rn) := realDOrdered hQm hRn
  let hQnLtRm : θ ⊢ₜ (qn <ᵣ rm) := realDOrdered hQn hRm
  let hDiff1 : θ ⊢ₜ ((qm -ᵣ qn) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    let hSub1 : θ ⊢ₜ ((qm -ᵣ qn) ≤ᵣ (rn -ᵣ qn)) :=
      ratAddLeMonoL (ratLeOfLt hQmLtRn) (ratNegT qn)
    let h0LtM : θ ⊢ₜ (ratZeroT ≤ᵣ ratPow2InvT m) := ratLeOfLt (ratPow2InvPos θ m)
    let hNLeMN : θ ⊢ₜ (ratPow2InvT n ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
      predCong (ratLeCong (ratAddZeroL_cong (ratPow2InvT n)) (Protop.Proof.refl _))
        (ratAddLeMonoL h0LtM (ratPow2InvT n))
    ratLeTrans hSub1 (ratLeTrans hWn hNLeMN)
  let hDiff2 : θ ⊢ₜ (ratNegT (qm -ᵣ qn) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    let hSub2 : θ ⊢ₜ ((qn -ᵣ qm) ≤ᵣ (rm -ᵣ qm)) :=
      ratAddLeMonoL (ratLeOfLt hQnLtRm) (ratNegT qm)
    let h0LtN : θ ⊢ₜ (ratZeroT ≤ᵣ ratPow2InvT n) := ratLeOfLt (ratPow2InvPos θ n)
    let hMLeMN : θ ⊢ₜ (ratPow2InvT m ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
      predCong (ratLeCong (ratAddZeroR_cong (ratPow2InvT m)) (Protop.Proof.refl _))
        (ratAddLeMonoR (ratPow2InvT m) h0LtN)
    let hFlip : ratNegT (qm -ᵣ qn) ≅ (qn -ᵣ qm) :=
      ratPoly2 qm qn (.neg (.sub (.atom 0) (.atom 1))) (.sub (.atom 1) (.atom 0)) rfl
    predCong (ratLeCong (Protop.Proof.sym hFlip) (Protop.Proof.refl _))
      (ratLeTrans hSub2 (ratLeTrans hWm hMLeMN))
  let hAbs : θ ⊢ₜ (ratAbsT (qm -ᵣ qn) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    iffValidBwd (ratAbsLeIff (qm -ᵣ qn) (ratPow2InvT m +ᵣ ratPow2InvT n)) (andIntro hDiff1 hDiff2)
  let pU1 : (acU ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ≅ qm :=
    Protop.Proof.ass Mor.fst _ _ ⟫
    Proof.compCongR Mor.fst
      (Protop.Proof.ass Mor.eval _ _ ⟫
       Proof.compCongR Mor.eval
         (Protop.Proof.pairComp (acF ∘ Mor.fst) Mor.snd _ ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass acF Mor.fst _ ⟫ Proof.compCongR acF (Protop.Proof.pair1 σ m))
            (Protop.Proof.pair2 σ m)))
  let pU2 : (acU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ≅ qn :=
    Protop.Proof.ass Mor.fst _ _ ⟫
    Proof.compCongR Mor.fst
      (Protop.Proof.ass Mor.eval _ _ ⟫
       Proof.compCongR Mor.eval
         (Protop.Proof.pairComp (acF ∘ Mor.fst) Mor.snd _ ⟫
          Protop.Proof.pairCong
            (Protop.Proof.ass acF Mor.fst _ ⟫ Proof.compCongR acF (Protop.Proof.pair1 σ n))
            (Protop.Proof.pair2 σ n)))
  let eqAbs : (ratAbsT ((acU ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) -ᵣ
                        (acU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ≤ᵣ
               (ratPow2InvT m +ᵣ ratPow2InvT n)) ≅
      (ratAbsT (qm -ᵣ qn) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    ratLeCong (Proof.compCongR ratAbs (binCong ratAdd pU1 (Proof.compCongR ratNeg pU2)))
      (Protop.Proof.refl _)
  cauchyLiftValid acU (validOfTtEntails (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqAbs) hAbs)))
  (by dsimp only [cauchyLiftValid]; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private def acSeq : acΘ ⟶ CauchySeq := Mor.delayOther (fun () => cauchyLift acU acUH)
  (by dsimp only [cauchyLift, compLift]; rfl)
private def acY : acΘ ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ acSeq)
  (by dsimp only [realCProj]; exact Mor.comp_shape_other _ _ (Mor.delayOther_shape _ _))

private def acSeqAtCong {Ξ : Ob} (σ : Ξ ⟶ acΘ) (k : Ξ ⟶ Ob.nat) :
    cauchyAt (acSeq ∘ σ) k ≅ acQAt σ k :=
  cauchyLiftAtComp acU acUH σ k ⟫
  Protop.Proof.ass Mor.fst _ (Mor.pair σ k) ⟫
  Proof.compCongR Mor.fst
    (Protop.Proof.ass Mor.eval _ (Mor.pair σ k) ⟫
     Proof.compCongR Mor.eval
       (Protop.Proof.pairComp (acF ∘ Mor.fst) Mor.snd (Mor.pair σ k) ⟫
        Protop.Proof.pairCong
          (Protop.Proof.ass acF Mor.fst (Mor.pair σ k) ⟫ Proof.compCongR acF (Protop.Proof.pair1 σ k))
          (Protop.Proof.pair2 σ k)))

private def acYEqX : Valid ((cauchyToDedekind ∘ acY) =ₜ acX) := Protop.Proof.delayFalse (fun () =>
  let Γ := acΘ ×ₜ ℚₜ
  let σ : Γ ⟶ acΘ := Mor.fst
  let p : Γ ⟶ ℚₜ := Mor.snd
  let x1 : Γ ⟶ ℝ_D := acX ∘ σ
  let y1 : Γ ⟶ ℝ_C := acY ∘ σ
  let s1 : Γ ⟶ CauchySeq := acSeq ∘ σ
  let hFwd : cutL (cauchyToDedekind ∘ y1) p ⊢ₜ cutL x1 p :=
    let C := cutL (cauchyToDedekind ∘ y1) p
    let eqProj : y1 ≅ (realCProj ∘ s1) := Protop.Proof.ass realCProj acSeq σ
    let eqC : cutL (cauchyToDedekind ∘ y1) p ≅ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ p) s1) :=
      cauchyToDedekindL_cong y1 p ⟫
      realCLtCong (realCOfRatAsProj p) eqProj ⟫
      realCLtProj_cong (realCOfRatSeqMor ∘ p) s1
    let hLtRel : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ p) s1) :=
      entailsCong (Protop.Proof.refl C) eqC (entailsRefl C)
    let C2 := (C ∘ Mor.fst) ∧ₜ
      ((cauchyAt ((realCOfRatSeqMor ∘ p) ∘ Mor.fst) Mor.snd +ᵣ
        (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (s1 ∘ Mor.fst) Mor.snd)
    let k : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let σ2 : (Γ ×ₜ Ob.nat) ⟶ acΘ := σ ∘ Mor.fst
    let p2 : (Γ ×ₜ Ob.nat) ⟶ ℚₜ := p ∘ Mor.fst
    let e := ratPow2InvT k
    let pConst : cauchyAt ((realCOfRatSeqMor ∘ p) ∘ Mor.fst) k ≅ p2 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor p Mor.fst) (Protop.Proof.refl k) ⟫
      realCOfRatSeqAt_cong p2 k
    let pSeq : cauchyAt (s1 ∘ Mor.fst) k ≅ acQAt σ2 k :=
      cauchyAtCong (Protop.Proof.ass acSeq σ Mor.fst) (Protop.Proof.refl k) ⟫
      acSeqAtCong σ2 k
    let hLtK : C2 ⊢ₜ ((p2 +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ acQAt σ2 k) :=
      predCong (ratLtCong (binCong ratAdd pConst (Protop.Proof.refl _)) pSeq) (andElim2 _ _)
    let hPosE3 : C2 ⊢ₜ (ratZeroT <ᵣ (e +ᵣ (e +ᵣ e))) :=
      let h0E := ratPow2InvPos C2 k
      ratLtTrans h0E (predCong (ratLtCong (ratAddZeroR_cong e) (Protop.Proof.refl _))
        (ratAddLtMonoR e (ratLtTrans h0E (predCong (ratLtCong (ratAddZeroR_cong e) (Protop.Proof.refl _))
          (ratAddLtMonoR e h0E)))))
    let hPLtQ : C2 ⊢ₜ (p2 <ᵣ acQAt σ2 k) :=
      ratLtTrans
        (predCong (ratLtCong (ratAddZeroR_cong p2) (Protop.Proof.refl _)) (ratAddLtMonoR p2 hPosE3))
        hLtK
    let hCutQk : C2 ⊢ₜ cutL (acX ∘ σ2) (acQAt σ2 k) :=
      andElim1Ctx (entailsOfValid C2 (acBracketAtValid σ2 k))
    let hCutP2 : C2 ⊢ₜ cutL (x1 ∘ Mor.fst) p2 :=
      entailsCong (Protop.Proof.refl C2)
        (cutLCong (Protop.Proof.sym (Protop.Proof.ass acX σ Mor.fst)) (Protop.Proof.refl p2))
        (realDDownL (ratLeOfLt hPLtQ) hCutQk)
    cauchyLtRelElim hLtRel (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (cutLSubst Mor.fst x1 p)) hCutP2)
  let hBwd : cutL x1 p ⊢ₜ cutL (cauchyToDedekind ∘ y1) p :=
    let hEx := realDRoundedLFwd (entailsRefl (cutL x1 p))
    let C := (cutL x1 p ∘ Mor.fst) ∧ₜ (((p ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x1 ∘ Mor.fst) Mor.snd)
    let p2 : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := p ∘ Mor.fst
    let q' : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let σ2 : (Γ ×ₜ ℚₜ) ⟶ acΘ := σ ∘ Mor.fst
    let hPLtQ' : C ⊢ₜ (p2 <ᵣ q') := andElim1Ctx (andElim2 _ _)
    let hCutQ' : C ⊢ₜ cutL (acX ∘ σ2) q' :=
      entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.ass acX σ Mor.fst) (Protop.Proof.refl q'))
        (andElim2Ctx (andElim2 _ _))
    let hPosDiff : C ⊢ₜ (ratZeroT <ᵣ (q' -ᵣ p2)) :=
      iffValidFwd (ratSubPosIff p2 q') hPLtQ'
    let m := ratPow2InvWitnessFast (q' -ᵣ p2)
    let k := natSucT (natSucT m)
    let e := ratPow2InvT k
    let hWit : C ⊢ₜ (ratPow2InvT m <ᵣ (q' -ᵣ p2)) :=
      ratPow2InvLtFast hPosDiff
    let eq4E : (((e +ᵣ (e +ᵣ e)) +ᵣ e)) ≅ ratPow2InvT m :=
      ratPoly1 e (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
        (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
      binCong ratAdd (ratPow2InvHalf_cong (natSucT m)) (ratPow2InvHalf_cong (natSucT m)) ⟫
      ratPow2InvHalf_cong m
    let hBr := acBracketAtValid σ2 k
    let qk := acQAt σ2 k
    let rk := acRAt σ2 k
    let hCutRk : C ⊢ₜ cutU (acX ∘ σ2) rk := andElim1Ctx (andElim2Ctx (entailsOfValid C hBr))
    let hWk : C ⊢ₜ ((rk -ᵣ qk) ≤ᵣ e) := andElim2Ctx (andElim2Ctx (entailsOfValid C hBr))
    let hQ'LtRk : C ⊢ₜ (q' <ᵣ rk) := realDOrdered hCutQ' hCutRk
    let hRkLeQkE : C ⊢ₜ (rk ≤ᵣ (qk +ᵣ e)) :=
      let hAdd := ratAddLeMonoL hWk qk
      predCong (ratLeCong
        (ratPoly2 rk qk (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
        (ratAddComm_cong e qk)) hAdd
    let hQ'LtQkE : C ⊢ₜ (q' <ᵣ (qk +ᵣ e)) := ratLtOfLtOfLe hQ'LtRk hRkLeQkE
    let hP4ELtQ' : C ⊢ₜ ((p2 +ᵣ ((e +ᵣ (e +ᵣ e)) +ᵣ e)) <ᵣ q') :=
      predCong (ratLtCong (binCong ratAdd (Protop.Proof.refl p2) (Protop.Proof.sym eq4E))
          (ratPoly2 p2 q' (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl))
        (ratAddLtMonoR p2 hWit)
    let hCombined : C ⊢ₜ (((p2 +ᵣ (e +ᵣ (e +ᵣ e))) +ᵣ e) <ᵣ (qk +ᵣ e)) :=
      predCong (ratLtCong
        (ratPoly3 p2 e (e +ᵣ e) (.add (.atom 0) (.add (.add (.atom 1) (.atom 2)) (.atom 1)))
          (.add (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 1)) rfl)
        (Protop.Proof.refl (qk +ᵣ e)))
        (ratLtTrans hP4ELtQ' hQ'LtQkE)
    let hFin : C ⊢ₜ ((p2 +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ qk) :=
      predCong (ratLtCong
        (ratPoly2 (p2 +ᵣ (e +ᵣ (e +ᵣ e))) e (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl)
        (ratPoly2 qk e (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl))
        (ratAddLtMonoL hCombined (ratNegT e))
    let hLtBody : C ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ p2) k +ᵣ (e +ᵣ (e +ᵣ e))) <ᵣ cauchyAt (acSeq ∘ σ2) k) :=
      predCong (ratLtCong
        (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong p2 k)) (Protop.Proof.refl _))
        (Protop.Proof.sym (acSeqAtCong σ2 k)))
        hFin
    let hCauchyLt : C ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ p2) (acSeq ∘ σ2)) :=
      cauchyLtRelIntro k hLtBody
    let eqGoal : (cutL (cauchyToDedekind ∘ y1) p ∘ Mor.fst) ≅
        (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ p2) (acSeq ∘ σ2)) :=
      cutLSubst Mor.fst (cauchyToDedekind ∘ y1) p ⟫
      cutLCong (Protop.Proof.ass cauchyToDedekind y1 Mor.fst ⟫
        Proof.compCongR cauchyToDedekind
          (Protop.Proof.ass (realCProj ∘ acSeq) σ Mor.fst ⟫ Protop.Proof.ass realCProj acSeq σ2))
        (Protop.Proof.refl p2) ⟫
      cauchyToDedekindL_cong (realCProj ∘ (acSeq ∘ σ2)) p2 ⟫
      realCLtCong (realCOfRatAsProj p2) (Protop.Proof.refl _) ⟫
      realCLtProj_cong (realCOfRatSeqMor ∘ p2) (acSeq ∘ σ2)
    existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqGoal) hCauchyLt)
  let eqLeft : cutL ((cauchyToDedekind ∘ acY) ∘ Mor.fst) Mor.snd ≅ cutL (cauchyToDedekind ∘ y1) p :=
    cutLCong (Protop.Proof.ass cauchyToDedekind acY σ) (Protop.Proof.refl p)
  validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (iffIntro
      (entailsTrans (andElim2 (tt ∘ Mor.fst) (cutL ((cauchyToDedekind ∘ acY) ∘ Mor.fst) Mor.snd))
        (entailsCong (Protop.Proof.sym eqLeft) (Protop.Proof.refl _) hFwd))
      (entailsTrans (andElim2 (tt ∘ Mor.fst) (cutL (acX ∘ Mor.fst) Mor.snd))
        (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqLeft) hBwd))))))
  (by dsimp only [validOfTtEntails, realDExtL, realDExt, compIncCancel]; exact validOfEntails_extEq_of_h _ _ (validCong_extEq_of_h _ _ (eqOfProof_extEq _)))

def dedekindToCauchyEx : Valid (existsₜ (X := ℝ_C) dedekindToCauchyRel) := Protop.Proof.delayFalse (fun () =>
  let hChoice : Valid (existsₜ (X := (ℚₜ ×ₜ ℚₜ) ^ₜ Ob.nat) (Protop.AC.acNatBody brRel)) :=
    Protop.AC.acNatLogicValid brRel brTot
  let hRelValid : Valid (dedekindToCauchyRel ∘ Mor.pair acX acY) :=
    validCong
      (Protop.Proof.sym (eqSubstMap (Mor.pair acX acY) (cauchyToDedekind ∘ Mor.snd) Mor.fst ⟫
        eqCongTerm (Protop.Proof.ass cauchyToDedekind Mor.snd (Mor.pair acX acY) ⟫
          Proof.compCongR cauchyToDedekind (Protop.Proof.pair2 acX acY))
          (Protop.Proof.pair1 acX acY)))
      acYEqX
  let hExInc : Protop.AC.acNatBody brRel ⊢ₜ (existsₜ (X := ℝ_C) dedekindToCauchyRel ∘ Mor.fst) :=
    validCong
      (Protop.Proof.sym (Protop.Proof.ass (existsₜ (X := ℝ_C) dedekindToCauchyRel) Mor.fst acInc))
      (existsIntroValidAt acX acY hRelValid)
  existsElimValid hChoice hExInc)
  (by dsimp only; exact existsElimValid_extEq _ _)

-- ============================================================
-- 3. Quotient Map `dedekindToCauchy : ℝ_D ⟶ ℝ_C`, Isomorphism & Preservation
-- ============================================================

def dedekindToCauchy : ℝ_D ⟶ ℝ_C := Mor.delayOther (fun () =>
  the dedekindToCauchyRel dedekindToCauchyEx dedekindToCauchyUniq)
  (by dsimp only; exact the_shape _ _ _)

def cauchyToDedekind_dedekindToCauchy :
    (cauchyToDedekind ∘ dedekindToCauchy) ≅ Mor.id (X := ℝ_D) := Protop.Proof.delayFalse (fun () =>
  let hSpec := theSpec dedekindToCauchyRel dedekindToCauchyEx dedekindToCauchyUniq
  let eqP : (dedekindToCauchyRel ∘ Mor.pair Mor.id dedekindToCauchy) ≅
      ((cauchyToDedekind ∘ dedekindToCauchy) =ₜ Mor.id (X := ℝ_D)) :=
    eqSubstMap (Mor.pair Mor.id dedekindToCauchy) (cauchyToDedekind ∘ Mor.snd) Mor.fst ⟫
    eqCongTerm
      (Protop.Proof.ass cauchyToDedekind Mor.snd (Mor.pair Mor.id dedekindToCauchy) ⟫
       Proof.compCongR cauchyToDedekind (Protop.Proof.pair2 Mor.id dedekindToCauchy))
      (Protop.Proof.pair1 Mor.id dedekindToCauchy)
  proofOfEq (validCong eqP hSpec))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

def dedekindToCauchy_cauchyToDedekind :
    (dedekindToCauchy ∘ cauchyToDedekind) ≅ Mor.id (X := ℝ_C) := Protop.Proof.delayFalse (fun () =>
  let hLeft : (cauchyToDedekind ∘ (dedekindToCauchy ∘ cauchyToDedekind)) ≅ (cauchyToDedekind ∘ Mor.id) :=
    Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind dedekindToCauchy cauchyToDedekind) ⟫
    Proof.compCongL cauchyToDedekind_dedekindToCauchy cauchyToDedekind ⟫
    Protop.Proof.leftId cauchyToDedekind ⟫
    Protop.Proof.sym (Protop.Proof.rightId cauchyToDedekind)
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := ℝ_C)) (eqOfProof hLeft)))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

def dedekindToCauchy_roundtrip {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    (cauchyToDedekind ∘ (dedekindToCauchy ∘ x)) ≅ x :=
  Protop.Proof.sym (Protop.Proof.ass cauchyToDedekind dedekindToCauchy x) ⟫
  Proof.compCongL cauchyToDedekind_dedekindToCauchy x ⟫
  Protop.Proof.leftId x

def dedekindToCauchyOfRat {Γ : Ob} (q : Γ ⟶ ℚₜ) :
    (dedekindToCauchy ∘ realDOfRat q) ≅ realCOfRat q :=
  let hEq : (cauchyToDedekind ∘ (dedekindToCauchy ∘ realDOfRat q)) ≅ (cauchyToDedekind ∘ realCOfRat q) :=
    dedekindToCauchy_roundtrip (realDOfRat q) ⟫ Protop.Proof.sym (cauchyToDedekindOfRat q)
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := Γ)) (eqOfProof hEq))))

def dedekindToCauchyOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    (dedekindToCauchy ∘ realDOfNat n) ≅ realCOfNat n :=
  Proof.compCongR dedekindToCauchy (Protop.Proof.ass realDOfRatMor ratOfNatMor n) ⟫
  dedekindToCauchyOfRat (ratOfNat n) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor n)

def dedekindToCauchyNeg {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    (dedekindToCauchy ∘ realDNegT x) ≅ realCNegT (dedekindToCauchy ∘ x) :=
  let hEq : (cauchyToDedekind ∘ (dedekindToCauchy ∘ realDNegT x)) ≅
      (cauchyToDedekind ∘ realCNegT (dedekindToCauchy ∘ x)) :=
    dedekindToCauchy_roundtrip (realDNegT x) ⟫
    Proof.compCongR realDNeg (Protop.Proof.sym (dedekindToCauchy_roundtrip x)) ⟫
    Protop.Proof.sym (cauchyToDedekindNeg (dedekindToCauchy ∘ x))
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := Γ)) (eqOfProof hEq))))

def dedekindToCauchyAdd {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    (dedekindToCauchy ∘ (x +d y)) ≅ ((dedekindToCauchy ∘ x) +c (dedekindToCauchy ∘ y)) :=
  let hEq : (cauchyToDedekind ∘ (dedekindToCauchy ∘ (x +d y))) ≅
      (cauchyToDedekind ∘ ((dedekindToCauchy ∘ x) +c (dedekindToCauchy ∘ y))) :=
    dedekindToCauchy_roundtrip (x +d y) ⟫
    Proof.compCongR realDAdd
      (Protop.Proof.pairCong (Protop.Proof.sym (dedekindToCauchy_roundtrip x))
        (Protop.Proof.sym (dedekindToCauchy_roundtrip y))) ⟫
    Protop.Proof.sym (cauchyToDedekindAdd (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y))
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := Γ)) (eqOfProof hEq))))

def dedekindToCauchySub {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    (dedekindToCauchy ∘ (x -d y)) ≅ ((dedekindToCauchy ∘ x) -c (dedekindToCauchy ∘ y)) :=
  dedekindToCauchyAdd x (realDNegT y) ⟫
  Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.refl (dedekindToCauchy ∘ x)) (dedekindToCauchyNeg y))

def dedekindToCauchyMul {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    (dedekindToCauchy ∘ (x *d y)) ≅ ((dedekindToCauchy ∘ x) *c (dedekindToCauchy ∘ y)) :=
  let hEq : (cauchyToDedekind ∘ (dedekindToCauchy ∘ (x *d y))) ≅
      (cauchyToDedekind ∘ ((dedekindToCauchy ∘ x) *c (dedekindToCauchy ∘ y))) :=
    dedekindToCauchy_roundtrip (x *d y) ⟫
    Proof.compCongR realDMul
      (Protop.Proof.pairCong (Protop.Proof.sym (dedekindToCauchy_roundtrip x))
        (Protop.Proof.sym (dedekindToCauchy_roundtrip y))) ⟫
    Protop.Proof.sym (cauchyToDedekindMul (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y))
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := Γ)) (eqOfProof hEq))))

def dedekindToCauchyScaleNat {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) :
    (dedekindToCauchy ∘ realDScaleNatT k x) ≅ realCScaleNatT k (dedekindToCauchy ∘ x) :=
  let hEq : (cauchyToDedekind ∘ (dedekindToCauchy ∘ realDScaleNatT k x)) ≅
      (cauchyToDedekind ∘ realCScaleNatT k (dedekindToCauchy ∘ x)) :=
    dedekindToCauchy_roundtrip (realDScaleNatT k x) ⟫
    Proof.compCongR realDScaleNat
      (Protop.Proof.pairCong (Protop.Proof.refl k) (Protop.Proof.sym (dedekindToCauchy_roundtrip x))) ⟫
    Protop.Proof.sym (cauchyToDedekindScaleNat k (dedekindToCauchy ∘ x))
  proofOfEq (validOfTtEntails (cauchyToDedekind_mono (entailsOfValid (tt (Γ := Γ)) (eqOfProof hEq))))

private def iffValidSymm {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) : Valid (ψ ⇔ₜ φ) :=
  andIntroValid (andElim2Valid h) (andElim1Valid h)

def dedekindToCauchyLeIff {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    Valid (((dedekindToCauchy ∘ x) ≤c (dedekindToCauchy ∘ y)) ⇔ₜ (x ≤d y)) :=
  let eqD : ((cauchyToDedekind ∘ (dedekindToCauchy ∘ x)) ≤d (cauchyToDedekind ∘ (dedekindToCauchy ∘ y))) ≅ (x ≤d y) :=
    realDLeCong (dedekindToCauchy_roundtrip x) (dedekindToCauchy_roundtrip y)
  validCong (iffCong (Protop.Proof.refl _) eqD)
    (iffValidSymm (cauchyToDedekindLeIff (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y)))

def dedekindToCauchyLtIff {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    Valid (((dedekindToCauchy ∘ x) <c (dedekindToCauchy ∘ y)) ⇔ₜ (x <d y)) :=
  let eqD : ((cauchyToDedekind ∘ (dedekindToCauchy ∘ x)) <d (cauchyToDedekind ∘ (dedekindToCauchy ∘ y))) ≅ (x <d y) :=
    realDLtCong (dedekindToCauchy_roundtrip x) (dedekindToCauchy_roundtrip y)
  validCong (iffCong (Protop.Proof.refl _) eqD)
    (iffValidSymm (cauchyToDedekindLtIff (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y)))

def dedekindToCauchyDistLe {Γ : Ob} (x y : Γ ⟶ ℝ_D) (ε : Γ ⟶ ℚₜ) :
    Valid (realCDistLe (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y) ε ⇔ₜ realDDistLe x y ε) :=
  let eqD : realDDistLe (cauchyToDedekind ∘ (dedekindToCauchy ∘ x)) (cauchyToDedekind ∘ (dedekindToCauchy ∘ y)) ε ≅
      realDDistLe x y ε :=
    realDDistLeCong (dedekindToCauchy_roundtrip x) (dedekindToCauchy_roundtrip y) (Protop.Proof.refl ε)
  validCong (iffCong (Protop.Proof.refl _) eqD)
    (iffValidSymm (cauchyToDedekindDistLe (dedekindToCauchy ∘ x) (dedekindToCauchy ∘ y) ε))

-- ============================================================
-- 4. Sequential Cauchy Completeness of `ℝ_C` via AC_ℕ (`realCLim`)
-- ============================================================

def CSeq : Ob := ℝ_C ^ₜ Ob.nat

theorem cSeq_isPure : CSeq.isPure = Bool.true := by
  have _ := realCOb_isPure
  prove_pure

def cSeqAt {Γ : Ob} (s : Γ ⟶ CSeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_C :=
  Mor.eval ∘ Mor.pair s n

theorem cSeqAt_isPure {Γ : Ob} {s : Γ ⟶ CSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cSeqAt s n).isPure = Bool.true := by
  have _ := realCOb_isPure
  prove_pure

def cSeqAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CSeq) (n : Γ ⟶ Ob.nat) :
    (cSeqAt s n ∘ σ) ≅ cSeqAt (s ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair s n) σ ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp s n σ)

def cSeqAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : cSeqAt s₁ n₁ ≅ cSeqAt s₂ n₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hs hn)

theorem cSeqAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CSeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cSeqAtSubst σ s n).isPure = Bool.true := by
  have _ := realCOb_isPure
  prove_pure

theorem cSeqAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ CSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (cSeqAtCong hs hn).isPure = Bool.true := by
  have _ := realCOb_isPure
  prove_pure

def isCauchyCSeq : Pred CSeq := Mor.delayOther (fun () =>
  forallₜ (Γ := CSeq) (X := Ob.nat)
    (forallₜ (Γ := CSeq ×ₜ Ob.nat) (X := Ob.nat)
      (realCDistLe
        (cSeqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
        (cSeqAt (Mor.fst ∘ Mor.fst) Mor.snd)
        (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))))
  (by dsimp only [forallₜ, forallOp, eqOp]; exact Mor.comp_shape_other _ _ (Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _)))

theorem isCauchyCSeq_isPure : isCauchyCSeq.isPure = Bool.true := by
  have _ := cSeq_isPure
  have _ := realCOb_isPure
  have _ := ratOb_isPure
  have _ := realCAdd_isPure
  have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure
  have _ := realCLeOp_isPure
  have _ := ratPow2Inv_isPure
  have _ := ratAdd_isPure
  prove_pure

def CauchyCSeq : Ob := Comp isCauchyCSeq

theorem cauchyCSeq_isPure : CauchyCSeq.isPure = Bool.true := by
  have _ := isCauchyCSeq_isPure
  prove_pure

def cauchyCInc : CauchyCSeq ⟶ CSeq := compInc isCauchyCSeq

theorem cauchyCInc_isPure : cauchyCInc.isPure = Bool.true := by
  have _ := isCauchyCSeq_isPure
  prove_pure

def cauchyCAt {Γ : Ob} (s : Γ ⟶ CauchyCSeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_C :=
  cSeqAt (cauchyCInc ∘ s) n

theorem cauchyCAt_isPure {Γ : Ob} {s : Γ ⟶ CauchyCSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyCAt s n).isPure = Bool.true := by
  have _ := cauchyCInc_isPure
  have _ := realCOb_isPure
  prove_pure

def cauchyCAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CauchyCSeq) (n : Γ ⟶ Ob.nat) :
    (cauchyCAt s n ∘ σ) ≅ cauchyCAt (s ∘ σ) (n ∘ σ) :=
  cSeqAtSubst σ (cauchyCInc ∘ s) n ⟫
  cSeqAtCong (Protop.Proof.ass cauchyCInc s σ) (Protop.Proof.refl (n ∘ σ))

def cauchyCAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchyCSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : cauchyCAt s₁ n₁ ≅ cauchyCAt s₂ n₂ :=
  cSeqAtCong (Proof.compCongR cauchyCInc hs) hn

theorem cauchyCAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CauchyCSeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyCAtSubst σ s n).isPure = Bool.true := by
  have _ := cauchyCInc_isPure
  have _ := @cSeqAtSubst_isPure
  have _ := @cSeqAtCong_isPure
  prove_pure

theorem cauchyCAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchyCSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (cauchyCAtCong hs hn).isPure = Bool.true := by
  have _ := cauchyCInc_isPure
  have _ := @cSeqAtCong_isPure
  prove_pure

def cauchyCModulus {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchyCSeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ realCDistLe (cauchyCAt s m) (cauchyCAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
  let ds := cauchyCInc ∘ s
  let body2 : Pred ((CSeq ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    realCDistLe (cSeqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) (cSeqAt (Mor.fst ∘ Mor.fst) Mor.snd)
      (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)
  let hAll : Valid (isCauchyCSeq ∘ ds) :=
    validCong (Protop.Proof.ass isCauchyCSeq cauchyCInc s) (validSubst s (compIncValid isCauchyCSeq))
  let hF1 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (forallₜ (Γ := CSeq ×ₜ Ob.nat) (X := Ob.nat) body2 ∘ (ds ×ₘ Mor.id))) :=
    validCong (forallSubst ds _) hAll
  let hEl1 := forallElimValid hF1 m
  let τ₁ : Γ ⟶ (CSeq ×ₜ Ob.nat) := (ds ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id m
  let pS1 : (Mor.fst ∘ τ₁) ≅ ds :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (ds ×ₘ Mor.id) _) ⟫
    Proof.compCongL (Proof.fstProdMap ds Mor.id) _ ⟫
    Protop.Proof.ass ds Mor.fst _ ⟫ Proof.compCongR ds (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId ds
  let pM1 : (Mor.snd ∘ τ₁) ≅ m :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (ds ×ₘ Mor.id) _) ⟫
    Proof.compCongL (Proof.sndProdMap ds Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id m
  let hF2 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (body2 ∘ (τ₁ ×ₘ Mor.id))) :=
    validCong (Protop.Proof.ass (forallₜ body2) (ds ×ₘ Mor.id) _ ⟫ forallSubst τ₁ body2) hEl1
  let hEl2 := forallElimValid hF2 n
  let τ₂ : Γ ⟶ ((CSeq ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₁ ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id n
  let pT1 : (Mor.fst ∘ τ₂) ≅ τ₁ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (τ₁ ×ₘ Mor.id) _) ⟫
    Proof.compCongL (Proof.fstProdMap τ₁ Mor.id) _ ⟫
    Protop.Proof.ass τ₁ Mor.fst _ ⟫ Proof.compCongR τ₁ (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId τ₁
  let pS2 : ((Mor.fst ∘ Mor.fst) ∘ τ₂) ≅ ds :=
    Protop.Proof.ass Mor.fst Mor.fst τ₂ ⟫ Proof.compCongR Mor.fst pT1 ⟫ pS1
  let pM2 : ((Mor.snd ∘ Mor.fst) ∘ τ₂) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst τ₂ ⟫ Proof.compCongR Mor.snd pT1 ⟫ pM1
  let pN2 : (Mor.snd ∘ τ₂) ≅ n :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (τ₁ ×ₘ Mor.id) _) ⟫
    Proof.compCongL (Proof.sndProdMap τ₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd) _ ⟫
    Protop.Proof.pair2 Mor.id n
  let eqBody : (body2 ∘ τ₂) ≅ realCDistLe (cauchyCAt s m) (cauchyCAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
    realCDistLeSubst τ₂ _ _ _ ⟫
    realCDistLeCong
      (cSeqAtSubst τ₂ _ _ ⟫ cSeqAtCong pS2 pM2)
      (cSeqAtSubst τ₂ _ _ ⟫ cSeqAtCong pS2 pN2)
      (binComp ratAdd τ₂ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst τ₂ _ ⟫ ratPow2InvCong pM2) (ratPow2InvSubst τ₂ _ ⟫ ratPow2InvCong pN2))
  entailsOfValid θ (validCong (Protop.Proof.ass body2 (τ₁ ×ₘ Mor.id) _ ⟫ eqBody) hEl2)

theorem cauchyCModulus_isPure {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchyCSeq) (m n : Γ ⟶ Ob.nat)
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyCModulus θ s m n).isPure = Bool.true := by
  have _ := isCauchyCSeq_isPure; have _ := cauchyCSeq_isPure; have _ := cauchyCInc_isPure
  have _ := cSeq_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCOfRatMor_isPure; have _ := realCLeOp_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  have _ := @realCDistLeSubst_isPure; have _ := @realCDistLeCong_isPure
  have _ := @cSeqAtSubst_isPure; have _ := @cSeqAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  prove_pure

private def mapCSeqBody : (CauchyCSeq ×ₜ Ob.nat) ⟶ ℝ_D := Mor.delay fun () =>
  cauchyToDedekind ∘ cauchyCAt Mor.fst Mor.snd

private theorem mapCSeqBody_isPure : mapCSeqBody.isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure
  have _ := cauchyCSeq_isPure
  have _ := @cauchyCAt_isPure
  prove_pure

private def mapCSeqValid : Valid (isCauchyDSeq ∘ Mor.curry mapCSeqBody) := Protop.Proof.delayFalse (fun () =>
  let g := Mor.curry mapCSeqBody
  let ctx := (CauchyCSeq ×ₜ Ob.nat) ×ₜ Ob.nat
  let θ := tt (Γ := ctx)
  let s : ctx ⟶ CauchyCSeq := Mor.fst ∘ Mor.fst
  let m : ctx ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let n : ctx ⟶ Ob.nat := Mor.snd
  let hMod := cauchyCModulus θ s m n
  let hDMod : θ ⊢ₜ realDDistLe (cauchyToDedekind ∘ cauchyCAt s m) (cauchyToDedekind ∘ cauchyCAt s n)
      (ratPow2InvT m +ᵣ ratPow2InvT n) :=
    iffValidBwd (cauchyToDedekindDistLe (cauchyCAt s m) (cauchyCAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n)) hMod
  let pTerm (k : ctx ⟶ Ob.nat) (pk : Mor.pair (Mor.fst (X := CauchyCSeq) (Y := Ob.nat) ∘ Mor.fst) k ≅ Mor.pair s k := Protop.Proof.refl _) :
      dSeqAt ((g ∘ Mor.fst) ∘ Mor.fst) k ≅ (cauchyToDedekind ∘ cauchyCAt s k) :=
    let _ := pk
    dSeqAtCong (Protop.Proof.ass g Mor.fst Mor.fst) (Protop.Proof.refl k) ⟫
    Protop.Proof.betaExp mapCSeqBody s k ⟫
    Protop.Proof.ass cauchyToDedekind (cauchyCAt Mor.fst Mor.snd) (Mor.pair s k) ⟫
    Proof.compCongR cauchyToDedekind
      (cauchyCAtSubst (Mor.pair s k) Mor.fst Mor.snd ⟫
       cauchyCAtCong (Protop.Proof.pair1 s k) (Protop.Proof.pair2 s k))
  let body2 : Pred ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    realDDistLe
      (dSeqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
      (dSeqAt (Mor.fst ∘ Mor.fst) Mor.snd)
      (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)
  let σ : ctx ⟶ ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) := (g ×ₘ (Mor.id (X := Ob.nat))) ×ₘ (Mor.id (X := Ob.nat))
  let hGm : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ ((g ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫
    Proof.compCongR Mor.fst (Proof.fstProdMap (g ×ₘ Mor.id) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (g ×ₘ Mor.id) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap g Mor.id) Mor.fst
  let hMm : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫
    Proof.compCongR Mor.snd (Proof.fstProdMap (g ×ₘ Mor.id) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (g ×ₘ Mor.id) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap g Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
  let hNm : (Mor.snd ∘ σ) ≅ n :=
    Proof.sndProdMap (g ×ₘ Mor.id) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqBody2 : (body2 ∘ σ) ≅ realDDistLe (cauchyToDedekind ∘ cauchyCAt s m) (cauchyToDedekind ∘ cauchyCAt s n)
      (ratPow2InvT m +ᵣ ratPow2InvT n) :=
    realDDistLeSubst σ _ _ _ ⟫
    realDDistLeCong
      (dSeqAtSubst σ _ _ ⟫ dSeqAtCong hGm hMm ⟫ pTerm m)
      (dSeqAtSubst σ _ _ ⟫ dSeqAtCong hGm hNm ⟫ pTerm n)
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hMm)
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hNm))
  let eqFull : (isCauchyDSeq ∘ g) ≅ forallₜ (forallₜ (body2 ∘ σ)) :=
    forallSubst g _ ⟫ forallCong (forallSubst (g ×ₘ Mor.id) body2)
  validCong (Protop.Proof.sym (eqFull ⟫ forallCong (forallCong eqBody2)))
    (forallIntroValid (forallIntroValid (validOfTtEntails hDMod))))
  (by dsimp only; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private theorem mapCSeqValid_isPure : mapCSeqValid.isPure = Bool.true := by
  have _ := isCauchyDSeq_isPure; have _ := cauchyDSeq_isPure; have _ := dSeq_isPure
  have _ := cauchyCSeq_isPure; have _ := cauchyCInc_isPure; have _ := cSeq_isPure
  have _ := realDOb_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := mapCSeqBody_isPure; have _ := cauchyToDedekind_isPure
  have _ := @cauchyCModulus_isPure; have _ := @cauchyToDedekindDistLe_isPure
  have _ := @cauchyCAtSubst_isPure; have _ := @cauchyCAtCong_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure
  have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @iffValidBwd_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  prove_pure

def mapCSeqToDSeq : CauchyCSeq ⟶ CauchyDSeq := Mor.delayOther (fun () =>
  compLift isCauchyDSeq (Mor.curry mapCSeqBody) mapCSeqValid)
  (by dsimp only [compLift]; rfl)

theorem mapCSeqToDSeq_isPure : mapCSeqToDSeq.isPure = Bool.true := by
  have _ := isCauchyDSeq_isPure
  have _ := mapCSeqBody_isPure
  have _ := mapCSeqValid_isPure
  prove_pure

def mapCSeqToDSeqAt_cong {Γ : Ob} (s : Γ ⟶ CauchyCSeq) (n : Γ ⟶ Ob.nat) :
    cauchyDAt (mapCSeqToDSeq ∘ s) n ≅ (cauchyToDedekind ∘ cauchyCAt s n) :=
  dSeqAtCong
    (Protop.Proof.sym (Protop.Proof.ass cauchyDInc mapCSeqToDSeq s) ⟫
     Proof.compCongL (compLiftComm isCauchyDSeq (Mor.curry mapCSeqBody) mapCSeqValid) s)
    (Protop.Proof.refl n) ⟫
  Protop.Proof.betaExp mapCSeqBody s n ⟫
  Protop.Proof.ass cauchyToDedekind (cauchyCAt Mor.fst Mor.snd) (Mor.pair s n) ⟫
  Proof.compCongR cauchyToDedekind
    (cauchyCAtSubst (Mor.pair s n) Mor.fst Mor.snd ⟫
     cauchyCAtCong (Protop.Proof.pair1 s n) (Protop.Proof.pair2 s n))

theorem mapCSeqToDSeqAt_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchyCSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (mapCSeqToDSeqAt_cong s n).isPure = Bool.true := by
  have _ := cauchyDInc_isPure; have _ := mapCSeqToDSeq_isPure; have _ := mapCSeqValid_isPure
  have _ := mapCSeqBody_isPure; have _ := cauchyToDedekind_isPure; have _ := isCauchyDSeq_isPure
  have _ := cauchyCSeq_isPure; have _ := cauchyCInc_isPure
  have _ := @dSeqAtCong_isPure; have _ := @cauchyCAtSubst_isPure; have _ := @cauchyCAtCong_isPure
  have _ := realDOb_isPure; have _ := dSeq_isPure
  prove_pure

def realCLim : CauchyCSeq ⟶ ℝ_C := Mor.delayOther (fun () =>
  dedekindToCauchy ∘ (realDLim ∘ mapCSeqToDSeq))
  (by dsimp only [dedekindToCauchy]; exact Mor.comp_shape_other _ _ (Mor.delayOther_shape _ _))

def realCLimSpec :
    Valid (forallₜ (Γ := CauchyCSeq) (X := Ob.nat)
      (realCDistLe (realCLim ∘ Mor.fst) (cauchyCAt Mor.fst Mor.snd) (ratPow2InvT Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let s : (CauchyCSeq ×ₜ Ob.nat) ⟶ CauchyCSeq := Mor.fst
  let n : (CauchyCSeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ := tt (Γ := CauchyCSeq ×ₜ Ob.nat)
  let ds := mapCSeqToDSeq ∘ s
  let body : Pred (CauchyDSeq ×ₜ Ob.nat) :=
    realDDistLe (realDLim ∘ Mor.fst) (cauchyDAt Mor.fst Mor.snd) (ratPow2InvT Mor.snd)
  let hElim := forallElimValid (validCong (forallSubst ds body) (validSubst ds realDLimSpec)) n
  let τ := (ds ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id n
  let pTau : τ ≅ Mor.pair ds n :=
    Proof.prodMapPair ds (Mor.id (X := Ob.nat)) Mor.id n ⟫
    Protop.Proof.pairCong (Protop.Proof.rightId ds) (Protop.Proof.leftId n)
  let eqSub : (body ∘ Mor.pair ds n) ≅
      realDDistLe (realDLim ∘ ds) (cauchyDAt ds n) (ratPow2InvT n) :=
    realDDistLeSubst (Mor.pair ds n) _ _ _ ⟫
    realDDistLeCong
      (Protop.Proof.ass realDLim Mor.fst (Mor.pair ds n) ⟫
       Proof.compCongR realDLim (Protop.Proof.pair1 ds n))
      (cauchyDAtSubst (Mor.pair ds n) Mor.fst Mor.snd ⟫
       cauchyDAtCong (Protop.Proof.pair1 ds n) (Protop.Proof.pair2 ds n))
      (ratPow2InvSubst (Mor.pair ds n) Mor.snd ⟫
       ratPow2InvCong (Protop.Proof.pair2 ds n))
  let hDLim : θ ⊢ₜ realDDistLe (realDLim ∘ ds) (cauchyDAt ds n) (ratPow2InvT n) :=
    entailsOfValid θ (validCong (Protop.Proof.ass body (ds ×ₘ Mor.id) (Mor.pair Mor.id n) ⟫
      Proof.compCongR body pTau ⟫ eqSub) hElim)
  let pLim : (realDLim ∘ ds) ≅ (cauchyToDedekind ∘ (realCLim ∘ s)) :=
    Protop.Proof.sym (dedekindToCauchy_roundtrip (realDLim ∘ ds)) ⟫
    Proof.compCongR cauchyToDedekind
      (Proof.compCongR dedekindToCauchy (Protop.Proof.sym (Protop.Proof.ass realDLim mapCSeqToDSeq s)) ⟫
       Protop.Proof.sym (Protop.Proof.ass dedekindToCauchy (realDLim ∘ mapCSeqToDSeq) s))
  let hDLimC : θ ⊢ₜ realDDistLe (cauchyToDedekind ∘ (realCLim ∘ s)) (cauchyToDedekind ∘ cauchyCAt s n)
      (ratPow2InvT n) :=
    predCong (realDDistLeCong pLim (mapCSeqToDSeqAt_cong s n) (Protop.Proof.refl (ratPow2InvT n))) hDLim
  forallIntroValid (validOfTtEntails (iffValidFwd (cauchyToDedekindDistLe (realCLim ∘ s) (cauchyCAt s n) (ratPow2InvT n)) hDLimC)))
  (by dsimp only; exact forallIntroValid_extEq _)

-- ============================================================
-- 5. O(1) Structural Impurity Propagation Proofs (0 Axioms)
-- ============================================================

theorem dedekindToCauchyEx_not_pure : dedekindToCauchyEx.isPure = false :=
  Protop.AC.not_true_is_false fun h => by
    dsimp only [dedekindToCauchyEx] at h
    have h := Proof.delayFalse_isPure_elim h
    have hC : (Protop.AC.acNatLogicValid brRel brTot).isPure = true :=
      Protop.AC.existsElimValid_isPure_elimEx (hEx := Protop.AC.acNatLogicValid brRel brTot) h
    exact Bool.noConfusion (Eq.symm hC ▸ Protop.AC.acNatLogicValid_not_pure brRel brTot)

theorem dedekindToCauchy_not_pure : dedekindToCauchy.isPure = false :=
  Protop.AC.not_true_is_false fun h => by
    dsimp only [dedekindToCauchy] at h
    have h := Mor.delayOther_isPure_elim h
    have hEx : dedekindToCauchyEx.isPure = true :=
      Protop.AC.the_isPure_elimEx dedekindToCauchyRel dedekindToCauchyEx dedekindToCauchyUniq h
    exact Bool.noConfusion (Eq.symm hEx ▸ dedekindToCauchyEx_not_pure)

theorem realCLim_not_pure : realCLim.isPure = false :=
  Protop.AC.not_true_is_false fun h => by
    dsimp only [realCLim] at h
    have h := Mor.delayOther_isPure_elim h
    have hD : dedekindToCauchy.isPure = true := Mor.comp_lhs_isPure h
    exact Bool.noConfusion (Eq.symm hD ▸ dedekindToCauchy_not_pure)

end Protop.Analysis
