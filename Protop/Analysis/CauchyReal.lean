/-
  Protop/Analysis/CauchyReal.lean

  Constructive Cauchy real numbers ℝ_C inside Protop's pure free elementary topos:
  - Sequences `QSeq := ℚₜ ^ₜ Ob.nat` with explicit Cauchy modulus `|s(m) - s(n)| ≤ 2⁻ᵐ + 2⁻ⁿ`.
  - Equivalence relation `|s(n) - t(n)| ≤ 2⁻ⁿ + 2⁻ⁿ` and quotient `ℝ_C`.
  - Pure ring/arithmetic operations (`realCNeg`, `realCAdd`, `realCSub`, `realCScaleNat`, `realCMul`),
    order (`≤c`, `<c`, `realCDistLe`), embeddings (`realCOfRat`, `realCOfNat`),
    `sqrt2C` with `(sqrt2C *c sqrt2C) ≅ realCOfRat (ratNumT 2)`,
    `floorAwayFromGrid`, `sqrt2C_scale_awayFromGrid`, and `roundNearInt`.
  - All constructions and proofs are verified pure (`isPure = true`) with zero Lean axioms.
-/
import Protop.Analysis.Rat

namespace Protop.Analysis

open Protop.Internal

private def ratAbsZeroUniv : ratAbsT (ratZeroT (Γ := Ob.top)) ≅ ratZeroT :=
  Protop.Proof.delayFalse (fun () =>
    proofOfEq (validOfTtEntails (impElim (andElim1Ctx (ratAbsSpec (tt (Γ := Ob.top)) ratZeroT)) (ratLeRefl _ ratZeroT))))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem ratAbsZeroUniv_isPure : ratAbsZeroUniv.isPure = Bool.true := by
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @ratAbsSpec_isPure; have _ := @ratLeRefl_isPure
  have _ := ratZeroUniv_isPure; have _ := ratAbs_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratAbsZero_cong {Γ : Ob} : ratAbsT (ratZeroT (Γ := Γ)) ≅ ratZeroT :=
  Proof.compCongR ratAbs (Protop.Proof.sym (ratZeroSubst (Mor.bang Γ))) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratAbs (ratZeroT (Γ := Ob.top)) (Mor.bang Γ)) ⟫
  Proof.compCongL ratAbsZeroUniv (Mor.bang Γ) ⟫
  ratZeroSubst (Mor.bang Γ)

private theorem ratAbsZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratAbsZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := ratAbsZeroUniv_isPure; have _ := @ratZeroSubst_isPure
  have _ := ratAbs_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratAddPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
  ratLtTrans ha (predCong (ratLtCong (ratAddZeroR_cong a) (Protop.Proof.refl (a +ᵣ b))) (ratAddLtMonoR a hb))

private theorem ratAddPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (ratAddPos ha hb).isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @predCong_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def ratOne_eq_ratOfNatOne {Γ : Ob} : (ratOneT (Γ := Γ)) ≅ ratOfNat (natNumT 1) :=
  Protop.Proof.ass ratOfIntMor intOneUniv (Mor.bang Γ) ⟫
  Proof.compCongR ratOfIntMor (Protop.Proof.ass intOfNatMor (Mor.numeral 1) (Mor.bang Γ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor (natNumT 1))

theorem ratOne_eq_ratOfNatOne_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratOne_eq_ratOfNatOne (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := intOneUniv_isPure
  prove_pure

-- ============================================================
-- 1. Cauchy Sequences `CauchySeq`, Equivalence, Quotient `ℝ_C`
-- ============================================================

def QSeq : Ob := ℚₜ ^ₜ Ob.nat

theorem qSeq_isPure : QSeq.isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

def seqAt {Γ : Ob} (s : Γ ⟶ QSeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  Mor.eval ∘ Mor.pair s n

theorem seqAt_isPure {Γ : Ob} {s : Γ ⟶ QSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (seqAt s n).isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

def seqAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ QSeq) (n : Γ ⟶ Ob.nat) :
    (seqAt s n ∘ σ) ≅ seqAt (s ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair s n) σ ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp s n σ)

def seqAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ QSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : seqAt s₁ n₁ ≅ seqAt s₂ n₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hs hn)

def seqAtCurry {Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ) (n : Γ ⟶ Ob.nat) :
    seqAt (Mor.curry f) n ≅ (f ∘ Mor.pair Mor.id n) :=
  seqAtCong (Protop.Proof.sym (Protop.Proof.rightId (Mor.curry f))) (Protop.Proof.refl n) ⟫
  Protop.Proof.betaExp f Mor.id n

theorem seqAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ QSeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (seqAtSubst σ s n).isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

theorem seqAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ QSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (seqAtCong hs hn).isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

theorem seqAtCurry_isPure {Γ : Ob} {f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ} {n : Γ ⟶ Ob.nat}
    (hf : f.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (seqAtCurry f n).isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

def isCauchyPred : Pred QSeq := Mor.delayOther (fun () =>
  forallₜ (Γ := QSeq) (X := Ob.nat)
    (forallₜ (Γ := QSeq ×ₜ Ob.nat) (X := Ob.nat)
      (ratAbsT (seqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) -ᵣ seqAt (Mor.fst ∘ Mor.fst) Mor.snd) ≤ᵣ
       (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

theorem isCauchyPred_isPure : isCauchyPred.isPure = Bool.true := by
  have _ := qSeq_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def CauchySeq : Ob := Comp isCauchyPred

theorem cauchySeq_isPure : CauchySeq.isPure = Bool.true := by
  have _ := isCauchyPred_isPure
  prove_pure

def cauchyInc : CauchySeq ⟶ QSeq := compInc isCauchyPred

theorem cauchyInc_isPure : cauchyInc.isPure = Bool.true := by
  have _ := isCauchyPred_isPure
  prove_pure

def cauchyAt {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  seqAt (cauchyInc ∘ s) n

theorem cauchyAt_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyAt s n).isPure = Bool.true := by
  have _ := cauchyInc_isPure; have _ := ratOb_isPure
  prove_pure

def cauchyAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    (cauchyAt s n ∘ σ) ≅ cauchyAt (s ∘ σ) (n ∘ σ) :=
  seqAtSubst σ (cauchyInc ∘ s) n ⟫
  seqAtCong (Protop.Proof.ass cauchyInc s σ) (Protop.Proof.refl (n ∘ σ))

def cauchyAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : cauchyAt s₁ n₁ ≅ cauchyAt s₂ n₂ :=
  seqAtCong (Proof.compCongR cauchyInc hs) hn

theorem cauchyAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyAtSubst σ s n).isPure = Bool.true := by
  have _ := cauchyInc_isPure; have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure
  prove_pure

theorem cauchyAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (cauchyAtCong hs hn).isPure = Bool.true := by
  have _ := cauchyInc_isPure; have _ := @seqAtCong_isPure
  prove_pure

def cauchyLift {Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ)
    (hC : Valid (isCauchyPred ∘ Mor.curry f)) : Γ ⟶ CauchySeq :=
  compLift isCauchyPred (Mor.curry f) hC

def cauchyLiftAt {Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ)
    (hC : Valid (isCauchyPred ∘ Mor.curry f)) (n : Γ ⟶ Ob.nat) :
    cauchyAt (cauchyLift f hC) n ≅ (f ∘ Mor.pair Mor.id n) :=
  seqAtCong (compLiftComm isCauchyPred (Mor.curry f) hC) (Protop.Proof.refl n) ⟫
  seqAtCurry f n

def cauchyLiftAtComp {Δ Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ)
    (hC : Valid (isCauchyPred ∘ Mor.curry f)) (σ : Δ ⟶ Γ) (n : Δ ⟶ Ob.nat) :
    cauchyAt (cauchyLift f hC ∘ σ) n ≅ (f ∘ Mor.pair σ n) :=
  seqAtCong (Protop.Proof.sym (Protop.Proof.ass cauchyInc (cauchyLift f hC) σ) ⟫
    Proof.compCongL (compLiftComm isCauchyPred (Mor.curry f) hC) σ) (Protop.Proof.refl n) ⟫
  Protop.Proof.betaExp f σ n

theorem cauchyLift_isPure {Γ : Ob} {f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ}
    {hC : Valid (isCauchyPred ∘ Mor.curry f)}
    (hf : f.isPure = Bool.true) (hhC : hC.isPure = Bool.true) :
    (cauchyLift f hC).isPure = Bool.true := by
  have _ := hf; have _ := isCauchyPred_isPure; have _ := ratOb_isPure
  prove_pure

theorem cauchyLiftAt_isPure {Γ : Ob} {f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ}
    {hC : Valid (isCauchyPred ∘ Mor.curry f)} {n : Γ ⟶ Ob.nat}
    (hf : f.isPure = Bool.true) (hhC : hC.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyLiftAt f hC n).isPure = Bool.true := by
  have _ := isCauchyPred_isPure; have _ := cauchyInc_isPure; have _ := ratOb_isPure
  have _ := @cauchyLift_isPure; have _ := @seqAtCong_isPure; have _ := @seqAtCurry_isPure
  prove_pure

theorem cauchyLiftAtComp_isPure {Δ Γ : Ob} {f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ}
    {hC : Valid (isCauchyPred ∘ Mor.curry f)} {σ : Δ ⟶ Γ} {n : Δ ⟶ Ob.nat}
    (hf : f.isPure = Bool.true) (hhC : hC.isPure = Bool.true)
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyLiftAtComp f hC σ n).isPure = Bool.true := by
  have _ := isCauchyPred_isPure; have _ := cauchyInc_isPure; have _ := ratOb_isPure
  have _ := @cauchyLift_isPure; have _ := @seqAtCong_isPure
  prove_pure

-- Unfold `isCauchyPred ∘ s` for an arbitrary `s : Γ ⟶ QSeq` cleanly!
def cauchyPredSubst {Γ : Ob} (s : Γ ⟶ QSeq) :
    (isCauchyPred ∘ s) ≅
    forallₜ (Γ := Γ) (X := Ob.nat)
      (forallₜ (Γ := Γ ×ₜ Ob.nat) (X := Ob.nat)
        (ratAbsT (seqAt ((s ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) -ᵣ
                  seqAt ((s ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ≤ᵣ
         (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))) :=
  let s1 := Mor.fst (X := QSeq) (Y := Ob.nat) ∘ Mor.fst (X := QSeq ×ₜ Ob.nat) (Y := Ob.nat)
  let m1 := Mor.snd (X := QSeq) (Y := Ob.nat) ∘ Mor.fst (X := QSeq ×ₜ Ob.nat) (Y := Ob.nat)
  let n1 : ((QSeq ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let body : Pred ((QSeq ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    ratAbsT (seqAt s1 m1 -ᵣ seqAt s1 n1) ≤ᵣ (ratPow2InvT m1 +ᵣ ratPow2InvT n1)
  let σ : ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ ((QSeq ×ₜ Ob.nat) ×ₜ Ob.nat) := (s ×ₘ Mor.id) ×ₘ Mor.id
  let hS1 : (s1 ∘ σ) ≅ ((s ∘ Mor.fst) ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (s ×ₘ Mor.id) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (s ×ₘ Mor.id) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap s Mor.id) Mor.fst
  let hM1 : (m1 ∘ σ) ≅ Mor.snd ∘ Mor.fst :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (s ×ₘ Mor.id) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (s ×ₘ Mor.id) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap s Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
  let hN1 : (n1 ∘ σ) ≅ Mor.snd :=
    Proof.sndProdMap (s ×ₘ Mor.id) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let hBody : (body ∘ σ) ≅
      (ratAbsT (seqAt ((s ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) -ᵣ
                seqAt ((s ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ≤ᵣ
       (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)) :=
    ratLeSubst σ _ _ ⟫
    ratLeCong
      (Protop.Proof.ass ratAbs _ σ ⟫ Proof.compCongR ratAbs
        (binComp ratAdd σ _ _ ⟫ binCong ratAdd
          (seqAtSubst σ s1 m1 ⟫ seqAtCong hS1 hM1)
          (Protop.Proof.ass ratNeg _ σ ⟫ Proof.compCongR ratNeg (seqAtSubst σ s1 n1 ⟫ seqAtCong hS1 hN1))))
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst σ m1 ⟫ ratPow2InvCong hM1)
        (ratPow2InvSubst σ n1 ⟫ ratPow2InvCong hN1))
  forallSubst s _ ⟫ forallCong (forallSubst (s ×ₘ Mor.id) body ⟫ forallCong hBody)

theorem cauchyPredSubst_isPure {Γ : Ob} {s : Γ ⟶ QSeq} (hs : s.isPure = Bool.true) :
    (cauchyPredSubst s).isPure = Bool.true := by
  have _ := qSeq_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratPow2InvCong_isPure
  prove_pure

def cauchyLiftValid {Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ)
    (h : Valid (ratAbsT ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) -ᵣ
                         (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ≤ᵣ
                (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))) :
    Valid (isCauchyPred ∘ Mor.curry f) :=
  let eqSub := cauchyPredSubst (Mor.curry f)
  let f1 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)
  let f2 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
  let hS : seqAt ((Mor.curry f ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ≅ f1 :=
    seqAtCong (Protop.Proof.ass (Mor.curry f) Mor.fst Mor.fst) (Protop.Proof.refl _) ⟫
    Protop.Proof.betaExp f (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)
  let hS2 : seqAt ((Mor.curry f ∘ Mor.fst) ∘ Mor.fst) Mor.snd ≅ f2 :=
    seqAtCong (Protop.Proof.ass (Mor.curry f) Mor.fst Mor.fst) (Protop.Proof.refl _) ⟫
    Protop.Proof.betaExp f (Mor.fst ∘ Mor.fst) Mor.snd
  let eqBody : (ratAbsT (seqAt ((Mor.curry f ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) -ᵣ
                         seqAt ((Mor.curry f ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ≤ᵣ
                (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)) ≅
      (ratAbsT (f1 -ᵣ f2) ≤ᵣ (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)) :=
    ratLeCong (Proof.compCongR ratAbs (binCong ratAdd hS (Proof.compCongR ratNeg hS2)))
      (Protop.Proof.refl _)
  validCong (Protop.Proof.sym (eqSub ⟫ forallCong (forallCong eqBody))) (forallIntroValid (forallIntroValid h))

private theorem cauchyLiftValid_extEq {Γ : Ob} (f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ)
    (h : Valid (ratAbsT ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) -ᵣ
                         (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ≤ᵣ
                (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))) :
    (cauchyLiftValid f h).extEq = false := by
  dsimp only [cauchyLiftValid]
  exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _)

theorem cauchyLiftValid_isPure {Γ : Ob} {f : (Γ ×ₜ Ob.nat) ⟶ ℚₜ}
    {h : Valid (ratAbsT ((f ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) -ᵣ
                         (f ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ≤ᵣ
                (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (cauchyLiftValid f h).isPure = Bool.true := by
  have _ := isCauchyPred_isPure; have _ := @cauchyPredSubst_isPure; have _ := @seqAtCong_isPure
  have _ := ratOb_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def cauchyModulus {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s m -ᵣ cauchyAt s n) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
  let hValid : Valid (isCauchyPred ∘ (cauchyInc ∘ s)) :=
    Protop.Proof.sym (Protop.Proof.ass isCauchyPred cauchyInc s) ⟫ validSubst s (compIncValid isCauchyPred)
  let hAll1 := entailsCong (Protop.Proof.refl θ) (cauchyPredSubst (cauchyInc ∘ s)) (entailsOfValid θ hValid)
  let hInst1 := forallElim hAll1 m
  let σ1 := Mor.pair Mor.id m
  let s' := cauchyInc ∘ s
  let inner : Pred ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    ratAbsT (seqAt ((s' ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) -ᵣ
             seqAt ((s' ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ≤ᵣ
    (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)
  let hAll2 := entailsCong (Protop.Proof.refl θ) (forallSubst σ1 inner) hInst1
  let hInst2 := forallElim hAll2 n
  let σ2 := Mor.pair Mor.id n
  let τ : Γ ⟶ ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) := (σ1 ×ₘ Mor.id) ∘ σ2
  let hFstTau : ((s' ∘ Mor.fst) ∘ Mor.fst) ∘ τ ≅ s' :=
    Protop.Proof.ass (s' ∘ Mor.fst) Mor.fst τ ⟫
    Proof.compCongR (s' ∘ Mor.fst)
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst (σ1 ×ₘ Mor.id) σ2) ⟫
       Proof.compCongL (Proof.fstProdMap σ1 Mor.id) σ2 ⟫
       Protop.Proof.ass σ1 Mor.fst σ2 ⟫
       Proof.compCongR σ1 (Protop.Proof.pair1 Mor.id n) ⟫
       Protop.Proof.rightId σ1) ⟫
    Protop.Proof.ass s' Mor.fst σ1 ⟫ Proof.compCongR s' (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId s'
  let hMTau : (Mor.snd ∘ Mor.fst) ∘ τ ≅ m :=
    Protop.Proof.ass Mor.snd Mor.fst τ ⟫
    Proof.compCongR Mor.snd
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst (σ1 ×ₘ Mor.id) σ2) ⟫
       Proof.compCongL (Proof.fstProdMap σ1 Mor.id) σ2 ⟫
       Protop.Proof.ass σ1 Mor.fst σ2 ⟫
       Proof.compCongR σ1 (Protop.Proof.pair1 Mor.id n) ⟫
       Protop.Proof.rightId σ1) ⟫
    Protop.Proof.pair2 Mor.id m
  let hNTau : (Mor.snd : ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) ∘ τ ≅ n :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (σ1 ×ₘ Mor.id) σ2) ⟫
    Proof.compCongL (Proof.sndProdMap σ1 Mor.id ⟫ Protop.Proof.leftId Mor.snd) σ2 ⟫
    Protop.Proof.pair2 Mor.id n
  let eqOut : ((inner ∘ (σ1 ×ₘ Mor.id)) ∘ σ2) ≅
      (ratAbsT (cauchyAt s m -ᵣ cauchyAt s n) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    Protop.Proof.ass inner (σ1 ×ₘ Mor.id) σ2 ⟫
    ratLeSubst τ _ _ ⟫
    ratLeCong
      (Protop.Proof.ass ratAbs _ τ ⟫ Proof.compCongR ratAbs
        (binComp ratAdd τ _ _ ⟫ binCong ratAdd
          (seqAtSubst τ ((s' ∘ Mor.fst) ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ seqAtCong hFstTau hMTau)
          (Protop.Proof.ass ratNeg _ τ ⟫ Proof.compCongR ratNeg
            (seqAtSubst τ ((s' ∘ Mor.fst) ∘ Mor.fst) Mor.snd ⟫ seqAtCong hFstTau hNTau))))
      (binComp ratAdd τ _ _ ⟫ binCong ratAdd (ratPow2InvSubst τ _ ⟫ ratPow2InvCong hMTau)
        (ratPow2InvSubst τ _ ⟫ ratPow2InvCong hNTau))
  entailsCong (Protop.Proof.refl θ) eqOut hInst2

def cauchyModulusDiff {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((cauchyAt s m ≤ᵣ (cauchyAt s n +ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n))) ∧ₜ
          (cauchyAt s n ≤ᵣ (cauchyAt s m +ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)))) :=
  iffValidFwd (ratAbsSubLeIff (cauchyAt s m) (cauchyAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n))
    (cauchyModulus θ s m n)

theorem cauchyModulus_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {m n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true)
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyModulus θ s m n).isPure = Bool.true := by
  have _ := isCauchyPred_isPure; have _ := cauchyInc_isPure; have _ := @cauchyPredSubst_isPure
  have _ := @seqAtSubst_isPure; have _ := @seqAtCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratPow2InvCong_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem cauchyModulusDiff_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {m n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true)
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyModulusDiff θ s m n).isPure = Bool.true := by
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @cauchyAt_isPure; have _ := @ratPow2InvT_isPure; have _ := ratAdd_isPure
  prove_pure

def cauchyRel : Pred (CauchySeq ×ₜ CauchySeq) := Mor.delayOther (fun () =>
  forallₜ (Γ := CauchySeq ×ₜ CauchySeq) (X := Ob.nat)
    (ratAbsT (cauchyAt (Mor.fst ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (Mor.snd ∘ Mor.fst) Mor.snd) ≤ᵣ
     (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

theorem cauchyRel_isPure : cauchyRel.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def cauchyRelElim {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s n -ᵣ cauchyAt t n) ≤ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
  let σ := Mor.pair s t
  let body : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) :=
    ratAbsT (cauchyAt (Mor.fst ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (Mor.snd ∘ Mor.fst) Mor.snd) ≤ᵣ
    (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)
  let hAll := entailsCong (Protop.Proof.refl θ) (forallSubst σ body) h
  let hInst := forallElim hAll n
  let τ : Γ ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) := (σ ×ₘ Mor.id) ∘ Mor.pair Mor.id n
  let hFst : (Mor.fst ∘ Mor.fst) ∘ τ ≅ s :=
    Protop.Proof.ass Mor.fst Mor.fst τ ⟫
    Proof.compCongR Mor.fst
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) (Mor.pair Mor.id n)) ⟫
       Proof.compCongL (Proof.fstProdMap σ Mor.id) (Mor.pair Mor.id n) ⟫
       Protop.Proof.ass σ Mor.fst (Mor.pair Mor.id n) ⟫
       Proof.compCongR σ (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId σ) ⟫
    Protop.Proof.pair1 s t
  let hSnd : (Mor.snd ∘ Mor.fst) ∘ τ ≅ t :=
    Protop.Proof.ass Mor.snd Mor.fst τ ⟫
    Proof.compCongR Mor.snd
      (Protop.Proof.sym (Protop.Proof.ass Mor.fst (σ ×ₘ Mor.id) (Mor.pair Mor.id n)) ⟫
       Proof.compCongL (Proof.fstProdMap σ Mor.id) (Mor.pair Mor.id n) ⟫
       Protop.Proof.ass σ Mor.fst (Mor.pair Mor.id n) ⟫
       Proof.compCongR σ (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId σ) ⟫
    Protop.Proof.pair2 s t
  let hN : (Mor.snd : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat) ∘ τ ≅ n :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (σ ×ₘ Mor.id) (Mor.pair Mor.id n)) ⟫
    Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Mor.pair Mor.id n) ⟫
    Protop.Proof.pair2 Mor.id n
  let eqOut : ((body ∘ (σ ×ₘ Mor.id)) ∘ Mor.pair Mor.id n) ≅
      (ratAbsT (cauchyAt s n -ᵣ cauchyAt t n) ≤ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
    Protop.Proof.ass body (σ ×ₘ Mor.id) (Mor.pair Mor.id n) ⟫
    ratLeSubst τ _ _ ⟫
    ratLeCong
      (Protop.Proof.ass ratAbs _ τ ⟫ Proof.compCongR ratAbs
        (binComp ratAdd τ _ _ ⟫ binCong ratAdd
          (cauchyAtSubst τ (Mor.fst ∘ Mor.fst) Mor.snd ⟫ cauchyAtCong hFst hN)
          (Protop.Proof.ass ratNeg _ τ ⟫ Proof.compCongR ratNeg
            (cauchyAtSubst τ (Mor.snd ∘ Mor.fst) Mor.snd ⟫ cauchyAtCong hSnd hN))))
      (binComp ratAdd τ _ _ ⟫ binCong ratAdd (ratPow2InvSubst τ _ ⟫ ratPow2InvCong hN)
        (ratPow2InvSubst τ _ ⟫ ratPow2InvCong hN))
  entailsCong (Protop.Proof.refl θ) eqOut hInst

def cauchyRelIntro {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : (θ ∘ Mor.fst) ⊢ₜ (ratAbsT (cauchyAt (s ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≤ᵣ
                           (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) :
    θ ⊢ₜ (cauchyRel ∘ Mor.pair s t) :=
  let σ := Mor.pair s t
  let body : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) :=
    ratAbsT (cauchyAt (Mor.fst ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (Mor.snd ∘ Mor.fst) Mor.snd) ≤ᵣ
    (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)
  let hFst : (Mor.fst ∘ Mor.fst) ∘ (σ ×ₘ Mor.id) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst (σ ×ₘ Mor.id) ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 s t) Mor.fst
  let hSnd : (Mor.snd ∘ Mor.fst) ∘ (σ ×ₘ Mor.id) ≅ (t ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst (σ ×ₘ Mor.id) ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 s t) Mor.fst
  let hN : (Mor.snd : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat) ∘ (σ ×ₘ Mor.id) ≅ Mor.snd :=
    Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqSub : (body ∘ (σ ×ₘ Mor.id)) ≅
      (ratAbsT (cauchyAt (s ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≤ᵣ
       (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
    ratLeSubst (σ ×ₘ Mor.id) _ _ ⟫
    ratLeCong
      (Protop.Proof.ass ratAbs _ (σ ×ₘ Mor.id) ⟫ Proof.compCongR ratAbs
        (binComp ratAdd (σ ×ₘ Mor.id) _ _ ⟫ binCong ratAdd
          (cauchyAtSubst (σ ×ₘ Mor.id) (Mor.fst ∘ Mor.fst) Mor.snd ⟫ cauchyAtCong hFst hN)
          (Protop.Proof.ass ratNeg _ (σ ×ₘ Mor.id) ⟫ Proof.compCongR ratNeg
            (cauchyAtSubst (σ ×ₘ Mor.id) (Mor.snd ∘ Mor.fst) Mor.snd ⟫ cauchyAtCong hSnd hN))))
      (binComp ratAdd (σ ×ₘ Mor.id) _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst (σ ×ₘ Mor.id) Mor.snd ⟫ ratPow2InvCong hN)
        (ratPow2InvSubst (σ ×ₘ Mor.id) Mor.snd ⟫ ratPow2InvCong hN))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (forallSubst σ body ⟫ forallCong eqSub)) (forallIntro h)

private theorem cauchyRelIntro_extEq {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : (θ ∘ Mor.fst) ⊢ₜ (ratAbsT (cauchyAt (s ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≤ᵣ
                           (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) :
    (cauchyRelIntro h).extEq = false := by
  dsimp only [cauchyRelIntro]
  exact entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _)

private theorem entailsOfImpValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (h : Valid (φ ⇒ₜ ψ)) :
    (entailsOfImpValid h).extEq = false := by
  dsimp only [entailsOfImpValid]
  exact impElim_extEq _ _

private theorem iffToEqEntails_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ (φ ⇔ₜ ψ)) :
    (iffToEqEntails h).extEq = false := by
  dsimp only [iffToEqEntails]
  exact validCong_extEq_of_h _ _ (eqOfProof_extEq _)

private theorem orIntro1Ctx_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ φ) :
    (orIntro1Ctx (ψ := ψ) h).extEq = false := by
  dsimp only [orIntro1Ctx]
  exact entailsTrans_extEq_of_h2 _ _ (validCong_extEq_of_h _ _ (orIntro1Valid_extEq _))

private theorem orIntro2Ctx_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : θ ⊢ₜ ψ) :
    (orIntro2Ctx (φ := φ) h).extEq = false := by
  dsimp only [orIntro2Ctx]
  exact entailsTrans_extEq_of_h2 _ _ (validCong_extEq_of_h _ _ (orIntro2Valid_extEq _))

theorem cauchyRelElim_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)} {n : Γ ⟶ Ob.nat}
    (hh : h.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyRelElim h n).isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure
  prove_pure

theorem cauchyRelIntro_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : (θ ∘ Mor.fst) ⊢ₜ (ratAbsT (cauchyAt (s ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≤ᵣ
                           (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))}
    (hh : h.isPure = Bool.true) :
    (cauchyRelIntro h).isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure
  prove_pure

private def ratPow2Inv3_cong {Γ : Ob} (j : Γ ⟶ Ob.nat) :
    let k := natSucT (natSucT (natSucT j))
    let p2 := ratPow2InvT k +ᵣ ratPow2InvT k
    ((p2 +ᵣ p2) +ᵣ (p2 +ᵣ p2)) ≅ ratPow2InvT j :=
  let h1 := ratPow2InvHalf_cong (natSucT (natSucT j))
  let h2 := ratPow2InvHalf_cong (natSucT j)
  let h3 := ratPow2InvHalf_cong j
  binCong ratAdd (binCong ratAdd h1 h1 ⟫ h2) (binCong ratAdd h1 h1 ⟫ h2) ⟫ h3

private theorem ratPow2Inv3_cong_isPure {Γ : Ob} {j : Γ ⟶ Ob.nat} (hj : j.isPure = Bool.true) :
    (ratPow2Inv3_cong j).isPure = Bool.true := by
  have _ := @ratPow2InvHalf_cong_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def ratPow2Inv2_cong {Γ : Ob} (j : Γ ⟶ Ob.nat) :
    let k := natSucT (natSucT j)
    let p2 := ratPow2InvT k +ᵣ ratPow2InvT k
    (p2 +ᵣ p2) ≅ ratPow2InvT j :=
  let h1 := ratPow2InvHalf_cong (natSucT j)
  let h2 := ratPow2InvHalf_cong j
  binCong ratAdd h1 h1 ⟫ h2

private theorem ratPow2Inv2_cong_isPure {Γ : Ob} {j : Γ ⟶ Ob.nat} (hj : j.isPure = Bool.true) :
    (ratPow2Inv2_cong j).isPure = Bool.true := by
  have _ := @ratPow2InvHalf_cong_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def ratPow2Inv4_cong {Γ : Ob} (j : Γ ⟶ Ob.nat) :
    let k := natSucT (natSucT (natSucT (natSucT j)))
    let p2 := ratPow2InvT k +ᵣ ratPow2InvT k
    let p4 := p2 +ᵣ p2
    let p8 := p4 +ᵣ p4
    (p8 +ᵣ p8) ≅ ratPow2InvT j :=
  let h1 := ratPow2InvHalf_cong (natSucT (natSucT (natSucT j)))
  let h2 := ratPow2InvHalf_cong (natSucT (natSucT j))
  let h3 := ratPow2InvHalf_cong (natSucT j)
  let h4 := ratPow2InvHalf_cong j
  let p4Eq := binCong ratAdd h1 h1 ⟫ h2
  let p8Eq := binCong ratAdd p4Eq p4Eq ⟫ h3
  binCong ratAdd p8Eq p8Eq ⟫ h4

private theorem ratPow2Inv4_cong_isPure {Γ : Ob} {j : Γ ⟶ Ob.nat} (hj : j.isPure = Bool.true) :
    (ratPow2Inv4_cong j).isPure = Bool.true := by
  have _ := @ratPow2InvHalf_cong_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def cauchyRelRefl : Valid (cauchyRel ∘ Mor.pair Mor.id (Mor.id (X := CauchySeq))) := Protop.Proof.delayFalse (fun () =>
  let eqP : (cauchyRel ∘ Mor.pair Mor.id (Mor.id (X := CauchySeq))) ≅
      forallₜ (ratAbsT (cauchyAt Mor.fst Mor.snd -ᵣ cauchyAt Mor.fst Mor.snd) ≤ᵣ
               (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
    forallSubst (Mor.pair Mor.id Mor.id) _ ⟫
    forallCong (ratLeSubst _ _ _ ⟫ ratLeCong
      (Protop.Proof.ass ratAbs _ _ ⟫ Proof.compCongR ratAbs (binComp ratAdd _ _ _ ⟫
        binCong ratAdd
          (cauchyAtSubst _ _ _ ⟫ cauchyAtCong
            (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap _ _) ⟫
              Protop.Proof.sym (Protop.Proof.ass Mor.fst _ Mor.fst) ⟫
              Proof.compCongL (Protop.Proof.pair1 Mor.id Mor.id) Mor.fst ⟫ Protop.Proof.leftId Mor.fst)
            (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))
          (Protop.Proof.ass ratNeg _ _ ⟫ Proof.compCongR ratNeg
            (cauchyAtSubst _ _ _ ⟫ cauchyAtCong
              (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap _ _) ⟫
                Protop.Proof.sym (Protop.Proof.ass Mor.snd _ Mor.fst) ⟫
                Proof.compCongL (Protop.Proof.pair2 Mor.id Mor.id) Mor.fst ⟫ Protop.Proof.leftId Mor.fst)
              (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd)))))
      (binComp ratAdd _ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst _ _ ⟫ ratPow2InvCong (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))
        (ratPow2InvSubst _ _ ⟫ ratPow2InvCong (Proof.sndProdMap _ _ ⟫ Protop.Proof.leftId Mor.snd))))
  let p0 : (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd -ᵣ cauchyAt Mor.fst Mor.snd) ≅ ratZeroT :=
    ratPoly1 (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
  let h0 : Valid (ratAbsT (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd -ᵣ cauchyAt Mor.fst Mor.snd) ≤ᵣ
                  (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
    validOfTtEntails (predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs p0 ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
      (ratLeOfLt (ratAddPos (ratPow2InvPos (tt (Γ := CauchySeq ×ₜ Ob.nat)) Mor.snd) (ratPow2InvPos (tt (Γ := CauchySeq ×ₜ Ob.nat)) Mor.snd))))
  validCong (Protop.Proof.sym eqP) (forallIntroValid h0))
  (by dsimp only; exact validCong_extEq_of_h _ _ (forallIntroValid_extEq _))

private def cauchyRelSymm :
    cauchyRel ⊢ₜ (cauchyRel ∘ Mor.pair Mor.snd Mor.fst) := Protop.Proof.delayFalse (fun () =>
  let C := cauchyRel ∘ Mor.fst
  let s := Mor.fst ∘ (Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat))
  let t := Mor.snd ∘ (Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat))
  let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hRel : cauchyRel ⊢ₜ (cauchyRel ∘ Mor.pair (Mor.fst (X := CauchySeq) (Y := CauchySeq)) Mor.snd) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.sym (Protop.Proof.rightId cauchyRel) ⟫ Proof.compCongR cauchyRel (Protop.Proof.sym Proof.pairEta))
      (entailsRefl cauchyRel)
  let hFstRel : C ⊢ₜ (cauchyRel ∘ Mor.pair s t) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.ass cauchyRel (Mor.pair Mor.fst Mor.snd) Mor.fst ⟫
      Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)) (entailsSubst Mor.fst hRel)
  let hStep := cauchyRelElim hFstRel n
  let pSymm : (cauchyAt s n -ᵣ cauchyAt t n) ≅ ratNegT (cauchyAt t n -ᵣ cauchyAt s n) :=
    ratPoly2 (cauchyAt s n) (cauchyAt t n) (.sub (.atom 0) (.atom 1)) (.neg (.sub (.atom 1) (.atom 0))) rfl
  let hNegAbs : ratAbsT (cauchyAt s n -ᵣ cauchyAt t n) ≅ ratAbsT (cauchyAt t n -ᵣ cauchyAt s n) :=
    Proof.compCongR ratAbs pSymm ⟫ ratAbsNeg_cong (cauchyAt t n -ᵣ cauchyAt s n)
  let hMain : (cauchyRel ∘ Mor.fst) ⊢ₜ
      (ratAbsT (cauchyAt t n -ᵣ cauchyAt s n) ≤ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
    predCong (ratLeCong hNegAbs (Protop.Proof.refl _)) hStep
  cauchyRelIntro hMain)
  (by dsimp only; exact cauchyRelIntro_extEq _)

private def cauchyRelTrans :
    ((cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (cauchyRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ⊢ₜ
      (cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let ant := (cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
             (cauchyRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)
  let s1 := (Mor.fst ∘ Mor.fst : ctx ⟶ CauchySeq) ∘ Mor.fst (X := ctx) (Y := Ob.nat)
  let t1 := (Mor.snd ∘ Mor.fst : ctx ⟶ CauchySeq) ∘ Mor.fst (X := ctx) (Y := Ob.nat)
  let u1 := (Mor.snd : ctx ⟶ CauchySeq) ∘ Mor.fst (X := ctx) (Y := Ob.nat)
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ1 := ant ∘ Mor.fst (X := ctx) (Y := Ob.nat)
  let j : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT (natSucT j))
  let s2 := s1 ∘ Mor.fst; let t2 := t1 ∘ Mor.fst; let u2 := u1 ∘ Mor.fst; let n2 := n ∘ Mor.fst
  let θ2 := θ1 ∘ Mor.fst
  let h12 : θ2 ⊢ₜ (cauchyRel ∘ Mor.pair s2 t2) :=
    let eqP : ((cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∘ (Mor.fst ∘ Mor.fst)) ≅
        (cauchyRel ∘ Mor.pair s2 t2) :=
      Protop.Proof.ass cauchyRel _ _ ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ _ ⟫
        Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst Mor.fst))
          (Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst Mor.fst)))
    entailsCong (Protop.Proof.sym (Protop.Proof.ass ant Mor.fst Mor.fst)) eqP (entailsSubst (Mor.fst ∘ Mor.fst) (andElim1Ctx (entailsRefl ant)))
  let h23 : θ2 ⊢ₜ (cauchyRel ∘ Mor.pair t2 u2) :=
    let eqP : ((cauchyRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ (Mor.fst ∘ Mor.fst)) ≅
        (cauchyRel ∘ Mor.pair t2 u2) :=
      Protop.Proof.ass cauchyRel _ _ ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ _ ⟫
        Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst Mor.fst))
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
    entailsCong (Protop.Proof.sym (Protop.Proof.ass ant Mor.fst Mor.fst)) eqP (entailsSubst (Mor.fst ∘ Mor.fst) (andElim2Ctx (entailsRefl ant)))
  let hs_nk := cauchyModulus θ2 s2 n2 k
  let h12_k := cauchyRelElim h12 k
  let h23_k := cauchyRelElim h23 k
  let hu_kn := cauchyModulus θ2 u2 k n2
  let pDiff : (cauchyAt s2 n2 -ᵣ cauchyAt u2 n2) ≅
      ((((cauchyAt s2 n2 -ᵣ cauchyAt s2 k) +ᵣ (cauchyAt s2 k -ᵣ cauchyAt t2 k)) +ᵣ
        (cauchyAt t2 k -ᵣ cauchyAt u2 k)) +ᵣ (cauchyAt u2 k -ᵣ cauchyAt u2 n2)) :=
    let a := cauchyAt s2 n2; let b := cauchyAt s2 k; let c := cauchyAt t2 k; let d := cauchyAt u2 k; let e := cauchyAt u2 n2
    -- 5 variables: group as (a - b) + (b - e) then split (b - e) via ratPoly4!
    let p1 := ratPoly3 a b e (.sub (.atom 0) (.atom 2)) (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) rfl
    let p2 := ratPoly4 b c d e (.sub (.atom 0) (.atom 3))
      (.add (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) (.sub (.atom 2) (.atom 3))) rfl
    let pAssoc := ratPoly4 (a -ᵣ b) (b -ᵣ c) (c -ᵣ d) (d -ᵣ e)
      (.add (.atom 0) (.add (.add (.atom 1) (.atom 2)) (.atom 3)))
      (.add (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.atom 3)) rfl
    p1 ⟫ binCong ratAdd (Protop.Proof.refl _) p2 ⟫ pAssoc
  let hTri1 := ratAbsAddLe θ2 ((cauchyAt s2 n2 -ᵣ cauchyAt s2 k) +ᵣ (cauchyAt s2 k -ᵣ cauchyAt t2 k) +ᵣ (cauchyAt t2 k -ᵣ cauchyAt u2 k)) (cauchyAt u2 k -ᵣ cauchyAt u2 n2)
  let hTri2 := ratAbsAddLe θ2 ((cauchyAt s2 n2 -ᵣ cauchyAt s2 k) +ᵣ (cauchyAt s2 k -ᵣ cauchyAt t2 k)) (cauchyAt t2 k -ᵣ cauchyAt u2 k)
  let hTri3 := ratAbsAddLe θ2 (cauchyAt s2 n2 -ᵣ cauchyAt s2 k) (cauchyAt s2 k -ᵣ cauchyAt t2 k)
  let hSumAbs : θ2 ⊢ₜ (ratAbsT (cauchyAt s2 n2 -ᵣ cauchyAt u2 n2) ≤ᵣ
      (((ratAbsT (cauchyAt s2 n2 -ᵣ cauchyAt s2 k) +ᵣ ratAbsT (cauchyAt s2 k -ᵣ cauchyAt t2 k)) +ᵣ
        ratAbsT (cauchyAt t2 k -ᵣ cauchyAt u2 k)) +ᵣ ratAbsT (cauchyAt u2 k -ᵣ cauchyAt u2 n2))) :=
    predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratLeTrans hTri1 (ratAddLeMonoL (ratLeTrans hTri2 (ratAddLeMonoL hTri3 _)) _))
  let hSumBd := ratLeTrans hSumAbs (ratAddLeMono (ratAddLeMono (ratAddLeMono hs_nk h12_k) h23_k) hu_kn)
  let p2k := ratPow2InvT k +ᵣ ratPow2InvT k
  let hKPos : θ2 ⊢ₜ (ratZeroT ≤ᵣ p2k) := ratLeOfLt (ratAddPos (ratPow2InvPos θ2 k) (ratPow2InvPos θ2 k))
  let hPad : θ2 ⊢ₜ (((((ratPow2InvT n2 +ᵣ ratPow2InvT k) +ᵣ p2k) +ᵣ p2k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT n2)) ≤ᵣ
      ((ratPow2InvT n2 +ᵣ ratPow2InvT n2) +ᵣ ((p2k +ᵣ p2k) +ᵣ (p2k +ᵣ p2k)))) :=
    let eqL : (((((ratPow2InvT n2 +ᵣ ratPow2InvT k) +ᵣ p2k) +ᵣ p2k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT n2)) +ᵣ ratZeroT) ≅
        (((((ratPow2InvT n2 +ᵣ ratPow2InvT k) +ᵣ p2k) +ᵣ p2k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT n2))) :=
      ratAddZeroR_cong _
    let eqR : ((ratPow2InvT n2 +ᵣ ratPow2InvT n2) +ᵣ ((p2k +ᵣ p2k) +ᵣ (p2k +ᵣ p2k))) ≅
        (((((ratPow2InvT n2 +ᵣ ratPow2InvT k) +ᵣ p2k) +ᵣ p2k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT n2)) +ᵣ p2k) :=
      ratPoly2 (ratPow2InvT n2) (ratPow2InvT k)
        (.add (.add (.atom 0) (.atom 0)) (.add (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))
          (.add (.add (.atom 1) (.atom 1)) (.add (.atom 1) (.atom 1)))))
        (.add (.add (.add (.add (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 1))) (.add (.atom 1) (.atom 1)))
          (.add (.atom 1) (.atom 0))) (.add (.atom 1) (.atom 1))) rfl
    predCong (ratLeCong eqL (Protop.Proof.sym eqR)) (ratAddLeMonoR _ hKPos)
  let hFinal : θ2 ⊢ₜ ((ratAbsT (cauchyAt s1 n -ᵣ cauchyAt u1 n) ∘ Mor.fst) ≤ᵣ
      (((ratPow2InvT n +ᵣ ratPow2InvT n) ∘ Mor.fst) +ᵣ ratPow2InvT j)) :=
    let eqL : (ratAbsT (cauchyAt s1 n -ᵣ cauchyAt u1 n) ∘ Mor.fst) ≅ ratAbsT (cauchyAt s2 n2 -ᵣ cauchyAt u2 n2) :=
      Protop.Proof.ass ratAbs _ Mor.fst ⟫ Proof.compCongR ratAbs
        (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (cauchyAtSubst Mor.fst s1 n)
          (Protop.Proof.ass ratNeg _ Mor.fst ⟫ Proof.compCongR ratNeg (cauchyAtSubst Mor.fst u1 n)))
    let eqR : (((ratPow2InvT n +ᵣ ratPow2InvT n) ∘ Mor.fst) +ᵣ ratPow2InvT j) ≅
        ((ratPow2InvT n2 +ᵣ ratPow2InvT n2) +ᵣ ((p2k +ᵣ p2k) +ᵣ (p2k +ᵣ p2k))) :=
      binCong ratAdd (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n) (ratPow2InvSubst Mor.fst n))
        (Protop.Proof.sym (ratPow2Inv3_cong j))
    predCong (ratLeCong (Protop.Proof.sym eqL) (Protop.Proof.sym eqR)) (ratLeTrans hSumBd hPad)
  cauchyRelIntro (ratLeOfForallAddPow2 (forallIntro hFinal)))
  (by dsimp only; exact cauchyRelIntro_extEq _)

private theorem cauchyRelRefl_isPure : cauchyRelRefl.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratAbsZero_cong_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

private theorem cauchyRelSymm_isPure : cauchyRelSymm.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyRelElim_isPure; have _ := @cauchyRelIntro_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratAbsNeg_cong_isPure
  have _ := @predCong_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

private theorem cauchyRelTrans_isPure : cauchyRelTrans.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyRelElim_isPure; have _ := @cauchyRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratPow2Inv3_cong_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratAbsAddLe_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratAddLeMonoR_isPure; have _ := @ratLeOfForallAddPow2_isPure; have _ := @predCong_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

def cauchyEquiv : EquivRel CauchySeq :=
  EquivRel.mk cauchyRel cauchyRelRefl cauchyRelSymm cauchyRelTrans

theorem cauchyEquiv_isPure : cauchyEquiv.isPure = Bool.true :=
  EquivRel.mk_isPure cauchyRel_isPure cauchyRelRefl_isPure cauchyRelSymm_isPure cauchyRelTrans_isPure

def ℝ_C : Ob := quotOb cauchyEquiv

theorem realCOb_isPure : ℝ_C.isPure = Bool.true :=
  quotOb_isPure cauchyEquiv_isPure

def realCProj : CauchySeq ⟶ ℝ_C := Mor.delayOther (fun () => quotProj cauchyEquiv)
  (by dsimp only [quotProj, compLift]; rfl)

private theorem realCProj_shape : realCProj.shape = .other :=
  Mor.delayOther_shape _ _

theorem realCProj_isPure : realCProj.isPure = Bool.true :=
  Mor.delayOther_isPure (quotProj_isPure cauchyEquiv_isPure)

def realCSound {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) :
    θ ⊢ₜ ((realCProj ∘ s) =ₜ (realCProj ∘ t)) :=
  let σ := Mor.pair s t
  let eqP : (((realCProj ∘ Mor.fst) =ₜ (realCProj ∘ Mor.snd)) ∘ σ) ≅ ((realCProj ∘ s) =ₜ (realCProj ∘ t)) :=
    eqSubstMap σ _ _ ⟫ eqCongTerm
      (Protop.Proof.ass realCProj Mor.fst σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 s t))
      (Protop.Proof.ass realCProj Mor.snd σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair2 s t))
  entailsCong (Protop.Proof.refl θ) eqP (entailsTrans h (entailsSubst σ (quotSound cauchyEquiv)))

private theorem realCSound_extEq {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) :
    (realCSound h).extEq = false := by
  dsimp only [realCSound]
  exact entailsCong_extEq_of_h _ _ _
    (entailsTrans_extEq_of_h2 _ _
      (entailsSubst_extEq _ _ (by dsimp only [quotSound, eqCancelMono]; exact validCong_extEq_of_h _ _ (eqOfProof_extEq _))))

def realCRelOfProjEq {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ ((realCProj ∘ s) =ₜ (realCProj ∘ t))) :
    θ ⊢ₜ (cauchyRel ∘ Mor.pair s t) :=
  let σ := Mor.pair s t
  let eqP : (((realCProj ∘ Mor.fst) =ₜ (realCProj ∘ Mor.snd)) ∘ σ) ≅ ((realCProj ∘ s) =ₜ (realCProj ∘ t)) :=
    eqSubstMap σ _ _ ⟫ eqCongTerm
      (Protop.Proof.ass realCProj Mor.fst σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 s t))
      (Protop.Proof.ass realCProj Mor.snd σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair2 s t))
  entailsTrans (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqP) h)
    (entailsSubst σ (quotRelOfProjEq cauchyEquiv))

theorem realCSound_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)} (hh : h.isPure = Bool.true) :
    (realCSound h).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := @quotSound_isPure
  prove_pure

theorem realCRelOfProjEq_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : θ ⊢ₜ ((realCProj ∘ s) =ₜ (realCProj ∘ t))} (hh : h.isPure = Bool.true) :
    (realCRelOfProjEq h).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := @quotRelOfProjEq_isPure
  prove_pure

def cauchyRelCross {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s m -ᵣ cauchyAt t n) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
  let θ1 := θ ∘ Mor.fst (X := Γ) (Y := Ob.nat)
  let s1 := s ∘ Mor.fst (X := Γ) (Y := Ob.nat); let t1 := t ∘ Mor.fst (X := Γ) (Y := Ob.nat)
  let m1 := m ∘ Mor.fst (X := Γ) (Y := Ob.nat); let n1 := n ∘ Mor.fst (X := Γ) (Y := Ob.nat)
  let j : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT j)
  let hRel1 : θ1 ⊢ₜ (cauchyRel ∘ Mor.pair s1 t1) :=
    entailsCong (Protop.Proof.refl θ1) (Protop.Proof.ass cauchyRel _ Mor.fst ⟫
      Proof.compCongR cauchyRel (Protop.Proof.pairComp s t Mor.fst)) (entailsSubst Mor.fst h)
  let hm := cauchyModulus θ1 s1 m1 k
  let hk := cauchyRelElim hRel1 k
  let hn := cauchyModulus θ1 t1 k n1
  let pDiff := ratPoly3 (cauchyAt s1 m1) (cauchyAt s1 k) (cauchyAt t1 n1)
    (.sub (.atom 0) (.atom 2)) (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) rfl ⟫
    binCong ratAdd (Protop.Proof.refl _)
      (ratPoly3 (cauchyAt s1 k) (cauchyAt t1 k) (cauchyAt t1 n1)
        (.sub (.atom 0) (.atom 2)) (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 1) (.atom 2))) rfl) ⟫
    ratPoly3 (cauchyAt s1 m1 -ᵣ cauchyAt s1 k) (cauchyAt s1 k -ᵣ cauchyAt t1 k) (cauchyAt t1 k -ᵣ cauchyAt t1 n1)
      (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.add (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hTri := ratLeTrans
    (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratLeTrans (ratAbsAddLe θ1 _ _) (ratAddLeMonoL (ratAbsAddLe θ1 _ _) _)))
    (ratAddLeMono (ratAddLeMono hm hk) hn)
  let p4 : ((((ratPow2InvT m1 +ᵣ ratPow2InvT k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k)) +ᵣ
             (ratPow2InvT k +ᵣ ratPow2InvT n1))) ≅
      ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) +ᵣ ((ratPow2InvT k +ᵣ ratPow2InvT k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k))) :=
    ratPoly3 (ratPow2InvT m1) (ratPow2InvT n1) (ratPow2InvT k)
      (.add (.add (.add (.atom 0) (.atom 2)) (.add (.atom 2) (.atom 2))) (.add (.atom 2) (.atom 1)))
      (.add (.add (.atom 0) (.atom 1)) (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))) rfl
  let eqL : (ratAbsT (cauchyAt s m -ᵣ cauchyAt t n) ∘ Mor.fst) ≅ ratAbsT (cauchyAt s1 m1 -ᵣ cauchyAt t1 n1) :=
    Protop.Proof.ass ratAbs _ Mor.fst ⟫ Proof.compCongR ratAbs
      (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (cauchyAtSubst Mor.fst s m)
        (Protop.Proof.ass ratNeg _ Mor.fst ⟫ Proof.compCongR ratNeg (cauchyAtSubst Mor.fst t n)))
  let eqR : (((ratPow2InvT m +ᵣ ratPow2InvT n) ∘ Mor.fst) +ᵣ ratPow2InvT j) ≅
      ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) +ᵣ ((ratPow2InvT k +ᵣ ratPow2InvT k) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k))) :=
    binCong ratAdd (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst m) (ratPow2InvSubst Mor.fst n))
      (Protop.Proof.sym (ratPow2Inv2_cong j))
  ratLeOfForallAddPow2 (forallIntro (predCong (ratLeCong (Protop.Proof.sym eqL) (p4 ⟫ Protop.Proof.sym eqR)) hTri))

theorem cauchyRelCross_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : θ ⊢ₜ (cauchyRel ∘ Mor.pair s t)} {m n : Γ ⟶ Ob.nat}
    (hh : h.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyRelCross h m n).isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := @cauchyModulus_isPure; have _ := @cauchyRelElim_isPure
  have _ := @ratPow2Inv2_cong_isPure; have _ := @ratAbsAddLe_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratLeOfForallAddPow2_isPure
  have _ := @predCong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

-- ============================================================
-- 2. Embeddings & Arithmetic (`realCNeg`, `realCAdd`, `realCScaleNat`, `realCMul`)
-- ============================================================

-- Constant sequence embedding ℚₜ ⟶ ℝ_C
private def constSeqCauchyValid :
    Valid (isCauchyPred ∘ Mor.curry (Mor.fst (X := ℚₜ) (Y := Ob.nat))) := Protop.Proof.delayFalse (fun () =>
  let f := Mor.fst (X := ℚₜ) (Y := Ob.nat)
  let m1 := Mor.snd (X := ℚₜ) (Y := Ob.nat) ∘ Mor.fst
  let n1 : ((ℚₜ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let f1 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) m1
  let f2 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) n1
  let hZero : (f1 -ᵣ f2) ≅ ratZeroT :=
    binCong ratAdd (Protop.Proof.pair1 _ _) (Proof.compCongR ratNeg (Protop.Proof.pair1 _ _)) ⟫
    ratPoly1 (Mor.fst ∘ (Mor.fst : ((ℚₜ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ _)) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
  let hLe : Valid (ratAbsT (f1 -ᵣ f2) ≤ᵣ (ratPow2InvT m1 +ᵣ ratPow2InvT n1)) :=
    validOfTtEntails (predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs hZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
      (ratLeOfLt (ratAddPos (ratPow2InvPos (tt (Γ := (ℚₜ ×ₜ Ob.nat) ×ₜ Ob.nat)) m1) (ratPow2InvPos (tt (Γ := (ℚₜ ×ₜ Ob.nat) ×ₜ Ob.nat)) n1))))
  cauchyLiftValid f hLe)
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

def realCOfRatSeqMor : ℚₜ ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift (Mor.fst (X := ℚₜ) (Y := Ob.nat)) constSeqCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

def realCOfRatMor : ℚₜ ⟶ ℝ_C := Mor.delayOther (fun () =>
  realCProj ∘ realCOfRatSeqMor)
  (Mor.comp_shape_other _ _ realCProj_shape)

private theorem realCOfRatMor_shape : realCOfRatMor.shape = .other :=
  Mor.delayOther_shape _ _

def realCOfRat {Γ : Ob} (q : Γ ⟶ ℚₜ) : Γ ⟶ ℝ_C := realCOfRatMor ∘ q
def realCOfNatMor : Ob.nat ⟶ ℝ_C := Mor.delayOther (fun () => realCOfRatMor ∘ ratOfNatMor)
  (Mor.comp_shape_other _ _ realCOfRatMor_shape)
def realCOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_C := realCOfNatMor ∘ n
def realCZeroUniv : Ob.top ⟶ ℝ_C := Mor.delayOther (fun () => realCOfRatMor ∘ ratZeroUniv)
  (Mor.comp_shape_other _ _ realCOfRatMor_shape)
def realCOneUniv  : Ob.top ⟶ ℝ_C := Mor.delayOther (fun () => realCOfRatMor ∘ ratOneUniv)
  (Mor.comp_shape_other _ _ realCOfRatMor_shape)
def realCZeroT {Γ : Ob} : Γ ⟶ ℝ_C := realCZeroUniv ∘ Mor.bang Γ
def realCOneT  {Γ : Ob} : Γ ⟶ ℝ_C := realCOneUniv ∘ Mor.bang Γ
def realCNumT  {Γ : Ob} (n : Nat) : Γ ⟶ ℝ_C := realCOfNat (natNumT n)

def realCOfRatSeqAt_cong {Γ : Ob} (q : Γ ⟶ ℚₜ) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCOfRatSeqMor ∘ q) n ≅ q :=
  cauchyLiftAtComp Mor.fst constSeqCauchyValid q n ⟫ Protop.Proof.pair1 q n

def realCOfRatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (q : Γ ⟶ ℚₜ) :
    (realCOfRat q ∘ σ) ≅ realCOfRat (q ∘ σ) :=
  Protop.Proof.ass realCOfRatMor q σ

def realCOfNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (realCOfNat n ∘ σ) ≅ realCOfNat (n ∘ σ) :=
  Protop.Proof.ass realCOfNatMor n σ

def realCZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realCZeroT (Γ := Γ) ∘ σ) ≅ realCZeroT :=
  Protop.Proof.ass realCZeroUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realCZeroUniv (Proof.bangComp σ)

def realCOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) : (realCOneT (Γ := Γ) ∘ σ) ≅ realCOneT :=
  Protop.Proof.ass realCOneUniv (Mor.bang Γ) σ ⟫ Proof.compCongR realCOneUniv (Proof.bangComp σ)

private theorem constSeqCauchyValid_isPure : constSeqCauchyValid.isPure = Bool.true := by
  have _ := @cauchyLiftValid_isPure; have _ := @ratAbsZero_cong_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure
  have _ := ratOb_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem realCOfRatSeqMor_isPure : realCOfRatSeqMor.isPure = Bool.true := by
  have _ := constSeqCauchyValid_isPure; have _ := @cauchyLift_isPure; have _ := ratOb_isPure
  prove_pure

theorem realCOfRatMor_isPure : realCOfRatMor.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCOfRatSeqMor_isPure; prove_pure

theorem realCOfRat_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (realCOfRat q).isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; prove_pure

theorem realCOfNatMor_isPure : realCOfNatMor.isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := ratOfNatMor_isPure; prove_pure

theorem realCOfNat_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (realCOfNat n).isPure = Bool.true := by
  have _ := realCOfNatMor_isPure; prove_pure

theorem realCZeroUniv_isPure : realCZeroUniv.isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := ratZeroUniv_isPure; prove_pure

theorem realCOneUniv_isPure : realCOneUniv.isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := ratOneUniv_isPure; prove_pure

theorem realCZeroT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCZeroT (Γ := Γ)).isPure = Bool.true := by
  have _ := realCZeroUniv_isPure; prove_pure

theorem realCOneT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (realCOneT (Γ := Γ)).isPure = Bool.true := by
  have _ := realCOneUniv_isPure; prove_pure

theorem realCNumT_isPure {Γ : Ob} (n : Nat) (hΓ : Γ.isPure = Bool.true) :
    (realCNumT (Γ := Γ) n).isPure = Bool.true := by
  have _ := realCOfNatMor_isPure; prove_pure

theorem realCOfRatSeqAt_cong_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} {n : Γ ⟶ Ob.nat}
    (hq : q.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfRatSeqAt_cong q n).isPure = Bool.true := by
  have _ := constSeqCauchyValid_isPure; have _ := @cauchyLiftAtComp_isPure; have _ := ratOb_isPure
  prove_pure

theorem realCOfRatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {q : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatSubst σ q).isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; prove_pure

theorem realCOfNatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatSubst σ n).isPure = Bool.true := by
  have _ := realCOfNatMor_isPure; prove_pure

theorem realCZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (realCZeroSubst σ).isPure = Bool.true := by
  have _ := realCZeroUniv_isPure; prove_pure

theorem realCOneSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (realCOneSubst σ).isPure = Bool.true := by
  have _ := realCOneUniv_isPure; prove_pure

-- Negation realCNeg : ℝ_C ⟶ ℝ_C
private def realCNegTerm : (CauchySeq ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratNegT (cauchyAt Mor.fst Mor.snd))
  (by dsimp only [ratNegT]; exact Mor.comp_shape_other _ _ (by dsimp only [ratNeg]; exact Mor.delayOther_shape _ _))

private def realCNegCauchyValid : Valid (isCauchyPred ∘ Mor.curry realCNegTerm) := Protop.Proof.delayFalse (fun () =>
  let m1 := Mor.snd (X := CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let n1 : ((CauchySeq ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let s1 := Mor.fst (X := CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let hMod := cauchyModulus (tt (Γ := (CauchySeq ×ₜ Ob.nat) ×ₜ Ob.nat)) s1 m1 n1
  let eqSub : ratAbsT ((realCNegTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) m1) -ᵣ
                       (realCNegTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) n1)) ≅
      ratAbsT (cauchyAt s1 m1 -ᵣ cauchyAt s1 n1) :=
    let gSub (x : ((CauchySeq ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
        (realCNegTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) x) ≅ ratNegT (cauchyAt s1 x) :=
      Protop.Proof.ass ratNeg _ _ ⟫ Proof.compCongR ratNeg
        (cauchyAtSubst _ Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _))
    Proof.compCongR ratAbs (binCong ratAdd (gSub m1) (Proof.compCongR ratNeg (gSub n1)) ⟫
      ratPoly2 (cauchyAt s1 m1) (cauchyAt s1 n1) (.sub (.neg (.atom 0)) (.neg (.atom 1)))
        (.neg (.sub (.atom 0) (.atom 1))) rfl) ⟫
    ratAbsNeg_cong (cauchyAt s1 m1 -ᵣ cauchyAt s1 n1)
  cauchyLiftValid realCNegTerm (validOfTtEntails (predCong (ratLeCong (Protop.Proof.sym eqSub) (Protop.Proof.refl _)) hMod)))
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

def realCNegSeq : CauchySeq ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift realCNegTerm realCNegCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

private def realCNegRaw : CauchySeq ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ realCNegSeq)
  (Mor.comp_shape_other _ _ realCProj_shape)

private def realCNegResp : cauchyRel ⊢ₜ ((realCNegRaw ∘ Mor.fst) =ₜ (realCNegRaw ∘ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let s := Mor.fst (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat)
  let t := Mor.snd (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat)
  let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hRel : cauchyRel ⊢ₜ (cauchyRel ∘ Mor.pair (Mor.fst (X := CauchySeq) (Y := CauchySeq)) Mor.snd) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.sym (Protop.Proof.rightId cauchyRel) ⟫ Proof.compCongR cauchyRel (Protop.Proof.sym Proof.pairEta))
      (entailsRefl cauchyRel)
  let hRel1 : (cauchyRel ∘ Mor.fst) ⊢ₜ (cauchyRel ∘ Mor.pair s t) :=
    entailsCong (Protop.Proof.refl _) (Protop.Proof.ass cauchyRel _ Mor.fst ⟫
      Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)) (entailsSubst Mor.fst hRel)
  let hStep := cauchyRelElim hRel1 n
  let eqA : cauchyAt ((realCNegSeq ∘ Mor.fst) ∘ Mor.fst) Mor.snd ≅ ratNegT (cauchyAt s n) :=
    cauchyAtCong (Protop.Proof.ass realCNegSeq Mor.fst Mor.fst) (Protop.Proof.refl _) ⟫
    cauchyLiftAtComp realCNegTerm realCNegCauchyValid (Mor.fst ∘ Mor.fst) n ⟫
    Protop.Proof.ass ratNeg _ _ ⟫ Proof.compCongR ratNeg
      (cauchyAtSubst _ Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _))
  let eqB : cauchyAt ((realCNegSeq ∘ Mor.snd) ∘ Mor.fst) Mor.snd ≅ ratNegT (cauchyAt t n) :=
    cauchyAtCong (Protop.Proof.ass realCNegSeq Mor.snd Mor.fst) (Protop.Proof.refl _) ⟫
    cauchyLiftAtComp realCNegTerm realCNegCauchyValid (Mor.snd ∘ Mor.fst) n ⟫
    Protop.Proof.ass ratNeg _ _ ⟫ Proof.compCongR ratNeg
      (cauchyAtSubst _ Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _))
  let pNeg := binCong ratAdd eqA (Proof.compCongR ratNeg eqB) ⟫
    ratPoly2 (cauchyAt s n) (cauchyAt t n) (.sub (.neg (.atom 0)) (.neg (.atom 1))) (.neg (.sub (.atom 0) (.atom 1))) rfl
  let eqAbs : ratAbsT (cauchyAt ((realCNegSeq ∘ Mor.fst) ∘ Mor.fst) Mor.snd -ᵣ
                       cauchyAt ((realCNegSeq ∘ Mor.snd) ∘ Mor.fst) Mor.snd) ≅
      ratAbsT (cauchyAt s n -ᵣ cauchyAt t n) :=
    Proof.compCongR ratAbs pNeg ⟫ ratAbsNeg_cong (cauchyAt s n -ᵣ cauchyAt t n)
  let hRelN := cauchyRelIntro (predCong (ratLeCong (Protop.Proof.sym eqAbs) (Protop.Proof.refl _)) hStep)
  entailsCong (Protop.Proof.refl _)
    (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass realCProj realCNegSeq Mor.fst))
      (Protop.Proof.sym (Protop.Proof.ass realCProj realCNegSeq Mor.snd)))
    (realCSound hRelN))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (realCSound_extEq _))

def realCNeg : ℝ_C ⟶ ℝ_C := Mor.delayOther (fun () => quotLift cauchyEquiv realCNegRaw realCNegResp)
  (quotLift_shape _ _ _)
def realCNegT {Γ : Ob} (a : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCNeg ∘ a

private def realCNegBeta : (realCNeg ∘ realCProj) ≅ realCNegRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta cauchyEquiv realCNegRaw realCNegResp)
    (quotBeta_extEq _ _ _ rfl)

def realCNegProj_cong {Γ : Ob} (s : Γ ⟶ CauchySeq) :
    (realCNeg ∘ (realCProj ∘ s)) ≅ (realCProj ∘ (realCNegSeq ∘ s)) :=
  Protop.Proof.sym (Protop.Proof.ass realCNeg realCProj s) ⟫
  Proof.compCongL realCNegBeta s ⟫
  Protop.Proof.ass realCProj realCNegSeq s

def realCNegSeqAt_cong {Γ : Ob} (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCNegSeq ∘ s) n ≅ ratNegT (cauchyAt s n) :=
  cauchyLiftAtComp realCNegTerm realCNegCauchyValid s n ⟫
  Protop.Proof.ass ratNeg (cauchyAt Mor.fst Mor.snd) (Mor.pair s n) ⟫
  Proof.compCongR ratNeg
    (cauchyAtSubst (Mor.pair s n) Mor.fst Mor.snd ⟫
     cauchyAtCong (Protop.Proof.pair1 s n) (Protop.Proof.pair2 s n))

private theorem realCNegTerm_isPure : realCNegTerm.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure; have _ := ratNeg_isPure
  prove_pure

private theorem realCNegCauchyValid_isPure : realCNegCauchyValid.isPure = Bool.true := by
  have _ := realCNegTerm_isPure; have _ := @cauchyLiftValid_isPure; have _ := @cauchyModulus_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure; have _ := @ratAbsNeg_cong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := cauchySeq_isPure
  have _ := cauchyInc_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem realCNegSeq_isPure : realCNegSeq.isPure = Bool.true := by
  have _ := realCNegTerm_isPure; have _ := realCNegCauchyValid_isPure; have _ := @cauchyLift_isPure
  prove_pure

private theorem realCNegRaw_isPure : realCNegRaw.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCNegSeq_isPure; prove_pure

private theorem realCNegResp_isPure : realCNegResp.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCProj_isPure; have _ := realCNegSeq_isPure
  have _ := realCNegRaw_isPure; have _ := realCNegTerm_isPure; have _ := realCNegCauchyValid_isPure
  have _ := @cauchyRelElim_isPure; have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratAbsNeg_cong_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly2_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

theorem realCNeg_isPure : realCNeg.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCNegRaw_isPure; have _ := realCNegResp_isPure
  have _ := @quotLift_isPure; prove_pure

theorem realCNegT_isPure {Γ : Ob} {a : Γ ⟶ ℝ_C} (ha : a.isPure = Bool.true) :
    (realCNegT a).isPure = Bool.true := by
  have _ := realCNeg_isPure; prove_pure

private theorem realCNegBeta_isPure : realCNegBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCNegRaw_isPure; have _ := realCNegResp_isPure
  have _ := @quotBeta_isPure; prove_pure

theorem realCNegProj_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} (hs : s.isPure = Bool.true) :
    (realCNegProj_cong s).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := realCNegSeq_isPure
  have _ := realCNegRaw_isPure; have _ := realCNeg_isPure
  have _ := realCNegBeta_isPure; prove_pure

theorem realCNegSeqAt_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCNegSeqAt_cong s n).isPure = Bool.true := by
  have _ := realCNegTerm_isPure; have _ := realCNegCauchyValid_isPure; have _ := realCNegSeq_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := ratNeg_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

-- Addition realCAdd : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C
private def realCAddTerm : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  let s := Mor.fst ∘ Mor.fst; let t := Mor.snd ∘ Mor.fst; let n := Mor.snd
  cauchyAt s (natSucT n) +ᵣ cauchyAt t (natSucT n))
  (by dsimp only [ratAddT]; exact Mor.comp_shape_other _ _ (by dsimp only [ratAdd]; exact Mor.delayOther_shape _ _))

private def realCAddCauchyValid : Valid (isCauchyPred ∘ Mor.curry realCAddTerm) := Protop.Proof.delayFalse (fun () =>
  let p := Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let s1 := Mor.fst ∘ p; let t1 := Mor.snd ∘ p
  let m1 := Mor.snd (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let n1 : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ := tt (Γ := ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat)
  let hm1 := cauchyModulus θ s1 (natSucT m1) (natSucT n1)
  let hm2 := cauchyModulus θ t1 (natSucT m1) (natSucT n1)
  let hTri := ratLeTrans
    (ratAbsAddLe θ (cauchyAt s1 (natSucT m1) -ᵣ cauchyAt s1 (natSucT n1))
                   (cauchyAt t1 (natSucT m1) -ᵣ cauchyAt t1 (natSucT n1)))
    (ratAddLeMono hm1 hm2)
  let pAdd : ((cauchyAt s1 (natSucT m1) -ᵣ cauchyAt s1 (natSucT n1)) +ᵣ
              (cauchyAt t1 (natSucT m1) -ᵣ cauchyAt t1 (natSucT n1))) ≅
      ((cauchyAt s1 (natSucT m1) +ᵣ cauchyAt t1 (natSucT m1)) -ᵣ
       (cauchyAt s1 (natSucT n1) +ᵣ cauchyAt t1 (natSucT n1))) :=
    ratPoly4 (cauchyAt s1 (natSucT m1)) (cauchyAt s1 (natSucT n1)) (cauchyAt t1 (natSucT m1)) (cauchyAt t1 (natSucT n1))
      (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 2) (.atom 3)))
      (.sub (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3))) rfl
  let pHalf : ((ratPow2InvT (natSucT m1) +ᵣ ratPow2InvT (natSucT n1)) +ᵣ
               (ratPow2InvT (natSucT m1) +ᵣ ratPow2InvT (natSucT n1))) ≅
      (ratPow2InvT m1 +ᵣ ratPow2InvT n1) :=
    ratPoly2 (ratPow2InvT (natSucT m1)) (ratPow2InvT (natSucT n1))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
      (.add (.add (.atom 0) (.atom 0)) (.add (.atom 1) (.atom 1))) rfl ⟫
    binCong ratAdd (ratPow2InvHalf_cong m1) (ratPow2InvHalf_cong n1)
  let evalAdd (x : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
      (realCAddTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) x) ≅ (cauchyAt s1 (natSucT x) +ᵣ cauchyAt t1 (natSucT x)) :=
    binComp ratAdd _ _ _ ⟫ binCong ratAdd
      (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _))
        (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ _)))
      (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _))
        (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ _)))
  let eqL : ratAbsT ((realCAddTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) m1) -ᵣ (realCAddTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) n1)) ≅
      ratAbsT ((cauchyAt s1 (natSucT m1) -ᵣ cauchyAt s1 (natSucT n1)) +ᵣ (cauchyAt t1 (natSucT m1) -ᵣ cauchyAt t1 (natSucT n1))) :=
    Proof.compCongR ratAbs (binCong ratAdd (evalAdd m1) (Proof.compCongR ratNeg (evalAdd n1)) ⟫ Protop.Proof.sym pAdd)
  cauchyLiftValid realCAddTerm (validOfTtEntails (predCong (ratLeCong (Protop.Proof.sym eqL) pHalf) hTri)))
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

def realCAddSeq : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift realCAddTerm realCAddCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

private def realCAddRaw : (CauchySeq ×ₜ CauchySeq) ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ realCAddSeq)
  (Mor.comp_shape_other _ _ realCProj_shape)

def realCAddEval {Γ : Ob} (s t : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCAddSeq ∘ Mor.pair s t) n ≅ (cauchyAt s (natSucT n) +ᵣ cauchyAt t (natSucT n)) :=
  cauchyLiftAtComp realCAddTerm realCAddCauchyValid (Mor.pair s t) n ⟫
  binComp ratAdd (Mor.pair (Mor.pair s t) n) _ _ ⟫
  binCong ratAdd
    (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 s t)
      (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ _)))
    (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 s t)
      (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ _)))

private def realCAddResp1 :
    (cauchyRel ∘ Mor.fst : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq)) ⊢ₜ
      ((realCAddRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (realCAddRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let p₁ : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ (CauchySeq ×ₜ CauchySeq) :=
    Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
  let p₂ : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ (CauchySeq ×ₜ CauchySeq) :=
    Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd
  let s₁ := (Mor.fst ∘ Mor.fst : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let s₂ := (Mor.snd ∘ Mor.fst : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let t1 := (Mor.snd : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let n : (((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hRel : (cauchyRel ∘ Mor.fst) ⊢ₜ (cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst))
      (entailsRefl _)
  let hRel1 : ((cauchyRel ∘ Mor.fst) ∘ Mor.fst) ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂) :=
    entailsCong (Protop.Proof.refl _) (Protop.Proof.ass cauchyRel _ Mor.fst ⟫
      Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ Mor.fst)) (entailsSubst Mor.fst hRel)
  let hStep := cauchyRelElim hRel1 (natSucT n)
  let eqA := cauchyAtCong (Protop.Proof.ass realCAddSeq p₁ Mor.fst ⟫
      Proof.compCongR realCAddSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫
    realCAddEval s₁ t1 n
  let eqB := cauchyAtCong (Protop.Proof.ass realCAddSeq p₂ Mor.fst ⟫
      Proof.compCongR realCAddSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫
    realCAddEval s₂ t1 n
  let pDiff := binCong ratAdd eqA (Proof.compCongR ratNeg eqB) ⟫
    ratPoly3 (cauchyAt s₁ (natSucT n)) (cauchyAt s₂ (natSucT n)) (cauchyAt t1 (natSucT n))
      (.sub (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 2))) (.sub (.atom 0) (.atom 1)) rfl
  let eqR : (ratPow2InvT (natSucT n) +ᵣ ratPow2InvT (natSucT n)) ≅ ratPow2InvT n := ratPow2InvHalf_cong n
  let hLe1 := predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pDiff)) eqR) hStep
  let hLe2 : ((cauchyRel ∘ Mor.fst) ∘ Mor.fst) ⊢ₜ
      (ratAbsT (cauchyAt ((realCAddSeq ∘ p₁) ∘ Mor.fst) n -ᵣ cauchyAt ((realCAddSeq ∘ p₂) ∘ Mor.fst) n) ≤ᵣ
       (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
    ratLeTrans hLe1
      (predCong (ratLeCong (ratAddZeroR_cong (ratPow2InvT n)) (Protop.Proof.refl _))
        (ratAddLeMonoR (ratPow2InvT n) (ratLeOfLt (ratPow2InvPos _ n))))
  entailsCong (Protop.Proof.refl _)
    (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass realCProj realCAddSeq p₁))
      (Protop.Proof.sym (Protop.Proof.ass realCProj realCAddSeq p₂)))
    (realCSound (cauchyRelIntro hLe2)))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (realCSound_extEq _))

private def realCAddCommSeq :
    (realCAddRaw ∘ swap (X := CauchySeq) (Y := CauchySeq)) ≅ realCAddRaw := Protop.Proof.delayFalse (fun () =>
  let s := Mor.fst (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst
  let t := Mor.snd (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst
  let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hZero : ((tt (Γ := CauchySeq ×ₜ CauchySeq)) ∘ Mor.fst) ⊢ₜ
      (ratAbsT (cauchyAt ((realCAddSeq ∘ swap) ∘ Mor.fst) n -ᵣ cauchyAt (realCAddSeq ∘ Mor.fst) n) ≤ᵣ
       (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
    let eqL : cauchyAt ((realCAddSeq ∘ swap) ∘ Mor.fst) n ≅ (cauchyAt t (natSucT n) +ᵣ cauchyAt s (natSucT n)) :=
      cauchyAtCong (Protop.Proof.ass realCAddSeq swap Mor.fst ⟫
        Proof.compCongR realCAddSeq (Protop.Proof.pairComp Mor.snd Mor.fst Mor.fst)) (Protop.Proof.refl n) ⟫
      realCAddEval t s n
    let eqR : cauchyAt (realCAddSeq ∘ Mor.fst) n ≅ (cauchyAt s (natSucT n) +ᵣ cauchyAt t (natSucT n)) :=
      cauchyAtCong (Proof.compCongR realCAddSeq (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)) (Protop.Proof.refl n) ⟫
      realCAddEval s t n
    let pZero : (cauchyAt ((realCAddSeq ∘ swap) ∘ Mor.fst) n -ᵣ cauchyAt (realCAddSeq ∘ Mor.fst) n) ≅ ratZeroT :=
      binCong ratAdd eqL (Proof.compCongR ratNeg eqR) ⟫
      ratPoly2 (cauchyAt s (natSucT n)) (cauchyAt t (natSucT n)) (.sub (.add (.atom 1) (.atom 0)) (.add (.atom 0) (.atom 1))) (.lit 0) rfl
    predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
      (ratLeOfLt (ratAddPos (ratPow2InvPos _ n) (ratPow2InvPos _ n)))
  Protop.Proof.ass realCProj realCAddSeq swap ⟫ proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hZero))))
  (by dsimp only; exact Protop.Proof.trans_extEq_of_right _ _ rfl (proofOfEq_extEq _ rfl))

private def realCAddResp2 :
    (cauchyRel ∘ Mor.snd : Pred (CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq))) ⊢ₜ
      ((realCAddRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (realCAddRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq)
  let σ : ctx ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) := Mor.pair Mor.snd Mor.fst
  let eqP1 : ((realCAddRaw ∘ swap) ∘ Mor.pair (Mor.fst ∘ Mor.snd) Mor.fst) ≅
      (realCAddRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) :=
    Protop.Proof.ass realCAddRaw swap _ ⟫ Proof.compCongR realCAddRaw (Proof.swapPair (Mor.fst ∘ Mor.snd) Mor.fst)
  let eqP2 : ((realCAddRaw ∘ swap) ∘ Mor.pair (Mor.snd ∘ Mor.snd) Mor.fst) ≅
      (realCAddRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) :=
    Protop.Proof.ass realCAddRaw swap _ ⟫ Proof.compCongR realCAddRaw (Proof.swapPair (Mor.snd ∘ Mor.snd) Mor.fst)
  let eqLhs : ((realCAddRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ σ) ≅
      (realCAddRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) :=
    Protop.Proof.ass realCAddRaw _ σ ⟫ Proof.compCongR realCAddRaw (Protop.Proof.pairComp _ _ σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _))
        (Protop.Proof.pair2 _ _)) ⟫
    Protop.Proof.sym (Proof.compCongL realCAddCommSeq _) ⟫ eqP1
  let eqRhs : ((realCAddRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ σ) ≅
      (realCAddRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) :=
    Protop.Proof.ass realCAddRaw _ σ ⟫ Proof.compCongR realCAddRaw (Protop.Proof.pairComp _ _ σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _))
        (Protop.Proof.pair2 _ _)) ⟫
    Protop.Proof.sym (Proof.compCongL realCAddCommSeq _) ⟫ eqP2
  let eqRel : ((cauchyRel ∘ Mor.fst) ∘ σ) ≅ (cauchyRel ∘ Mor.snd) :=
    Protop.Proof.ass cauchyRel Mor.fst σ ⟫ Proof.compCongR cauchyRel (Protop.Proof.pair1 Mor.snd Mor.fst)
  entailsCong eqRel (eqSubstMap σ _ _ ⟫ eqCongTerm eqLhs eqRhs) (entailsSubst σ realCAddResp1))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (entailsSubst_extEq _ _ rfl))

def realCAdd : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.delayOther (fun () =>
  quotLift2 cauchyEquiv cauchyEquiv realCAddRaw realCAddResp1 realCAddResp2)
  (quotLift2_shape _ _ _ _ _)

def realCAddT {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCAdd ∘ Mor.pair a b
def realCSubT {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCAddT a (realCNegT b)

scoped infixl:65 " +c " => realCAddT
scoped infixl:65 " -c " => realCSubT

private def realCAddBeta : (realCAdd ∘ (realCProj ×ₘ realCProj)) ≅ realCAddRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta2 cauchyEquiv cauchyEquiv realCAddRaw realCAddResp1 realCAddResp2)
    (quotBeta2_extEq _ _ _ _ _ rfl)

def realCAddProj_cong {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    ((realCProj ∘ s) +c (realCProj ∘ t)) ≅ (realCProj ∘ (realCAddSeq ∘ Mor.pair s t)) :=
  Proof.compCongR realCAdd
    (Protop.Proof.sym (Proof.prodMapPair realCProj realCProj s t)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCAdd (realCProj ×ₘ realCProj) (Mor.pair s t)) ⟫
  Proof.compCongL realCAddBeta (Mor.pair s t) ⟫
  Protop.Proof.ass realCProj realCAddSeq (Mor.pair s t)

private theorem realCAddTerm_isPure : realCAddTerm.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure; have _ := ratAdd_isPure; prove_pure

private theorem realCAddCauchyValid_isPure : realCAddCauchyValid.isPure = Bool.true := by
  have _ := realCAddTerm_isPure; have _ := @cauchyLiftValid_isPure; have _ := @cauchyModulus_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @ratAbsAddLe_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly4_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem realCAddSeq_isPure : realCAddSeq.isPure = Bool.true := by
  have _ := realCAddTerm_isPure; have _ := realCAddCauchyValid_isPure; have _ := @cauchyLift_isPure
  prove_pure

private theorem realCAddRaw_isPure : realCAddRaw.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCAddSeq_isPure; prove_pure

theorem realCAddEval_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCAddEval s t n).isPure = Bool.true := by
  have _ := realCAddTerm_isPure; have _ := realCAddCauchyValid_isPure; have _ := realCAddSeq_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAdd_isPure
  prove_pure

private theorem realCAddResp1_isPure : realCAddResp1.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCProj_isPure; have _ := realCAddSeq_isPure
  have _ := realCAddRaw_isPure; have _ := @cauchyRelElim_isPure; have _ := @cauchyRelIntro_isPure
  have _ := @realCSound_isPure; have _ := @realCAddEval_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem realCAddCommSeq_isPure : realCAddCommSeq.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCAddSeq_isPure; have _ := realCAddRaw_isPure
  have _ := @realCAddEval_isPure; have _ := @cauchyAtCong_isPure; have _ := @cauchyRelIntro_isPure
  have _ := @realCSound_isPure; have _ := @ratAbsZero_cong_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @proofOfEq_isPure
  have _ := @validOfTtEntails_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem realCAddResp2_isPure : realCAddResp2.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCAddRaw_isPure; have _ := realCAddResp1_isPure
  have _ := realCAddCommSeq_isPure; have _ := realCOb_isPure; have _ := cauchySeq_isPure
  prove_pure

theorem realCAdd_isPure : realCAdd.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCAddRaw_isPure
  have _ := realCAddResp1_isPure; have _ := realCAddResp2_isPure; have _ := @quotLift2_isPure
  prove_pure

theorem realCAddT_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a +c b).isPure = Bool.true := by
  have _ := realCAdd_isPure; prove_pure

theorem realCSubT_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a -c b).isPure = Bool.true := by
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; prove_pure

private theorem realCAddBeta_isPure : realCAddBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCAddRaw_isPure
  have _ := realCAddResp1_isPure; have _ := realCAddResp2_isPure
  have _ := @quotBeta2_isPure; prove_pure

theorem realCAddProj_cong_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (realCAddProj_cong s t).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := realCAddSeq_isPure
  have _ := realCAddRaw_isPure; have _ := realCAdd_isPure
  have _ := realCAddBeta_isPure; prove_pure

-- Helper bounds for multiplication & nat-scaling: a ≤ ratOfNat B and B ≤ pow2 k
private def ratMulPow2InvLeOne {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    (ha0 : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)) (hB : θ ⊢ₜ (B ≤ₙ natPow2T k)) :
    θ ⊢ₜ ((a *ᵣ ratPow2InvT k) ≤ᵣ ratOneT) :=
  let hLePow := ratLeTrans haB (iffValidBwd (ratOfNatLeIff B (natPow2T k)) hB)
  let hScaled := ratMulLeMonoR hLePow (ratLeOfLt (ratPow2InvPos θ k))
  let _ := ha0
  predCong (ratLeCong (Protop.Proof.refl _) (ratMulComm_cong (ratOfNat (natPow2T k)) (ratPow2InvT k) ⟫ ratPow2InvMulPow2_cong k)) hScaled

private def ratMulPow2InvLeHalf {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    (ha0 : θ ⊢ₜ (ratZeroT ≤ᵣ a)) (haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)) (hB : θ ⊢ₜ (B ≤ₙ natPow2T k)) :
    θ ⊢ₜ ((a *ᵣ ratPow2InvT (natSucT k)) ≤ᵣ ratPow2InvT (natSucT natZeroT)) :=
  let h1 : θ ⊢ₜ ((a *ᵣ ratPow2InvT k) ≤ᵣ ratOneT) := ratMulPow2InvLeOne ha0 haB hB
  let hHalfPos := ratPow2InvPos θ (natSucT natZeroT)
  let hScaled := ratMulLeMonoR h1 (ratLeOfLt hHalfPos)
  let pL : ((a *ᵣ ratPow2InvT k) *ᵣ ratPow2InvT (natSucT natZeroT)) ≅ (a *ᵣ ratPow2InvT (natSucT k)) :=
    ratPoly3 a (ratPow2InvT k) (ratPow2InvT (natSucT natZeroT))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
    binCong ratMul (Protop.Proof.refl a)
      (ratPow2InvAdd_cong k (natSucT natZeroT) ⟫
       ratPow2InvCong (natPoly1 k (.add (.atom 0) (.suc (.lit 0))) (.suc (.atom 0))))
  predCong (ratLeCong pL (ratMulOneL_cong (ratPow2InvT (natSucT natZeroT)))) hScaled

private theorem ratMulPow2InvLeOne_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    {ha0 : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)} {hB : θ ⊢ₜ (B ≤ₙ natPow2T k)}
    (h1 : ha0.isPure = Bool.true) (h2 : haB.isPure = Bool.true) (h3 : hB.isPure = Bool.true) :
    (ratMulPow2InvLeOne ha0 haB hB).isPure = Bool.true := by
  have _ := @ratLeTrans_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  prove_pure

private theorem ratMulPow2InvLeHalf_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    {ha0 : θ ⊢ₜ (ratZeroT ≤ᵣ a)} {haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)} {hB : θ ⊢ₜ (B ≤ₙ natPow2T k)}
    (h1 : ha0.isPure = Bool.true) (h2 : haB.isPure = Bool.true) (h3 : hB.isPure = Bool.true) :
    (ratMulPow2InvLeHalf ha0 haB hB).isPure = Bool.true := by
  have _ := @ratMulPow2InvLeOne_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly3_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @natPoly1_isPure; have _ := @rMulOneL_cong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  prove_pure

-- Nat scalar multiplication realCScaleNat : (Ob.nat ×ₜ ℝ_C) ⟶ ℝ_C
private def realCScaleNatTerm : ((Ob.nat ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  let k := Mor.fst ∘ Mor.fst; let s := Mor.snd ∘ Mor.fst; let n := Mor.snd
  ratOfNat k *ᵣ cauchyAt s (n +ₙ expBoundT k))
  (by dsimp only [ratMulT]; exact Mor.comp_shape_other _ _ (by dsimp only [ratMul]; exact Mor.delayOther_shape _ _))

private def realCScaleNatCauchyValid : Valid (isCauchyPred ∘ Mor.curry realCScaleNatTerm) := Protop.Proof.delayFalse (fun () =>
  let p := Mor.fst (X := Ob.nat ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let k1 := Mor.fst ∘ p; let s1 := Mor.snd ∘ p
  let m1 := Mor.snd (X := Ob.nat ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let n1 : (((Ob.nat ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ := tt (Γ := ((Ob.nat ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat)
  let e1 := expBoundT k1
  let hMod := cauchyModulus θ s1 (m1 +ₙ e1) (n1 +ₙ e1)
  let hScaled := ratMulLeMonoR hMod (ratOfNatNonneg θ k1)
  let eqAbs : (ratAbsT (cauchyAt s1 (m1 +ₙ e1) -ᵣ cauchyAt s1 (n1 +ₙ e1)) *ᵣ ratOfNat k1) ≅
      ratAbsT ((realCScaleNatTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) m1) -ᵣ
               (realCScaleNatTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) n1)) :=
    let gSub (x : (((Ob.nat ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
        (realCScaleNatTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) x) ≅ (ratOfNat k1 *ᵣ cauchyAt s1 (x +ₙ e1)) :=
      binComp ratMul _ _ _ ⟫ binCong ratMul
        (ratOfNatSubst _ _ ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _)))
        (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _))
          (binComp add _ _ _ ⟫ binCong add (Protop.Proof.pair2 _ _)
            (expBoundSubst _ _ ⟫ expBoundCong (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _)))))
    let hKAbs : ratOfNat k1 ≅ ratAbsT (ratOfNat k1) :=
      Protop.Proof.sym (proofOfEq (validOfTtEntails (impElim (andElim1Ctx (ratAbsSpec θ (ratOfNat k1))) (ratOfNatNonneg θ k1))))
    ratMulComm_cong _ (ratOfNat k1) ⟫
    binCong ratMul hKAbs (Protop.Proof.refl _) ⟫
    Protop.Proof.sym (ratAbsMul_cong (ratOfNat k1) _) ⟫
    Proof.compCongR ratAbs (ratPoly3 (ratOfNat k1) (cauchyAt s1 (m1 +ₙ e1)) (cauchyAt s1 (n1 +ₙ e1))
      (.mul (.atom 0) (.sub (.atom 1) (.atom 2)))
      (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl) ⟫
    Protop.Proof.sym (Proof.compCongR ratAbs (binCong ratAdd (gSub m1) (Proof.compCongR ratNeg (gSub n1))))
  let pExp : ((ratPow2InvT (m1 +ₙ e1) +ᵣ ratPow2InvT (n1 +ₙ e1)) *ᵣ ratOfNat k1) ≅
      ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ (ratOfNat k1 *ᵣ ratPow2InvT e1)) :=
    binCong ratMul (binCong ratAdd (Protop.Proof.sym (ratPow2InvAdd_cong m1 e1)) (Protop.Proof.sym (ratPow2InvAdd_cong n1 e1)))
      (Protop.Proof.refl (ratOfNat k1)) ⟫
    ratPoly4 (ratPow2InvT m1) (ratPow2InvT n1) (ratOfNat k1) (ratPow2InvT e1)
      (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 3))) (.atom 2))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
  let hKPow : θ ⊢ₜ ((ratOfNat k1 *ᵣ ratPow2InvT e1) ≤ᵣ ratOneT) :=
    ratMulPow2InvLeOne (ratOfNatNonneg θ k1) (ratLeRefl θ (ratOfNat k1)) (expBoundGe θ k1)
  let hBound := ratLeTrans (predCong (ratLeCong eqAbs pExp) hScaled)
    (predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneR_cong _))
      (ratMulLeMonoR hKPow (ratLeOfLt (ratAddPos (ratPow2InvPos θ m1) (ratPow2InvPos θ n1))) |> fun hTmp =>
       predCong (ratLeCong (ratMulComm_cong _ _) (ratMulComm_cong _ _)) hTmp))
  cauchyLiftValid realCScaleNatTerm (validOfTtEntails hBound))
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

def realCScaleNatSeq : (Ob.nat ×ₜ CauchySeq) ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift realCScaleNatTerm realCScaleNatCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

private def realCScaleNatRaw : (Ob.nat ×ₜ CauchySeq) ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ realCScaleNatSeq)
  (Mor.comp_shape_other _ _ realCProj_shape)

def realCScaleNatEval {Γ : Ob} (k : Γ ⟶ Ob.nat) (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCScaleNatSeq ∘ Mor.pair k s) n ≅ (ratOfNat k *ᵣ cauchyAt s (n +ₙ expBoundT k)) :=
  cauchyLiftAtComp realCScaleNatTerm realCScaleNatCauchyValid (Mor.pair k s) n ⟫
  binComp ratMul _ _ _ ⟫ binCong ratMul
    (ratOfNatSubst _ _ ⟫ Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 k s))
    (cauchyAtSubst _ _ _ ⟫ cauchyAtCong (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 k s)
      (binComp add _ _ _ ⟫ binCong add (Protop.Proof.pair2 _ _)
        (expBoundSubst _ _ ⟫ expBoundCong (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 k s))))

private def realCScaleNatResp :
    (cauchyRel ∘ Mor.snd : Pred (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq))) ⊢ₜ
      ((realCScaleNatRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (realCScaleNatRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let p₁ := Mor.pair (Mor.fst (X := Ob.nat) (Y := CauchySeq ×ₜ CauchySeq)) (Mor.fst ∘ Mor.snd)
  let p₂ := Mor.pair (Mor.fst (X := Ob.nat) (Y := CauchySeq ×ₜ CauchySeq)) (Mor.snd ∘ Mor.snd)
  let θ1 := (cauchyRel ∘ Mor.snd : Pred (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq))) ∘ Mor.fst (Y := Ob.nat)
  let k := (Mor.fst : (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ⟶ Ob.nat) ∘ Mor.fst
  let s₁ := (Mor.fst ∘ Mor.snd : (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ⟶ CauchySeq) ∘ Mor.fst
  let s₂ := (Mor.snd ∘ Mor.snd : (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ⟶ CauchySeq) ∘ Mor.fst
  let n : ((Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let e := expBoundT k
  let eqSnd : (Mor.snd : (Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ⟶ (CauchySeq ×ₜ CauchySeq)) ≅
      Mor.pair (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) :=
    Protop.Proof.sym (Protop.Proof.leftId Mor.snd) ⟫
    Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.snd ⟫
    Protop.Proof.pairComp Mor.fst Mor.snd Mor.snd
  let hRel : θ1 ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel Mor.snd Mor.fst ⟫
       Proof.compCongR cauchyRel (Proof.compCongL eqSnd Mor.fst ⟫
         Protop.Proof.pairComp (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd) Mor.fst))
      (entailsSubst Mor.fst (entailsRefl _))
  let hStep := cauchyRelElim hRel (n +ₙ e)
  let hScaled := ratMulLeMonoR hStep (ratOfNatNonneg θ1 k)
  let eqA := cauchyAtCong (Protop.Proof.ass realCScaleNatSeq p₁ Mor.fst ⟫
      Proof.compCongR realCScaleNatSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫
    realCScaleNatEval k s₁ n
  let eqB := cauchyAtCong (Protop.Proof.ass realCScaleNatSeq p₂ Mor.fst ⟫
      Proof.compCongR realCScaleNatSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫
    realCScaleNatEval k s₂ n
  let hKAbs : ratOfNat k ≅ ratAbsT (ratOfNat k) :=
    Protop.Proof.sym (proofOfEq (validOfTtEntails (impElim (andElim1Ctx (ratAbsSpec (tt (Γ := ((Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ×ₜ Ob.nat))) (ratOfNat k))) (ratOfNatNonneg (tt (Γ := ((Ob.nat ×ₜ (CauchySeq ×ₜ CauchySeq)) ×ₜ Ob.nat))) k))))
  let eqAbs : (ratAbsT (cauchyAt s₁ (n +ₙ e) -ᵣ cauchyAt s₂ (n +ₙ e)) *ᵣ ratOfNat k) ≅
      ratAbsT (cauchyAt ((realCScaleNatSeq ∘ p₁) ∘ Mor.fst) n -ᵣ cauchyAt ((realCScaleNatSeq ∘ p₂) ∘ Mor.fst) n) :=
    ratMulComm_cong _ (ratOfNat k) ⟫ binCong ratMul hKAbs (Protop.Proof.refl _) ⟫
    Protop.Proof.sym (ratAbsMul_cong (ratOfNat k) _) ⟫
    Proof.compCongR ratAbs (ratPoly3 (ratOfNat k) (cauchyAt s₁ (n +ₙ e)) (cauchyAt s₂ (n +ₙ e))
      (.mul (.atom 0) (.sub (.atom 1) (.atom 2)))
      (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl) ⟫
    Protop.Proof.sym (Proof.compCongR ratAbs (binCong ratAdd eqA (Proof.compCongR ratNeg eqB)))
  let pExp : ((ratPow2InvT (n +ₙ e) +ᵣ ratPow2InvT (n +ₙ e)) *ᵣ ratOfNat k) ≅
      ((ratPow2InvT n +ᵣ ratPow2InvT n) *ᵣ (ratOfNat k *ᵣ ratPow2InvT e)) :=
    binCong ratMul (binCong ratAdd (Protop.Proof.sym (ratPow2InvAdd_cong n e)) (Protop.Proof.sym (ratPow2InvAdd_cong n e)))
      (Protop.Proof.refl (ratOfNat k)) ⟫
    ratPoly4 (ratPow2InvT n) (ratPow2InvT n) (ratOfNat k) (ratPow2InvT e)
      (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 3))) (.atom 2))
      (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
  let hKPow : θ1 ⊢ₜ ((ratOfNat k *ᵣ ratPow2InvT e) ≤ᵣ ratOneT) :=
    ratMulPow2InvLeOne (ratOfNatNonneg θ1 k) (ratLeRefl θ1 (ratOfNat k)) (expBoundGe θ1 k)
  let hBd := ratLeTrans (predCong (ratLeCong eqAbs pExp) hScaled)
    (predCong (ratLeCong (Protop.Proof.refl _) (ratMulOneR_cong _))
      (predCong (ratLeCong (ratMulComm_cong _ _) (ratMulComm_cong _ _))
        (ratMulLeMonoR hKPow (ratLeOfLt (ratAddPos (ratPow2InvPos θ1 n) (ratPow2InvPos θ1 n))))))
  entailsCong (Protop.Proof.refl _)
    (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass realCProj realCScaleNatSeq p₁))
      (Protop.Proof.sym (Protop.Proof.ass realCProj realCScaleNatSeq p₂)))
    (realCSound (cauchyRelIntro hBd)))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (realCSound_extEq _))

def realCScaleNat : (Ob.nat ×ₜ ℝ_C) ⟶ ℝ_C := Mor.delayOther (fun () =>
  quotLiftParam cauchyEquiv realCScaleNatRaw realCScaleNatResp)
  (quotLiftParam_shape _ _ _)

def realCScaleNatT {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C :=
  realCScaleNat ∘ Mor.pair k x

private def realCScaleNatBeta : (realCScaleNat ∘ (Mor.id ×ₘ realCProj)) ≅ realCScaleNatRaw :=
  Protop.Proof.delayFalse (fun () => quotBetaParam cauchyEquiv realCScaleNatRaw realCScaleNatResp)
    (quotBetaParam_extEq _ _ _ rfl)

def realCScaleNatProj_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) (s : Γ ⟶ CauchySeq) :
    realCScaleNatT k (realCProj ∘ s) ≅ (realCProj ∘ (realCScaleNatSeq ∘ Mor.pair k s)) :=
  Proof.compCongR realCScaleNat (Protop.Proof.sym (Proof.prodMapPair Mor.id realCProj k s ⟫
    Protop.Proof.pairCong (Protop.Proof.leftId k) (Protop.Proof.refl _))) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCScaleNat (Mor.id ×ₘ realCProj) (Mor.pair k s)) ⟫
  Proof.compCongL realCScaleNatBeta (Mor.pair k s) ⟫
  Protop.Proof.ass realCProj realCScaleNatSeq (Mor.pair k s)

private theorem realCScaleNatTerm_isPure : realCScaleNatTerm.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure; have _ := ratMul_isPure
  have _ := ratOfNatMor_isPure; have _ := expBound_isPure; prove_pure

private theorem realCScaleNatCauchyValid_isPure : realCScaleNatCauchyValid.isPure = Bool.true := by
  have _ := realCScaleNatTerm_isPure; have _ := @cauchyLiftValid_isPure; have _ := @cauchyModulus_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratAbsSpec_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratMulPow2InvLeOne_isPure
  have _ := @ratLeRefl_isPure; have _ := @expBoundGe_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure
  have _ := @predCong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratOfNatSubst_isPure; have _ := @expBoundSubst_isPure; have _ := @expBoundCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneR_cong_isPure; have _ := @proofOfEq_isPure
  have _ := @validOfTtEntails_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOfNatMor_isPure
  have _ := ratOneUniv_isPure; have _ := expBound_isPure
  prove_pure

theorem realCScaleNatSeq_isPure : realCScaleNatSeq.isPure = Bool.true := by
  have _ := realCScaleNatTerm_isPure; have _ := realCScaleNatCauchyValid_isPure
  have _ := @cauchyLift_isPure; prove_pure

private theorem realCScaleNatRaw_isPure : realCScaleNatRaw.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCScaleNatSeq_isPure; prove_pure

theorem realCScaleNatEval_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hk : k.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCScaleNatEval k s n).isPure = Bool.true := by
  have _ := realCScaleNatTerm_isPure; have _ := realCScaleNatCauchyValid_isPure; have _ := realCScaleNatSeq_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @ratOfNatSubst_isPure; have _ := @cauchyAtSubst_isPure
  have _ := @cauchyAtCong_isPure; have _ := @expBoundSubst_isPure; have _ := @expBoundCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratMul_isPure
  have _ := ratOfNatMor_isPure; have _ := expBound_isPure
  prove_pure

private theorem realCScaleNatResp_isPure : realCScaleNatResp.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCProj_isPure; have _ := realCScaleNatSeq_isPure
  have _ := realCScaleNatRaw_isPure; have _ := @cauchyRelElim_isPure; have _ := @cauchyRelIntro_isPure
  have _ := @realCSound_isPure; have _ := @realCScaleNatEval_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratAbsSpec_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratMulPow2InvLeOne_isPure
  have _ := @ratLeRefl_isPure; have _ := @expBoundGe_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @ratPoly4_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOfNatMor_isPure
  have _ := ratOneUniv_isPure; have _ := expBound_isPure
  prove_pure

theorem realCScaleNat_isPure : realCScaleNat.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCScaleNatRaw_isPure; have _ := realCScaleNatResp_isPure
  have _ := @quotLiftParam_isPure; prove_pure

theorem realCScaleNatT_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_C}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCScaleNatT k x).isPure = Bool.true := by
  have _ := realCScaleNat_isPure; prove_pure

private theorem realCScaleNatBeta_isPure : realCScaleNatBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCScaleNatRaw_isPure; have _ := realCScaleNatResp_isPure
  have _ := @quotBetaParam_isPure; prove_pure

theorem realCScaleNatProj_cong_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {s : Γ ⟶ CauchySeq}
    (hk : k.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (realCScaleNatProj_cong k s).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := realCScaleNatSeq_isPure
  have _ := realCScaleNatRaw_isPure; have _ := realCScaleNat_isPure
  have _ := realCScaleNatBeta_isPure; prove_pure

-- Uniform bound cauchyBound and Cauchy multiplication realCMul : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C
def cauchyBound {Γ : Ob} (s : Γ ⟶ CauchySeq) : Γ ⟶ Ob.nat :=
  ratFloorNatT (ratAbsT (cauchyAt s natZeroT)) +ₙ natNumT 3

def cauchyBoundSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CauchySeq) :
    (cauchyBound s ∘ σ) ≅ cauchyBound (s ∘ σ) :=
  binComp add σ _ (natNumT 3) ⟫
  binCong add
    (ratFloorNatSubst σ _ ⟫ ratFloorNatCong
      (Protop.Proof.ass ratAbs _ σ ⟫ Proof.compCongR ratAbs (cauchyAtSubst σ s natZeroT ⟫
        cauchyAtCong (Protop.Proof.refl _) (natZeroSubst σ))))
    (natNumSubst 3 σ)

def cauchyBoundCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} (hs : s₁ ≅ s₂) :
    cauchyBound s₁ ≅ cauchyBound s₂ :=
  binCong add (ratFloorNatCong (Proof.compCongR ratAbs (cauchyAtCong hs (Protop.Proof.refl natZeroT))))
    (Protop.Proof.refl (natNumT 3))

theorem cauchyBoundCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchySeq} {hs : s₁ ≅ s₂}
    (hhs : hs.isPure = Bool.true) : (cauchyBoundCong hs).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; have _ := @ratFloorNatCong_isPure; have _ := ratAbs_isPure
  have _ := @cauchyAtCong_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

def cauchyBoundPos {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) :
    θ ⊢ₜ (natZeroT <ₙ cauchyBound s) :=
  let h3 : θ ⊢ₜ (natZeroT <ₙ natNumT 3) :=
    predCong (natLeCong (Protop.Proof.refl _)
      (Protop.Proof.sym (Protop.Proof.ass Mor.suc (Mor.numeral 2) (Mor.bang Γ))))
      (natZeroLtSuc θ (natNumT 2))
  let hSum := natAddLtMonoR (natZeroLe θ (ratFloorNatT (ratAbsT (cauchyAt s natZeroT)))) h3
  predCong (natLeCong (Proof.compCongR Mor.suc (addZeroL_cong natZeroT)) (Protop.Proof.refl _)) hSum

def cauchyBoundSpec {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s n) ≤ᵣ ratOfNat (cauchyBound s)) :=
  let s0 := cauchyAt s natZeroT
  let sn := cauchyAt s n
  let hMod := cauchyModulus θ s n natZeroT
  let hPow1 := ratAddLeMono (ratPow2InvLeOne θ n)
    (predCong (ratLeCong (Protop.Proof.refl _) ratPow2InvZero_cong) (ratLeRefl θ (ratPow2InvT natZeroT)))
  let hTwo : (ratOneT +ᵣ ratOneT) ≅ ratOfNat (natNumT 2 (Γ := Γ)) :=
    binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
    ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫
    Proof.compCongR ratOfNatMor (natPoly1 (natNumT (Γ := Γ) 0) (.add (.num 1) (.num 1)) (.num 2))
  let hMod2 : θ ⊢ₜ (ratAbsT (sn -ᵣ s0) ≤ᵣ ratOfNat (natNumT 2)) :=
    predCong (ratLeCong (Protop.Proof.refl _) hTwo) (ratLeTrans hMod hPow1)
  let hAbs0 := andElim2Ctx (ratFloorNatSpec (ratAbsNonneg θ s0))
  let hTri := ratLeTrans
    (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (ratPoly2 sn s0 (.atom 0) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) rfl)))
      (Protop.Proof.refl _))
      (ratAbsAddLe θ (sn -ᵣ s0) s0))
    (ratAddLeMono hMod2 (ratLeOfLt hAbs0))
  let eqSum : (ratOfNat (natNumT 2) +ᵣ ratOfNat (natSucT (ratFloorNatT (ratAbsT s0)))) ≅ ratOfNat (cauchyBound s) :=
    ratOfNatAdd_cong (natNumT 2) (natSucT (ratFloorNatT (ratAbsT s0))) ⟫
    Proof.compCongR ratOfNatMor (natPoly1 (ratFloorNatT (ratAbsT s0)) (.add (.num 2) (.suc (.atom 0))) (.add (.atom 0) (.num 3)))
  predCong (ratLeCong (Protop.Proof.refl _) eqSum) hTri

theorem cauchyBound_isPure {Γ : Ob} {s : Γ ⟶ CauchySeq} (hs : s.isPure = Bool.true) :
    (cauchyBound s).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; have _ := ratAbs_isPure; have _ := @cauchyAt_isPure
  prove_pure

theorem cauchyBoundSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CauchySeq}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (cauchyBoundSubst σ s).isPure = Bool.true := by
  have _ := ratFloorNat_isPure; have _ := @ratFloorNatSubst_isPure; have _ := @ratFloorNatCong_isPure
  have _ := ratAbs_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := cauchyInc_isPure; have _ := cauchySeq_isPure
  prove_pure

theorem cauchyBoundPos_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) :
    (cauchyBoundPos θ s).isPure = Bool.true := by
  have _ := @addZeroL_cong_isPure; have _ := @natAddLtMonoR_isPure; have _ := @natZeroLe_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @predCong_isPure; have _ := @natLeCong_isPure
  have _ := @cauchyBound_isPure; have _ := ratFloorNat_isPure; have _ := ratAbs_isPure
  have _ := @cauchyAt_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  prove_pure

theorem cauchyBoundSpec_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyBoundSpec θ s n).isPure = Bool.true := by
  have _ := @cauchyModulus_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratLeRefl_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @natPoly1_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratFloorNatSpec_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratAbsAddLe_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly2_isPure; have _ := ratFloorNat_isPure; have _ := ratOfNatMor_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure
  have _ := @cauchyAt_isPure
  prove_pure

def mulShift {Γ : Ob} (s t : Γ ⟶ CauchySeq) : Γ ⟶ Ob.nat :=
  natSucT (expBoundT (cauchyBound s +ₙ cauchyBound t))

def mulShiftSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s t : Γ ⟶ CauchySeq) :
    (mulShift s t ∘ σ) ≅ mulShift (s ∘ σ) (t ∘ σ) :=
  Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc
    (expBoundSubst σ _ ⟫ expBoundCong (binComp add σ _ _ ⟫ binCong add (cauchyBoundSubst σ s) (cauchyBoundSubst σ t)))

theorem mulShift_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (mulShift s t).isPure = Bool.true := by
  have _ := expBound_isPure; have _ := @cauchyBound_isPure; prove_pure

theorem mulShiftSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s t : Γ ⟶ CauchySeq}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (mulShiftSubst σ s t).isPure = Bool.true := by
  have _ := expBound_isPure; have _ := @expBoundSubst_isPure; have _ := @expBoundCong_isPure
  have _ := @cauchyBoundSubst_isPure; have _ := @cauchyBound_isPure
  prove_pure

private def realCMulTerm : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ ℚₜ := Mor.delayOther (fun () =>
  let s := Mor.fst ∘ Mor.fst; let t := Mor.snd ∘ Mor.fst; let n := Mor.snd
  let sh := mulShift s t
  cauchyAt s (n +ₙ sh) *ᵣ cauchyAt t (n +ₙ sh))
  (by dsimp only [ratMulT]; exact Mor.comp_shape_other _ _ (by dsimp only [ratMul]; exact Mor.delayOther_shape _ _))

private def realCMulCauchyValid : Valid (isCauchyPred ∘ Mor.curry realCMulTerm) := Protop.Proof.delayFalse (fun () =>
  let p := Mor.fst (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let s1 := Mor.fst ∘ p; let t1 := Mor.snd ∘ p
  let m1 := Mor.snd (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ Mor.fst
  let n1 : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ := tt (Γ := ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat)
  let B1 := cauchyBound s1 +ₙ cauchyBound t1
  let k1 := expBoundT B1
  let sh1 := natSucT k1
  let sM := cauchyAt s1 (m1 +ₙ sh1); let tM := cauchyAt t1 (m1 +ₙ sh1)
  let sN := cauchyAt s1 (n1 +ₙ sh1); let tN := cauchyAt t1 (n1 +ₙ sh1)
  let pDiff : ((sM *ᵣ tM) -ᵣ (sN *ᵣ tN)) ≅ (((sM -ᵣ sN) *ᵣ tM) +ᵣ (sN *ᵣ (tM -ᵣ tN))) :=
    ratPoly4 sM tM sN tN (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.add (.mul (.sub (.atom 0) (.atom 2)) (.atom 1)) (.mul (.atom 2) (.sub (.atom 1) (.atom 3)))) rfl
  let evalMul (x : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
      (realCMulTerm ∘ Mor.pair (Mor.fst ∘ Mor.fst) x) ≅
      (cauchyAt s1 (x +ₙ sh1) *ᵣ cauchyAt t1 (x +ₙ sh1)) :=
    let σ : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) :=
      Mor.pair (Mor.fst ∘ Mor.fst) x
    let hS1 : (Mor.fst ∘ Mor.fst) ∘ σ ≅ s1 :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _)
    let hT1 : (Mor.snd ∘ Mor.fst) ∘ σ ≅ t1 :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _)
    let hSh : (mulShift (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∘ σ) ≅ sh1 :=
      mulShiftSubst σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫
      Proof.compCongR Mor.suc (expBoundCong (binCong add (cauchyBoundCong hS1) (cauchyBoundCong hT1)))
    binComp ratMul σ _ _ ⟫ binCong ratMul
      (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hS1 (binComp add σ _ _ ⟫ binCong add (Protop.Proof.pair2 _ _) hSh))
      (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hT1 (binComp add σ _ _ ⟫ binCong add (Protop.Proof.pair2 _ _) hSh))
  let hAbsTri := ratLeTrans
    (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratAbsAddLe θ ((sM -ᵣ sN) *ᵣ tM) (sN *ᵣ (tM -ᵣ tN))))
    (predCong (ratLeCong (binCong ratAdd (Protop.Proof.sym (ratAbsMul_cong (sM -ᵣ sN) tM))
        (Protop.Proof.sym (ratAbsMul_cong sN (tM -ᵣ tN)))) (Protop.Proof.refl _))
      (ratLeRefl θ _))
  let hsMod := cauchyModulus θ s1 (m1 +ₙ sh1) (n1 +ₙ sh1)
  let htMod := cauchyModulus θ t1 (m1 +ₙ sh1) (n1 +ₙ sh1)
  let hTMBd : θ ⊢ₜ (ratAbsT tM ≤ᵣ ratOfNat B1) :=
    ratLeTrans (cauchyBoundSpec θ t1 (m1 +ₙ sh1))
      (iffValidBwd (ratOfNatLeIff (cauchyBound t1) B1)
        (predCong (natLeCong (addZeroL_cong (cauchyBound t1)) (Protop.Proof.refl B1))
          (natAddLeMono (natZeroLe θ (cauchyBound s1)) (natLeRefl θ (cauchyBound t1)))))
  let hSNBd : θ ⊢ₜ (ratAbsT sN ≤ᵣ ratOfNat B1) :=
    ratLeTrans (cauchyBoundSpec θ s1 (n1 +ₙ sh1))
      (iffValidBwd (ratOfNatLeIff (cauchyBound s1) B1)
        (predCong (natLeCong (addZeroR_cong (cauchyBound s1)) (Protop.Proof.refl B1))
          (natAddLeMono (natLeRefl θ (cauchyBound s1)) (natZeroLe θ (cauchyBound t1)))))
  let hTerm1 : θ ⊢ₜ ((ratAbsT (sM -ᵣ sN) *ᵣ ratAbsT tM) ≤ᵣ ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ ratPow2InvT (natSucT natZeroT))) :=
    let h1 := ratMulLeMonoR hsMod (ratAbsNonneg θ tM)
    let pExp : ((ratPow2InvT (m1 +ₙ sh1) +ᵣ ratPow2InvT (n1 +ₙ sh1)) *ᵣ ratAbsT tM) ≅
        ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ (ratAbsT tM *ᵣ ratPow2InvT sh1)) :=
      binCong ratMul (binCong ratAdd (Protop.Proof.sym (ratPow2InvAdd_cong m1 sh1)) (Protop.Proof.sym (ratPow2InvAdd_cong n1 sh1)))
        (Protop.Proof.refl (ratAbsT tM)) ⟫
      ratPoly4 (ratPow2InvT m1) (ratPow2InvT n1) (ratAbsT tM) (ratPow2InvT sh1)
        (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 3))) (.atom 2))
        (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
    let hHalf := ratMulPow2InvLeHalf (ratAbsNonneg θ tM) hTMBd (expBoundGe θ B1)
    let h2 := ratMulLeMonoR hHalf (ratLeOfLt (ratAddPos (ratPow2InvPos θ m1) (ratPow2InvPos θ n1)))
    ratLeTrans h1 (predCong (ratLeCong (Protop.Proof.sym pExp) (ratMulComm_cong (ratPow2InvT (natSucT natZeroT)) _))
      (predCong (ratLeCong (ratMulComm_cong _ _) (Protop.Proof.refl _)) h2))
  let hTerm2 : θ ⊢ₜ ((ratAbsT sN *ᵣ ratAbsT (tM -ᵣ tN)) ≤ᵣ ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ ratPow2InvT (natSucT natZeroT))) :=
    let h1 := predCong (ratLeCong (ratMulComm_cong (ratAbsT (tM -ᵣ tN)) (ratAbsT sN)) (Protop.Proof.refl _))
      (ratMulLeMonoR htMod (ratAbsNonneg θ sN))
    let pExp : ((ratPow2InvT (m1 +ₙ sh1) +ᵣ ratPow2InvT (n1 +ₙ sh1)) *ᵣ ratAbsT sN) ≅
        ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ (ratAbsT sN *ᵣ ratPow2InvT sh1)) :=
      binCong ratMul (binCong ratAdd (Protop.Proof.sym (ratPow2InvAdd_cong m1 sh1)) (Protop.Proof.sym (ratPow2InvAdd_cong n1 sh1)))
        (Protop.Proof.refl (ratAbsT sN)) ⟫
      ratPoly4 (ratPow2InvT m1) (ratPow2InvT n1) (ratAbsT sN) (ratPow2InvT sh1)
        (.mul (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 3))) (.atom 2))
        (.mul (.add (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3))) rfl
    let hHalf := ratMulPow2InvLeHalf (ratAbsNonneg θ sN) hSNBd (expBoundGe θ B1)
    let h2 := ratMulLeMonoR hHalf (ratLeOfLt (ratAddPos (ratPow2InvPos θ m1) (ratPow2InvPos θ n1)))
    ratLeTrans h1 (predCong (ratLeCong (Protop.Proof.sym pExp) (ratMulComm_cong (ratPow2InvT (natSucT natZeroT)) _))
      (predCong (ratLeCong (ratMulComm_cong _ _) (Protop.Proof.refl _)) h2))
  let pOne : (((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ ratPow2InvT (natSucT natZeroT)) +ᵣ
              ((ratPow2InvT m1 +ᵣ ratPow2InvT n1) *ᵣ ratPow2InvT (natSucT natZeroT))) ≅
      (ratPow2InvT m1 +ᵣ ratPow2InvT n1) :=
    ratPoly2 (ratPow2InvT m1 +ᵣ ratPow2InvT n1) (ratPow2InvT (natSucT natZeroT))
      (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
      (.mul (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
    binCong ratMul (Protop.Proof.refl _) (ratPow2InvHalf_cong natZeroT ⟫ ratPow2InvZero_cong) ⟫
    ratMulOneR_cong _
  let hBd := predCong
    (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (binCong ratAdd (evalMul m1) (Proof.compCongR ratNeg (evalMul n1))))) pOne)
    (ratLeTrans hAbsTri (ratAddLeMono hTerm1 hTerm2))
  cauchyLiftValid realCMulTerm (validOfTtEntails hBd))
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

def realCMulSeq : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.delayOther (fun () =>
  cauchyLift realCMulTerm realCMulCauchyValid)
  (by dsimp only [cauchyLift, compLift]; rfl)

private def realCMulRaw : (CauchySeq ×ₜ CauchySeq) ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ realCMulSeq)
  (Mor.comp_shape_other _ _ realCProj_shape)

def realCMulEval {Γ : Ob} (s t : Γ ⟶ CauchySeq) (n : Γ ⟶ Ob.nat) :
    cauchyAt (realCMulSeq ∘ Mor.pair s t) n ≅
    (cauchyAt s (n +ₙ mulShift s t) *ᵣ cauchyAt t (n +ₙ mulShift s t)) :=
  let σ := Mor.pair s t
  let σn := Mor.pair σ n
  let hS : (Mor.fst ∘ Mor.fst) ∘ σn ≅ s :=
    Protop.Proof.ass Mor.fst Mor.fst σn ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ n) ⟫ Protop.Proof.pair1 s t
  let hT : (Mor.snd ∘ Mor.fst) ∘ σn ≅ t :=
    Protop.Proof.ass Mor.snd Mor.fst σn ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ n) ⟫ Protop.Proof.pair2 s t
  let hSh : (mulShift (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ∘ σn) ≅ mulShift s t :=
    mulShiftSubst σn _ _ ⟫
    Proof.compCongR Mor.suc (expBoundCong (binCong add (cauchyBoundCong hS) (cauchyBoundCong hT)))
  cauchyLiftAtComp realCMulTerm realCMulCauchyValid σ n ⟫
  binComp ratMul σn _ _ ⟫ binCong ratMul
    (cauchyAtSubst σn _ _ ⟫ cauchyAtCong hS (binComp add σn _ _ ⟫ binCong add (Protop.Proof.pair2 σ n) hSh))
    (cauchyAtSubst σn _ _ ⟫ cauchyAtCong hT (binComp add σn _ _ ⟫ binCong add (Protop.Proof.pair2 σ n) hSh))

private def realCMulResp1 :
    (cauchyRel ∘ Mor.fst : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq)) ⊢ₜ
      ((realCMulRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (realCMulRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let p₁ : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ (CauchySeq ×ₜ CauchySeq) :=
    Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd
  let p₂ : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ (CauchySeq ×ₜ CauchySeq) :=
    Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd
  let s₁ := (Mor.fst ∘ Mor.fst : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let s₂ := (Mor.snd ∘ Mor.fst : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let t1 := (Mor.snd : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ CauchySeq) ∘ Mor.fst
  let n : (((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let θ1 := (cauchyRel ∘ Mor.fst : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq)) ∘ Mor.fst (Y := Ob.nat)
  let hRel : (cauchyRel ∘ Mor.fst) ⊢ₜ (cauchyRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst))
      (entailsRefl _)
  let hRel1 : θ1 ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂) :=
    entailsCong (Protop.Proof.refl _) (Protop.Proof.ass cauchyRel _ Mor.fst ⟫
      Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ Mor.fst)) (entailsSubst Mor.fst hRel)
  let k₁ := expBoundT (cauchyBound s₁ +ₙ cauchyBound t1)
  let k₂ := expBoundT (cauchyBound s₂ +ₙ cauchyBound t1)
  let sh₁ := natSucT k₁
  let sh₂ := natSucT k₂
  let a₁ := cauchyAt s₁ (n +ₙ sh₁); let b₁ := cauchyAt t1 (n +ₙ sh₁)
  let a₂ := cauchyAt s₂ (n +ₙ sh₂); let b₂ := cauchyAt t1 (n +ₙ sh₂)
  let eqA := cauchyAtCong (Protop.Proof.ass realCMulSeq p₁ Mor.fst ⟫
      Proof.compCongR realCMulSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫ realCMulEval s₁ t1 n
  let eqB := cauchyAtCong (Protop.Proof.ass realCMulSeq p₂ Mor.fst ⟫
      Proof.compCongR realCMulSeq (Protop.Proof.pairComp _ _ Mor.fst)) (Protop.Proof.refl n) ⟫ realCMulEval s₂ t1 n
  let pDiff : ((a₁ *ᵣ b₁) -ᵣ (a₂ *ᵣ b₂)) ≅ (((a₁ -ᵣ a₂) *ᵣ b₁) +ᵣ (a₂ *ᵣ (b₁ -ᵣ b₂))) :=
    ratPoly4 a₁ b₁ a₂ b₂ (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.add (.mul (.sub (.atom 0) (.atom 2)) (.atom 1)) (.mul (.atom 2) (.sub (.atom 1) (.atom 3)))) rfl
  let hTri := ratLeTrans
    (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratAbsAddLe θ1 ((a₁ -ᵣ a₂) *ᵣ b₁) (a₂ *ᵣ (b₁ -ᵣ b₂))))
    (predCong (ratLeCong (binCong ratAdd (Protop.Proof.sym (ratAbsMul_cong (a₁ -ᵣ a₂) b₁))
        (Protop.Proof.sym (ratAbsMul_cong a₂ (b₁ -ᵣ b₂)))) (Protop.Proof.refl _))
      (ratLeRefl θ1 _))
  -- Bounds on |b₁| and |a₂| against BOTH B₁ and B₂
  let B₁ := cauchyBound s₁ +ₙ cauchyBound t1
  let B₂ := cauchyBound s₂ +ₙ cauchyBound t1
  let hB₁_B1 : θ1 ⊢ₜ (ratAbsT b₁ ≤ᵣ ratOfNat B₁) :=
    ratLeTrans (cauchyBoundSpec θ1 t1 (n +ₙ sh₁))
      (iffValidBwd (ratOfNatLeIff (cauchyBound t1) B₁)
        (predCong (natLeCong (addZeroL_cong _) (Protop.Proof.refl B₁)) (natAddLeMono (natZeroLe θ1 _) (natLeRefl θ1 _))))
  let hB₁_B2 : θ1 ⊢ₜ (ratAbsT b₁ ≤ᵣ ratOfNat B₂) :=
    ratLeTrans (cauchyBoundSpec θ1 t1 (n +ₙ sh₁))
      (iffValidBwd (ratOfNatLeIff (cauchyBound t1) B₂)
        (predCong (natLeCong (addZeroL_cong _) (Protop.Proof.refl B₂)) (natAddLeMono (natZeroLe θ1 _) (natLeRefl θ1 _))))
  let hA₂_B2 : θ1 ⊢ₜ (ratAbsT a₂ ≤ᵣ ratOfNat B₂) :=
    ratLeTrans (cauchyBoundSpec θ1 s₂ (n +ₙ sh₂))
      (iffValidBwd (ratOfNatLeIff (cauchyBound s₂) B₂)
        (predCong (natLeCong (addZeroR_cong _) (Protop.Proof.refl B₂)) (natAddLeMono (natLeRefl θ1 _) (natZeroLe θ1 _))))
  -- Bound |a₂| ≤ cauchyBound s₁ ≤ B₁ using cauchyRelCross hRel1 0 (n + sh₂)!
  let hA₂_B1 : θ1 ⊢ₜ (ratAbsT a₂ ≤ᵣ ratOfNat B₁) :=
    let s10 := cauchyAt s₁ natZeroT
    let hDiff2 := cauchyRelCross hRel1 (natZeroT (Γ := ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ×ₜ Ob.nat)) (n +ₙ sh₂)
    let hPow2 : θ1 ⊢ₜ (ratAbsT (s10 -ᵣ a₂) ≤ᵣ ratOfNat (natNumT 2)) :=
      let hPowSum := ratAddLeMono (predCong (ratLeCong (Protop.Proof.refl _) ratPow2InvZero_cong) (ratLeRefl θ1 _)) (ratPow2InvLeOne θ1 (n +ₙ sh₂))
      let hTwo : (ratOneT +ᵣ ratOneT) ≅ ratOfNat (natNumT 2 (Γ := ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ×ₜ Ob.nat)) :=
        binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
        ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫ Proof.compCongR ratOfNatMor (natPoly1 (natNumT 0) (.add (.num 1) (.num 1)) (.num 2))
      ratLeTrans hDiff2 (predCong (ratLeCong (Protop.Proof.refl _) hTwo) hPowSum)
    let hAbs0 := ratLeOfLt (andElim2Ctx (ratFloorNatSpec (ratAbsNonneg θ1 s10)))
    let pA2 : a₂ ≅ (s10 -ᵣ (s10 -ᵣ a₂)) := ratPoly2 s10 a₂ (.atom 1) (.sub (.atom 0) (.sub (.atom 0) (.atom 1))) rfl
    let hA2Abs : θ1 ⊢ₜ (ratAbsT a₂ ≤ᵣ ratOfNat (cauchyBound s₁)) :=
      let hSum := ratLeTrans
        (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pA2)) (Protop.Proof.refl _))
          (ratAbsAddLe θ1 s10 (ratNegT (s10 -ᵣ a₂))))
        (predCong (ratLeCong (binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym (ratAbsNeg_cong (s10 -ᵣ a₂)))) (Protop.Proof.refl _))
          (ratAddLeMono hAbs0 hPow2))
      let eqSum : (ratOfNat (natSucT (ratFloorNatT (ratAbsT s10))) +ᵣ ratOfNat (natNumT 2)) ≅ ratOfNat (cauchyBound s₁) :=
        ratOfNatAdd_cong _ (natNumT 2) ⟫
        Proof.compCongR ratOfNatMor (natPoly1 (ratFloorNatT (ratAbsT s10)) (.add (.suc (.atom 0)) (.num 2)) (.add (.atom 0) (.num 3)))
      predCong (ratLeCong (Protop.Proof.refl _) eqSum) hSum
    ratLeTrans hA2Abs (iffValidBwd (ratOfNatLeIff (cauchyBound s₁) B₁)
      (predCong (natLeCong (addZeroR_cong _) (Protop.Proof.refl B₁)) (natAddLeMono (natLeRefl θ1 _) (natZeroLe θ1 _))))
  let scaleHalfBd (a : (((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ ℚₜ)
      (ha0 : θ1 ⊢ₜ (ratZeroT ≤ᵣ a)) (ha1 : θ1 ⊢ₜ (a ≤ᵣ ratOfNat B₁)) (ha2 : θ1 ⊢ₜ (a ≤ᵣ ratOfNat B₂)) :
      θ1 ⊢ₜ (((ratPow2InvT (n +ₙ sh₁) +ᵣ ratPow2InvT (n +ₙ sh₂)) *ᵣ a) ≤ᵣ ratPow2InvT n) :=
    let hL1 := ratMulPow2InvLeHalf ha0 ha1 (expBoundGe θ1 B₁)
    let hL2 := ratMulPow2InvLeHalf ha0 ha2 (expBoundGe θ1 B₂)
    let hSum : θ1 ⊢ₜ (((a *ᵣ ratPow2InvT sh₁) +ᵣ (a *ᵣ ratPow2InvT sh₂)) ≤ᵣ ratOneT) :=
      predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong natZeroT ⟫ ratPow2InvZero_cong))
        (ratAddLeMono hL1 hL2)
    let hMulN := ratMulLeMonoR hSum (ratLeOfLt (ratPow2InvPos θ1 n))
    let pL : (((a *ᵣ ratPow2InvT sh₁) +ᵣ (a *ᵣ ratPow2InvT sh₂)) *ᵣ ratPow2InvT n) ≅
        ((ratPow2InvT (n +ₙ sh₁) +ᵣ ratPow2InvT (n +ₙ sh₂)) *ᵣ a) :=
      ratPoly3 a (ratPow2InvT sh₁) (ratPow2InvT sh₂)
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) (.mul (.atom 0) (.add (.atom 1) (.atom 2))) rfl |> fun p1 =>
      binCong ratMul p1 (Protop.Proof.refl _) ⟫
      ratPoly4 a (ratPow2InvT sh₁) (ratPow2InvT sh₂) (ratPow2InvT n)
        (.mul (.mul (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 3))
        (.mul (.add (.mul (.atom 3) (.atom 1)) (.mul (.atom 3) (.atom 2))) (.atom 0)) rfl ⟫
      binCong ratMul (binCong ratAdd (ratPow2InvAdd_cong n sh₁) (ratPow2InvAdd_cong n sh₂)) (Protop.Proof.refl a)
    predCong (ratLeCong pL (ratMulOneL_cong (ratPow2InvT n))) hMulN
  let hTerm1 : θ1 ⊢ₜ ((ratAbsT (a₁ -ᵣ a₂) *ᵣ ratAbsT b₁) ≤ᵣ ratPow2InvT n) :=
    ratLeTrans (ratMulLeMonoR (cauchyRelCross hRel1 (n +ₙ sh₁) (n +ₙ sh₂)) (ratAbsNonneg θ1 b₁))
      (scaleHalfBd (ratAbsT b₁) (ratAbsNonneg θ1 b₁) hB₁_B1 hB₁_B2)
  let hTerm2 : θ1 ⊢ₜ ((ratAbsT a₂ *ᵣ ratAbsT (b₁ -ᵣ b₂)) ≤ᵣ ratPow2InvT n) :=
    let hMul := predCong (ratLeCong (ratMulComm_cong (ratAbsT (b₁ -ᵣ b₂)) (ratAbsT a₂)) (Protop.Proof.refl _))
      (ratMulLeMonoR (cauchyModulus θ1 t1 (n +ₙ sh₁) (n +ₙ sh₂)) (ratAbsNonneg θ1 a₂))
    ratLeTrans hMul (scaleHalfBd (ratAbsT a₂) (ratAbsNonneg θ1 a₂) hA₂_B1 hA₂_B2)
  let hBd := predCong
    (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym (binCong ratAdd eqA (Proof.compCongR ratNeg eqB))))
      (Protop.Proof.refl _))
    (ratLeTrans hTri (ratAddLeMono hTerm1 hTerm2))
  entailsCong (Protop.Proof.refl _)
    (eqCongTerm (Protop.Proof.sym (Protop.Proof.ass realCProj realCMulSeq p₁))
      (Protop.Proof.sym (Protop.Proof.ass realCProj realCMulSeq p₂)))
    (realCSound (cauchyRelIntro hBd)))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (realCSound_extEq _))

private def realCMulCommSeq :
    (realCMulRaw ∘ swap (X := CauchySeq) (Y := CauchySeq)) ≅ realCMulRaw := Protop.Proof.delayFalse (fun () =>
  let s := Mor.fst (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst
  let t := Mor.snd (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst
  let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hZero : ((tt (Γ := CauchySeq ×ₜ CauchySeq)) ∘ Mor.fst) ⊢ₜ
      (ratAbsT (cauchyAt ((realCMulSeq ∘ swap) ∘ Mor.fst) n -ᵣ cauchyAt (realCMulSeq ∘ Mor.fst) n) ≤ᵣ
       (ratPow2InvT n +ᵣ ratPow2InvT n)) :=
    let eqL : cauchyAt ((realCMulSeq ∘ swap) ∘ Mor.fst) n ≅
        (cauchyAt t (n +ₙ mulShift t s) *ᵣ cauchyAt s (n +ₙ mulShift t s)) :=
      cauchyAtCong (Protop.Proof.ass realCMulSeq swap Mor.fst ⟫
        Proof.compCongR realCMulSeq (Protop.Proof.pairComp Mor.snd Mor.fst Mor.fst)) (Protop.Proof.refl n) ⟫
      realCMulEval t s n
    let eqR : cauchyAt (realCMulSeq ∘ Mor.fst) n ≅
        (cauchyAt s (n +ₙ mulShift s t) *ᵣ cauchyAt t (n +ₙ mulShift s t)) :=
      cauchyAtCong (Proof.compCongR realCMulSeq (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst)) (Protop.Proof.refl n) ⟫
      realCMulEval s t n
    let hShiftEq : mulShift t s ≅ mulShift s t :=
      Proof.compCongR Mor.suc (expBoundCong (addComm_cong (cauchyBound t) (cauchyBound s)))
    let eqL' := eqL ⟫
      ratMulComm_cong (cauchyAt t (n +ₙ mulShift t s)) (cauchyAt s (n +ₙ mulShift t s)) ⟫
      binCong ratMul
        (cauchyAtCong (Protop.Proof.refl s) (binCong add (Protop.Proof.refl n) hShiftEq))
        (cauchyAtCong (Protop.Proof.refl t) (binCong add (Protop.Proof.refl n) hShiftEq))
    let pZero : (cauchyAt ((realCMulSeq ∘ swap) ∘ Mor.fst) n -ᵣ cauchyAt (realCMulSeq ∘ Mor.fst) n) ≅ ratZeroT :=
      binCong ratAdd eqL' (Proof.compCongR ratNeg eqR) ⟫
      ratPoly1 (cauchyAt s (n +ₙ mulShift s t) *ᵣ cauchyAt t (n +ₙ mulShift s t)) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
    predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
      (ratLeOfLt (ratAddPos (ratPow2InvPos _ n) (ratPow2InvPos _ n)))
  Protop.Proof.ass realCProj realCMulSeq swap ⟫ proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hZero))))
  (by dsimp only; exact Protop.Proof.trans_extEq_of_right _ _ rfl (proofOfEq_extEq _ rfl))

private def realCMulResp2 :
    (cauchyRel ∘ Mor.snd : Pred (CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq))) ⊢ₜ
      ((realCMulRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (realCMulRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq)
  let σ : ctx ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) := Mor.pair Mor.snd Mor.fst
  let eqP1 : ((realCMulRaw ∘ swap) ∘ Mor.pair (Mor.fst ∘ Mor.snd) Mor.fst) ≅
      (realCMulRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) :=
    Protop.Proof.ass realCMulRaw swap _ ⟫ Proof.compCongR realCMulRaw (Proof.swapPair (Mor.fst ∘ Mor.snd) Mor.fst)
  let eqP2 : ((realCMulRaw ∘ swap) ∘ Mor.pair (Mor.snd ∘ Mor.snd) Mor.fst) ≅
      (realCMulRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) :=
    Protop.Proof.ass realCMulRaw swap _ ⟫ Proof.compCongR realCMulRaw (Proof.swapPair (Mor.snd ∘ Mor.snd) Mor.fst)
  let eqLhs : ((realCMulRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) ∘ σ) ≅
      (realCMulRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) :=
    Protop.Proof.ass realCMulRaw _ σ ⟫ Proof.compCongR realCMulRaw (Protop.Proof.pairComp _ _ σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _))
        (Protop.Proof.pair2 _ _)) ⟫
    Protop.Proof.sym (Proof.compCongL realCMulCommSeq _) ⟫ eqP1
  let eqRhs : ((realCMulRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) ∘ σ) ≅
      (realCMulRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)) :=
    Protop.Proof.ass realCMulRaw _ σ ⟫ Proof.compCongR realCMulRaw (Protop.Proof.pairComp _ _ σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _))
        (Protop.Proof.pair2 _ _)) ⟫
    Protop.Proof.sym (Proof.compCongL realCMulCommSeq _) ⟫ eqP2
  let eqRel : ((cauchyRel ∘ Mor.fst) ∘ σ) ≅ (cauchyRel ∘ Mor.snd) :=
    Protop.Proof.ass cauchyRel Mor.fst σ ⟫ Proof.compCongR cauchyRel (Protop.Proof.pair1 Mor.snd Mor.fst)
  entailsCong eqRel (eqSubstMap σ _ _ ⟫ eqCongTerm eqLhs eqRhs) (entailsSubst σ realCMulResp1))
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (entailsSubst_extEq _ _ rfl))

def realCMul : (ℝ_C ×ₜ ℝ_C) ⟶ ℝ_C := Mor.delayOther (fun () =>
  quotLift2 cauchyEquiv cauchyEquiv realCMulRaw realCMulResp1 realCMulResp2)
  (quotLift2_shape _ _ _ _ _)

def realCMulT {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Γ ⟶ ℝ_C := realCMul ∘ Mor.pair a b
scoped infixl:70 " *c " => realCMulT

private def realCMulBeta : (realCMul ∘ (realCProj ×ₘ realCProj)) ≅ realCMulRaw :=
  Protop.Proof.delayFalse (fun () => quotBeta2 cauchyEquiv cauchyEquiv realCMulRaw realCMulResp1 realCMulResp2)
    (quotBeta2_extEq _ _ _ _ _ rfl)

def realCMulProj_cong {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    ((realCProj ∘ s) *c (realCProj ∘ t)) ≅ (realCProj ∘ (realCMulSeq ∘ Mor.pair s t)) :=
  Proof.compCongR realCMul
    (Protop.Proof.sym (Proof.prodMapPair realCProj realCProj s t)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCMul (realCProj ×ₘ realCProj) (Mor.pair s t)) ⟫
  Proof.compCongL realCMulBeta (Mor.pair s t) ⟫
  Protop.Proof.ass realCProj realCMulSeq (Mor.pair s t)

private theorem realCMulTerm_isPure : realCMulTerm.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure; have _ := @mulShift_isPure
  have _ := ratMul_isPure; prove_pure

private theorem realCMulCauchyValid_isPure : realCMulCauchyValid.isPure = Bool.true := by
  have _ := realCMulTerm_isPure; have _ := @cauchyLiftValid_isPure; have _ := @cauchyModulus_isPure
  have _ := @cauchyBoundSpec_isPure; have _ := @cauchyBound_isPure; have _ := @cauchyBoundCong_isPure
  have _ := @mulShift_isPure
  have _ := @mulShiftSubst_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @expBoundCong_isPure; have _ := @ratAbsAddLe_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratAbsNonneg_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratMulPow2InvLeHalf_isPure; have _ := @expBoundGe_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvZero_cong_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := @natAddLeMono_isPure; have _ := @natZeroLe_isPure; have _ := @natLeRefl_isPure
  have _ := @addZeroL_cong_isPure; have _ := @addZeroR_cong_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure
  have _ := @predCong_isPure; have _ := @natLeCong_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly4_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := expBound_isPure
  have _ := ratFloorNat_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLeOp_isPure; have _ := ratOfNatMor_isPure; have _ := ratOneUniv_isPure
  prove_pure

theorem realCMulSeq_isPure : realCMulSeq.isPure = Bool.true := by
  have _ := realCMulTerm_isPure; have _ := realCMulCauchyValid_isPure; have _ := @cauchyLift_isPure
  prove_pure

private theorem realCMulRaw_isPure : realCMulRaw.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCMulSeq_isPure; prove_pure

theorem realCMulEval_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCMulEval s t n).isPure = Bool.true := by
  have _ := realCMulTerm_isPure; have _ := realCMulCauchyValid_isPure; have _ := realCMulSeq_isPure
  have _ := @cauchyLiftAtComp_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @mulShiftSubst_isPure; have _ := @mulShift_isPure; have _ := @expBoundCong_isPure
  have _ := @cauchyBound_isPure; have _ := @cauchyBoundCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratMul_isPure; have _ := expBound_isPure
  prove_pure

private theorem realCMulResp1_isPure : realCMulResp1.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCProj_isPure; have _ := realCMulSeq_isPure
  have _ := realCMulRaw_isPure; have _ := @realCMulEval_isPure; have _ := @cauchyAtCong_isPure
  have _ := @cauchyRelCross_isPure; have _ := @cauchyModulus_isPure; have _ := @cauchyRelIntro_isPure
  have _ := @realCSound_isPure; have _ := @cauchyBoundSpec_isPure; have _ := @cauchyBound_isPure
  have _ := @ratAbsAddLe_isPure; have _ := @ratAbsMul_cong_isPure; have _ := @ratAbsNeg_cong_isPure
  have _ := @ratAbsNonneg_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratMulPow2InvLeHalf_isPure; have _ := @expBoundGe_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratOfNatAdd_cong_isPure; have _ := @ratOne_eq_ratOfNatOne_isPure
  have _ := @ratOfNatLeIff_isPure
  have _ := @ratFloorNatSpec_isPure; have _ := @natPoly1_isPure; have _ := @natAddLeMono_isPure
  have _ := @natZeroLe_isPure; have _ := @natLeRefl_isPure; have _ := @addZeroL_cong_isPure
  have _ := @addZeroR_cong_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := @natLeCong_isPure
  have _ := @iffValidBwd_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure; have _ := @rMulComm_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := expBound_isPure; have _ := ratFloorNat_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOfNatMor_isPure
  have _ := ratOneUniv_isPure
  prove_pure

private theorem realCMulCommSeq_isPure : realCMulCommSeq.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCMulSeq_isPure; have _ := realCMulRaw_isPure
  have _ := @realCMulEval_isPure; have _ := @cauchyAtCong_isPure; have _ := @expBoundCong_isPure
  have _ := @addComm_cong_isPure; have _ := @cauchyBound_isPure; have _ := @mulShift_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure; have _ := @ratAbsZero_cong_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratPoly1_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := expBound_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem realCMulResp2_isPure : realCMulResp2.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := realCMulRaw_isPure; have _ := realCMulResp1_isPure
  have _ := realCMulCommSeq_isPure; have _ := realCOb_isPure; have _ := cauchySeq_isPure
  prove_pure

theorem realCMul_isPure : realCMul.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCMulRaw_isPure
  have _ := realCMulResp1_isPure; have _ := realCMulResp2_isPure; have _ := @quotLift2_isPure
  prove_pure

theorem realCMulT_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a *c b).isPure = Bool.true := by
  have _ := realCMul_isPure; prove_pure

private theorem realCMulBeta_isPure : realCMulBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCMulRaw_isPure
  have _ := realCMulResp1_isPure; have _ := realCMulResp2_isPure
  have _ := @quotBeta2_isPure; prove_pure

theorem realCMulProj_cong_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (realCMulProj_cong s t).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := realCMulSeq_isPure
  have _ := realCMulRaw_isPure; have _ := realCMul_isPure
  have _ := realCMulBeta_isPure; prove_pure

-- ============================================================
-- 3. Order (`≤c`, `<c`, `realCDistLe`) & Algebraic Homomorphisms
-- ============================================================

def realCOfRatAsProj {Γ : Ob} (q : Γ ⟶ ℚₜ) :
    realCOfRat q ≅ (realCProj ∘ (realCOfRatSeqMor ∘ q)) :=
  Protop.Proof.ass realCProj realCOfRatSeqMor q

theorem realCOfRatAsProj_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (realCOfRatAsProj q).isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := realCOfRatSeqMor_isPure; prove_pure

private def iffTransValid {Γ : Ob} {φ ψ ρ : Pred Γ}
    (h₁ : Valid (φ ⇔ₜ ψ)) (h₂ : Valid (ψ ⇔ₜ ρ)) : Valid (φ ⇔ₜ ρ) :=
  iffIntroValid
    (entailsTrans (iffValidFwd h₁ (entailsRefl φ)) (iffValidFwd h₂ (entailsRefl ψ)))
    (entailsTrans (iffValidBwd h₂ (entailsRefl ρ)) (iffValidBwd h₁ (entailsRefl ψ)))

private theorem iffTransValid_isPure {Γ : Ob} {φ ψ ρ : Pred Γ}
    {h₁ : Valid (φ ⇔ₜ ψ)} {h₂ : Valid (ψ ⇔ₜ ρ)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (iffTransValid h₁ h₂).isPure = Bool.true := by
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @iffIntroValid_isPure
  prove_pure

def ratZero_eq_ratOfNatZero {Γ : Ob} : (ratZeroT (Γ := Γ)) ≅ ratOfNat natZeroT :=
  Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang Γ) ⟫
  Proof.compCongR ratOfIntMor (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor natZeroT)

theorem ratZero_eq_ratOfNatZero_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratZero_eq_ratOfNatZero (Γ := Γ)).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := intZeroUniv_isPure
  prove_pure

private def ratOfNatSuc_cong {Γ : Ob} (a : Γ ⟶ Ob.nat) :
    ratOfNat (natSucT a) ≅ (ratOfNat a +ᵣ ratOneT) :=
  Proof.compCongR ratOfNatMor (natPoly1 a (.suc (.atom 0)) (.add (.atom 0) (.num 1))) ⟫
  Protop.Proof.sym (ratOfNatAdd_cong a (natNumT 1)) ⟫
  binCong ratAdd (Protop.Proof.refl (ratOfNat a)) (Protop.Proof.sym ratOne_eq_ratOfNatOne)

private theorem ratOfNatSuc_cong_isPure {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = Bool.true) :
    (ratOfNatSuc_cong a).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := ratOneUniv_isPure
  have _ := ratAdd_isPure; have _ := @natPoly1_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure
  prove_pure

private def ratAddLtMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    (hab : θ ⊢ₜ (a <ᵣ b)) (hcd : θ ⊢ₜ (c ≤ᵣ d)) : θ ⊢ₜ ((a +ᵣ c) <ᵣ (b +ᵣ d)) :=
  ratLtOfLtOfLe (ratAddLtMonoL hab c) (ratAddLeMonoR b hcd)

private theorem ratAddLtMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    {hab : θ ⊢ₜ (a <ᵣ b)} {hcd : θ ⊢ₜ (c ≤ᵣ d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (ratAddLtMono hab hcd).isPure = Bool.true := by
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := ratAdd_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratAddLtCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ ((a +ᵣ c) <ᵣ (b +ᵣ c))) : θ ⊢ₜ (a <ᵣ b) :=
  let h1 := ratAddLtMonoL h (ratNegT c)
  let p1 : ((a +ᵣ c) +ᵣ ratNegT c) ≅ a :=
    ratPoly2 a c (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl
  let p2 : ((b +ᵣ c) +ᵣ ratNegT c) ≅ b :=
    ratPoly2 b c (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl
  predCong (ratLtCong p1 p2) h1

private theorem ratAddLtCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ ((a +ᵣ c) <ᵣ (b +ᵣ c))} (hh : h.isPure = Bool.true) :
    (ratAddLtCancelR h).isPure = Bool.true := by
  have _ := @ratAddLtMonoL_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLtOp_isPure
  prove_pure

-- Order predicates on CauchySeq and lifted `≤c`, `<c`, `realCDistLe`
def cauchyLeRel : Pred (CauchySeq ×ₜ CauchySeq) := Mor.delayOther (fun () =>
  forallₜ (Γ := CauchySeq ×ₜ CauchySeq) (X := Ob.nat)
    (cauchyAt (Mor.fst ∘ Mor.fst) Mor.snd ≤ᵣ
     (cauchyAt (Mor.snd ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

theorem cauchyLeRel_isPure : cauchyLeRel.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure
  have _ := ratLeOp_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def cauchyLeBodySubst {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    (cauchyLeRel ∘ Mor.pair s t) ≅
    forallₜ (Γ := Γ) (X := Ob.nat)
      (cauchyAt (s ∘ Mor.fst) Mor.snd ≤ᵣ
       (cauchyAt (t ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) :=
  let σ : (Γ ×ₜ Ob.nat) ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) := Mor.pair s t ×ₘ Mor.id
  let hS : ((Mor.fst (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst) ∘ σ) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair s t) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair s t) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair1 s t) Mor.fst
  let hT : ((Mor.snd (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst) ∘ σ) ≅ (t ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair s t) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair s t) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair2 s t) Mor.fst
  let hN : (Mor.snd (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ σ) ≅ Mor.snd :=
    Proof.sndProdMap (Mor.pair s t) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  forallSubst (Mor.pair s t) _ ⟫
  forallCong (ratLeSubst σ _ _ ⟫ ratLeCong
    (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hS hN)
    (binComp ratAdd σ _ _ ⟫ binCong ratAdd
      (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hT hN)
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hN)
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hN))))

theorem cauchyLeBodySubst_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (cauchyLeBodySubst s t).isPure = Bool.true := by
  have _ := cauchyLeRel_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLeOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def cauchyLeRelElim {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s t)) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (cauchyAt s n ≤ᵣ (cauchyAt t n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) :=
  let hAll := entailsCong (Protop.Proof.refl θ) (cauchyLeBodySubst s t) h
  let hEl := forallElim hAll n
  let eqCons :
      ((cauchyAt (s ∘ Mor.fst) Mor.snd ≤ᵣ
        (cauchyAt (t ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) ∘ Mor.pair Mor.id n) ≅
      (cauchyAt s n ≤ᵣ (cauchyAt t n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) :=
    ratLeSubst (Mor.pair Mor.id n) _ _ ⟫ ratLeCong
      (cauchyAtSubst (Mor.pair Mor.id n) _ _ ⟫ cauchyAtCong
        (Protop.Proof.ass s Mor.fst _ ⟫ Proof.compCongR s (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId s)
        (Protop.Proof.pair2 Mor.id n))
      (binComp ratAdd (Mor.pair Mor.id n) _ _ ⟫ binCong ratAdd
        (cauchyAtSubst (Mor.pair Mor.id n) _ _ ⟫ cauchyAtCong
          (Protop.Proof.ass t Mor.fst _ ⟫ Proof.compCongR t (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId t)
          (Protop.Proof.pair2 Mor.id n))
        (binComp ratAdd (Mor.pair Mor.id n) _ _ ⟫ binCong ratAdd
          (ratPow2InvSubst (Mor.pair Mor.id n) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id n))
          (ratPow2InvSubst (Mor.pair Mor.id n) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id n))))
  entailsCong (Protop.Proof.refl θ) eqCons hEl

def cauchyLeRelIntro {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (h : (θ ∘ Mor.fst) ⊢ₜ
      (cauchyAt (s ∘ Mor.fst) Mor.snd ≤ᵣ
       (cauchyAt (t ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)))) :
    θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s t) :=
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (cauchyLeBodySubst s t)) (forallIntro h)

theorem cauchyLeRelElim_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s t)} {n : Γ ⟶ Ob.nat}
    (hh : h.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyLeRelElim h n).isPure = Bool.true := by
  have _ := cauchyLeRel_isPure; have _ := @cauchyLeBodySubst_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLeOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem cauchyLeRelIntro_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {h : (θ ∘ Mor.fst) ⊢ₜ
      (cauchyAt (s ∘ Mor.fst) Mor.snd ≤ᵣ
       (cauchyAt (t ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)))}
    (hh : h.isPure = Bool.true) :
    (cauchyLeRelIntro h).isPure = Bool.true := by
  have _ := cauchyLeRel_isPure; have _ := @cauchyLeBodySubst_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLeOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def cauchyLeRelMono {Γ : Ob} {θ : Pred Γ} {s₁ s₂ t₁ t₂ : Γ ⟶ CauchySeq}
    (hs : θ ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂))
    (ht : θ ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂))
    (hle : θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s₁ t₁)) :
    θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s₂ t₂) :=
  let θ1 := θ ∘ Mor.fst (Y := Ob.nat)
  let θ2 := θ1 ∘ Mor.fst (Y := Ob.nat)
  let s1' := (s₁ ∘ Mor.fst) ∘ Mor.fst; let s2' := (s₂ ∘ Mor.fst) ∘ Mor.fst
  let t1' := (t₁ ∘ Mor.fst) ∘ Mor.fst; let t2' := (t₂ ∘ Mor.fst) ∘ Mor.fst
  let n : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let n2 := n ∘ Mor.fst (Y := Ob.nat)
  let j : ((Γ ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT (natSucT j))
  let hs2 : θ2 ⊢ₜ (cauchyRel ∘ Mor.pair s1' s2') :=
    entailsCong (Protop.Proof.refl θ2)
      (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ Mor.fst))
      (entailsSubst Mor.fst (entailsCong (Protop.Proof.refl θ1)
        (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp s₁ s₂ Mor.fst))
        (entailsSubst Mor.fst hs)))
  let ht2 : θ2 ⊢ₜ (cauchyRel ∘ Mor.pair t1' t2') :=
    entailsCong (Protop.Proof.refl θ2)
      (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp _ _ Mor.fst))
      (entailsSubst Mor.fst (entailsCong (Protop.Proof.refl θ1)
        (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp t₁ t₂ Mor.fst))
        (entailsSubst Mor.fst ht)))
  let hle2 : θ2 ⊢ₜ (cauchyLeRel ∘ Mor.pair s1' t1') :=
    entailsCong (Protop.Proof.refl θ2)
      (Protop.Proof.ass cauchyLeRel _ Mor.fst ⟫ Proof.compCongR cauchyLeRel (Protop.Proof.pairComp _ _ Mor.fst))
      (entailsSubst Mor.fst (entailsCong (Protop.Proof.refl θ1)
        (Protop.Proof.ass cauchyLeRel _ Mor.fst ⟫ Proof.compCongR cauchyLeRel (Protop.Proof.pairComp s₁ t₁ Mor.fst))
        (entailsSubst Mor.fst hle)))
  let hS2Mod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ2 s2' n2 k))
  let hsSymRel := entailsCong (Protop.Proof.refl θ2)
    (Protop.Proof.ass cauchyRel _ (Mor.pair s1' s2') ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫
      Protop.Proof.pairCong (Protop.Proof.pair2 s1' s2') (Protop.Proof.pair1 s1' s2')))
    (entailsTrans hs2 (entailsSubst (Mor.pair s1' s2') cauchyRelSymm))
  let hS21 := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyRelElim hsSymRel k))
  let h1Le := cauchyLeRelElim hle2 k
  let hT12 := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyRelElim ht2 k))
  let hT2Mod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ2 t2' k n2))
  -- Chain inequalities sequentially instead of monolithic sums!
  let s2n := cauchyAt s2' n2; let s2k := cauchyAt s2' k
  let s1k := cauchyAt s1' k; let t1k := cauchyAt t1' k
  let t2k := cauchyAt t2' k; let t2n := cauchyAt t2' n2
  let pn := ratPow2InvT n2; let pk := ratPow2InvT k
  let c1 : θ2 ⊢ₜ (s2n ≤ᵣ (s2k +ᵣ (pn +ᵣ pk))) := hS2Mod
  let c2 : θ2 ⊢ₜ ((s2k +ᵣ (pn +ᵣ pk)) ≤ᵣ ((s1k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL hS21 (pn +ᵣ pk)
  let c3 : θ2 ⊢ₜ (((s1k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ (((t1k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL (ratAddLeMonoL h1Le (pk +ᵣ pk)) (pn +ᵣ pk)
  let c4 : θ2 ⊢ₜ ((((t1k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ
      ((((t2k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL hT12 (pk +ᵣ pk)) (pk +ᵣ pk)) (pn +ᵣ pk)
  let c5 : θ2 ⊢ₜ (((((t2k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ
      (((((t2n +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL hT2Mod (pk +ᵣ pk)) (pk +ᵣ pk)) (pk +ᵣ pk)) (pn +ᵣ pk)
  let hChain := ratLeTrans c1 (ratLeTrans c2 (ratLeTrans c3 (ratLeTrans c4 c5)))
  let pR : (((((t2n +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≅
      ((t2n +ᵣ (pn +ᵣ pn)) +ᵣ (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)))) :=
    ratPoly3 t2n pn pk
      (.add (.add (.add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.atom 2)))
        (.add (.atom 2) (.atom 2))) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2)))
      (.add (.add (.atom 0) (.add (.atom 1) (.atom 1)))
        (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
          (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))) rfl
  let eqGoalL : ((cauchyAt (s₂ ∘ Mor.fst) n) ∘ Mor.fst) ≅ s2n :=
    cauchyAtSubst Mor.fst (s₂ ∘ Mor.fst) n
  let eqGoalR : (((cauchyAt (t₂ ∘ Mor.fst) n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n)) ∘ Mor.fst) +ᵣ ratPow2InvT j) ≅
      ((t2n +ᵣ (pn +ᵣ pn)) +ᵣ (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)))) :=
    binCong ratAdd
      (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
        (cauchyAtSubst Mor.fst (t₂ ∘ Mor.fst) n)
        (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n) (ratPow2InvSubst Mor.fst n)))
      (Protop.Proof.sym (ratPow2Inv3_cong j))
  let hGoal := predCong (ratLeCong (Protop.Proof.sym eqGoalL) (pR ⟫ Protop.Proof.sym eqGoalR)) hChain
  cauchyLeRelIntro (ratLeOfForallAddPow2 (forallIntro hGoal))

private theorem cauchyLeRelMono_isPure {Γ : Ob} {θ : Pred Γ} {s₁ s₂ t₁ t₂ : Γ ⟶ CauchySeq}
    {hs : θ ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂)} {ht : θ ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂)}
    {hle : θ ⊢ₜ (cauchyLeRel ∘ Mor.pair s₁ t₁)}
    (h1 : hs.isPure = Bool.true) (h2 : ht.isPure = Bool.true) (h3 : hle.isPure = Bool.true) :
    (cauchyLeRelMono hs ht hle).isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLeRel_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @cauchyRelElim_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeOfForallAddPow2_isPure; have _ := @ratPow2Inv3_cong_isPure
  have _ := @predCong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAdd_isPure
  have _ := ratAbs_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def realCLeResp1 :
    (cauchyRel ∘ Mor.fst : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq)) ⊢ₜ
      ((cauchyLeRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (cauchyLeRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let ant := (cauchyRel ∘ Mor.fst : Pred ctx)
  let s₁ : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let s₂ : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd
  let hs12 : ant ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst))
      (entailsRefl ant)
  let hs21 : ant ⊢ₜ (cauchyRel ∘ Mor.pair s₂ s₁) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ (Mor.pair s₁ s₂) ⟫ Proof.compCongR cauchyRel
        (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 s₁ s₂) (Protop.Proof.pair1 s₁ s₂)))
      (entailsTrans hs12 (entailsSubst (Mor.pair s₁ s₂) cauchyRelSymm))
  let hReflT : ant ⊢ₜ (cauchyRel ∘ Mor.pair t t) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel (Mor.pair Mor.id Mor.id) t ⟫
       Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.id Mor.id t ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId t) (Protop.Proof.leftId t)))
      (entailsOfValid ant (validSubst t cauchyRelRefl))
  let hFwd := cauchyLeRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hs12)
    (entailsTrans (andElim1Ctx (entailsRefl _)) hReflT) (andElim2Ctx (entailsRefl _))
  let hBwd := cauchyLeRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hs21)
    (entailsTrans (andElim1Ctx (entailsRefl _)) hReflT) (andElim2Ctx (entailsRefl _))
  iffToEqEntails (iffIntro hFwd hBwd))
  (by dsimp only; exact iffToEqEntails_extEq _)

private def realCLeResp2 :
    (cauchyRel ∘ Mor.snd : Pred (CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq))) ⊢ₜ
      ((cauchyLeRel ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (cauchyLeRel ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq)
  let ant := (cauchyRel ∘ Mor.snd : Pred ctx)
  let s : ctx ⟶ CauchySeq := Mor.fst
  let t₁ : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.snd
  let t₂ : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.snd
  let ht12 : ant ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.snd) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.snd ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.snd))
      (entailsRefl ant)
  let ht21 : ant ⊢ₜ (cauchyRel ∘ Mor.pair t₂ t₁) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ (Mor.pair t₁ t₂) ⟫ Proof.compCongR cauchyRel
        (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 t₁ t₂) (Protop.Proof.pair1 t₁ t₂)))
      (entailsTrans ht12 (entailsSubst (Mor.pair t₁ t₂) cauchyRelSymm))
  let hReflS : ant ⊢ₜ (cauchyRel ∘ Mor.pair s s) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel (Mor.pair Mor.id Mor.id) s ⟫
       Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.id Mor.id s ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId s) (Protop.Proof.leftId s)))
      (entailsOfValid ant (validSubst s cauchyRelRefl))
  let hFwd := cauchyLeRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hReflS)
    (entailsTrans (andElim1Ctx (entailsRefl _)) ht12) (andElim2Ctx (entailsRefl _))
  let hBwd := cauchyLeRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hReflS)
    (entailsTrans (andElim1Ctx (entailsRefl _)) ht21) (andElim2Ctx (entailsRefl _))
  iffToEqEntails (iffIntro hFwd hBwd))
  (by dsimp only; exact iffToEqEntails_extEq _)

private theorem realCLeResp1_isPure : realCLeResp1.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLeRel_isPure
  have _ := cauchyRelRefl_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLeRelMono_isPure; have _ := cauchySeq_isPure
  prove_pure

private theorem realCLeResp2_isPure : realCLeResp2.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLeRel_isPure
  have _ := cauchyRelRefl_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLeRelMono_isPure; have _ := cauchySeq_isPure
  prove_pure

def realCLeOp : (ℝ_C ×ₜ ℝ_C) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 cauchyEquiv cauchyEquiv cauchyLeRel)
  (existsₜ_shape _)

def realCLe {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Pred Γ :=
  realCLeOp ∘ Mor.pair a b

scoped infix:50 " ≤c " => realCLe

def realCLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℝ_C) :
    ((a ≤c b) ∘ σ) ≅ ((a ∘ σ) ≤c (b ∘ σ)) :=
  Protop.Proof.ass realCLeOp (Mor.pair a b) σ ⟫
  Proof.compCongR realCLeOp (Protop.Proof.pairComp a b σ)

def realCLeCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℝ_C} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ ≤c b₁) ≅ (a₂ ≤c b₂) :=
  Proof.compCongR realCLeOp (Protop.Proof.pairCong ha hb)

private def realCLeBeta : (realCLeOp ∘ (realCProj ×ₘ realCProj)) ≅ cauchyLeRel :=
  Protop.Proof.delayFalse (fun () => quotPred2Beta cauchyEquiv cauchyEquiv cauchyLeRel realCLeResp1 realCLeResp2)
    (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

def realCLeProj_cong {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    ((realCProj ∘ s) ≤c (realCProj ∘ t)) ≅ (cauchyLeRel ∘ Mor.pair s t) :=
  Proof.compCongR realCLeOp (Protop.Proof.sym (Proof.prodMapPair realCProj realCProj s t)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCLeOp (realCProj ×ₘ realCProj) (Mor.pair s t)) ⟫
  Proof.compCongL realCLeBeta (Mor.pair s t)

theorem realCLeOp_isPure : realCLeOp.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure
  have _ := @quotPred2_isPure; prove_pure

theorem realCLe_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a ≤c b).isPure = Bool.true := by
  have _ := realCLeOp_isPure; prove_pure

theorem realCLeSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℝ_C}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCLeSubst σ a b).isPure = Bool.true := by
  have _ := realCLeOp_isPure; prove_pure

theorem realCLeCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℝ_C} {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (realCLeCong ha hb).isPure = Bool.true := by
  have _ := realCLeOp_isPure; prove_pure

private theorem realCLeBeta_isPure : realCLeBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure
  have _ := realCLeResp1_isPure; have _ := realCLeResp2_isPure
  have _ := @quotPred2Beta_isPure; prove_pure

theorem realCLeProj_cong_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (realCLeProj_cong s t).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure
  have _ := realCLeOp_isPure; have _ := realCLeBeta_isPure; prove_pure

-- Strict order `cauchyLtRel`, `realCLtOp`, `<c`
def cauchyLtRel : Pred (CauchySeq ×ₜ CauchySeq) := Mor.delayOther (fun () =>
  existsₜ (Γ := CauchySeq ×ₜ CauchySeq) (X := Ob.nat)
    ((cauchyAt (Mor.fst ∘ Mor.fst) Mor.snd +ᵣ
      (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
     cauchyAt (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

theorem cauchyLtRel_isPure : cauchyLtRel.isPure = Bool.true := by
  have _ := cauchySeq_isPure; have _ := @cauchyAt_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def cauchyLtBodySubst {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    (cauchyLtRel ∘ Mor.pair s t) ≅
    existsₜ (Γ := Γ) (X := Ob.nat)
      ((cauchyAt (s ∘ Mor.fst) Mor.snd +ᵣ
        (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (t ∘ Mor.fst) Mor.snd) :=
  let σ : (Γ ×ₜ Ob.nat) ⟶ ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) := Mor.pair s t ×ₘ Mor.id
  let hS : ((Mor.fst (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst) ∘ σ) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair s t) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair s t) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair1 s t) Mor.fst
  let hT : ((Mor.snd (X := CauchySeq) (Y := CauchySeq) ∘ Mor.fst) ∘ σ) ≅ (t ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair s t) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair s t) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.pair2 s t) Mor.fst
  let hN : (Mor.snd (X := CauchySeq ×ₜ CauchySeq) (Y := Ob.nat) ∘ σ) ≅ Mor.snd :=
    Proof.sndProdMap (Mor.pair s t) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  existsSubst (Mor.pair s t) _ ⟫
  existsCong (ratLtSubst σ _ _ ⟫ ratLtCong
    (binComp ratAdd σ _ _ ⟫ binCong ratAdd
      (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hS hN)
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hN)
        (binComp ratAdd σ _ _ ⟫ binCong ratAdd
          (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hN)
          (ratPow2InvSubst σ _ ⟫ ratPow2InvCong hN))))
    (cauchyAtSubst σ _ _ ⟫ cauchyAtCong hT hN))

theorem cauchyLtBodySubst_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (cauchyLtBodySubst s t).isPure = Bool.true := by
  have _ := cauchyLtRel_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLtOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def cauchyLtRelIntro {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} (n : Γ ⟶ Ob.nat)
    (h : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t n)) :
    θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s t) :=
  let eqSub :
      ((cauchyAt (s ∘ Mor.fst) Mor.snd +ᵣ
        (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (t ∘ Mor.fst) Mor.snd) ∘ Mor.pair Mor.id n ≅
      ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t n) :=
    ratLtSubst (Mor.pair Mor.id n) _ _ ⟫ ratLtCong
      (binComp ratAdd (Mor.pair Mor.id n) _ _ ⟫ binCong ratAdd
        (cauchyAtSubst (Mor.pair Mor.id n) _ _ ⟫ cauchyAtCong
          (Protop.Proof.ass s Mor.fst _ ⟫ Proof.compCongR s (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId s)
          (Protop.Proof.pair2 Mor.id n))
        (binComp ratAdd (Mor.pair Mor.id n) _ _ ⟫ binCong ratAdd
          (ratPow2InvSubst (Mor.pair Mor.id n) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id n))
          (binComp ratAdd (Mor.pair Mor.id n) _ _ ⟫ binCong ratAdd
            (ratPow2InvSubst (Mor.pair Mor.id n) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id n))
            (ratPow2InvSubst (Mor.pair Mor.id n) Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 Mor.id n)))))
      (cauchyAtSubst (Mor.pair Mor.id n) _ _ ⟫ cauchyAtCong
        (Protop.Proof.ass t Mor.fst _ ⟫ Proof.compCongR t (Protop.Proof.pair1 Mor.id n) ⟫ Protop.Proof.rightId t)
        (Protop.Proof.pair2 Mor.id n))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (cauchyLtBodySubst s t))
    (existsIntroCtx n (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) h))

def cauchyLtRelElim {Γ : Ob} {θ ψ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    (hEx : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s t))
    (hStep : ((θ ∘ Mor.fst) ∧ₜ
      ((cauchyAt (s ∘ Mor.fst) Mor.snd +ᵣ
        (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (t ∘ Mor.fst) Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  existsElimCtx (entailsCong (Protop.Proof.refl θ) (cauchyLtBodySubst s t) hEx) hStep

theorem cauchyLtRelIntro_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} {n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t n)}
    (hn : n.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (cauchyLtRelIntro n h).isPure = Bool.true := by
  have _ := cauchyLtRel_isPure; have _ := @cauchyLtBodySubst_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLtOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem cauchyLtRelElim_isPure {Γ : Ob} {θ ψ : Pred Γ} {s t : Γ ⟶ CauchySeq}
    {hEx : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s t)}
    {hStep : ((θ ∘ Mor.fst) ∧ₜ
      ((cauchyAt (s ∘ Mor.fst) Mor.snd +ᵣ
        (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (t ∘ Mor.fst) Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)}
    (h1 : hEx.isPure = Bool.true) (h2 : hStep.isPure = Bool.true) :
    (cauchyLtRelElim hEx hStep).isPure = Bool.true := by
  have _ := cauchyLtRel_isPure; have _ := @cauchyLtBodySubst_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratLtOp_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def cauchyLtRelMono {Γ : Ob} {θ : Pred Γ} {s₁ s₂ t₁ t₂ : Γ ⟶ CauchySeq}
    (hs : θ ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂))
    (ht : θ ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂))
    (hlt : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s₁ t₁)) :
    θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s₂ t₂) :=
  let ant : Pred (Γ ×ₜ Ob.nat) := (θ ∘ Mor.fst) ∧ₜ
    ((cauchyAt (s₁ ∘ Mor.fst) Mor.snd +ᵣ
      (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
     cauchyAt (t₁ ∘ Mor.fst) Mor.snd)
  let s1' := s₁ ∘ Mor.fst; let s2' := s₂ ∘ Mor.fst
  let t1' := t₁ ∘ Mor.fst; let t2' := t₂ ∘ Mor.fst
  let n : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT (natSucT (natSucT n)))
  let hθ : ant ⊢ₜ (θ ∘ Mor.fst) := andElim1Ctx (entailsRefl ant)
  let hs' : ant ⊢ₜ (cauchyRel ∘ Mor.pair s1' s2') :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp s₁ s₂ Mor.fst))
      (entailsTrans hθ (entailsSubst Mor.fst hs))
  let ht' : ant ⊢ₜ (cauchyRel ∘ Mor.pair t1' t2') :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ Mor.fst ⟫ Proof.compCongR cauchyRel (Protop.Proof.pairComp t₁ t₂ Mor.fst))
      (entailsTrans hθ (entailsSubst Mor.fst ht))
  let hlt' := andElim2Ctx (entailsRefl ant)
  let hsSymRel := entailsCong (Protop.Proof.refl ant)
    (Protop.Proof.ass cauchyRel _ (Mor.pair s1' s2') ⟫ Proof.compCongR cauchyRel
      (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 s1' s2') (Protop.Proof.pair1 s1' s2')))
    (entailsTrans hs' (entailsSubst (Mor.pair s1' s2') cauchyRelSymm))
  let hS21 := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyRelElim hsSymRel k))
  let hS1Mod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant s1' k n))
  let hS : ant ⊢ₜ (cauchyAt s2' k ≤ᵣ ((cauchyAt s1' n +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT n)) +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k))) :=
    ratLeTrans hS21 (ratAddLeMonoL hS1Mod (ratPow2InvT k +ᵣ ratPow2InvT k))
  let hT1Mod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant t1' n k))
  let hT12 := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyRelElim ht' k))
  let hT : ant ⊢ₜ (cauchyAt t1' n ≤ᵣ ((cauchyAt t2' k +ᵣ (ratPow2InvT k +ᵣ ratPow2InvT k)) +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT k))) :=
    ratLeTrans hT1Mod (ratAddLeMonoL hT12 (ratPow2InvT n +ᵣ ratPow2InvT k))
  let pk := ratPow2InvT k; let pn := ratPow2InvT n
  let p7Pos : ant ⊢ₜ (ratZeroT ≤ᵣ ((((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ pk)) :=
    let pPos := ratPow2InvPos ant k
    let p2 := ratAddPos pPos pPos
    let p4 := ratAddPos p2 p2
    let p6 := ratAddPos p4 p2
    ratLeOfLt (ratAddPos p6 pPos)
  let hPad : ant ⊢ₜ ((cauchyAt s2' k +ᵣ (pk +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ (pk +ᵣ (pk +ᵣ pk)))) ≤ᵣ
      (cauchyAt s1' n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
    let pm7 := (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ pk
    let h1 := predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
      (ratAddLeMonoR (cauchyAt s2' k +ᵣ (pk +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ (pk +ᵣ (pk +ᵣ pk)))) p7Pos)
    let h2 := ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL hS (pk +ᵣ (pk +ᵣ pk))) (pn +ᵣ (pk +ᵣ (pk +ᵣ pk)))) pm7
    let hComb := ratLeTrans h1 h2
    let pk2 := pk +ᵣ pk; let pk4 := pk2 +ᵣ pk2; let pk8 := pk4 +ᵣ pk4; let pk16 := pk8 +ᵣ pk8
    let pR : ((((((cauchyAt s1' n +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ (pk +ᵣ pk))) +ᵣ (pn +ᵣ (pk +ᵣ (pk +ᵣ pk))))) +ᵣ pm7) ≅
        (cauchyAt s1' n +ᵣ ((pn +ᵣ pn) +ᵣ pk16)) :=
      ratPoly3 (cauchyAt s1' n) pn pk
        (.add (.add (.add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.atom 2)))
          (.add (.atom 2) (.add (.atom 2) (.atom 2))))
          (.add (.atom 1) (.add (.atom 2) (.add (.atom 2) (.atom 2)))))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))) (.add (.atom 2) (.atom 2))) (.atom 2)))
        (.add (.atom 0) (.add (.add (.atom 1) (.atom 1))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
                (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))))) rfl
    let p16 : pk16 ≅ pn := ratPow2Inv4_cong n
    let pR' : (cauchyAt s1' n +ᵣ ((pn +ᵣ pn) +ᵣ pk16)) ≅
        (cauchyAt s1' n +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
      binCong ratAdd (Protop.Proof.refl _)
        (binCong ratAdd (Protop.Proof.refl _) p16 ⟫
         ratPoly1 pn (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl)
    predCong (ratLeCong (Protop.Proof.refl _) (pR ⟫ pR')) hComb
  let cShift := pn +ᵣ (pk +ᵣ (pk +ᵣ pk))
  let hStrict : ant ⊢ₜ ((cauchyAt s2' k +ᵣ (pk +ᵣ (pk +ᵣ pk)) +ᵣ cShift) <ᵣ (cauchyAt t2' k +ᵣ cShift)) :=
    let hLt := ratLtOfLtOfLe hlt' hT
    let pTR : ((cauchyAt t2' k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≅ (cauchyAt t2' k +ᵣ cShift) :=
      ratPoly3 (cauchyAt t2' k) pn pk
        (.add (.add (.atom 0) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2)))
        (.add (.atom 0) (.add (.atom 1) (.add (.atom 2) (.add (.atom 2) (.atom 2))))) rfl
    ratLtOfLeOfLt hPad (predCong (ratLtCong (Protop.Proof.refl _) pTR) hLt)
  let hWitness := cauchyLtRelIntro k (ratAddLtCancelR hStrict)
  cauchyLtRelElim hlt (entailsCong (Protop.Proof.refl ant)
    (Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair s₂ t₂) Mor.fst ⟫
      Proof.compCongR cauchyLtRel (Protop.Proof.pairComp s₂ t₂ Mor.fst)))
    hWitness)

private theorem cauchyLtRelMono_isPure {Γ : Ob} {θ : Pred Γ} {s₁ s₂ t₁ t₂ : Γ ⟶ CauchySeq}
    {hs : θ ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂)} {ht : θ ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂)}
    {hlt : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s₁ t₁)}
    (h1 : hs.isPure = Bool.true) (h2 : ht.isPure = Bool.true) (h3 : hlt.isPure = Bool.true) :
    (cauchyLtRelMono hs ht hlt).isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLtRel_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @cauchyRelElim_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratAddLtCancelR_isPure
  have _ := @ratPow2Inv4_cong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAdd_isPure; have _ := ratAbs_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private def realCLtResp1 :
    (cauchyRel ∘ Mor.fst : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq)) ⊢ₜ
      ((cauchyLtRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (cauchyLtRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let ant := (cauchyRel ∘ Mor.fst : Pred ctx)
  let s₁ : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let s₂ : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd
  let hs12 : ant ⊢ₜ (cauchyRel ∘ Mor.pair s₁ s₂) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.fst) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.fst ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.fst))
      (entailsRefl ant)
  let hs21 : ant ⊢ₜ (cauchyRel ∘ Mor.pair s₂ s₁) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ (Mor.pair s₁ s₂) ⟫ Proof.compCongR cauchyRel
        (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 s₁ s₂) (Protop.Proof.pair1 s₁ s₂)))
      (entailsTrans hs12 (entailsSubst (Mor.pair s₁ s₂) cauchyRelSymm))
  let hReflT : ant ⊢ₜ (cauchyRel ∘ Mor.pair t t) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel (Mor.pair Mor.id Mor.id) t ⟫
       Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.id Mor.id t ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId t) (Protop.Proof.leftId t)))
      (entailsOfValid ant (validSubst t cauchyRelRefl))
  let hFwd := cauchyLtRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hs12)
    (entailsTrans (andElim1Ctx (entailsRefl _)) hReflT) (andElim2Ctx (entailsRefl _))
  let hBwd := cauchyLtRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hs21)
    (entailsTrans (andElim1Ctx (entailsRefl _)) hReflT) (andElim2Ctx (entailsRefl _))
  iffToEqEntails (iffIntro hFwd hBwd))
  (by dsimp only; exact iffToEqEntails_extEq _)

private def realCLtResp2 :
    (cauchyRel ∘ Mor.snd : Pred (CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq))) ⊢ₜ
      ((cauchyLtRel ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (cauchyLtRel ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := CauchySeq ×ₜ (CauchySeq ×ₜ CauchySeq)
  let ant := (cauchyRel ∘ Mor.snd : Pred ctx)
  let s : ctx ⟶ CauchySeq := Mor.fst
  let t₁ : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.snd
  let t₂ : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.snd
  let ht12 : ant ⊢ₜ (cauchyRel ∘ Mor.pair t₁ t₂) :=
    entailsCong (Protop.Proof.refl _)
      (Proof.compCongR cauchyRel (Protop.Proof.sym (Protop.Proof.leftId Mor.snd) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) Mor.snd ⟫ Protop.Proof.pairComp Mor.fst Mor.snd Mor.snd))
      (entailsRefl ant)
  let ht21 : ant ⊢ₜ (cauchyRel ∘ Mor.pair t₂ t₁) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel _ (Mor.pair t₁ t₂) ⟫ Proof.compCongR cauchyRel
        (Protop.Proof.pairComp Mor.snd Mor.fst _ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 t₁ t₂) (Protop.Proof.pair1 t₁ t₂)))
      (entailsTrans ht12 (entailsSubst (Mor.pair t₁ t₂) cauchyRelSymm))
  let hReflS : ant ⊢ₜ (cauchyRel ∘ Mor.pair s s) :=
    entailsCong (Protop.Proof.refl _)
      (Protop.Proof.ass cauchyRel (Mor.pair Mor.id Mor.id) s ⟫
       Proof.compCongR cauchyRel (Protop.Proof.pairComp Mor.id Mor.id s ⟫
         Protop.Proof.pairCong (Protop.Proof.leftId s) (Protop.Proof.leftId s)))
      (entailsOfValid ant (validSubst s cauchyRelRefl))
  let hFwd := cauchyLtRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hReflS)
    (entailsTrans (andElim1Ctx (entailsRefl _)) ht12) (andElim2Ctx (entailsRefl _))
  let hBwd := cauchyLtRelMono (entailsTrans (andElim1Ctx (entailsRefl _)) hReflS)
    (entailsTrans (andElim1Ctx (entailsRefl _)) ht21) (andElim2Ctx (entailsRefl _))
  iffToEqEntails (iffIntro hFwd hBwd))
  (by dsimp only; exact iffToEqEntails_extEq _)

private theorem realCLtResp1_isPure : realCLtResp1.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLtRel_isPure
  have _ := cauchyRelRefl_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLtRelMono_isPure; have _ := cauchySeq_isPure
  prove_pure

private theorem realCLtResp2_isPure : realCLtResp2.isPure = Bool.true := by
  have _ := cauchyRel_isPure; have _ := cauchyLtRel_isPure
  have _ := cauchyRelRefl_isPure; have _ := cauchyRelSymm_isPure
  have _ := @cauchyLtRelMono_isPure; have _ := cauchySeq_isPure
  prove_pure

def realCLtOp : (ℝ_C ×ₜ ℝ_C) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 cauchyEquiv cauchyEquiv cauchyLtRel)
  (existsₜ_shape _)

def realCLt {Γ : Ob} (a b : Γ ⟶ ℝ_C) : Pred Γ :=
  realCLtOp ∘ Mor.pair a b

scoped infix:50 " <c " => realCLt

def realCLtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℝ_C) :
    ((a <c b) ∘ σ) ≅ ((a ∘ σ) <c (b ∘ σ)) :=
  Protop.Proof.ass realCLtOp (Mor.pair a b) σ ⟫
  Proof.compCongR realCLtOp (Protop.Proof.pairComp a b σ)

def realCLtCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℝ_C} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ <c b₁) ≅ (a₂ <c b₂) :=
  Proof.compCongR realCLtOp (Protop.Proof.pairCong ha hb)

private def realCLtBeta : (realCLtOp ∘ (realCProj ×ₘ realCProj)) ≅ cauchyLtRel :=
  Protop.Proof.delayFalse (fun () => quotPred2Beta cauchyEquiv cauchyEquiv cauchyLtRel realCLtResp1 realCLtResp2)
    (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

def realCLtProj_cong {Γ : Ob} (s t : Γ ⟶ CauchySeq) :
    ((realCProj ∘ s) <c (realCProj ∘ t)) ≅ (cauchyLtRel ∘ Mor.pair s t) :=
  Proof.compCongR realCLtOp (Protop.Proof.sym (Proof.prodMapPair realCProj realCProj s t)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCLtOp (realCProj ×ₘ realCProj) (Mor.pair s t)) ⟫
  Proof.compCongL realCLtBeta (Mor.pair s t)

theorem realCLtOp_isPure : realCLtOp.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure
  have _ := @quotPred2_isPure; prove_pure

theorem realCLt_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_C} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a <c b).isPure = Bool.true := by
  have _ := realCLtOp_isPure; prove_pure

theorem realCLtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ ℝ_C}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realCLtSubst σ a b).isPure = Bool.true := by
  have _ := realCLtOp_isPure; prove_pure

theorem realCLtCong_isPure {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℝ_C} {ha : a₁ ≅ a₂} {hb : b₁ ≅ b₂}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (realCLtCong ha hb).isPure = Bool.true := by
  have _ := realCLtOp_isPure; prove_pure

private theorem realCLtBeta_isPure : realCLtBeta.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure
  have _ := realCLtResp1_isPure; have _ := realCLtResp2_isPure
  have _ := @quotPred2Beta_isPure; prove_pure

theorem realCLtProj_cong_isPure {Γ : Ob} {s t : Γ ⟶ CauchySeq}
    (hs : s.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (realCLtProj_cong s t).isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure
  have _ := realCLtOp_isPure; have _ := realCLtBeta_isPure; prove_pure

-- Distance bound predicate `realCDistLe x y ε`
def realCDistLe {Γ : Ob} (x y : Γ ⟶ ℝ_C) (ε : Γ ⟶ ℚₜ) : Pred Γ :=
  (x ≤c (y +c realCOfRat ε)) ∧ₜ ((y -c realCOfRat ε) ≤c x)

def realCDistLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_C) (ε : Γ ⟶ ℚₜ) :
    (realCDistLe x y ε ∘ σ) ≅ realCDistLe (x ∘ σ) (y ∘ σ) (ε ∘ σ) :=
  andSubst σ _ _ ⟫
  andCong
    (realCLeSubst σ _ _ ⟫ realCLeCong (Protop.Proof.refl _)
      (Protop.Proof.ass realCAdd _ σ ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp y (realCOfRat ε) σ ⟫
        Protop.Proof.pairCong (Protop.Proof.refl _) (realCOfRatSubst σ ε))))
    (realCLeSubst σ _ _ ⟫ realCLeCong
      (Protop.Proof.ass realCAdd _ σ ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp y (realCNegT (realCOfRat ε)) σ ⟫
        Protop.Proof.pairCong (Protop.Proof.refl _)
          (Protop.Proof.ass realCNeg _ σ ⟫ Proof.compCongR realCNeg (realCOfRatSubst σ ε))))
      (Protop.Proof.refl _))

def realCDistLeCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_C} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) (hε : ε₁ ≅ ε₂) :
    realCDistLe x₁ y₁ ε₁ ≅ realCDistLe x₂ y₂ ε₂ :=
  andCong
    (realCLeCong hx (Proof.compCongR realCAdd (Protop.Proof.pairCong hy (Proof.compCongR realCOfRatMor hε))))
    (realCLeCong (Proof.compCongR realCAdd (Protop.Proof.pairCong hy (Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor hε)))) hx)

theorem realCDistLe_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C} {ε : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (realCDistLe x y ε).isPure = Bool.true := by
  have _ := realCLeOp_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure; prove_pure

theorem realCDistLeSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_C} {ε : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (realCDistLeSubst σ x y ε).isPure = Bool.true := by
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := realCLeOp_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure; prove_pure

theorem realCDistLeCong_isPure {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_C} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    {hx : x₁ ≅ x₂} {hy : y₁ ≅ y₂} {hε : ε₁ ≅ ε₂}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) (hhε : hε.isPure = Bool.true) :
    (realCDistLeCong hx hy hε).isPure = Bool.true := by
  have _ := @realCLeCong_isPure; have _ := realCLeOp_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCOfRatMor_isPure
  prove_pure

-- Algebraic homomorphisms for `realCOfRat` and `realCScaleNatEqMul`
private def realCOfRatNegUniv :
    realCNegT (realCOfRat (Mor.id (X := ℚₜ))) ≅ realCOfRat (ratNegT (Mor.id (X := ℚₜ))) :=
  Protop.Proof.delayFalse (fun () =>
    let q := Mor.id (X := ℚₜ)
    let s := realCOfRatSeqMor ∘ q; let t := realCOfRatSeqMor ∘ ratNegT q
    let hRel : (tt (Γ := ℚₜ) ∘ Mor.fst) ⊢ₜ
        (ratAbsT (cauchyAt ((realCNegSeq ∘ s) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≤ᵣ
         (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
      let eqL := cauchyAtCong (Protop.Proof.ass realCNegSeq s Mor.fst) (Protop.Proof.refl (Mor.snd : (ℚₜ ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
        realCNegSeqAt_cong (s ∘ Mor.fst) Mor.snd ⟫
        Proof.compCongR ratNeg (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl _) ⟫
          realCOfRatSeqAt_cong (q ∘ Mor.fst) _)
      let eqR := cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (ratNegT q) Mor.fst) (Protop.Proof.refl (Mor.snd : (ℚₜ ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
        realCOfRatSeqAt_cong (ratNegT q ∘ Mor.fst) Mor.snd ⟫
        Protop.Proof.ass ratNeg q Mor.fst
      let pZero : (cauchyAt ((realCNegSeq ∘ s) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (t ∘ Mor.fst) Mor.snd) ≅ ratZeroT :=
        binCong ratAdd eqL (Proof.compCongR ratNeg eqR) ⟫
        ratPoly1 (ratNegT (q ∘ Mor.fst)) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
      predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
        (ratLeOfLt (ratAddPos (ratPow2InvPos _ Mor.snd) (ratPow2InvPos _ Mor.snd)))
    Proof.compCongR realCNeg (realCOfRatAsProj q) ⟫
    realCNegProj_cong s ⟫
    proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hRel))) ⟫
    Protop.Proof.sym (realCOfRatAsProj (ratNegT q)))
  (by
    dsimp only
    exact Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (proofOfEq_extEq _ rfl))))

def realCOfRatNeg_cong {Γ : Ob} (q : Γ ⟶ ℚₜ) :
    realCNegT (realCOfRat q) ≅ realCOfRat (ratNegT q) :=
  Proof.compCongR realCNeg (Proof.compCongR realCOfRatMor (Protop.Proof.sym (Protop.Proof.leftId q)) ⟫
    Protop.Proof.sym (Protop.Proof.ass realCOfRatMor Mor.id q)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCNeg (realCOfRat (Mor.id (X := ℚₜ))) q) ⟫
  Proof.compCongL realCOfRatNegUniv q ⟫
  Protop.Proof.ass realCOfRatMor (ratNegT (Mor.id (X := ℚₜ))) q ⟫
  Proof.compCongR realCOfRatMor (Protop.Proof.ass ratNeg Mor.id q ⟫ Proof.compCongR ratNeg (Protop.Proof.leftId q))

private def realCOfRatAddUniv :
    (realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) +c realCOfRat Mor.snd) ≅ realCOfRat (Mor.fst +ᵣ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let p : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let q : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let s := realCOfRatSeqMor ∘ p; let t := realCOfRatSeqMor ∘ q; let u := realCOfRatSeqMor ∘ (p +ᵣ q)
    let hRel : (tt (Γ := ℚₜ ×ₜ ℚₜ) ∘ Mor.fst) ⊢ₜ
        (ratAbsT (cauchyAt ((realCAddSeq ∘ Mor.pair s t) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (u ∘ Mor.fst) Mor.snd) ≤ᵣ
         (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
      let eqL := cauchyAtCong (Protop.Proof.ass realCAddSeq (Mor.pair s t) Mor.fst ⟫
          Proof.compCongR realCAddSeq (Protop.Proof.pairComp s t Mor.fst)) (Protop.Proof.refl (Mor.snd : ((ℚₜ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
        realCAddEval (s ∘ Mor.fst) (t ∘ Mor.fst) Mor.snd ⟫
        binCong ratAdd
          (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor p Mor.fst) (Protop.Proof.refl _) ⟫
            realCOfRatSeqAt_cong (p ∘ Mor.fst) _)
          (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl _) ⟫
            realCOfRatSeqAt_cong (q ∘ Mor.fst) _)
      let eqR := cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (p +ᵣ q) Mor.fst) (Protop.Proof.refl (Mor.snd : ((ℚₜ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
        realCOfRatSeqAt_cong ((p +ᵣ q) ∘ Mor.fst) Mor.snd ⟫
        binComp ratAdd Mor.fst p q
      let pZero : (cauchyAt ((realCAddSeq ∘ Mor.pair s t) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (u ∘ Mor.fst) Mor.snd) ≅ ratZeroT :=
        binCong ratAdd eqL (Proof.compCongR ratNeg eqR) ⟫
        ratPoly1 ((p ∘ Mor.fst) +ᵣ (q ∘ Mor.fst)) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
      predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
        (ratLeOfLt (ratAddPos (ratPow2InvPos _ Mor.snd) (ratPow2InvPos _ Mor.snd)))
    Proof.compCongR realCAdd (Protop.Proof.pairCong (realCOfRatAsProj p) (realCOfRatAsProj q)) ⟫
    realCAddProj_cong s t ⟫
    proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hRel))) ⟫
    Protop.Proof.sym (realCOfRatAsProj (p +ᵣ q)))
  (by
    dsimp only
    exact Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (proofOfEq_extEq _ rfl))))

def realCOfRatAdd_cong {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    (realCOfRat p +c realCOfRat q) ≅ realCOfRat (p +ᵣ q) :=
  let σ : Γ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.pair p q
  let eqL : (realCOfRat p +c realCOfRat q) ≅
      ((realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) +c realCOfRat Mor.snd) ∘ σ) :=
    Protop.Proof.sym
      (binComp realCAdd σ (realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ))) (realCOfRat Mor.snd) ⟫
       binCong realCAdd
         (realCOfRatSubst σ Mor.fst ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair1 p q))
         (realCOfRatSubst σ Mor.snd ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 p q)))
  let eqR : (realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ) +ᵣ Mor.snd) ∘ σ) ≅ realCOfRat (p +ᵣ q) :=
    realCOfRatSubst σ (Mor.fst +ᵣ Mor.snd) ⟫
    Proof.compCongR realCOfRatMor
      (binComp ratAdd σ Mor.fst Mor.snd ⟫ binCong ratAdd (Protop.Proof.pair1 p q) (Protop.Proof.pair2 p q))
  eqL ⟫ Proof.compCongL realCOfRatAddUniv σ ⟫ eqR

def realCOfRatSub_cong {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    (realCOfRat p -c realCOfRat q) ≅ realCOfRat (p -ᵣ q) :=
  Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.refl (realCOfRat p)) (realCOfRatNeg_cong q)) ⟫
  realCOfRatAdd_cong p (ratNegT q)

def realCOfRatMul_cong {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    (realCOfRat p *c realCOfRat q) ≅ realCOfRat (p *ᵣ q) :=
  let s := realCOfRatSeqMor ∘ p; let t := realCOfRatSeqMor ∘ q; let u := realCOfRatSeqMor ∘ (p *ᵣ q)
  let hRel : (tt (Γ := Γ) ∘ Mor.fst) ⊢ₜ
      (ratAbsT (cauchyAt ((realCMulSeq ∘ Mor.pair s t) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (u ∘ Mor.fst) Mor.snd) ≤ᵣ
       (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
    let eqL := cauchyAtCong (Protop.Proof.ass realCMulSeq (Mor.pair s t) Mor.fst ⟫
        Proof.compCongR realCMulSeq (Protop.Proof.pairComp s t Mor.fst)) (Protop.Proof.refl (Mor.snd : (Γ ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
      realCMulEval (s ∘ Mor.fst) (t ∘ Mor.fst) Mor.snd ⟫
      binCong ratMul
        (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor p Mor.fst) (Protop.Proof.refl _) ⟫
          realCOfRatSeqAt_cong (p ∘ Mor.fst) _)
        (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl _) ⟫
          realCOfRatSeqAt_cong (q ∘ Mor.fst) _)
    let eqR := cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (p *ᵣ q) Mor.fst) (Protop.Proof.refl (Mor.snd : (Γ ×ₜ Ob.nat) ⟶ Ob.nat)) ⟫
      realCOfRatSeqAt_cong ((p *ᵣ q) ∘ Mor.fst) Mor.snd ⟫
      binComp ratMul Mor.fst p q
    let pZero : (cauchyAt ((realCMulSeq ∘ Mor.pair s t) ∘ Mor.fst) Mor.snd -ᵣ cauchyAt (u ∘ Mor.fst) Mor.snd) ≅ ratZeroT :=
      binCong ratAdd eqL (Proof.compCongR ratNeg eqR) ⟫
      ratPoly1 ((p ∘ Mor.fst) *ᵣ (q ∘ Mor.fst)) (.sub (.atom 0) (.atom 0)) (.lit 0) rfl
    predCong (ratLeCong (Protop.Proof.sym (Proof.compCongR ratAbs pZero ⟫ ratAbsZero_cong)) (Protop.Proof.refl _))
      (ratLeOfLt (ratAddPos (ratPow2InvPos _ Mor.snd) (ratPow2InvPos _ Mor.snd)))
  Proof.compCongR realCMul (Protop.Proof.pairCong (realCOfRatAsProj p) (realCOfRatAsProj q)) ⟫
  realCMulProj_cong s t ⟫
  proofOfEq (validOfTtEntails (realCSound (cauchyRelIntro hRel))) ⟫
  Protop.Proof.sym (realCOfRatAsProj (p *ᵣ q))

private theorem realCOfRatNegUniv_isPure : realCOfRatNegUniv.isPure = Bool.true := by
  have _ := @realCNegProj_cong_isPure; have _ := @realCNegSeqAt_cong_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCNegSeq_isPure; have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure; have _ := @cauchyAtCong_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @ratAbsZero_cong_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly1_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem realCOfRatNeg_cong_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (realCOfRatNeg_cong q).isPure = Bool.true := by
  have _ := realCOfRatNegUniv_isPure
  have _ := realCNeg_isPure; have _ := realCOfRatMor_isPure; have _ := ratNeg_isPure
  prove_pure

private theorem realCOfRatAddUniv_isPure : realCOfRatAddUniv.isPure = Bool.true := by
  have _ := @realCAddProj_cong_isPure; have _ := @realCAddEval_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCAddSeq_isPure; have _ := realCAdd_isPure
  have _ := realCOfRatMor_isPure; have _ := @cauchyAtCong_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @ratAbsZero_cong_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly1_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

theorem realCOfRatAdd_cong_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatAdd_cong p q).isPure = Bool.true := by
  have _ := realCOfRatAddUniv_isPure; have _ := @realCOfRatSubst_isPure
  have _ := realCAdd_isPure; have _ := realCOfRatMor_isPure; have _ := ratAdd_isPure
  prove_pure

theorem realCOfRatSub_cong_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatSub_cong p q).isPure = Bool.true := by
  have _ := @realCOfRatNeg_cong_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCOfRatMor_isPure
  have _ := ratNeg_isPure
  prove_pure

theorem realCOfRatMul_cong_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatMul_cong p q).isPure = Bool.true := by
  have _ := @realCMulProj_cong_isPure; have _ := @realCMulEval_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCMulSeq_isPure; have _ := realCMul_isPure
  have _ := realCOfRatMor_isPure; have _ := @cauchyAtCong_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @ratAbsZero_cong_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLeOfLt_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly1_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

-- Universal order laws on ℝ_C proved once by quotient induction, then instantiated
private def realCLeReflUniv : Valid (Mor.id (X := ℝ_C) ≤c Mor.id) := Protop.Proof.delayFalse (fun () =>
  let s : (CauchySeq ×ₜ Ob.nat) ⟶ CauchySeq := (Mor.id (X := CauchySeq)) ∘ Mor.fst
  let n : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let h0 : ((tt (Γ := CauchySeq)) ∘ Mor.fst) ⊢ₜ
      (cauchyAt s n ≤ᵣ (cauchyAt s n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) :=
    let pZero : (cauchyAt s n +ᵣ ratZeroT) ≅ cauchyAt s n := ratAddZeroR_cong (cauchyAt s n)
    predCong (ratLeCong pZero (Protop.Proof.refl _))
      (ratAddLeMonoR (cauchyAt s n) (ratLeOfLt (ratAddPos (ratPow2InvPos _ n) (ratPow2InvPos _ n))))
  let hLe : Valid (cauchyLeRel ∘ Mor.pair (Mor.id (X := CauchySeq)) Mor.id) :=
    validOfTtEntails (cauchyLeRelIntro h0)
  let eqP : ((Mor.id (X := ℝ_C) ≤c Mor.id) ∘ realCProj) ≅ (cauchyLeRel ∘ Mor.pair Mor.id Mor.id) :=
    realCLeSubst realCProj Mor.id Mor.id ⟫
    realCLeCong (Protop.Proof.leftId realCProj) (Protop.Proof.leftId realCProj) ⟫
    Protop.Proof.sym (Proof.compCongR realCLeOp (Protop.Proof.pairCong (Protop.Proof.rightId realCProj) (Protop.Proof.rightId realCProj))) ⟫
    realCLeProj_cong Mor.id Mor.id
  quotInd cauchyEquiv (Mor.id ≤c Mor.id) (validCong (Protop.Proof.sym eqP) hLe))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem realCLeReflUniv_isPure : realCLeReflUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure; have _ := realCLeOp_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @cauchyLeRelIntro_isPure; have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @quotInd_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def realCLeRefl {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℝ_C) : θ ⊢ₜ (a ≤c a) :=
  let eqSub : ((Mor.id (X := ℝ_C) ≤c Mor.id) ∘ a) ≅ (a ≤c a) :=
    realCLeSubst a Mor.id Mor.id ⟫ realCLeCong (Protop.Proof.leftId a) (Protop.Proof.leftId a)
  entailsCong (Protop.Proof.refl θ) eqSub (entailsOfValid θ (validSubst a realCLeReflUniv))

theorem realCLeRefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (realCLeRefl θ a).isPure = Bool.true := by
  have _ := realCLeReflUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure
  prove_pure

private def realCLeTransUniv :
    Valid ((((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) ≤c (Mor.snd ∘ Mor.fst)) ∧ₜ
            ((Mor.snd ∘ Mor.fst) ≤c Mor.snd)) ⇒ₜ
           ((Mor.fst ∘ Mor.fst) ≤c Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let R := ((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) ≤c (Mor.snd ∘ Mor.fst)) ∧ₜ
           ((Mor.snd ∘ Mor.fst) ≤c Mor.snd)
  let C := (Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) ≤c Mor.snd
  let qm := (realCProj ×ₘ realCProj) ×ₘ realCProj
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let s : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let u : ctx ⟶ CauchySeq := Mor.snd
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let antRaw : Pred ctx := (cauchyLeRel ∘ Mor.pair s t) ∧ₜ (cauchyLeRel ∘ Mor.pair t u)
  let s1 := s ∘ Mor.fst; let t1 := t ∘ Mor.fst; let u1 := u ∘ Mor.fst; let n1 := n
  let ant1 := antRaw ∘ Mor.fst (Y := Ob.nat)
  let s2 := s1 ∘ Mor.fst; let t2 := t1 ∘ Mor.fst; let u2 := u1 ∘ Mor.fst; let n2 := n1 ∘ Mor.fst
  let ant2 := ant1 ∘ Mor.fst (Y := Ob.nat)
  let j : ((ctx ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT (natSucT j))
  let hst : ant2 ⊢ₜ (cauchyLeRel ∘ Mor.pair s2 t2) :=
    entailsCong (Protop.Proof.sym (Protop.Proof.ass antRaw Mor.fst Mor.fst))
      (Protop.Proof.ass cauchyLeRel _ (Mor.fst ∘ Mor.fst) ⟫
       Proof.compCongR cauchyLeRel (Protop.Proof.pairComp s t (Mor.fst ∘ Mor.fst) ⟫
         Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass t Mor.fst Mor.fst))))
      (entailsSubst (Mor.fst ∘ Mor.fst) (andElim1Ctx (entailsRefl antRaw)))
  let htu : ant2 ⊢ₜ (cauchyLeRel ∘ Mor.pair t2 u2) :=
    entailsCong (Protop.Proof.sym (Protop.Proof.ass antRaw Mor.fst Mor.fst))
      (Protop.Proof.ass cauchyLeRel _ (Mor.fst ∘ Mor.fst) ⟫
       Proof.compCongR cauchyLeRel (Protop.Proof.pairComp t u (Mor.fst ∘ Mor.fst) ⟫
         Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass t Mor.fst Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass u Mor.fst Mor.fst))))
      (entailsSubst (Mor.fst ∘ Mor.fst) (andElim2Ctx (entailsRefl antRaw)))
  let hsMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant2 s2 n2 k))
  let hstK := cauchyLeRelElim hst k
  let htuK := cauchyLeRelElim htu k
  let huMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant2 u2 k n2))
  let pk := ratPow2InvT k; let pn := ratPow2InvT n2
  let c1 : ant2 ⊢ₜ (cauchyAt s2 n2 ≤ᵣ (cauchyAt s2 k +ᵣ (pn +ᵣ pk))) := hsMod
  let c2 : ant2 ⊢ₜ ((cauchyAt s2 k +ᵣ (pn +ᵣ pk)) ≤ᵣ ((cauchyAt t2 k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL hstK (pn +ᵣ pk)
  let c3 : ant2 ⊢ₜ (((cauchyAt t2 k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ
      (((cauchyAt u2 k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL (ratAddLeMonoL htuK (pk +ᵣ pk)) (pn +ᵣ pk)
  let c4 : ant2 ⊢ₜ ((((cauchyAt u2 k +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ
      ((((cauchyAt u2 n2 +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
    ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL huMod (pk +ᵣ pk)) (pk +ᵣ pk)) (pn +ᵣ pk)
  let p7Pos := ratLeOfLt (ratAddPos (ratPow2InvPos ant2 k) (ratPow2InvPos ant2 k))
  let hSum := ratLeTrans c1 (ratLeTrans c2 (ratLeTrans c3 (ratLeTrans c4
    (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLeMonoR _ p7Pos)))))
  let pk2 := pk +ᵣ pk; let pk4 := pk2 +ᵣ pk2; let pk8 := pk4 +ᵣ pk4
  let e8 : RingPoly [cauchyAt u2 n2, pn, pk] :=
    .add (.add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.atom 2)))
      (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2))
  let e8' : RingPoly [cauchyAt u2 n2, pn, pk] := .add e8 (.add (.atom 2) (.atom 2))
  let eR : RingPoly [cauchyAt u2 n2, pn, pk] :=
    .add (.add (.atom 0) (.add (.atom 1) (.atom 1)))
      (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
        (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
  let pR : (((((cauchyAt u2 n2 +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) +ᵣ pk2) ≅
      ((cauchyAt u2 n2 +ᵣ (pn +ᵣ pn)) +ᵣ pk8) :=
    ratPoly3 (cauchyAt u2 n2) pn pk e8' eR rfl
  let eqGoalL : ((cauchyAt s1 n1) ∘ Mor.fst) ≅ cauchyAt s2 n2 :=
    cauchyAtSubst Mor.fst s1 n1
  let eqGoalR : (((cauchyAt u1 n1 +ᵣ (ratPow2InvT n1 +ᵣ ratPow2InvT n1)) ∘ Mor.fst) +ᵣ ratPow2InvT j) ≅
      ((cauchyAt u2 n2 +ᵣ (pn +ᵣ pn)) +ᵣ pk8) :=
    binCong ratAdd
      (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
        (cauchyAtSubst Mor.fst u1 n1)
        (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n1) (ratPow2InvSubst Mor.fst n1)))
      (Protop.Proof.sym (ratPow2Inv3_cong j))
  let hFinal := predCong (ratLeCong (Protop.Proof.sym eqGoalL) (pR ⟫ Protop.Proof.sym eqGoalR)) hSum
  let hRaw : antRaw ⊢ₜ (cauchyLeRel ∘ Mor.pair s u) := cauchyLeRelIntro (ratLeOfForallAddPow2 (forallIntro hFinal))
  let hsQ : ((Mor.fst ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ s) :=
    Protop.Proof.ass Mor.fst Mor.fst qm ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.fst Mor.fst
  let htQ : ((Mor.snd ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ t) :=
    Protop.Proof.ass Mor.snd Mor.fst qm ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.snd Mor.fst
  let huQ : (Mor.snd ∘ qm) ≅ (realCProj ∘ u) := Proof.sndProdMap (realCProj ×ₘ realCProj) realCProj
  let eqR : (R ∘ qm) ≅ antRaw :=
    andSubst qm _ _ ⟫ andCong
      (realCLeSubst qm _ _ ⟫ realCLeCong hsQ htQ ⟫ realCLeProj_cong s t)
      (realCLeSubst qm _ _ ⟫ realCLeCong htQ huQ ⟫ realCLeProj_cong t u)
  let eqC : (C ∘ qm) ≅ (cauchyLeRel ∘ Mor.pair s u) :=
    realCLeSubst qm _ _ ⟫ realCLeCong hsQ huQ ⟫ realCLeProj_cong s u
  quotInd3 cauchyEquiv cauchyEquiv cauchyEquiv (R ⇒ₜ C)
    (validCong (Protop.Proof.sym (impSubst qm R C ⟫ impCong eqR eqC)) (impIntroValid hRaw)))
  (by dsimp only; exact quotInd3_extEq _ _ _ _ _)

private theorem realCLeTransUniv_isPure : realCLeTransUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure; have _ := realCLeOp_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2Inv3_cong_isPure; have _ := @ratLeOfForallAddPow2_isPure; have _ := @predCong_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure; have _ := @quotInd3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def realCLeTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (h₁ : θ ⊢ₜ (a ≤c b)) (h₂ : θ ⊢ₜ (b ≤c c)) : θ ⊢ₜ (a ≤c c) :=
  let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := Mor.pair (Mor.pair a b) c
  let ha : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let hb : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let hc : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 _ _
  let eqImp : ((((Mor.fst ∘ Mor.fst ≤c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst ≤c Mor.snd)) ⇒ₜ
      (Mor.fst ∘ Mor.fst ≤c Mor.snd)) ∘ σ) ≅ (((a ≤c b) ∧ₜ (b ≤c c)) ⇒ₜ (a ≤c c)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (realCLeSubst σ _ _ ⟫ realCLeCong ha hb) (realCLeSubst σ _ _ ⟫ realCLeCong hb hc))
      (realCLeSubst σ _ _ ⟫ realCLeCong ha hc)
  impElim (entailsCong (Protop.Proof.refl θ) eqImp (entailsOfValid θ (validSubst σ realCLeTransUniv)))
    (andIntro h₁ h₂)

theorem realCLeTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {h₁ : θ ⊢ₜ (a ≤c b)} {h₂ : θ ⊢ₜ (b ≤c c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (realCLeTrans h₁ h₂).isPure = Bool.true := by
  have _ := realCLeTransUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure
  prove_pure

private def realCLeAntisymUniv :
    Valid (((Mor.fst (X := ℝ_C) (Y := ℝ_C) ≤c Mor.snd) ∧ₜ (Mor.snd ≤c Mor.fst)) ⇒ₜ (Mor.fst =ₜ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let s : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.fst
  let t : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.snd
  let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let antRaw : Pred (CauchySeq ×ₜ CauchySeq) := (cauchyLeRel ∘ Mor.pair s t) ∧ₜ (cauchyLeRel ∘ Mor.pair t s)
  let s1 := s ∘ Mor.fst; let t1 := t ∘ Mor.fst
  let ant1 := antRaw ∘ Mor.fst (Y := Ob.nat)
  let s2 := s1 ∘ Mor.fst; let t2 := t1 ∘ Mor.fst; let n2 := n ∘ Mor.fst (Y := Ob.nat)
  let ant2 := ant1 ∘ Mor.fst (Y := Ob.nat)
  let j : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let k := natSucT (natSucT (natSucT j))
  let hst : ant2 ⊢ₜ (cauchyLeRel ∘ Mor.pair s2 t2) :=
    entailsCong (Protop.Proof.sym (Protop.Proof.ass antRaw Mor.fst Mor.fst))
      (Protop.Proof.ass cauchyLeRel _ (Mor.fst ∘ Mor.fst) ⟫
       Proof.compCongR cauchyLeRel (Protop.Proof.pairComp s t (Mor.fst ∘ Mor.fst) ⟫
         Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass t Mor.fst Mor.fst))))
      (entailsSubst (Mor.fst ∘ Mor.fst) (andElim1Ctx (entailsRefl antRaw)))
  let hts : ant2 ⊢ₜ (cauchyLeRel ∘ Mor.pair t2 s2) :=
    entailsCong (Protop.Proof.sym (Protop.Proof.ass antRaw Mor.fst Mor.fst))
      (Protop.Proof.ass cauchyLeRel _ (Mor.fst ∘ Mor.fst) ⟫
       Proof.compCongR cauchyLeRel (Protop.Proof.pairComp t s (Mor.fst ∘ Mor.fst) ⟫
         Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass t Mor.fst Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst))))
      (entailsSubst (Mor.fst ∘ Mor.fst) (andElim2Ctx (entailsRefl antRaw)))
  let pk := ratPow2InvT k; let pn := ratPow2InvT n2
  let boundSide (u v : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat ⟶ CauchySeq)
      (huv : ant2 ⊢ₜ (cauchyLeRel ∘ Mor.pair u v)) :
      ant2 ⊢ₜ (cauchyAt u n2 ≤ᵣ ((cauchyAt v n2 +ᵣ (pn +ᵣ pn)) +ᵣ (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk))))) :=
    let hUMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant2 u n2 k))
    let hUVK := cauchyLeRelElim huv k
    let hVMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant2 v k n2))
    let c1 : ant2 ⊢ₜ (cauchyAt u n2 ≤ᵣ (cauchyAt u k +ᵣ (pn +ᵣ pk))) := hUMod
    let c2 : ant2 ⊢ₜ ((cauchyAt u k +ᵣ (pn +ᵣ pk)) ≤ᵣ ((cauchyAt v k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
      ratAddLeMonoL hUVK (pn +ᵣ pk)
    let c3 : ant2 ⊢ₜ (((cauchyAt v k +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) ≤ᵣ
        (((cauchyAt v n2 +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk))) :=
      ratAddLeMonoL (ratAddLeMonoL hVMod (pk +ᵣ pk)) (pn +ᵣ pk)
    let p4Pos := ratLeOfLt (ratAddPos (ratAddPos (ratPow2InvPos ant2 k) (ratPow2InvPos ant2 k))
      (ratAddPos (ratPow2InvPos ant2 k) (ratPow2InvPos ant2 k)))
    let hComb := ratLeTrans c1 (ratLeTrans c2 (ratLeTrans c3
      (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLeMonoR _ p4Pos))))
    let e4 : RingPoly [cauchyAt v n2, pn, pk] :=
      .add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2))
    let e4' : RingPoly [cauchyAt v n2, pn, pk] :=
      .add e4 (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
    let eR : RingPoly [cauchyAt v n2, pn, pk] :=
      .add (.add (.atom 0) (.add (.atom 1) (.atom 1)))
        (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
              (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
    let pR : ((((cauchyAt v n2 +ᵣ (pk +ᵣ pn)) +ᵣ (pk +ᵣ pk)) +ᵣ (pn +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk))) ≅
        ((cauchyAt v n2 +ᵣ (pn +ᵣ pn)) +ᵣ (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)))) :=
      ratPoly3 (cauchyAt v n2) pn pk e4' eR rfl
    predCong (ratLeCong (Protop.Proof.refl _) pR) hComb
  let b1 := boundSide s2 t2 hst
  let b2 := boundSide t2 s2 hts
  let eps := ratPow2InvT n2 +ᵣ ratPow2InvT n2
  let pk8 := ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk))
  let hAbsJ : ant2 ⊢ₜ ((ratAbsT (cauchyAt s1 n -ᵣ cauchyAt t1 n) ∘ Mor.fst) ≤ᵣ
      (((ratPow2InvT n +ᵣ ratPow2InvT n) ∘ Mor.fst) +ᵣ ratPow2InvT j)) :=
    let hBoth := iffValidBwd (ratAbsSubLeIff (cauchyAt s2 n2) (cauchyAt t2 n2) (eps +ᵣ pk8))
      (andIntro
        (predCong (ratLeCong (Protop.Proof.refl _) (ratPoly3 (cauchyAt t2 n2) eps pk8
          (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl)) b1)
        (predCong (ratLeCong (Protop.Proof.refl _) (ratPoly3 (cauchyAt s2 n2) eps pk8
          (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl)) b2))
    let eqL : (ratAbsT (cauchyAt s1 n -ᵣ cauchyAt t1 n) ∘ Mor.fst) ≅ ratAbsT (cauchyAt s2 n2 -ᵣ cauchyAt t2 n2) :=
      Protop.Proof.ass ratAbs _ Mor.fst ⟫ Proof.compCongR ratAbs (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
        (cauchyAtSubst Mor.fst s1 n)
        (Protop.Proof.ass ratNeg _ Mor.fst ⟫ Proof.compCongR ratNeg
          (cauchyAtSubst Mor.fst t1 n)))
    let eqR : (((ratPow2InvT n +ᵣ ratPow2InvT n) ∘ Mor.fst) +ᵣ ratPow2InvT j) ≅ (eps +ᵣ pk8) :=
      binCong ratAdd (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n) (ratPow2InvSubst Mor.fst n))
        (Protop.Proof.sym (ratPow2Inv3_cong j))
    predCong (ratLeCong (Protop.Proof.sym eqL) (Protop.Proof.sym eqR)) hBoth
  let hSound := realCSound (cauchyRelIntro (ratLeOfForallAddPow2 (forallIntro hAbsJ)))
  let qm := realCProj ×ₘ realCProj
  let eqAnt : (((Mor.fst ≤c Mor.snd) ∧ₜ (Mor.snd ≤c Mor.fst)) ∘ qm) ≅ antRaw :=
    andSubst qm _ _ ⟫ andCong
      (realCLeSubst qm Mor.fst Mor.snd ⟫ realCLeCong (Proof.fstProdMap _ _) (Proof.sndProdMap _ _) ⟫ realCLeProj_cong s t)
      (realCLeSubst qm Mor.snd Mor.fst ⟫ realCLeCong (Proof.sndProdMap _ _) (Proof.fstProdMap _ _) ⟫ realCLeProj_cong t s)
  let eqCons : ((Mor.fst =ₜ Mor.snd) ∘ qm) ≅ ((realCProj ∘ s) =ₜ (realCProj ∘ t)) :=
    eqSubstMap qm Mor.fst Mor.snd ⟫ eqCongTerm (Proof.fstProdMap _ _) (Proof.sndProdMap _ _)
  quotInd2 cauchyEquiv cauchyEquiv (((Mor.fst ≤c Mor.snd) ∧ₜ (Mor.snd ≤c Mor.fst)) ⇒ₜ (Mor.fst =ₜ Mor.snd))
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hSound)))
  (by dsimp only; exact quotInd2_extEq _ _ _ _)

private theorem realCLeAntisymUniv_isPure : realCLeAntisymUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure; have _ := realCLeOp_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @iffValidBwd_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratPow2Inv3_cong_isPure; have _ := @ratLeOfForallAddPow2_isPure
  have _ := @predCong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly3_isPure
  have _ := @quotInd2_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def realCLeAntisym {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (h₁ : θ ⊢ₜ (a ≤c b)) (h₂ : θ ⊢ₜ (b ≤c a)) : θ ⊢ₜ (a =ₜ b) :=
  let σ : Γ ⟶ (ℝ_C ×ₜ ℝ_C) := Mor.pair a b
  let eqImp : ((((Mor.fst ≤c Mor.snd) ∧ₜ (Mor.snd ≤c Mor.fst)) ⇒ₜ (Mor.fst =ₜ Mor.snd)) ∘ σ) ≅
      (((a ≤c b) ∧ₜ (b ≤c a)) ⇒ₜ (a =ₜ b)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong
        (realCLeSubst σ Mor.fst Mor.snd ⟫ realCLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
        (realCLeSubst σ Mor.snd Mor.fst ⟫ realCLeCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b)))
      (eqSubstMap σ Mor.fst Mor.snd ⟫ eqCongTerm (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  impElim (entailsCong (Protop.Proof.refl θ) eqImp (entailsOfValid θ (validSubst σ realCLeAntisymUniv)))
    (andIntro h₁ h₂)

theorem realCLeAntisym_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {h₁ : θ ⊢ₜ (a ≤c b)} {h₂ : θ ⊢ₜ (b ≤c a)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (realCLeAntisym h₁ h₂).isPure = Bool.true := by
  have _ := realCLeAntisymUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure
  prove_pure

private def realCLeOfLtUniv :
    Valid ((Mor.fst (X := ℝ_C) (Y := ℝ_C) <c Mor.snd) ⇒ₜ (Mor.fst ≤c Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let s : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.fst
  let t : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.snd
  let hBase : (cauchyLtRel ∘ Mor.pair s t) ⊢ₜ (cauchyLeRel ∘ Mor.pair s t) :=
    let s1 := s ∘ Mor.fst; let t1 := t ∘ Mor.fst
    let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    cauchyLtRelElim (entailsRefl (cauchyLtRel ∘ Mor.pair s t))
      (entailsCong (Protop.Proof.refl _)
        (Protop.Proof.sym (Protop.Proof.ass cauchyLeRel (Mor.pair s t) Mor.fst ⟫
          Proof.compCongR cauchyLeRel (Protop.Proof.pairComp s t Mor.fst)))
        (cauchyLeRelIntro
          (let s2 := s1 ∘ Mor.fst; let t2 := t1 ∘ Mor.fst
           let n2 := n ∘ Mor.fst; let m : (((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
           let θ := (((cauchyLtRel ∘ Mor.pair s t) ∘ Mor.fst ∧ₜ
              ((cauchyAt s1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t1 n)) ∘ Mor.fst)
           let hsMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ s2 m n2))
           let htMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ t2 n2 m))
           let hLtN : θ ⊢ₜ ((cauchyAt s2 n2 +ᵣ (ratPow2InvT n2 +ᵣ (ratPow2InvT n2 +ᵣ ratPow2InvT n2))) <ᵣ cauchyAt t2 n2) :=
             entailsCong (Protop.Proof.refl θ)
               (ratLtSubst Mor.fst _ _ ⟫ ratLtCong
                 (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
                   (cauchyAtSubst Mor.fst s1 n ⟫ cauchyAtCong (Protop.Proof.refl s2) (Protop.Proof.refl n2))
                   (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n)
                     (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n) (ratPow2InvSubst Mor.fst n))))
                 (cauchyAtSubst Mor.fst t1 n ⟫ cauchyAtCong (Protop.Proof.refl t2) (Protop.Proof.refl n2)))
               (entailsSubst Mor.fst (andElim2Ctx (entailsRefl _)))
           let pm := ratPow2InvT m; let pn := ratPow2InvT n2
           let hLtWeak : θ ⊢ₜ ((cauchyAt s2 n2 +ᵣ (pn +ᵣ pn)) ≤ᵣ cauchyAt t2 n2) :=
             let hAdd := predCong (ratLeCong (ratAddZeroR_cong (cauchyAt s2 n2 +ᵣ (pn +ᵣ pn))) (Protop.Proof.refl _))
               (ratAddLeMonoR (cauchyAt s2 n2 +ᵣ (pn +ᵣ pn)) (ratLeOfLt (ratPow2InvPos θ n2)))
             let pAssoc : ((cauchyAt s2 n2 +ᵣ (pn +ᵣ pn)) +ᵣ pn) ≅
                 (cauchyAt s2 n2 +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
               ratPoly2 (cauchyAt s2 n2) pn (.add (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1))
                 (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl
             ratLeOfLt (ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) pAssoc) hAdd) hLtN)
           let c1 := ratAddLeMonoL hsMod pn
           let c2 := ratAddLeMonoL hLtWeak pm
           let c3 := ratAddLeMonoL htMod pm
           let p12 : ((cauchyAt s2 n2 +ᵣ (pm +ᵣ pn)) +ᵣ pn) ≅ ((cauchyAt s2 n2 +ᵣ (pn +ᵣ pn)) +ᵣ pm) :=
             ratPoly3 (cauchyAt s2 n2) pm pn
               (.add (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 2))
               (.add (.add (.atom 0) (.add (.atom 2) (.atom 2))) (.atom 1)) rfl
           let p23 : ((cauchyAt t2 m +ᵣ (pn +ᵣ pm)) +ᵣ pm) ≅ ((cauchyAt t2 m +ᵣ (pm +ᵣ pm)) +ᵣ pn) :=
             ratPoly3 (cauchyAt t2 m) pn pm
               (.add (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 2))
               (.add (.add (.atom 0) (.add (.atom 2) (.atom 2))) (.atom 1)) rfl
           let hChain := ratLeTrans c1 (ratLeTrans (predCong (ratLeCong (Protop.Proof.sym p12) (Protop.Proof.refl _)) c2)
             (predCong (ratLeCong (Protop.Proof.refl _) p23) c3))
           ratAddLeCancelR hChain)))
  let qm := realCProj ×ₘ realCProj
  let eqAnt : ((Mor.fst <c Mor.snd) ∘ qm) ≅ (cauchyLtRel ∘ Mor.pair s t) :=
    realCLtSubst qm Mor.fst Mor.snd ⟫ realCLtCong (Proof.fstProdMap _ _) (Proof.sndProdMap _ _) ⟫ realCLtProj_cong s t
  let eqCons : ((Mor.fst ≤c Mor.snd) ∘ qm) ≅ (cauchyLeRel ∘ Mor.pair s t) :=
    realCLeSubst qm Mor.fst Mor.snd ⟫ realCLeCong (Proof.fstProdMap _ _) (Proof.sndProdMap _ _) ⟫ realCLeProj_cong s t
  quotInd2 cauchyEquiv cauchyEquiv ((Mor.fst <c Mor.snd) ⇒ₜ (Mor.fst ≤c Mor.snd))
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hBase)))
  (by dsimp only; exact quotInd2_extEq _ _ _ _)

private theorem realCLeOfLtUniv_isPure : realCLeOfLtUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure; have _ := cauchyLeRel_isPure
  have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeCancelR_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure; have _ := @cauchyAtSubst_isPure
  have _ := @cauchyAtCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @quotInd2_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

def realCLeOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (a <c b)) : θ ⊢ₜ (a ≤c b) :=
  let σ : Γ ⟶ (ℝ_C ×ₜ ℝ_C) := Mor.pair a b
  let eqImp : (((Mor.fst <c Mor.snd) ⇒ₜ (Mor.fst ≤c Mor.snd)) ∘ σ) ≅ ((a <c b) ⇒ₜ (a ≤c b)) :=
    impSubst σ _ _ ⟫ impCong
      (realCLtSubst σ Mor.fst Mor.snd ⟫ realCLtCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
      (realCLeSubst σ Mor.fst Mor.snd ⟫ realCLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  impElim (entailsCong (Protop.Proof.refl θ) eqImp (entailsOfValid θ (validSubst σ realCLeOfLtUniv))) h

theorem realCLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (a <c b)} (hh : h.isPure = Bool.true) :
    (realCLeOfLt h).isPure = Bool.true := by
  have _ := realCLeOfLtUniv_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := realCOb_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  prove_pure

private def realCLtIrreflUniv : Valid (¬ₜ (Mor.id (X := ℝ_C) <c Mor.id)) := Protop.Proof.delayFalse (fun () =>
  let s : CauchySeq ⟶ CauchySeq := Mor.id
  let hNeg : (cauchyLtRel ∘ Mor.pair s s) ⊢ₜ ff :=
    let s1 := s ∘ Mor.fst; let n : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let ant := (cauchyLtRel ∘ Mor.pair s s) ∘ Mor.fst (Y := Ob.nat) ∧ₜ
      ((cauchyAt s1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s1 n)
    let hLt := andElim2Ctx (entailsRefl ant)
    let pn := ratPow2InvT n
    let hZeroLt : ant ⊢ₜ (cauchyAt s1 n <ᵣ (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
      predCong (ratLtCong (ratAddZeroR_cong (cauchyAt s1 n)) (Protop.Proof.refl _))
        (ratAddLtMonoR (cauchyAt s1 n) (ratAddPos (ratPow2InvPos ant n)
          (ratAddPos (ratPow2InvPos ant n) (ratPow2InvPos ant n))))
    let hContr := ratLtIrrefl (ratLtTrans hZeroLt hLt)
    cauchyLtRelElim (entailsRefl (cauchyLtRel ∘ Mor.pair s s))
      (entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym (ffSubst Mor.fst)) hContr)
  let eqP : ((¬ₜ (Mor.id (X := ℝ_C) <c Mor.id)) ∘ realCProj) ≅ (¬ₜ (cauchyLtRel ∘ Mor.pair s s)) :=
    notSubst realCProj _ ⟫ notCong
      (realCLtSubst realCProj Mor.id Mor.id ⟫
       realCLtCong (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj))
         (Protop.Proof.leftId realCProj ⟫ Protop.Proof.sym (Protop.Proof.rightId realCProj)) ⟫
       realCLtProj_cong s s)
  quotInd cauchyEquiv (¬ₜ (Mor.id <c Mor.id)) (validCong (Protop.Proof.sym eqP) (impIntroValid hNeg)))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem realCLtIrreflUniv_isPure : realCLtIrreflUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure; have _ := realCLtOp_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @ratLtIrrefl_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @quotInd_isPure; have _ := cauchySeq_isPure; have _ := ratAdd_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def realCLtIrrefl {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ (a <c a)) : θ ⊢ₜ ff :=
  let eqN : ((¬ₜ (Mor.id (X := ℝ_C) <c Mor.id)) ∘ a) ≅ (¬ₜ (a <c a)) :=
    notSubst a _ ⟫ notCong (realCLtSubst a Mor.id Mor.id ⟫ realCLtCong (Protop.Proof.leftId a) (Protop.Proof.leftId a))
  notElim (entailsCong (Protop.Proof.refl θ) eqN (entailsOfValid θ (validSubst a realCLtIrreflUniv))) h ff

theorem realCLtIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ (a <c a)} (hh : h.isPure = Bool.true) :
    (realCLtIrrefl h).isPure = Bool.true := by
  have _ := realCLtIrreflUniv_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := realCOb_isPure; have _ := realCLtOp_isPure
  prove_pure

private def realCLtOfLeOfLtUniv :
    Valid ((((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) ≤c (Mor.snd ∘ Mor.fst)) ∧ₜ
            ((Mor.snd ∘ Mor.fst) <c Mor.snd)) ⇒ₜ
           ((Mor.fst ∘ Mor.fst) <c Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let s : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let u : ctx ⟶ CauchySeq := Mor.snd
  let antRaw : Pred ctx := (cauchyLeRel ∘ Mor.pair s t) ∧ₜ (cauchyLtRel ∘ Mor.pair t u)
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat); let u1 := u ∘ Mor.fst (Y := Ob.nat)
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let ant : Pred (ctx ×ₜ Ob.nat) := (antRaw ∘ Mor.fst) ∧ₜ
    ((cauchyAt t1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt u1 n)
  let m := natSucT (natSucT (natSucT (natSucT n)))
  let hLe : ant ⊢ₜ (cauchyLeRel ∘ Mor.pair s1 t1) :=
    entailsCong (Protop.Proof.refl ant)
      (Protop.Proof.ass cauchyLeRel _ Mor.fst ⟫ Proof.compCongR cauchyLeRel (Protop.Proof.pairComp s t Mor.fst))
      (entailsTrans (andElim1Ctx (entailsRefl ant)) (entailsSubst Mor.fst (andElim1Ctx (entailsRefl antRaw))))
  let hLtEx : antRaw ⊢ₜ (cauchyLtRel ∘ Mor.pair t u) := andElim2Ctx (entailsRefl antRaw)
  let hsLe := cauchyLeRelElim hLe m
  let htMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant t1 m n))
  let huMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant u1 n m))
  let hLtN := andElim2Ctx (entailsRefl ant)
  let pm := ratPow2InvT m; let pn := ratPow2InvT n
  let hS : ant ⊢ₜ (cauchyAt s1 m ≤ᵣ ((cauchyAt t1 n +ᵣ (pm +ᵣ pn)) +ᵣ (pm +ᵣ pm))) :=
    ratLeTrans hsLe (ratAddLeMonoL htMod (pm +ᵣ pm))
  let pm9Pos : ant ⊢ₜ (ratZeroT ≤ᵣ ((((pm +ᵣ pm) +ᵣ (pm +ᵣ pm)) +ᵣ ((pm +ᵣ pm) +ᵣ (pm +ᵣ pm))) +ᵣ pm)) :=
    let pPos := ratPow2InvPos ant m
    let p2 := ratAddPos pPos pPos; let p4 := ratAddPos p2 p2; let p8 := ratAddPos p4 p4
    ratLeOfLt (ratAddPos p8 pPos)
  let cShift := pn +ᵣ pm
  let hPad : ant ⊢ₜ ((cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) ≤ᵣ
      (cauchyAt t1 n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
    let pm9 := (((pm +ᵣ pm) +ᵣ (pm +ᵣ pm)) +ᵣ ((pm +ᵣ pm) +ᵣ (pm +ᵣ pm))) +ᵣ pm
    let h1 := predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
      (ratAddLeMonoR (cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) pm9Pos)
    let h2 := ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL hS (pm +ᵣ (pm +ᵣ pm))) cShift) pm9
    let hComb := ratLeTrans h1 h2
    let pm2 := pm +ᵣ pm; let pm4 := pm2 +ᵣ pm2; let pm8 := pm4 +ᵣ pm4; let pm16 := pm8 +ᵣ pm8
    let pR : (((((cauchyAt t1 n +ᵣ (pm +ᵣ pn)) +ᵣ (pm +ᵣ pm)) +ᵣ (pm +ᵣ (pm +ᵣ pm))) +ᵣ cShift) +ᵣ pm9) ≅
        (cauchyAt t1 n +ᵣ ((pn +ᵣ pn) +ᵣ pm16)) :=
      ratPoly3 (cauchyAt t1 n) pn pm
        (.add (.add (.add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.atom 2)))
          (.add (.atom 2) (.add (.atom 2) (.atom 2))))
          (.add (.atom 1) (.atom 2)))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                             (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))) (.atom 2)))
        (.add (.atom 0) (.add (.add (.atom 1) (.atom 1))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
                (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))))) rfl
    let pR' : (cauchyAt t1 n +ᵣ ((pn +ᵣ pn) +ᵣ pm16)) ≅ (cauchyAt t1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
      binCong ratAdd (Protop.Proof.refl _) (binCong ratAdd (Protop.Proof.refl _) (ratPow2Inv4_cong n) ⟫
        ratPoly1 pn (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl)
    predCong (ratLeCong (Protop.Proof.refl _) (pR ⟫ pR')) hComb
  let hStrict : ant ⊢ₜ ((cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) <ᵣ (cauchyAt u1 m +ᵣ cShift)) :=
    ratLtOfLeOfLt hPad (ratLtOfLtOfLe hLtN huMod)
  let hStep := cauchyLtRelIntro m (ratAddLtCancelR hStrict)
  let hRaw : antRaw ⊢ₜ (cauchyLtRel ∘ Mor.pair s u) :=
    cauchyLtRelElim hLtEx (entailsCong (Protop.Proof.refl ant)
      (Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair s u) Mor.fst ⟫
        Proof.compCongR cauchyLtRel (Protop.Proof.pairComp s u Mor.fst))) hStep)
  let qm : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) :=
    (realCProj ×ₘ realCProj) ×ₘ realCProj
  let hsQ : ((Mor.fst ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ s) :=
    Protop.Proof.ass Mor.fst Mor.fst qm ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.fst Mor.fst
  let htQ : ((Mor.snd ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ t) :=
    Protop.Proof.ass Mor.snd Mor.fst qm ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.snd Mor.fst
  let huQ : (Mor.snd ∘ qm) ≅ (realCProj ∘ u) := Proof.sndProdMap (realCProj ×ₘ realCProj) realCProj
  let eqAnt : ((((Mor.fst ∘ Mor.fst ≤c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst <c Mor.snd))) ∘ qm) ≅ antRaw :=
    andSubst qm _ _ ⟫ andCong
      (realCLeSubst qm _ _ ⟫ realCLeCong hsQ htQ ⟫ realCLeProj_cong s t)
      (realCLtSubst qm _ _ ⟫ realCLtCong htQ huQ ⟫ realCLtProj_cong t u)
  let eqCons : (((Mor.fst ∘ Mor.fst) <c Mor.snd) ∘ qm) ≅ (cauchyLtRel ∘ Mor.pair s u) :=
    realCLtSubst qm _ _ ⟫ realCLtCong hsQ huQ ⟫ realCLtProj_cong s u
  quotInd3 cauchyEquiv cauchyEquiv cauchyEquiv
    (((Mor.fst ∘ Mor.fst ≤c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst <c Mor.snd)) ⇒ₜ ((Mor.fst ∘ Mor.fst) <c Mor.snd))
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hRaw)))
  (by dsimp only; exact quotInd3_extEq _ _ _ _ _)

private def realCLtOfLtOfLeUniv :
    Valid ((((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) <c (Mor.snd ∘ Mor.fst)) ∧ₜ
            ((Mor.snd ∘ Mor.fst) ≤c Mor.snd)) ⇒ₜ
           ((Mor.fst ∘ Mor.fst) <c Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let s : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let u : ctx ⟶ CauchySeq := Mor.snd
  let antRaw : Pred ctx := (cauchyLtRel ∘ Mor.pair s t) ∧ₜ (cauchyLeRel ∘ Mor.pair t u)
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat); let u1 := u ∘ Mor.fst (Y := Ob.nat)
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let ant : Pred (ctx ×ₜ Ob.nat) := (antRaw ∘ Mor.fst) ∧ₜ
    ((cauchyAt s1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t1 n)
  let m := natSucT (natSucT (natSucT (natSucT n)))
  let hLe : ant ⊢ₜ (cauchyLeRel ∘ Mor.pair t1 u1) :=
    entailsCong (Protop.Proof.refl ant)
      (Protop.Proof.ass cauchyLeRel _ Mor.fst ⟫ Proof.compCongR cauchyLeRel (Protop.Proof.pairComp t u Mor.fst))
      (entailsTrans (andElim1Ctx (entailsRefl ant)) (entailsSubst Mor.fst (andElim2Ctx (entailsRefl antRaw))))
  let hLtEx : antRaw ⊢ₜ (cauchyLtRel ∘ Mor.pair s t) := andElim1Ctx (entailsRefl antRaw)
  let hsMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant s1 m n))
  let htMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant t1 n m))
  let huLe := cauchyLeRelElim hLe m
  let hLtN := andElim2Ctx (entailsRefl ant)
  let pm := ratPow2InvT m; let pn := ratPow2InvT n
  let hT : ant ⊢ₜ (cauchyAt t1 n ≤ᵣ ((cauchyAt u1 m +ᵣ (pm +ᵣ pm)) +ᵣ (pn +ᵣ pm))) :=
    ratLeTrans htMod (ratAddLeMonoL huLe (pn +ᵣ pm))
  let pm9Pos : ant ⊢ₜ (ratZeroT ≤ᵣ ((((pm +ᵣ pm) +ᵣ (pm +ᵣ pm)) +ᵣ ((pm +ᵣ pm) +ᵣ (pm +ᵣ pm))) +ᵣ pm)) :=
    let pPos := ratPow2InvPos ant m
    let p2 := ratAddPos pPos pPos; let p4 := ratAddPos p2 p2; let p8 := ratAddPos p4 p4
    ratLeOfLt (ratAddPos p8 pPos)
  let cShift := pn +ᵣ ((pm +ᵣ pm) +ᵣ pm)
  let hPad : ant ⊢ₜ ((cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) ≤ᵣ
      (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
    let pm9 := (((pm +ᵣ pm) +ᵣ (pm +ᵣ pm)) +ᵣ ((pm +ᵣ pm) +ᵣ (pm +ᵣ pm))) +ᵣ pm
    let h1 := predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
      (ratAddLeMonoR (cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) pm9Pos)
    let h2 := ratAddLeMonoL (ratAddLeMonoL (ratAddLeMonoL hsMod (pm +ᵣ (pm +ᵣ pm))) cShift) pm9
    let hComb := ratLeTrans h1 h2
    let pm2 := pm +ᵣ pm; let pm4 := pm2 +ᵣ pm2; let pm8 := pm4 +ᵣ pm4; let pm16 := pm8 +ᵣ pm8
    let pR : ((((cauchyAt s1 n +ᵣ (pm +ᵣ pn)) +ᵣ (pm +ᵣ (pm +ᵣ pm))) +ᵣ cShift) +ᵣ pm9) ≅
        (cauchyAt s1 n +ᵣ ((pn +ᵣ pn) +ᵣ pm16)) :=
      ratPoly3 (cauchyAt s1 n) pn pm
        (.add (.add (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.add (.atom 2) (.atom 2))))
          (.add (.atom 1) (.add (.add (.atom 2) (.atom 2)) (.atom 2))))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                             (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))) (.atom 2)))
        (.add (.atom 0) (.add (.add (.atom 1) (.atom 1))
          (.add (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
                (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
                    (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))))) rfl
    let pR' : (cauchyAt s1 n +ᵣ ((pn +ᵣ pn) +ᵣ pm16)) ≅ (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
      binCong ratAdd (Protop.Proof.refl _) (binCong ratAdd (Protop.Proof.refl _) (ratPow2Inv4_cong n) ⟫
        ratPoly1 pn (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl)
    predCong (ratLeCong (Protop.Proof.refl _) (pR ⟫ pR')) hComb
  let hStrict : ant ⊢ₜ ((cauchyAt s1 m +ᵣ (pm +ᵣ (pm +ᵣ pm)) +ᵣ cShift) <ᵣ (cauchyAt u1 m +ᵣ cShift)) :=
    let pU : ((cauchyAt u1 m +ᵣ (pm +ᵣ pm)) +ᵣ (pn +ᵣ pm)) ≅ (cauchyAt u1 m +ᵣ cShift) :=
      ratPoly3 (cauchyAt u1 m) pn pm
        (.add (.add (.atom 0) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2)))
        (.add (.atom 0) (.add (.atom 1) (.add (.add (.atom 2) (.atom 2)) (.atom 2)))) rfl
    ratLtOfLeOfLt hPad (ratLtOfLtOfLe hLtN (predCong (ratLeCong (Protop.Proof.refl _) pU) hT))
  let hStep := cauchyLtRelIntro m (ratAddLtCancelR hStrict)
  let hRaw : antRaw ⊢ₜ (cauchyLtRel ∘ Mor.pair s u) :=
    cauchyLtRelElim hLtEx (entailsCong (Protop.Proof.refl ant)
      (Protop.Proof.sym (Protop.Proof.ass cauchyLtRel (Mor.pair s u) Mor.fst ⟫
        Proof.compCongR cauchyLtRel (Protop.Proof.pairComp s u Mor.fst))) hStep)
  let qm : ((CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq) ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) :=
    (realCProj ×ₘ realCProj) ×ₘ realCProj
  let hsQ : ((Mor.fst ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ s) :=
    Protop.Proof.ass Mor.fst Mor.fst qm ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.fst Mor.fst
  let htQ : ((Mor.snd ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ t) :=
    Protop.Proof.ass Mor.snd Mor.fst qm ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.snd Mor.fst
  let huQ : (Mor.snd ∘ qm) ≅ (realCProj ∘ u) := Proof.sndProdMap (realCProj ×ₘ realCProj) realCProj
  let eqAnt : ((((Mor.fst ∘ Mor.fst <c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst ≤c Mor.snd))) ∘ qm) ≅ antRaw :=
    andSubst qm _ _ ⟫ andCong
      (realCLtSubst qm _ _ ⟫ realCLtCong hsQ htQ ⟫ realCLtProj_cong s t)
      (realCLeSubst qm _ _ ⟫ realCLeCong htQ huQ ⟫ realCLeProj_cong t u)
  let eqCons : (((Mor.fst ∘ Mor.fst) <c Mor.snd) ∘ qm) ≅ (cauchyLtRel ∘ Mor.pair s u) :=
    realCLtSubst qm _ _ ⟫ realCLtCong hsQ huQ ⟫ realCLtProj_cong s u
  quotInd3 cauchyEquiv cauchyEquiv cauchyEquiv
    (((Mor.fst ∘ Mor.fst <c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst ≤c Mor.snd)) ⇒ₜ ((Mor.fst ∘ Mor.fst) <c Mor.snd))
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqAnt eqCons)) (impIntroValid hRaw)))
  (by dsimp only; exact quotInd3_extEq _ _ _ _ _)

private theorem realCLtOfLeOfLtUniv_isPure : realCLtOfLeOfLtUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure; have _ := cauchyLtRel_isPure
  have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2Inv4_cong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @quotInd3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem realCLtOfLtOfLeUniv_isPure : realCLtOfLtOfLeUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLeRel_isPure; have _ := cauchyLtRel_isPure
  have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2Inv4_cong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @quotInd3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

def realCLtOfLeOfLt {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (h₁ : θ ⊢ₜ (a ≤c b)) (h₂ : θ ⊢ₜ (b <c c)) : θ ⊢ₜ (a <c c) :=
  let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := Mor.pair (Mor.pair a b) c
  let ha : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let hb : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let hc : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 _ _
  let eqImp : ((((Mor.fst ∘ Mor.fst ≤c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst <c Mor.snd)) ⇒ₜ
      (Mor.fst ∘ Mor.fst <c Mor.snd)) ∘ σ) ≅ (((a ≤c b) ∧ₜ (b <c c)) ⇒ₜ (a <c c)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (realCLeSubst σ _ _ ⟫ realCLeCong ha hb) (realCLtSubst σ _ _ ⟫ realCLtCong hb hc))
      (realCLtSubst σ _ _ ⟫ realCLtCong ha hc)
  impElim (entailsCong (Protop.Proof.refl θ) eqImp (entailsOfValid θ (validSubst σ realCLtOfLeOfLtUniv)))
    (andIntro h₁ h₂)

def realCLtOfLtOfLe {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (h₁ : θ ⊢ₜ (a <c b)) (h₂ : θ ⊢ₜ (b ≤c c)) : θ ⊢ₜ (a <c c) :=
  let σ : Γ ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := Mor.pair (Mor.pair a b) c
  let ha : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let hb : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let hc : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 _ _
  let eqImp : ((((Mor.fst ∘ Mor.fst <c Mor.snd ∘ Mor.fst) ∧ₜ (Mor.snd ∘ Mor.fst ≤c Mor.snd)) ⇒ₜ
      (Mor.fst ∘ Mor.fst <c Mor.snd)) ∘ σ) ≅ (((a <c b) ∧ₜ (b ≤c c)) ⇒ₜ (a <c c)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (realCLtSubst σ _ _ ⟫ realCLtCong ha hb) (realCLeSubst σ _ _ ⟫ realCLeCong hb hc))
      (realCLtSubst σ _ _ ⟫ realCLtCong ha hc)
  impElim (entailsCong (Protop.Proof.refl θ) eqImp (entailsOfValid θ (validSubst σ realCLtOfLtOfLeUniv)))
    (andIntro h₁ h₂)

def realCLtTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    (h₁ : θ ⊢ₜ (a <c b)) (h₂ : θ ⊢ₜ (b <c c)) : θ ⊢ₜ (a <c c) :=
  realCLtOfLtOfLe h₁ (realCLeOfLt h₂)

theorem realCLtOfLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {h₁ : θ ⊢ₜ (a ≤c b)} {h₂ : θ ⊢ₜ (b <c c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (realCLtOfLeOfLt h₁ h₂).isPure = Bool.true := by
  have _ := realCLtOfLeOfLtUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  prove_pure

theorem realCLtOfLtOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {h₁ : θ ⊢ₜ (a <c b)} {h₂ : θ ⊢ₜ (b ≤c c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (realCLtOfLtOfLe h₁ h₂).isPure = Bool.true := by
  have _ := realCLtOfLtOfLeUniv_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := realCOb_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  prove_pure

theorem realCLtTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C}
    {h₁ : θ ⊢ₜ (a <c b)} {h₂ : θ ⊢ₜ (b <c c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (realCLtTrans h₁ h₂).isPure = Bool.true := by
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLeOfLt_isPure
  prove_pure

def realCAddLtMonoRUniv :
    Valid (((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) <c (Mor.snd ∘ Mor.fst)) ⇒ₜ
           (((Mor.fst ∘ Mor.fst) +c Mor.snd) <c ((Mor.snd ∘ Mor.fst) +c Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let s : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let u : ctx ⟶ CauchySeq := Mor.snd
  let antRaw : Pred ctx := cauchyLtRel ∘ Mor.pair s t
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat); let u1 := u ∘ Mor.fst (Y := Ob.nat)
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let m := natSucT (natSucT n)
  let sucM := natSucT m
  let pn := ratPow2InvT n; let pm := ratPow2InvT m; let ps := ratPow2InvT sucM
  let ant : Pred (ctx ×ₜ Ob.nat) := (antRaw ∘ Mor.fst) ∧ₜ
    ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ cauchyAt t1 n)
  let hLtN : ant ⊢ₜ ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ cauchyAt t1 n) := andElim2 _ _
  let hsMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant s1 sucM n))
  let htMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus ant t1 n sucM))
  let cPad := (pm +ᵣ (pm +ᵣ pm)) +ᵣ (pn +ᵣ ps)
  let hS2 := ratAddLeMonoL hsMod cPad
  let pLhs : ((cauchyAt s1 sucM +ᵣ (pm +ᵣ (pm +ᵣ pm))) +ᵣ (pn +ᵣ ps)) ≅ (cauchyAt s1 sucM +ᵣ cPad) :=
    ratPoly3 (cauchyAt s1 sucM) (pm +ᵣ (pm +ᵣ pm)) (pn +ᵣ ps)
      (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl
  let pRearr : ((cauchyAt s1 n +ᵣ (ps +ᵣ pn)) +ᵣ cPad) ≅
      (cauchyAt s1 n +ᵣ ((pn +ᵣ pn) +ᵣ (((ps +ᵣ ps) +ᵣ pm) +ᵣ (pm +ᵣ pm)))) :=
    ratPoly4 (cauchyAt s1 n) pn pm ps
      (.add (.add (.atom 0) (.add (.atom 3) (.atom 1))) (.add (.add (.atom 2) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 3))))
      (.add (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.add (.add (.atom 3) (.atom 3)) (.atom 2)) (.add (.atom 2) (.atom 2))))) rfl
  let hSuc := ratPow2InvHalf_cong m
  let hM := ratPow2InvHalf_cong (natSucT n)
  let hN := ratPow2InvHalf_cong n
  let pThreeM : (((ps +ᵣ ps) +ᵣ pm) +ᵣ (pm +ᵣ pm)) ≅ pn :=
    binCong ratAdd (binCong ratAdd hSuc (Protop.Proof.refl pm) ⟫ hM) hM ⟫ hN
  let pPow : ((pn +ᵣ pn) +ᵣ (((ps +ᵣ ps) +ᵣ pm) +ᵣ (pm +ᵣ pm))) ≅ (pn +ᵣ (pn +ᵣ pn)) :=
    binCong ratAdd (Protop.Proof.refl (pn +ᵣ pn)) pThreeM ⟫
    ratPoly1 pn (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl
  let pRhs := pRearr ⟫ binCong ratAdd (Protop.Proof.refl (cauchyAt s1 n)) pPow
  let hS3 := predCong (ratLeCong (Protop.Proof.sym pLhs) pRhs) hS2
  let hStrict := ratAddLtCancelR (ratLtOfLtOfLe (ratLtOfLeOfLt hS3 hLtN) htMod)
  let hAddU := ratAddLtMonoL hStrict (cauchyAt u1 sucM)
  let pMove : ((cauchyAt s1 sucM +ᵣ (pm +ᵣ (pm +ᵣ pm))) +ᵣ cauchyAt u1 sucM) ≅
      ((cauchyAt s1 sucM +ᵣ cauchyAt u1 sucM) +ᵣ (pm +ᵣ (pm +ᵣ pm))) :=
    ratPoly3 (cauchyAt s1 sucM) (pm +ᵣ (pm +ᵣ pm)) (cauchyAt u1 sucM)
      (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.add (.atom 0) (.atom 2)) (.atom 1)) rfl
  let eqAddS : (cauchyAt (realCAddSeq ∘ Mor.pair s1 u1) m) ≅ (cauchyAt s1 sucM +ᵣ cauchyAt u1 sucM) :=
    realCAddEval s1 u1 m
  let eqAddT : (cauchyAt (realCAddSeq ∘ Mor.pair t1 u1) m) ≅ (cauchyAt t1 sucM +ᵣ cauchyAt u1 sucM) :=
    realCAddEval t1 u1 m
  let hAtSum : ant ⊢ₜ
      ((cauchyAt (realCAddSeq ∘ Mor.pair s1 u1) m +ᵣ (pm +ᵣ (pm +ᵣ pm))) <ᵣ
       cauchyAt (realCAddSeq ∘ Mor.pair t1 u1) m) :=
    predCong
      (ratLtCong (pMove ⟫ binCong ratAdd (Protop.Proof.sym eqAddS) (Protop.Proof.refl (pm +ᵣ (pm +ᵣ pm))))
        (Protop.Proof.sym eqAddT))
      hAddU
  let sAdd := realCAddSeq ∘ Mor.pair s u
  let tAdd := realCAddSeq ∘ Mor.pair t u
  let eqSAdd : (sAdd ∘ Mor.fst (Y := Ob.nat)) ≅ (realCAddSeq ∘ Mor.pair s1 u1) :=
    Protop.Proof.ass realCAddSeq (Mor.pair s u) Mor.fst ⟫ Proof.compCongR realCAddSeq (Protop.Proof.pairComp s u Mor.fst)
  let eqTAdd : (tAdd ∘ Mor.fst (Y := Ob.nat)) ≅ (realCAddSeq ∘ Mor.pair t1 u1) :=
    Protop.Proof.ass realCAddSeq (Mor.pair t u) Mor.fst ⟫ Proof.compCongR realCAddSeq (Protop.Proof.pairComp t u Mor.fst)
  let eqRelSubst : ((cauchyLtRel ∘ Mor.pair sAdd tAdd) ∘ Mor.fst (Y := Ob.nat)) ≅
      (cauchyLtRel ∘ Mor.pair (realCAddSeq ∘ Mor.pair s1 u1) (realCAddSeq ∘ Mor.pair t1 u1)) :=
    Protop.Proof.ass cauchyLtRel (Mor.pair sAdd tAdd) Mor.fst ⟫
    Proof.compCongR cauchyLtRel (Protop.Proof.pairComp sAdd tAdd Mor.fst ⟫ Protop.Proof.pairCong eqSAdd eqTAdd)
  let hStep := entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym eqRelSubst) (cauchyLtRelIntro m hAtSum)
  let hRaw : antRaw ⊢ₜ (cauchyLtRel ∘ Mor.pair sAdd tAdd) := cauchyLtRelElim (entailsRefl antRaw) hStep
  let qm : ctx ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := (realCProj ×ₘ realCProj) ×ₘ realCProj
  let hsQ : ((Mor.fst ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ s) :=
    Protop.Proof.ass Mor.fst Mor.fst qm ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.fst Mor.fst
  let htQ : ((Mor.snd ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ t) :=
    Protop.Proof.ass Mor.snd Mor.fst qm ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.snd Mor.fst
  let huQ : (Mor.snd ∘ qm) ≅ (realCProj ∘ u) := Proof.sndProdMap (realCProj ×ₘ realCProj) realCProj
  let eqPrem : (((Mor.fst ∘ Mor.fst) <c (Mor.snd ∘ Mor.fst)) ∘ qm) ≅ antRaw :=
    realCLtSubst qm _ _ ⟫ realCLtCong hsQ htQ ⟫ realCLtProj_cong s t
  let eqAddLHS : (((Mor.fst ∘ Mor.fst) +c Mor.snd) ∘ qm) ≅ (realCProj ∘ sAdd) :=
    binComp realCAdd qm _ _ ⟫ binCong realCAdd hsQ huQ ⟫ realCAddProj_cong s u
  let eqAddRHS : (((Mor.snd ∘ Mor.fst) +c Mor.snd) ∘ qm) ≅ (realCProj ∘ tAdd) :=
    binComp realCAdd qm _ _ ⟫ binCong realCAdd htQ huQ ⟫ realCAddProj_cong t u
  let eqCons : ((((Mor.fst ∘ Mor.fst) +c Mor.snd) <c ((Mor.snd ∘ Mor.fst) +c Mor.snd)) ∘ qm) ≅
      (cauchyLtRel ∘ Mor.pair sAdd tAdd) :=
    realCLtSubst qm _ _ ⟫ realCLtCong eqAddLHS eqAddRHS ⟫ realCLtProj_cong sAdd tAdd
  quotInd3 cauchyEquiv cauchyEquiv cauchyEquiv _
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqPrem eqCons)) (impIntroValid hRaw)))
  (by dsimp only; exact quotInd3_extEq _ _ _ _ _)

theorem realCAddLtMonoRUniv_isPure : realCAddLtMonoRUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure; have _ := realCLtOp_isPure
  have _ := realCAdd_isPure; have _ := realCAddSeq_isPure
  have _ := @realCAddEval_isPure; have _ := @realCAddProj_cong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLtCancelR_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure; have _ := @impIntroValid_isPure
  have _ := @quotInd3_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

def realCLtLocatedUniv :
    Valid (((Mor.fst (X := ℝ_C) (Y := ℝ_C) ∘ Mor.fst (Y := ℝ_C)) <c (Mor.snd ∘ Mor.fst)) ⇒ₜ
           (((Mor.fst ∘ Mor.fst) <c Mor.snd) ∨ₜ (Mor.snd <c (Mor.snd ∘ Mor.fst)))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (CauchySeq ×ₜ CauchySeq) ×ₜ CauchySeq
  let s : ctx ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ctx ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let u : ctx ⟶ CauchySeq := Mor.snd
  let antRaw : Pred ctx := cauchyLtRel ∘ Mor.pair s t
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat); let u1 := u ∘ Mor.fst (Y := Ob.nat)
  let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let m := natSucT (natSucT (natSucT n))
  let p0 := ratPow2InvT n; let pm := ratPow2InvT m
  let ant : Pred (ctx ×ₜ Ob.nat) := (antRaw ∘ Mor.fst) ∧ₜ
    ((cauchyAt s1 n +ᵣ (p0 +ᵣ (p0 +ᵣ p0))) <ᵣ cauchyAt t1 n)
  let cMid := (cauchyAt s1 n +ᵣ p0) +ᵣ ((pm +ᵣ pm) +ᵣ (pm +ᵣ pm))
  let goalRaw : Pred ctx := (cauchyLtRel ∘ Mor.pair s u) ∨ₜ (cauchyLtRel ∘ Mor.pair u t)
  let eqGoalSubst : (goalRaw ∘ Mor.fst (Y := Ob.nat)) ≅
      ((cauchyLtRel ∘ Mor.pair s1 u1) ∨ₜ (cauchyLtRel ∘ Mor.pair u1 t1)) :=
    orSubst Mor.fst _ _ ⟫ orCong
      (Protop.Proof.ass cauchyLtRel (Mor.pair s u) Mor.fst ⟫ Proof.compCongR cauchyLtRel (Protop.Proof.pairComp s u Mor.fst))
      (Protop.Proof.ass cauchyLtRel (Mor.pair u t) Mor.fst ⟫ Proof.compCongR cauchyLtRel (Protop.Proof.pairComp u t Mor.fst))
  let branch1 : (ant ∧ₜ (cauchyAt u1 m ≤ᵣ cMid)) ⊢ₜ
      ((cauchyLtRel ∘ Mor.pair s1 u1) ∨ₜ (cauchyLtRel ∘ Mor.pair u1 t1)) :=
    let θ1 := ant ∧ₜ (cauchyAt u1 m ≤ᵣ cMid)
    let hULe : θ1 ⊢ₜ (cauchyAt u1 m ≤ᵣ cMid) := andElim2 _ _
    let hLtN : θ1 ⊢ₜ ((cauchyAt s1 n +ᵣ (p0 +ᵣ (p0 +ᵣ p0))) <ᵣ cauchyAt t1 n) :=
      entailsTrans (andElim1 _ _) (andElim2 _ _)
    let htMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ1 t1 n m))
    let cTail := (pm +ᵣ (pm +ᵣ pm)) +ᵣ (p0 +ᵣ pm)
    let pLhs : ((cauchyAt u1 m +ᵣ (pm +ᵣ (pm +ᵣ pm))) +ᵣ (p0 +ᵣ pm)) ≅ (cauchyAt u1 m +ᵣ cTail) :=
      ratPoly3 (cauchyAt u1 m) (pm +ᵣ (pm +ᵣ pm)) (p0 +ᵣ pm)
        (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl
    let p2 := pm +ᵣ pm; let p4 := p2 +ᵣ p2
    let pRearr : (cMid +ᵣ cTail) ≅ (cauchyAt s1 n +ᵣ ((p0 +ᵣ p0) +ᵣ (p4 +ᵣ p4))) :=
      ratPoly3 (cauchyAt s1 n) p0 pm
        (.add (.add (.add (.atom 0) (.atom 1)) (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2))))
              (.add (.add (.atom 2) (.add (.atom 2) (.atom 2))) (.add (.atom 1) (.atom 2))))
        (.add (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.add (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))
              (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))))) rfl
    let pPow : ((p0 +ᵣ p0) +ᵣ (p4 +ᵣ p4)) ≅ (p0 +ᵣ (p0 +ᵣ p0)) :=
      binCong ratAdd (Protop.Proof.refl (p0 +ᵣ p0)) (ratPow2Inv3_cong n) ⟫
      ratPoly1 p0 (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.add (.atom 0) (.add (.atom 0) (.atom 0))) rfl
    let pRhs := pRearr ⟫ binCong ratAdd (Protop.Proof.refl (cauchyAt s1 n)) pPow
    let hU2 := predCong (ratLeCong (Protop.Proof.sym pLhs) pRhs) (ratAddLeMonoL hULe cTail)
    let hUT := ratAddLtCancelR (ratLtOfLtOfLe (ratLtOfLeOfLt hU2 hLtN) htMod)
    orIntro2Ctx (cauchyLtRelIntro m hUT)
  let branch2 : (ant ∧ₜ (¬ₜ (cauchyAt u1 m ≤ᵣ cMid))) ⊢ₜ
      ((cauchyLtRel ∘ Mor.pair s1 u1) ∨ₜ (cauchyLtRel ∘ Mor.pair u1 t1)) :=
    let θ2 := ant ∧ₜ (¬ₜ (cauchyAt u1 m ≤ᵣ cMid))
    let hCmp : θ2 ⊢ₜ (cMid <ᵣ cauchyAt u1 m) := ratNotLeToLt (andElim2 _ _)
    let hsMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ2 s1 m n))
    let hS2 := ratAddLeMonoL hsMod (pm +ᵣ (pm +ᵣ pm))
    let pRhs : ((cauchyAt s1 n +ᵣ (pm +ᵣ p0)) +ᵣ (pm +ᵣ (pm +ᵣ pm))) ≅ cMid :=
      ratPoly3 (cauchyAt s1 n) p0 pm
        (.add (.add (.atom 0) (.add (.atom 2) (.atom 1))) (.add (.atom 2) (.add (.atom 2) (.atom 2))))
        (.add (.add (.atom 0) (.atom 1)) (.add (.add (.atom 2) (.atom 2)) (.add (.atom 2) (.atom 2)))) rfl
    let hS3 := ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) pRhs) hS2) hCmp
    orIntro1Ctx (cauchyLtRelIntro m hS3)
  let hStep := entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym eqGoalSubst)
    (orElimCtx (entailsOfValid ant (ratLeDecidable (cauchyAt u1 m) cMid)) branch1 branch2)
  let hRaw : antRaw ⊢ₜ goalRaw := cauchyLtRelElim (entailsRefl antRaw) hStep
  let qm : ctx ⟶ ((ℝ_C ×ₜ ℝ_C) ×ₜ ℝ_C) := (realCProj ×ₘ realCProj) ×ₘ realCProj
  let hsQ : ((Mor.fst ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ s) :=
    Protop.Proof.ass Mor.fst Mor.fst qm ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.fst Mor.fst
  let htQ : ((Mor.snd ∘ Mor.fst) ∘ qm) ≅ (realCProj ∘ t) :=
    Protop.Proof.ass Mor.snd Mor.fst qm ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) realCProj) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫
    Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫ Protop.Proof.ass realCProj Mor.snd Mor.fst
  let huQ : (Mor.snd ∘ qm) ≅ (realCProj ∘ u) := Proof.sndProdMap (realCProj ×ₘ realCProj) realCProj
  let eqPrem : (((Mor.fst ∘ Mor.fst) <c (Mor.snd ∘ Mor.fst)) ∘ qm) ≅ antRaw :=
    realCLtSubst qm _ _ ⟫ realCLtCong hsQ htQ ⟫ realCLtProj_cong s t
  let eqCons : ((((Mor.fst ∘ Mor.fst) <c Mor.snd) ∨ₜ (Mor.snd <c (Mor.snd ∘ Mor.fst))) ∘ qm) ≅ goalRaw :=
    orSubst qm _ _ ⟫ orCong
      (realCLtSubst qm _ _ ⟫ realCLtCong hsQ huQ ⟫ realCLtProj_cong s u)
      (realCLtSubst qm _ _ ⟫ realCLtCong huQ htQ ⟫ realCLtProj_cong u t)
  quotInd3 cauchyEquiv cauchyEquiv cauchyEquiv _
    (validCong (Protop.Proof.sym (impSubst qm _ _ ⟫ impCong eqPrem eqCons)) (impIntroValid hRaw)))
  (by dsimp only; exact quotInd3_extEq _ _ _ _ _)

theorem realCLtLocatedUniv_isPure : realCLtLocatedUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := cauchyLtRel_isPure; have _ := realCLtOp_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratAddLtCancelR_isPure; have _ := @ratPow2Inv3_cong_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @orElimCtx_isPure; have _ := @orIntro1Ctx_isPure; have _ := @orIntro2Ctx_isPure
  have _ := @orSubst_isPure; have _ := @orCong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly3_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure; have _ := @impIntroValid_isPure
  have _ := @quotInd3_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

-- Rational order reflection into `ℝ_C`
private def realCOfRatLeIffUniv :
    Valid ((realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) ≤c realCOfRat Mor.snd) ⇔ₜ (Mor.fst ≤ᵣ Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let p : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let q : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let s := realCOfRatSeqMor ∘ p; let t := realCOfRatSeqMor ∘ q
    let hFwd : (realCOfRat p ≤c realCOfRat q) ⊢ₜ (p ≤ᵣ q) :=
      let j : ((ℚₜ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let n := natSucT j
      let θ1 := (realCOfRat p ≤c realCOfRat q) ∘ Mor.fst (Y := Ob.nat)
      let hLeRaw : θ1 ⊢ₜ (cauchyLeRel ∘ Mor.pair (realCOfRatSeqMor ∘ (p ∘ Mor.fst)) (realCOfRatSeqMor ∘ (q ∘ Mor.fst))) :=
        entailsCong (Protop.Proof.refl θ1)
          (realCLeSubst Mor.fst (realCOfRat p) (realCOfRat q) ⟫
           realCLeCong (realCOfRatSubst Mor.fst p ⟫ realCOfRatAsProj _) (realCOfRatSubst Mor.fst q ⟫ realCOfRatAsProj _) ⟫
           realCLeProj_cong (realCOfRatSeqMor ∘ (p ∘ Mor.fst)) (realCOfRatSeqMor ∘ (q ∘ Mor.fst)))
          (entailsRefl θ1)
      let hStep := cauchyLeRelElim hLeRaw n
      let hSimp := predCong (ratLeCong (realCOfRatSeqAt_cong (p ∘ Mor.fst) n)
        (binCong ratAdd (realCOfRatSeqAt_cong (q ∘ Mor.fst) n) (ratPow2InvHalf_cong j))) hStep
      ratLeOfForallAddPow2 (forallIntro hSimp)
    let hBwd : (p ≤ᵣ q) ⊢ₜ (realCOfRat p ≤c realCOfRat q) :=
      let θ1 := (p ≤ᵣ q) ∘ Mor.fst (Y := Ob.nat)
      let hPq : θ1 ⊢ₜ ((p ∘ Mor.fst) ≤ᵣ (q ∘ Mor.fst)) :=
        entailsCong (Protop.Proof.refl θ1) (ratLeSubst Mor.fst p q) (entailsRefl θ1)
      let hAdd := ratLeTrans hPq (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
        (ratAddLeMonoR (q ∘ Mor.fst) (ratLeOfLt (ratAddPos (ratPow2InvPos θ1 Mor.snd) (ratPow2InvPos θ1 Mor.snd)))))
      let hRaw := cauchyLeRelIntro (predCong (ratLeCong
        (Protop.Proof.sym (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor p Mor.fst) (Protop.Proof.refl Mor.snd) ⟫
          realCOfRatSeqAt_cong (p ∘ Mor.fst) Mor.snd))
        (binCong ratAdd (Protop.Proof.sym (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl Mor.snd) ⟫
          realCOfRatSeqAt_cong (q ∘ Mor.fst) Mor.snd)) (Protop.Proof.refl _))) hAdd)
      entailsCong (Protop.Proof.refl (p ≤ᵣ q)) (Protop.Proof.sym (realCLeCong (realCOfRatAsProj p) (realCOfRatAsProj q) ⟫ realCLeProj_cong s t)) hRaw
    iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def realCOfRatLeIff {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    Valid ((realCOfRat p ≤c realCOfRat q) ⇔ₜ (p ≤ᵣ q)) :=
  let σ : Γ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.pair p q
  let eqSub : (((realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) ≤c realCOfRat Mor.snd) ⇔ₜ (Mor.fst ≤ᵣ Mor.snd)) ∘ σ) ≅
      ((realCOfRat p ≤c realCOfRat q) ⇔ₜ (p ≤ᵣ q)) :=
    iffSubst σ _ _ ⟫ iffCong
      (realCLeSubst σ (realCOfRat Mor.fst) (realCOfRat Mor.snd) ⟫
       realCLeCong
         (realCOfRatSubst σ Mor.fst ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair1 p q))
         (realCOfRatSubst σ Mor.snd ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 p q)))
      (ratLeSubst σ Mor.fst Mor.snd ⟫ ratLeCong (Protop.Proof.pair1 p q) (Protop.Proof.pair2 p q))
  validCong eqSub (validSubst σ realCOfRatLeIffUniv)

private def realCOfRatLtIffUniv :
    Valid ((realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) <c realCOfRat Mor.snd) ⇔ₜ (Mor.fst <ᵣ Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let p : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst; let q : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let s := realCOfRatSeqMor ∘ p; let t := realCOfRatSeqMor ∘ q
    let hFwd : (realCOfRat p <c realCOfRat q) ⊢ₜ (p <ᵣ q) :=
      let hRaw := entailsCong (Protop.Proof.refl _) (realCLtCong (realCOfRatAsProj p) (realCOfRatAsProj q) ⟫ realCLtProj_cong s t) (entailsRefl _)
      let n : ((ℚₜ ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
      let ant := ((realCOfRat p <c realCOfRat q) ∘ Mor.fst) ∧ₜ
        ((cauchyAt (s ∘ Mor.fst) n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt (t ∘ Mor.fst) n)
      let hStep := andElim2Ctx (entailsRefl ant)
      let pn := ratPow2InvT n
      let hZeroLt : ant ⊢ₜ ((p ∘ Mor.fst) <ᵣ (cauchyAt (s ∘ Mor.fst) n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
        predCong (ratLtCong (ratAddZeroR_cong (cauchyAt (s ∘ Mor.fst) n) ⟫
            cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor p Mor.fst) (Protop.Proof.refl n) ⟫
            realCOfRatSeqAt_cong (p ∘ Mor.fst) n) (Protop.Proof.refl _))
          (ratAddLtMonoR (cauchyAt (s ∘ Mor.fst) n)
            (ratAddPos (ratPow2InvPos ant n) (ratAddPos (ratPow2InvPos ant n) (ratPow2InvPos ant n))))
      let hGoal : ant ⊢ₜ ((p <ᵣ q) ∘ Mor.fst) :=
        entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym (ratLtSubst Mor.fst p q))
          (ratLtTrans hZeroLt (predCong (ratLtCong (Protop.Proof.refl _)
            (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl n) ⟫
              realCOfRatSeqAt_cong (q ∘ Mor.fst) n)) hStep))
      cauchyLtRelElim hRaw hGoal
    let hBwd : (p <ᵣ q) ⊢ₜ (realCOfRat p <c realCOfRat q) :=
      let ant := p <ᵣ q
      let hDiffPos : ant ⊢ₜ (ratZeroT <ᵣ (q -ᵣ p)) :=
        let h1 := ratAddLtMonoL (entailsRefl ant) (ratNegT p)
        predCong (ratLtCong (ratPoly1 p (.add (.atom 0) (.neg (.atom 0))) (.lit 0) rfl)
          (Protop.Proof.refl _)) h1
      let w := ratPow2InvWitness (q -ᵣ p)
      let n := natSucT (natSucT w)
      let hPow : ant ⊢ₜ (ratPow2InvT w <ᵣ (q -ᵣ p)) := ratPow2InvLt hDiffPos
      let pn := ratPow2InvT n
      let h3Lt4 : ant ⊢ₜ ((pn +ᵣ (pn +ᵣ pn)) <ᵣ ((pn +ᵣ pn) +ᵣ (pn +ᵣ pn))) :=
        predCong (ratLtCong (ratAddZeroR_cong _)
          (ratPoly1 pn (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
            (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl))
          (ratAddLtMonoR (pn +ᵣ (pn +ᵣ pn)) (ratPow2InvPos ant n))
      let h4Eq : ((pn +ᵣ pn) +ᵣ (pn +ᵣ pn)) ≅ ratPow2InvT w :=
        binCong ratAdd (ratPow2InvHalf_cong (natSucT w)) (ratPow2InvHalf_cong (natSucT w)) ⟫ ratPow2InvHalf_cong w
      let h3LtDiff : ant ⊢ₜ ((pn +ᵣ (pn +ᵣ pn)) <ᵣ (q -ᵣ p)) :=
        ratLtTrans (predCong (ratLtCong (Protop.Proof.refl _) h4Eq) h3Lt4) hPow
      let hAdded := predCong (ratLtCong (ratAddComm_cong (pn +ᵣ (pn +ᵣ pn)) p)
          (ratPoly2 q p (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLtMonoL h3LtDiff p)
      let hRaw := cauchyLtRelIntro n (predCong (ratLtCong
        (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong p n)) (Protop.Proof.refl _))
        (Protop.Proof.sym (realCOfRatSeqAt_cong q n))) hAdded)
      entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym (realCLtCong (realCOfRatAsProj p) (realCOfRatAsProj q) ⟫ realCLtProj_cong s t)) hRaw
    iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def realCOfRatLtIff {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    Valid ((realCOfRat p <c realCOfRat q) ⇔ₜ (p <ᵣ q)) :=
  let σ : Γ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.pair p q
  let eqSub : (((realCOfRat (Mor.fst (X := ℚₜ) (Y := ℚₜ)) <c realCOfRat Mor.snd) ⇔ₜ (Mor.fst <ᵣ Mor.snd)) ∘ σ) ≅
      ((realCOfRat p <c realCOfRat q) ⇔ₜ (p <ᵣ q)) :=
    iffSubst σ _ _ ⟫ iffCong
      (realCLtSubst σ (realCOfRat Mor.fst) (realCOfRat Mor.snd) ⟫
       realCLtCong
         (realCOfRatSubst σ Mor.fst ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair1 p q))
         (realCOfRatSubst σ Mor.snd ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 p q)))
      (ratLtSubst σ Mor.fst Mor.snd ⟫ ratLtCong (Protop.Proof.pair1 p q) (Protop.Proof.pair2 p q))
  validCong eqSub (validSubst σ realCOfRatLtIffUniv)

def realCOfNatLeIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((realCOfNat m ≤c realCOfNat n) ⇔ₜ (m ≤ₙ n)) :=
  validCong
    (iffCong
      (realCLeCong
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor m))
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor n)))
      (Protop.Proof.refl _))
    (iffTransValid (realCOfRatLeIff (ratOfNat m) (ratOfNat n)) (ratOfNatLeIff m n))

def realCOfNatLtIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((realCOfNat m <c realCOfNat n) ⇔ₜ (m <ₙ n)) :=
  validCong
    (iffCong
      (realCLtCong
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor m))
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor n)))
      (Protop.Proof.refl _))
    (iffTransValid (realCOfRatLtIff (ratOfNat m) (ratOfNat n)) (ratOfNatLtIff m n))

private theorem realCOfRatLeIffUniv_isPure : realCOfRatLeIffUniv.isPure = Bool.true := by
  have _ := realCOfRatSeqMor_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @realCOfRatSubst_isPure; have _ := cauchyLeRel_isPure; have _ := realCOfRatMor_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @ratLeOfForallAddPow2_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure
  have _ := @cauchyAtCong_isPure; have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratLeOp_isPure; have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem realCOfRatLeIff_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatLeIff p q).isPure = Bool.true := by
  have _ := realCOfRatLeIffUniv_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := realCOfRatMor_isPure; have _ := realCLeOp_isPure; have _ := ratLeOp_isPure
  prove_pure

private theorem realCOfRatLtIffUniv_isPure : realCOfRatLtIffUniv.isPure = Bool.true := by
  have _ := realCOfRatSeqMor_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure; have _ := cauchyLtRel_isPure
  have _ := realCOfRatMor_isPure; have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvLt_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddPos_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @predCong_isPure; have _ := @cauchyAtCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddComm_cong_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem realCOfRatLtIff_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realCOfRatLtIff p q).isPure = Bool.true := by
  have _ := realCOfRatLtIffUniv_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := realCOfRatMor_isPure; have _ := realCLtOp_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realCOfNatLeIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatLeIff m n).isPure = Bool.true := by
  have _ := @iffTransValid_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @iffCong_isPure; have _ := @realCLeCong_isPure; have _ := realCLeOp_isPure
  have _ := ratOfNatMor_isPure; have _ := realCOfRatMor_isPure
  prove_pure

theorem realCOfNatLtIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCOfNatLtIff m n).isPure = Bool.true := by
  have _ := @iffTransValid_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @ratOfNatLtIff_isPure
  have _ := @iffCong_isPure; have _ := @realCLtCong_isPure; have _ := realCLtOp_isPure
  have _ := ratOfNatMor_isPure; have _ := realCOfRatMor_isPure
  prove_pure

-- Equality `realCScaleNatEqMul : realCScaleNatT k x ≅ (realCOfNat k *c x)`
private def realCScaleNatEqMulUniv :
    Valid ((realCScaleNat ∘ Mor.pair Mor.fst Mor.snd) =ₜ (realCMul ∘ Mor.pair (realCOfNat Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let qm : (Ob.nat ×ₜ CauchySeq) ⟶ (Ob.nat ×ₜ ℝ_C) := Mor.id ×ₘ realCProj
  let ctx := Ob.nat ×ₜ CauchySeq
  let k : ctx ⟶ Ob.nat := Mor.fst; let s : ctx ⟶ CauchySeq := Mor.snd
  let θ1 := (tt (Γ := ctx)) ∘ Mor.fst (Y := Ob.nat)
  let k1 := k ∘ Mor.fst (Y := Ob.nat); let s1 := s ∘ Mor.fst (Y := Ob.nat); let n : (ctx ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let e1 := expBoundT k1
  let ks := realCOfRatSeqMor ∘ ratOfNat k1
  let sh := mulShift ks s1
  let hEq : Valid ((realCProj ∘ (realCScaleNatSeq ∘ Mor.pair k s)) =ₜ
                   (realCProj ∘ (realCMulSeq ∘ Mor.pair (realCOfRatSeqMor ∘ ratOfNat k) s))) :=
    let eqL := cauchyAtCong (Protop.Proof.ass realCScaleNatSeq (Mor.pair k s) Mor.fst ⟫
        Proof.compCongR realCScaleNatSeq (Protop.Proof.pairComp k s Mor.fst)) (Protop.Proof.refl n) ⟫
      realCScaleNatEval k1 s1 n
    let eqR := cauchyAtCong (Protop.Proof.ass realCMulSeq (Mor.pair (realCOfRatSeqMor ∘ ratOfNat k) s) Mor.fst ⟫
        Proof.compCongR realCMulSeq (Protop.Proof.pairComp _ s Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCOfRatSeqMor (ratOfNatMor ∘ k) Mor.fst ⟫
            Proof.compCongR realCOfRatSeqMor (Protop.Proof.ass ratOfNatMor k Mor.fst)) (Protop.Proof.refl s1)))
        (Protop.Proof.refl n) ⟫
      realCMulEval ks s1 n ⟫
      binCong ratMul (realCOfRatSeqAt_cong (ratOfNat k1) (n +ₙ sh)) (Protop.Proof.refl _)
    let hKAbs : ratOfNat k1 ≅ ratAbsT (ratOfNat k1) :=
      Protop.Proof.sym (proofOfEq (validOfTtEntails (impElim (andElim1Ctx (ratAbsSpec (tt (Γ := ctx ×ₜ Ob.nat)) (ratOfNat k1)))
        (ratOfNatNonneg (tt (Γ := ctx ×ₜ Ob.nat)) k1))))
    let eqAbs : (ratOfNat k1 *ᵣ ratAbsT (cauchyAt s1 (n +ₙ e1) -ᵣ cauchyAt s1 (n +ₙ sh))) ≅
        ratAbsT (cauchyAt ((realCScaleNatSeq ∘ Mor.pair k s) ∘ Mor.fst) n -ᵣ
                 cauchyAt ((realCMulSeq ∘ Mor.pair (realCOfRatSeqMor ∘ ratOfNat k) s) ∘ Mor.fst) n) :=
      binCong ratMul hKAbs (Protop.Proof.refl _) ⟫
      Protop.Proof.sym (ratAbsMul_cong (ratOfNat k1) _) ⟫
      Proof.compCongR ratAbs (ratPoly3 (ratOfNat k1) (cauchyAt s1 (n +ₙ e1)) (cauchyAt s1 (n +ₙ sh))
        (.mul (.atom 0) (.sub (.atom 1) (.atom 2)))
        (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl) ⟫
      Protop.Proof.sym (Proof.compCongR ratAbs (binCong ratAdd eqL (Proof.compCongR ratNeg eqR)))
    let hMod := predCong (ratLeCong (ratMulComm_cong _ (ratOfNat k1)) (ratMulComm_cong _ (ratOfNat k1)))
      (ratMulLeMonoR (cauchyModulus θ1 s1 (n +ₙ e1) (n +ₙ sh)) (ratOfNatNonneg θ1 k1))
    let pExp1 : ((ratOfNat k1 *ᵣ ratPow2InvT e1) *ᵣ ratPow2InvT n) ≅
        (ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ e1)) :=
      ratPoly3 (ratOfNat k1) (ratPow2InvT n) (ratPow2InvT e1)
        (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
      binCong ratMul (Protop.Proof.refl _) (ratPow2InvAdd_cong n e1)
    let h1 : θ1 ⊢ₜ ((ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ e1)) ≤ᵣ ratPow2InvT n) :=
      predCong (ratLeCong pExp1 (ratMulOneL_cong (ratPow2InvT n)))
        (ratMulLeMonoR (ratMulPow2InvLeOne (ratOfNatNonneg θ1 k1) (ratLeRefl θ1 (ratOfNat k1)) (expBoundGe θ1 k1))
          (ratLeOfLt (ratPow2InvPos θ1 n)))
    let B := cauchyBound ks +ₙ cauchyBound s1
    let hKLeSh : θ1 ⊢ₜ (k1 ≤ₙ natPow2T sh) :=
      let hAbsEq : ratAbsT (cauchyAt ks natZeroT) ≅ ratOfNat k1 :=
        Proof.compCongR ratAbs (realCOfRatSeqAt_cong (ratOfNat k1) natZeroT) ⟫ Protop.Proof.sym hKAbs
      let hKLeCB : θ1 ⊢ₜ (k1 ≤ₙ cauchyBound ks) :=
        iffValidFwd (ratOfNatLeIff k1 (cauchyBound ks))
          (predCong (ratLeCong hAbsEq (Protop.Proof.refl _)) (cauchyBoundSpec θ1 ks natZeroT))
      let hCBLeB : θ1 ⊢ₜ (cauchyBound ks ≤ₙ B) :=
        predCong (natLeCong (addZeroR_cong _) (Protop.Proof.refl _))
          (natAddLeMono (natLeRefl θ1 _) (natZeroLe θ1 (cauchyBound s1)))
      let hBLeSh := natLeTrans (expBoundGe θ1 B) (pow2Mono (natLeSelfSuc θ1 (expBoundT B)))
      natLeTrans (natLeTrans hKLeCB hCBLeB) hBLeSh
    let pExp2 : ((ratOfNat k1 *ᵣ ratPow2InvT sh) *ᵣ ratPow2InvT n) ≅
        (ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ sh)) :=
      ratPoly3 (ratOfNat k1) (ratPow2InvT n) (ratPow2InvT sh)
        (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
      binCong ratMul (Protop.Proof.refl _) (ratPow2InvAdd_cong n sh)
    let h2 : θ1 ⊢ₜ ((ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ sh)) ≤ᵣ ratPow2InvT n) :=
      predCong (ratLeCong pExp2 (ratMulOneL_cong (ratPow2InvT n)))
        (ratMulLeMonoR (ratMulPow2InvLeOne (ratOfNatNonneg θ1 k1) (ratLeRefl θ1 (ratOfNat k1)) hKLeSh)
          (ratLeOfLt (ratPow2InvPos θ1 n)))
    let pDist : (ratOfNat k1 *ᵣ (ratPow2InvT (n +ₙ e1) +ᵣ ratPow2InvT (n +ₙ sh))) ≅
        ((ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ e1)) +ᵣ (ratOfNat k1 *ᵣ ratPow2InvT (n +ₙ sh))) :=
      ratPoly3 (ratOfNat k1) (ratPow2InvT (n +ₙ e1)) (ratPow2InvT (n +ₙ sh))
        (.mul (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl
    let hBd := ratLeTrans (predCong (ratLeCong eqAbs pDist) hMod) (ratAddLeMono h1 h2)
    validOfTtEntails (realCSound (cauchyRelIntro hBd))
  let eqP : (((realCScaleNat ∘ Mor.pair Mor.fst Mor.snd) =ₜ (realCMul ∘ Mor.pair (realCOfNat Mor.fst) Mor.snd)) ∘ qm) ≅
      ((realCProj ∘ (realCScaleNatSeq ∘ Mor.pair k s)) =ₜ
       (realCProj ∘ (realCMulSeq ∘ Mor.pair (realCOfRatSeqMor ∘ ratOfNat k) s))) :=
    eqSubstMap qm _ _ ⟫ eqCongTerm
      (Protop.Proof.ass realCScaleNat _ qm ⟫ Proof.compCongR realCScaleNat (Protop.Proof.pairComp Mor.fst Mor.snd qm ⟫
        Protop.Proof.pairCong (Proof.fstProdMap _ _ ⟫ Protop.Proof.leftId k) (Proof.sndProdMap _ _)) ⟫
       realCScaleNatProj_cong k s)
      (Protop.Proof.ass realCMul _ qm ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp (realCOfNat Mor.fst) Mor.snd qm ⟫
        Protop.Proof.pairCong (Protop.Proof.ass realCOfNatMor Mor.fst qm ⟫ Proof.compCongR realCOfNatMor
          (Proof.fstProdMap _ _ ⟫ Protop.Proof.leftId k) ⟫ Protop.Proof.ass realCOfRatMor ratOfNatMor k ⟫
          realCOfRatAsProj (ratOfNat k))
          (Proof.sndProdMap _ _)) ⟫
       realCMulProj_cong (realCOfRatSeqMor ∘ ratOfNat k) s)
  quotIndParam cauchyEquiv
    ((realCScaleNat ∘ Mor.pair Mor.fst Mor.snd) =ₜ (realCMul ∘ Mor.pair (realCOfNat Mor.fst) Mor.snd))
    (validCong (Protop.Proof.sym eqP) hEq))
  (by dsimp only; exact quotIndParam_extEq _ _ _)

private theorem realCScaleNatEqMulUniv_isPure : realCScaleNatEqMulUniv.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := realCScaleNat_isPure; have _ := realCMul_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatSeqMor_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := realCScaleNatSeq_isPure; have _ := @realCScaleNatEval_isPure
  have _ := realCMulSeq_isPure; have _ := @realCMulEval_isPure; have _ := @realCMulProj_cong_isPure
  have _ := @realCScaleNatProj_cong_isPure; have _ := @quotIndParam_isPure; have _ := @cauchyAtCong_isPure
  have _ := @realCSound_isPure; have _ := @cauchyModulus_isPure; have _ := @cauchyBound_isPure
  have _ := @cauchyBoundSpec_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @natLeSelfSuc_isPure
  have _ := @mulShift_isPure; have _ := @ratAbsSpec_isPure; have _ := @ratOfNatNonneg_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratMulPow2InvLeOne_isPure; have _ := @expBoundGe_isPure; have _ := @ratOfNatLtIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @ratFloorNatSpec_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @natLeTrans_isPure; have _ := @natLeOfLt_isPure
  have _ := @natAddLeMono_isPure; have _ := @natZeroLe_isPure; have _ := @natLeRefl_isPure
  have _ := @addZeroR_cong_isPure; have _ := @pow2Mono_isPure
  have _ := @predCong_isPure; have _ := @natLeCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly3_isPure; have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := realCOfRatMor_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratFloorNat_isPure; have _ := expBound_isPure; have _ := pow2_isPure; have _ := ratOneUniv_isPure
  prove_pure

def realCScaleNatEqMul {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_C) :
    realCScaleNatT k x ≅ (realCOfNat k *c x) :=
  let σ : Γ ⟶ (Ob.nat ×ₜ ℝ_C) := Mor.pair k x
  let eqP := eqSubstMap σ (realCScaleNat ∘ Mor.pair Mor.fst Mor.snd)
      (realCMul ∘ Mor.pair (realCOfNat Mor.fst) Mor.snd) ⟫
    eqCongTerm
      (Protop.Proof.ass realCScaleNat _ σ ⟫ Proof.compCongR realCScaleNat (Protop.Proof.pairComp Mor.fst Mor.snd σ ⟫
        Protop.Proof.pairCong (Protop.Proof.pair1 k x) (Protop.Proof.pair2 k x)))
      (Protop.Proof.ass realCMul _ σ ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp (realCOfNat Mor.fst) Mor.snd σ ⟫
        Protop.Proof.pairCong (Protop.Proof.ass realCOfNatMor Mor.fst σ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair1 k x))
          (Protop.Proof.pair2 k x)))
  proofOfEq (validCong eqP (validSubst σ realCScaleNatEqMulUniv))

theorem realCScaleNatEqMul_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_C}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCScaleNatEqMul k x).isPure = Bool.true := by
  have _ := realCScaleNatEqMulUniv_isPure; have _ := realCScaleNat_isPure
  have _ := realCMul_isPure; have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  have _ := @proofOfEq_isPure
  prove_pure

-- Extract concrete rational distance from `realCDistLe (realCProj ∘ s) (realCOfRat q) ε`
def realCProjDistLeElim {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {q ε : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ realCDistLe (realCProj ∘ s) (realCOfRat q) ε) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratAbsT (cauchyAt s n -ᵣ q) ≤ᵣ (ε +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) :=
  let hUpper := predCong (realCLeCong (Protop.Proof.refl _) (realCOfRatAdd_cong q ε ⟫ realCOfRatAsProj (q +ᵣ ε)) ⟫
      realCLeProj_cong s (realCOfRatSeqMor ∘ (q +ᵣ ε))) (andElim1Ctx h)
  let hU := predCong (ratLeCong (Protop.Proof.refl _)
      (binCong ratAdd (realCOfRatSeqAt_cong (q +ᵣ ε) n) (Protop.Proof.refl _)))
    (cauchyLeRelElim hUpper n)
  let hU' := predCong (ratLeCong (Protop.Proof.refl (cauchyAt s n))
      (ratPoly3 q ε (ratPow2InvT n +ᵣ ratPow2InvT n)
        (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl)) hU
  let hLower := predCong (realCLeCong (realCOfRatSub_cong q ε ⟫ realCOfRatAsProj (q -ᵣ ε)) (Protop.Proof.refl _) ⟫
      realCLeProj_cong (realCOfRatSeqMor ∘ (q -ᵣ ε)) s) (andElim2Ctx h)
  let hL := predCong (ratLeCong (realCOfRatSeqAt_cong (q -ᵣ ε) n) (Protop.Proof.refl _))
    (cauchyLeRelElim hLower n)
  let hL' := predCong (ratLeCong
      (ratPoly2 q ε (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
      (ratPoly3 (cauchyAt s n) (ratPow2InvT n +ᵣ ratPow2InvT n) ε
        (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 2) (.atom 1))) rfl))
    (ratAddLeMonoL hL ε)
  iffValidBwd (ratAbsSubLeIff (cauchyAt s n) q (ε +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) (andIntro hU' hL')

theorem realCProjDistLeElim_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {q ε : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ realCDistLe (realCProj ∘ s) (realCOfRat q) ε} {n : Γ ⟶ Ob.nat}
    (hh : h.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCProjDistLeElim h n).isPure = Bool.true := by
  have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatSub_cong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCLeCong_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @cauchyLeRelElim_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @iffValidBwd_isPure; have _ := @ratAbsSubLeIff_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := realCProj_isPure; have _ := realCOfRatMor_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := ratAbs_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

-- ============================================================
-- 4. `sqrt2C`, Pure `floorAwayFromGrid`, `sqrt2C_scale_awayFromGrid`, `roundNearInt`
-- ============================================================

-- Dyadic & square-root small utilities

private def ratDyadicZero_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) :
    ratDyadic intZeroT k ≅ ratZeroT :=
  ratDyadicMulPow2Inv_cong intZeroT k ⟫
  binCong ratMul
    (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang Γ)))
    (Protop.Proof.refl (ratPow2InvT k)) ⟫
  ratMulZeroL_cong (ratPow2InvT k)

private theorem ratDyadicZero_cong_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat}
    (hk : k.isPure = Bool.true) : (ratDyadicZero_cong k).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := ratRingOps_isPure
  have _ := @rMulZeroL_cong_isPure; have _ := ratOfIntMor_isPure
  have _ := intZeroUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  prove_pure

private def ratDyadicPow2Inv_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) :
    ratDyadic intOneT k ≅ ratPow2InvT k :=
  ratDyadicMulPow2Inv_cong intOneT k ⟫
  binCong ratMul
    (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOneUniv (Mor.bang Γ)))
    (Protop.Proof.refl (ratPow2InvT k)) ⟫
  ratMulOneL_cong (ratPow2InvT k)

private theorem ratDyadicPow2Inv_cong_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat}
    (hk : k.isPure = Bool.true) : (ratDyadicPow2Inv_cong k).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := ratRingOps_isPure
  have _ := @rMulOneL_cong_isPure; have _ := ratOfIntMor_isPure
  have _ := intOneUniv_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  prove_pure

private def ratDyadicMul_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) (m n : Γ ⟶ Ob.nat) :
    (ratDyadic a m *ᵣ ratDyadic b n) ≅ ratDyadic (a *ᵢ b) (m +ₙ n) :=
  binCong ratMul (ratDyadicMulPow2Inv_cong a m) (ratDyadicMulPow2Inv_cong b n) ⟫
  ratPoly4 (ratOfInt a) (ratPow2InvT m) (ratOfInt b) (ratPow2InvT n)
    (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
    (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl ⟫
  binCong ratMul (ratOfIntMul_cong a b) (ratPow2InvAdd_cong m n) ⟫
  Protop.Proof.sym (ratDyadicMulPow2Inv_cong (a *ᵢ b) (m +ₙ n))

private theorem ratDyadicMul_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {m n : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratDyadicMul_cong a b m n).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := @ratOfIntMul_cong_isPure
  have _ := @ratPow2InvAdd_cong_isPure; have _ := ratRingOps_isPure
  have _ := @ratPoly4_isPure; have _ := ratMul_isPure; have _ := ratOfIntMor_isPure
  have _ := ratPow2Inv_isPure; have _ := intMul_isPure
  prove_pure

private def ratDyadicPow2_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    ratDyadic (intOfNat (natPow2T n)) n ≅ ratOneT :=
  ratDyadicMulPow2Inv_cong (intOfNat (natPow2T n)) n ⟫
  binCong ratMul
    (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor (natPow2T n)))
    (Protop.Proof.refl (ratPow2InvT n)) ⟫
  ratMulComm_cong (ratOfNat (natPow2T n)) (ratPow2InvT n) ⟫
  ratPow2InvMulPow2_cong n

private theorem ratDyadicPow2_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) : (ratDyadicPow2_cong n).isPure = Bool.true := by
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure
  have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  prove_pure

private def ratDyadicOfNatMulPow2_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) (n : Γ ⟶ Ob.nat) :
    ratDyadic (intOfNat (k *ₙ natPow2T n)) n ≅ ratOfNat k :=
  Proof.compCongR ratProj
    (Protop.Proof.pairCong (Protop.Proof.sym (intOfNatMul_cong k (natPow2T n))) (Protop.Proof.refl _)) ⟫
  Protop.Proof.sym (ratDyadicMul_cong (intOfNat k) (intOfNat (natPow2T n)) natZeroT n ⟫
    ratDyadicCong (Protop.Proof.refl _) (addZeroL_cong n)) ⟫
  binCong ratMul
    (ratDyadicMulPow2Inv_cong (intOfNat k) natZeroT ⟫
     binCong ratMul (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor k)) ratPow2InvZero_cong ⟫
     ratMulOneR_cong (ratOfNat k))
    (ratDyadicPow2_cong n) ⟫
  ratMulOneR_cong (ratOfNat k)

private theorem ratDyadicOfNatMulPow2_cong_isPure {Γ : Ob} {k n : Γ ⟶ Ob.nat}
    (hk : k.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (ratDyadicOfNatMulPow2_cong k n).isPure = Bool.true := by
  have _ := @intOfNatMul_cong_isPure; have _ := @ratDyadicMul_cong_isPure
  have _ := @ratDyadicCong_isPure; have _ := @addZeroL_cong_isPure
  have _ := @ratDyadicMulPow2Inv_cong_isPure; have _ := @ratPow2InvZero_cong_isPure
  have _ := @ratDyadicPow2_cong_isPure; have _ := ratRingOps_isPure; have _ := @rMulOneR_cong_isPure
  have _ := ratProj_isPure; have _ := predRaw_isPure; have _ := pow2_isPure
  have _ := intOfNatMor_isPure; have _ := ratOfIntMor_isPure; have _ := ratMul_isPure
  prove_pure

def ratMulLeMonoL {Γ : Ob} {θ : Pred Γ} (c : Γ ⟶ ℚₜ)
    (hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)) {a b : Γ ⟶ ℚₜ} (h : θ ⊢ₜ (a ≤ᵣ b)) :
    θ ⊢ₜ ((c *ᵣ a) ≤ᵣ (c *ᵣ b)) :=
  predCong (ratLeCong (ratMulComm_cong a c) (ratMulComm_cong b c)) (ratMulLeMonoR h hc)

theorem ratMulLeMonoL_isPure {Γ : Ob} {θ : Pred Γ} {c a b : Γ ⟶ ℚₜ}
    {hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)} {h : θ ⊢ₜ (a ≤ᵣ b)}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true)
    (hcP : c.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (ratMulLeMonoL c hc h).isPure = Bool.true := by
  have _ := hhc; have _ := hh; have _ := hcP; have _ := ha; have _ := hb
  have _ := @ratMulLeMonoR_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := ratMul_isPure; have _ := ratLeOp_isPure
  prove_pure

def ratMulLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    (hab : θ ⊢ₜ (a ≤ᵣ b)) (hcd : θ ⊢ₜ (c ≤ᵣ d))
    (hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)) (hb : θ ⊢ₜ (ratZeroT ≤ᵣ b)) :
    θ ⊢ₜ ((a *ᵣ c) ≤ᵣ (b *ᵣ d)) :=
  ratLeTrans (ratMulLeMonoR hab hc) (ratMulLeMonoL b hb hcd)

theorem ratMulLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℚₜ}
    {hab : θ ⊢ₜ (a ≤ᵣ b)} {hcd : θ ⊢ₜ (c ≤ᵣ d)}
    {hc : θ ⊢ₜ (ratZeroT ≤ᵣ c)} {hb : θ ⊢ₜ (ratZeroT ≤ᵣ b)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true)
    (h3 : hc.isPure = Bool.true) (h4 : hb.isPure = Bool.true)
    (ha : a.isPure = Bool.true) (hbP : b.isPure = Bool.true)
    (hcP : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (ratMulLeMono hab hcd hc hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := h3; have _ := h4
  have _ := ha; have _ := hbP; have _ := hcP; have _ := hd
  have _ := @ratLeTrans_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratMulLeMonoL_isPure
  prove_pure

def natNumSuc_cong {Γ : Ob} (n : Nat) :
    natNumT (Γ := Γ) (n + 1) ≅ natSucT (natNumT n) :=
  Protop.Proof.ass Mor.suc (Mor.numeral n) (Mor.bang Γ)

theorem natNumSuc_cong_isPure {Γ : Ob} {n : Nat} (hΓ : Γ.isPure = Bool.true) :
    (natNumSuc_cong (Γ := Γ) n).isPure = Bool.true := by prove_pure

def pow2Nat : Nat → Nat
  | 0 => 1
  | k + 1 => pow2Nat k + pow2Nat k

def natNumAdd_cong {Γ : Ob} (a : Nat) :
    (b : Nat) → (natNumT (Γ := Γ) a +ₙ natNumT b) ≅ natNumT (a + b)
  | 0 => addZeroR_cong (natNumT a)
  | b + 1 =>
      binCong add (Protop.Proof.refl (natNumT a)) (natNumSuc_cong b) ⟫
      addSucR_cong (natNumT a) (natNumT b) ⟫
      Proof.compCongR Mor.suc (natNumAdd_cong a b) ⟫
      Protop.Proof.sym (natNumSuc_cong (a + b))

theorem natNumAdd_cong_isPure {Γ : Ob} (a : Nat) :
    (b : Nat) → (hΓ : Γ.isPure = Bool.true) → (natNumAdd_cong (Γ := Γ) a b).isPure = Bool.true
  | 0, hΓ => by have _ := hΓ; have _ := @addZeroR_cong_isPure; prove_pure
  | b + 1, hΓ => by
      have ih := natNumAdd_cong_isPure a b hΓ
      have _ := @natNumSuc_cong_isPure; have _ := @addSucR_cong_isPure
      prove_pure

def natNumMul_cong {Γ : Ob} (a : Nat) :
    (b : Nat) → (natNumT (Γ := Γ) a *ₙ natNumT b) ≅ natNumT (a * b)
  | 0 => mulZeroR_cong (natNumT a)
  | b + 1 =>
      binCong mul (Protop.Proof.refl (natNumT a)) (natNumSuc_cong b) ⟫
      mulSucR_cong (natNumT a) (natNumT b) ⟫
      binCong add (natNumMul_cong a b) (Protop.Proof.refl (natNumT a)) ⟫
      natNumAdd_cong (a * b) a

theorem natNumMul_cong_isPure {Γ : Ob} (a : Nat) :
    (b : Nat) → (hΓ : Γ.isPure = Bool.true) → (natNumMul_cong (Γ := Γ) a b).isPure = Bool.true
  | 0, hΓ => by have _ := hΓ; have _ := @mulZeroR_cong_isPure; prove_pure
  | b + 1, hΓ => by
      have ih := natNumMul_cong_isPure a b hΓ
      have _ := @natNumSuc_cong_isPure; have _ := @mulSucR_cong_isPure
      have _ := @natNumAdd_cong_isPure
      prove_pure

def natNumLeAdd {Γ : Ob} (θ : Pred Γ) (a k : Nat) :
    θ ⊢ₜ (natNumT a ≤ₙ natNumT (a + k)) :=
  natLeOfAdd (natNumT a) (natNumT (a + k)) (natNumT k)
    (entailsOfValid θ (eqOfProof (natNumAdd_cong a k)))

theorem natNumLeAdd_isPure {Γ : Ob} {θ : Pred Γ} (a k : Nat)
    (hθ : θ.isPure = Bool.true) :
    (natNumLeAdd θ a k).isPure = Bool.true := by
  have _ := @natLeOfAdd_isPure; have _ := @natNumAdd_cong_isPure
  have _ := @eqOfProof_isPure; have _ := @entailsOfValid_isPure
  prove_pure

def natNumPow2_cong {Γ : Ob} :
    (k : Nat) → natPow2T (natNumT (Γ := Γ) k) ≅ natNumT (pow2Nat k)
  | 0 => pow2Zero_cong
  | k + 1 =>
      Proof.compCongR pow2 (natNumSuc_cong k) ⟫
      pow2Suc_cong (natNumT k) ⟫
      binCong add (natNumPow2_cong k) (natNumPow2_cong k) ⟫
      natNumAdd_cong (pow2Nat k) (pow2Nat k)

theorem natNumPow2_cong_isPure {Γ : Ob} :
    (k : Nat) → (hΓ : Γ.isPure = Bool.true) → (natNumPow2_cong (Γ := Γ) k).isPure = Bool.true
  | 0, hΓ => by have _ := hΓ; have _ := @pow2Zero_cong_isPure; prove_pure
  | k + 1, hΓ => by
      have ih := natNumPow2_cong_isPure k hΓ
      have _ := @natNumSuc_cong_isPure; have _ := @pow2Suc_cong_isPure
      have _ := @natNumAdd_cong_isPure; have _ := pow2_isPure
      prove_pure

def natNumLeFalse {Γ : Ob} {θ : Pred Γ} :
    (a b : Nat) → a > b → (θ ⊢ₜ (natNumT a ≤ₙ natNumT b)) → (θ ⊢ₜ ff)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | a + 1, 0, _, hle =>
      let hZ := natLeAntisym (predCong (natLeCong (natNumSuc_cong a) (Protop.Proof.refl _)) hle)
        (natZeroLe θ (natSucT (natNumT a)))
      sucNeZero hZ
  | a + 1, b + 1, h, hle =>
      let hle' := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusSucSuc_cong (natNumT a) (natNumT b)))))
        (predCong (natLeCong (natNumSuc_cong a) (natNumSuc_cong b)) hle)
      natNumLeFalse a b (Nat.lt_of_succ_lt_succ h) hle'

theorem natNumLeFalse_isPure {Γ : Ob} {θ : Pred Γ} :
    (a b : Nat) → (h : a > b) → (hle : θ ⊢ₜ (natNumT a ≤ₙ natNumT b)) →
    (hθ : θ.isPure = Bool.true) → (hhle : hle.isPure = Bool.true) →
    (natNumLeFalse a b h hle).isPure = Bool.true
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | a + 1, 0, _, hle, hθ, hhle => by
      have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure; have _ := @sucNeZero_isPure
      have _ := @natNumSuc_cong_isPure; have _ := @natLeCong_isPure; have _ := @predCong_isPure
      prove_pure
  | a + 1, b + 1, h, hle, hθ, hhle => by
      let hle' := eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (monusSucSuc_cong (natNumT a) (natNumT b)))))
        (predCong (natLeCong (natNumSuc_cong a) (natNumSuc_cong b)) hle)
      have hlePure : hle'.isPure = Bool.true := by
        have _ := @monusSucSuc_cong_isPure; have _ := @natNumSuc_cong_isPure
        have _ := @natLeCong_isPure; have _ := @predCong_isPure
        have _ := @eqOfProof_isPure; have _ := @entailsOfValid_isPure
        prove_pure
      exact natNumLeFalse_isPure a b (Nat.lt_of_succ_lt_succ h) hle' hθ hlePure

private def natLeSqrtOfSqLe {Γ : Ob} {θ : Pred Γ} {a c : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a *ₙ a) ≤ₙ c)) : θ ⊢ₜ (a ≤ₙ natSqrtT c) :=
  orElimCtx (entailsOfValid θ (natLeDecidable a (natSqrtT c))) (andElim2 _ _)
    (let ant := θ ∧ₜ ¬ₜ (a ≤ₙ natSqrtT c)
     let hGt : ant ⊢ₜ (natSucT (natSqrtT c) ≤ₙ a) := natNotLeToLt (andElim2 _ _)
     let hSqLe : ant ⊢ₜ ((natSucT (natSqrtT c) *ₙ natSucT (natSqrtT c)) ≤ₙ c) :=
       natLeTrans (natMulLeMono hGt hGt) (entailsTrans (andElim1 _ _) h)
     ffElimCtx (natLtIrrefl (natLtOfLtOfLe (andElim2Ctx (isqrtSpec ant c)) hSqLe)) (a ≤ₙ natSqrtT c))

private theorem natLeSqrtOfSqLe_isPure {Γ : Ob} {θ : Pred Γ} {a c : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a *ₙ a) ≤ₙ c)} (hh : h.isPure = Bool.true)
    (ha : a.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (natLeSqrtOfSqLe h).isPure = Bool.true := by
  have _ := hh; have _ := ha; have _ := hc
  have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure
  have _ := @natLeTrans_isPure; have _ := @natMulLeMono_isPure
  have _ := @natLtIrrefl_isPure; have _ := @natLtOfLtOfLe_isPure; have _ := @isqrtSpec_isPure
  have _ := isqrt_isPure
  prove_pure

private def natSqrtLtOfLtSq {Γ : Ob} {θ : Pred Γ} {c a : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (c <ₙ (a *ₙ a))) : θ ⊢ₜ (natSqrtT c <ₙ a) :=
  natNotLeToLt
    (notIntro
      (let ant := θ ∧ₜ (a ≤ₙ natSqrtT c)
       let hSq : ant ⊢ₜ ((a *ₙ a) ≤ₙ c) :=
         natLeTrans (natMulLeMono (andElim2 _ _) (andElim2 _ _)) (andElim1Ctx (isqrtSpec ant c))
       natLtIrrefl (natLtOfLtOfLe (entailsTrans (andElim1 _ _) h) hSq)))

private theorem natSqrtLtOfLtSq_isPure {Γ : Ob} {θ : Pred Γ} {c a : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (c <ₙ (a *ₙ a))} (hh : h.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (natSqrtLtOfLtSq h).isPure = Bool.true := by
  have _ := hh; have _ := hc; have _ := ha
  have _ := @natNotLeToLt_isPure; have _ := @natLeTrans_isPure; have _ := @natMulLeMono_isPure
  have _ := @isqrtSpec_isPure; have _ := @natLtIrrefl_isPure; have _ := @natLtOfLtOfLe_isPure
  have _ := isqrt_isPure
  prove_pure

-- O(N^(1/4)) fast exponential upper bound `expBoundFast`

def expBoundFast : Ob.nat ⟶ Ob.nat := Mor.delay fun () =>
  let s1 := natSqrtT (Mor.id (X := Ob.nat))
  let s2 := natSqrtT s1
  let e := expBoundT s2
  (e +ₙ e) +ₙ (e +ₙ e)

def expBoundFastT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  expBoundFast ∘ n

def expBoundFastSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (expBoundFastT n ∘ σ) ≅ expBoundFastT (n ∘ σ) :=
  Protop.Proof.ass expBoundFast n σ

def expBoundFastCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (h : n₁ ≅ n₂) :
    expBoundFastT n₁ ≅ expBoundFastT n₂ :=
  Proof.compCongR expBoundFast h

theorem expBoundFast_isPure : expBoundFast.isPure = Bool.true := by
  have _ := isqrt_isPure; have _ := expBound_isPure; prove_pure

theorem expBoundFastT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (expBoundFastT n).isPure = Bool.true := by
  have _ := expBoundFast_isPure; prove_pure

theorem expBoundFastSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundFastSubst σ n).isPure = Bool.true := by
  have _ := expBoundFast_isPure; prove_pure

theorem expBoundFastCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {h : n₁ ≅ n₂}
    (hh : h.isPure = Bool.true) : (expBoundFastCong h).isPure = Bool.true := by
  have _ := expBoundFast_isPure; prove_pure

private def expBoundFastUnfold {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    expBoundFastT n ≅
      let e := expBoundT (natSqrtT (natSqrtT n))
      (e +ₙ e) +ₙ (e +ₙ e) :=
  let s1 := natSqrtT (Mor.id (X := Ob.nat))
  let s2 := natSqrtT s1
  let e0 := expBoundT s2
  let eqS1 : (s1 ∘ n) ≅ natSqrtT n := Protop.Proof.ass isqrt Mor.id n ⟫ Proof.compCongR isqrt (Protop.Proof.leftId n)
  let eqS2 : (s2 ∘ n) ≅ natSqrtT (natSqrtT n) := Protop.Proof.ass isqrt s1 n ⟫ Proof.compCongR isqrt eqS1
  let eqE : (e0 ∘ n) ≅ expBoundT (natSqrtT (natSqrtT n)) := Protop.Proof.ass expBound s2 n ⟫ Proof.compCongR expBound eqS2
  binComp add n (e0 +ₙ e0) (e0 +ₙ e0) ⟫
  binCong add (binComp add n e0 e0 ⟫ binCong add eqE eqE) (binComp add n e0 e0 ⟫ binCong add eqE eqE)

private theorem expBoundFastUnfold_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (expBoundFastUnfold n).isPure = Bool.true := by
  have _ := isqrt_isPure; have _ := expBound_isPure; prove_pure

def expBoundFastSpec {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (natSucT n ≤ₙ natPow2T (expBoundFastT n)) :=
  natEqEraseDelay fun () =>
    let s1 := natSqrtT n
    let s2 := natSqrtT s1
    let e := expBoundT s2
    let hS2 : θ ⊢ₜ (natSucT s2 ≤ₙ natPow2T e) := expBoundSpec θ s2
    let hS1Sq : θ ⊢ₜ (natSucT s1 ≤ₙ (natSucT s2 *ₙ natSucT s2)) := andElim2Ctx (isqrtSpec θ s1)
    let hS1Pow : θ ⊢ₜ (natSucT s1 ≤ₙ natPow2T (e +ₙ e)) :=
      natLeTrans hS1Sq (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (pow2Add_cong e e))) (natMulLeMono hS2 hS2))
    let hNSq : θ ⊢ₜ (natSucT n ≤ₙ (natSucT s1 *ₙ natSucT s1)) := andElim2Ctx (isqrtSpec θ n)
    let hNPow : θ ⊢ₜ (natSucT n ≤ₙ natPow2T ((e +ₙ e) +ₙ (e +ₙ e))) :=
      natLeTrans hNSq (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (pow2Add_cong (e +ₙ e) (e +ₙ e))))
        (natMulLeMono hS1Pow hS1Pow))
    predCong (natLeCong (Protop.Proof.refl _) (Proof.compCongR pow2 (Protop.Proof.sym (expBoundFastUnfold n)))) hNPow

def expBoundFastGe {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natPow2T (expBoundFastT n)) :=
  natLeTrans (natLeSelfSuc θ n) (expBoundFastSpec θ n)

theorem expBoundFastSpec_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundFastSpec θ n).isPure = Bool.true := by
  have _ := hθ; have _ := hn
  have _ := @expBoundSpec_isPure; have _ := @isqrtSpec_isPure; have _ := @pow2Add_cong_isPure
  have _ := @natMulLeMono_isPure; have _ := @natLeTrans_isPure; have _ := @expBoundFastUnfold_isPure
  have _ := @predCong_isPure; have _ := @natLeCong_isPure; have _ := @natEqEraseDelay_isPure
  have _ := isqrt_isPure; have _ := expBound_isPure; have _ := pow2_isPure
  prove_pure

theorem expBoundFastGe_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundFastGe θ n).isPure = Bool.true := by
  have _ := @natLeSelfSuc_isPure; have _ := @expBoundFastSpec_isPure; have _ := @natLeTrans_isPure
  prove_pure

-- `sqrt2Term` and `sqrt2C : ⊤ ⟶ ℝ_C`

private def sqrt2Radicand {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natNumT 2 *ₙ natPow2T (n +ₙ n)

private theorem sqrt2Radicand_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (sqrt2Radicand n).isPure = Bool.true := by
  have _ := pow2_isPure; prove_pure

private def sqrt2Num {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natSqrtT (sqrt2Radicand n)

private theorem sqrt2Num_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (sqrt2Num n).isPure = Bool.true := by
  have _ := isqrt_isPure; have _ := @sqrt2Radicand_isPure; prove_pure

def sqrt2TermMor : Ob.nat ⟶ ℚₜ := Mor.delayOther (fun () =>
  ratDyadic (intOfNat (sqrt2Num Mor.id)) Mor.id)
  (by dsimp only [ratDyadic, ratPair]; exact Mor.comp_shape_other _ _ (by dsimp only [ratProj]; exact Mor.delayOther_shape _ _))

theorem sqrt2TermMor_isPure : sqrt2TermMor.isPure = Bool.true := by
  have _ := @ratDyadic_isPure; have _ := intOfNatMor_isPure; have _ := @sqrt2Num_isPure
  prove_pure

def sqrt2Term {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℚₜ :=
  sqrt2TermMor ∘ n

def sqrt2TermSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (sqrt2Term n ∘ σ) ≅ sqrt2Term (n ∘ σ) :=
  Protop.Proof.ass sqrt2TermMor n σ

def sqrt2TermCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (hn : n₁ ≅ n₂) :
    sqrt2Term n₁ ≅ sqrt2Term n₂ :=
  Proof.compCongR sqrt2TermMor hn

private def sqrt2TermAsDyadic {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    sqrt2Term n ≅ ratDyadic (intOfNat (sqrt2Num n)) n :=
  ratDyadicSubst n (intOfNat (sqrt2Num Mor.id)) Mor.id ⟫
  ratDyadicCong
    (Protop.Proof.ass intOfNatMor _ n ⟫
     Proof.compCongR intOfNatMor
       (Protop.Proof.ass isqrt _ n ⟫
        Proof.compCongR isqrt
          (binComp mul n (natNumT 2) _ ⟫
           binCong mul (natNumSubst 2 n)
             (Protop.Proof.ass pow2 _ n ⟫
              Proof.compCongR pow2 (binComp add n Mor.id Mor.id ⟫
                binCong add (Protop.Proof.leftId n) (Protop.Proof.leftId n))))))
    (Protop.Proof.leftId n)

theorem sqrt2Term_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (sqrt2Term n).isPure = Bool.true := by
  have _ := sqrt2TermMor_isPure; prove_pure

theorem sqrt2TermSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermSubst σ n).isPure = Bool.true := by
  have _ := sqrt2TermMor_isPure; prove_pure

theorem sqrt2TermCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {hn : n₁ ≅ n₂}
    (hhn : hn.isPure = Bool.true) : (sqrt2TermCong hn).isPure = Bool.true := by
  have _ := sqrt2TermMor_isPure; prove_pure

private theorem sqrt2TermAsDyadic_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat}
    (hn : n.isPure = Bool.true) : (sqrt2TermAsDyadic n).isPure = Bool.true := by
  have _ := @ratDyadicSubst_isPure; have _ := @ratDyadicCong_isPure
  have _ := intOfNatMor_isPure; have _ := isqrt_isPure; have _ := pow2_isPure
  prove_pure

private def sqrt2TermNonnegUniv :
    Valid (ratZeroT ≤ᵣ sqrt2Term (Mor.id (X := Ob.nat))) :=
  Protop.Proof.delayFalse (fun () =>
    let n := Mor.id (X := Ob.nat)
    let θ := tt (Γ := Ob.nat)
    let eqZ : ratDyadic intZeroT n ≅ ratZeroT := ratDyadicZero_cong n
    let hLe : θ ⊢ₜ (intZeroT ≤ᵢ intOfNat (sqrt2Num n)) :=
      predCong (intLeCong (Protop.Proof.sym (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Ob.nat))) (Protop.Proof.refl _))
        (iffValidBwd (intOfNatLeIff natZeroT (sqrt2Num n)) (natZeroLe θ (sqrt2Num n)))
    validOfTtEntails
      (predCong (ratLeCong eqZ (Protop.Proof.sym (sqrt2TermAsDyadic n)))
        (iffValidBwd (ratDyadicLeIff intZeroT (intOfNat (sqrt2Num n)) n) hLe)))
    (by
      dsimp only [validOfTtEntails, predCong, iffValidBwd, entailsOfImpValid]
      exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))))

private theorem sqrt2TermNonnegUniv_isPure : sqrt2TermNonnegUniv.isPure = Bool.true := by
  have _ := @ratDyadicZero_cong_isPure; have _ := @sqrt2TermAsDyadic_isPure
  have _ := @ratDyadicLeIff_isPure; have _ := @intOfNatLeIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @natZeroLe_isPure; have _ := @predCong_isPure
  have _ := @sqrt2Num_isPure; have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure
  have _ := intZeroUniv_isPure; have _ := intOfNatMor_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

def sqrt2TermNonneg {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratZeroT ≤ᵣ sqrt2Term n) :=
  let eqSub : ((ratZeroT ≤ᵣ sqrt2Term (Mor.id (X := Ob.nat))) ∘ n) ≅ (ratZeroT ≤ᵣ sqrt2Term n) :=
    ratLeSubst n ratZeroT (sqrt2Term Mor.id) ⟫
    ratLeCong (ratZeroSubst n) (sqrt2TermSubst n Mor.id ⟫ Proof.compCongR sqrt2TermMor (Protop.Proof.leftId n))
  entailsCong (Protop.Proof.refl θ) eqSub (entailsOfValid θ (validSubst n sqrt2TermNonnegUniv))

theorem sqrt2TermNonneg_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermNonneg θ n).isPure = Bool.true := by
  have _ := sqrt2TermNonnegUniv_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := sqrt2TermMor_isPure
  have _ := @ratZeroSubst_isPure; have _ := @sqrt2TermSubst_isPure
  prove_pure

private def sqrt2TermSqLeUniv :
    Valid ((sqrt2Term (Mor.id (X := Ob.nat)) *ᵣ sqrt2Term Mor.id) ≤ᵣ ratOfNat (natNumT 2)) :=
  Protop.Proof.delayFalse (fun () =>
    let n := Mor.id (X := Ob.nat)
    let θ := tt (Γ := Ob.nat)
    let s := sqrt2Num n
    let hSq : θ ⊢ₜ ((s *ₙ s) ≤ₙ sqrt2Radicand n) := andElim1Ctx (isqrtSpec θ (sqrt2Radicand n))
    let hRat := iffValidBwd (ratDyadicLeIff (intOfNat (s *ₙ s)) (intOfNat (sqrt2Radicand n)) (n +ₙ n))
      (iffValidBwd (intOfNatLeIff (s *ₙ s) (sqrt2Radicand n)) hSq)
    let eqL : ratDyadic (intOfNat (s *ₙ s)) (n +ₙ n) ≅ (sqrt2Term n *ᵣ sqrt2Term n) :=
      ratDyadicCong (Protop.Proof.sym (intOfNatMul_cong s s)) (Protop.Proof.refl _) ⟫
      Protop.Proof.sym (ratDyadicMul_cong (intOfNat s) (intOfNat s) n n) ⟫
      binCong ratMul (Protop.Proof.sym (sqrt2TermAsDyadic n)) (Protop.Proof.sym (sqrt2TermAsDyadic n))
    let eqR : ratDyadic (intOfNat (sqrt2Radicand n)) (n +ₙ n) ≅ ratOfNat (natNumT 2) :=
      ratDyadicOfNatMulPow2_cong (natNumT 2) (n +ₙ n)
    validOfTtEntails (predCong (ratLeCong eqL eqR) hRat))
    (by
      dsimp only [validOfTtEntails, predCong, iffValidBwd, entailsOfImpValid]
      exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))))

private theorem sqrt2TermSqLeUniv_isPure : sqrt2TermSqLeUniv.isPure = Bool.true := by
  have _ := @isqrtSpec_isPure; have _ := @ratDyadicLeIff_isPure; have _ := @intOfNatLeIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @intOfNatMul_cong_isPure; have _ := @ratDyadicMul_cong_isPure
  have _ := @sqrt2TermAsDyadic_isPure; have _ := @ratDyadicOfNatMulPow2_cong_isPure
  have _ := @predCong_isPure; have _ := @sqrt2Num_isPure; have _ := @ratDyadicCong_isPure
  have _ := ratProj_isPure; have _ := ratMul_isPure; have _ := ratLeOp_isPure
  have _ := ratOfNatMor_isPure; have _ := intOfNatMor_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

def sqrt2TermSqLe {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((sqrt2Term n *ᵣ sqrt2Term n) ≤ᵣ ratOfNat (natNumT 2)) :=
  let sTerm := sqrt2TermSubst n Mor.id ⟫ Proof.compCongR sqrt2TermMor (Protop.Proof.leftId n)
  let eqSub : (((sqrt2Term (Mor.id (X := Ob.nat)) *ᵣ sqrt2Term Mor.id) ≤ᵣ ratOfNat (natNumT 2)) ∘ n) ≅
      ((sqrt2Term n *ᵣ sqrt2Term n) ≤ᵣ ratOfNat (natNumT 2)) :=
    ratLeSubst n _ _ ⟫ ratLeCong (binComp ratMul n _ _ ⟫ binCong ratMul sTerm sTerm)
      (ratOfNatSubst n (natNumT 2) ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 n))
  entailsCong (Protop.Proof.refl θ) eqSub (entailsOfValid θ (validSubst n sqrt2TermSqLeUniv))

theorem sqrt2TermSqLe_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermSqLe θ n).isPure = Bool.true := by
  have _ := sqrt2TermSqLeUniv_isPure
  have _ := ratLeOp_isPure; have _ := ratMul_isPure; have _ := sqrt2TermMor_isPure; have _ := ratOfNatMor_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @ratOfNatSubst_isPure
  prove_pure

private def sqrt2TermSqLtSucUniv :
    Valid (ratOfNat (natNumT 2) <ᵣ ((sqrt2Term (Mor.id (X := Ob.nat)) +ᵣ ratPow2InvT Mor.id) *ᵣ
      (sqrt2Term Mor.id +ᵣ ratPow2InvT Mor.id))) :=
  Protop.Proof.delayFalse (fun () =>
    let n := Mor.id (X := Ob.nat)
    let θ := tt (Γ := Ob.nat)
    let s := sqrt2Num n
    let s1 := natSucT s
    let hSq : θ ⊢ₜ (sqrt2Radicand n <ₙ (s1 *ₙ s1)) := andElim2Ctx (isqrtSpec θ (sqrt2Radicand n))
    let hRat := iffValidBwd (ratDyadicLtIff (intOfNat (sqrt2Radicand n)) (intOfNat (s1 *ₙ s1)) (n +ₙ n))
      (iffValidBwd (intOfNatLtIff (sqrt2Radicand n) (s1 *ₙ s1)) hSq)
    let eqL : ratDyadic (intOfNat (sqrt2Radicand n)) (n +ₙ n) ≅ ratOfNat (natNumT 2) :=
      ratDyadicOfNatMulPow2_cong (natNumT 2) (n +ₙ n)
    let eqAdd : ratDyadic (intOfNat s1) n ≅ (sqrt2Term n +ᵣ ratPow2InvT n) :=
      ratDyadicCong
        (Proof.compCongR intOfNatMor (natPoly1 s (.suc (.atom 0)) (.add (.atom 0) (.num 1))) ⟫
         Protop.Proof.sym (intOfNatAdd_cong s (natNumT 1)))
        (Protop.Proof.refl n) ⟫
      Protop.Proof.sym (ratDyadicAdd_cong (intOfNat s) (intOfNat (natNumT 1)) n) ⟫
      binCong ratAdd (Protop.Proof.sym (sqrt2TermAsDyadic n))
        (ratDyadicCong (Protop.Proof.sym (Protop.Proof.ass intOfNatMor (Mor.numeral 1) (Mor.bang Ob.nat)))
          (Protop.Proof.refl n) ⟫ ratDyadicPow2Inv_cong n)
    let eqR : ratDyadic (intOfNat (s1 *ₙ s1)) (n +ₙ n) ≅ ((sqrt2Term n +ᵣ ratPow2InvT n) *ᵣ (sqrt2Term n +ᵣ ratPow2InvT n)) :=
      ratDyadicCong (Protop.Proof.sym (intOfNatMul_cong s1 s1)) (Protop.Proof.refl _) ⟫
      Protop.Proof.sym (ratDyadicMul_cong (intOfNat s1) (intOfNat s1) n n) ⟫
      binCong ratMul eqAdd eqAdd
    validOfTtEntails (predCong (ratLtCong eqL eqR) hRat))
    (by
      dsimp only [validOfTtEntails, predCong, iffValidBwd, entailsOfImpValid]
      exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))))

private theorem sqrt2TermSqLtSucUniv_isPure : sqrt2TermSqLtSucUniv.isPure = Bool.true := by
  have _ := @isqrtSpec_isPure; have _ := @ratDyadicLtIff_isPure; have _ := @intOfNatLtIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @ratDyadicOfNatMulPow2_cong_isPure
  have _ := @natPoly1_isPure; have _ := @intOfNatAdd_cong_isPure; have _ := @ratDyadicAdd_cong_isPure
  have _ := @sqrt2TermAsDyadic_isPure; have _ := @ratDyadicPow2Inv_cong_isPure
  have _ := @intOfNatMul_cong_isPure; have _ := @ratDyadicMul_cong_isPure
  have _ := @predCong_isPure; have _ := @sqrt2Num_isPure
  have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := ratLtOp_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := @validOfTtEntails_isPure
  prove_pure

def sqrt2TermSqLtSuc {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratOfNat (natNumT 2) <ᵣ ((sqrt2Term n +ᵣ ratPow2InvT n) *ᵣ (sqrt2Term n +ᵣ ratPow2InvT n))) :=
  let sTerm := sqrt2TermSubst n Mor.id ⟫ Proof.compCongR sqrt2TermMor (Protop.Proof.leftId n)
  let sPow := ratPow2InvSubst n Mor.id ⟫ Proof.compCongR ratPow2Inv (Protop.Proof.leftId n)
  let sAdd := binComp ratAdd n _ _ ⟫ binCong ratAdd sTerm sPow
  let eqR := binComp ratMul n _ _ ⟫ binCong ratMul sAdd sAdd
  let eqL := ratOfNatSubst n (natNumT 2) ⟫ Proof.compCongR ratOfNatMor (natNumSubst 2 n)
  let eqSub : ((ratOfNat (natNumT 2) <ᵣ ((sqrt2Term (Mor.id (X := Ob.nat)) +ᵣ ratPow2InvT Mor.id) *ᵣ
      (sqrt2Term Mor.id +ᵣ ratPow2InvT Mor.id))) ∘ n) ≅
      (ratOfNat (natNumT 2) <ᵣ ((sqrt2Term n +ᵣ ratPow2InvT n) *ᵣ (sqrt2Term n +ᵣ ratPow2InvT n))) :=
    ratLtSubst n _ _ ⟫ ratLtCong eqL eqR
  entailsCong (Protop.Proof.refl θ) eqSub (entailsOfValid θ (validSubst n sqrt2TermSqLtSucUniv))

theorem sqrt2TermSqLtSuc_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermSqLtSuc θ n).isPure = Bool.true := by
  have _ := sqrt2TermSqLtSucUniv_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratMul_isPure
  have _ := sqrt2TermMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratOfNatMor_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratOfNatSubst_isPure
  prove_pure

private def sqrt2TermGeOneUniv :
    Valid (ratOneT ≤ᵣ sqrt2Term (Mor.id (X := Ob.nat))) :=
  Protop.Proof.delayFalse (fun () =>
    let n := Mor.id (X := Ob.nat)
    let θ := tt (Γ := Ob.nat)
    let p := natPow2T n
    let hLeRad : θ ⊢ₜ ((p *ₙ p) ≤ₙ sqrt2Radicand n) :=
      let h12 : θ ⊢ₜ (natNumT 1 ≤ₙ natNumT 2) :=
        natLeOfLt (predCong (natLeCong (Protop.Proof.refl _)
          (Protop.Proof.sym (Protop.Proof.ass Mor.suc (Mor.numeral 1) (Mor.bang Ob.nat)))) (natLtSelfSuc θ (natNumT 1)))
      let hMul := natMulLeMono h12 (natLeRefl θ (natPow2T (n +ₙ n)))
      predCong (natLeCong (mulOneL_cong (natPow2T (n +ₙ n)) ⟫ pow2Add_cong n n)
        (Protop.Proof.refl _)) hMul
    let hP2Le : θ ⊢ₜ (p ≤ₙ sqrt2Num n) := natLeSqrtOfSqLe hLeRad
    let hDy := iffValidBwd (ratDyadicLeIff (intOfNat p) (intOfNat (sqrt2Num n)) n)
      (iffValidBwd (intOfNatLeIff p (sqrt2Num n)) hP2Le)
    validOfTtEntails (predCong (ratLeCong (ratDyadicPow2_cong n) (Protop.Proof.sym (sqrt2TermAsDyadic n))) hDy))
    (by
      dsimp only [validOfTtEntails, predCong, iffValidBwd, entailsOfImpValid]
      exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _))))

private theorem sqrt2TermGeOneUniv_isPure : sqrt2TermGeOneUniv.isPure = Bool.true := by
  have _ := @natLeOfLt_isPure; have _ := @natLtSelfSuc_isPure; have _ := @natMulLeMono_isPure
  have _ := @natLeRefl_isPure; have _ := @pow2Add_cong_isPure; have _ := @natLeSqrtOfSqLe_isPure
  have _ := @ratDyadicLeIff_isPure; have _ := @intOfNatLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratDyadicPow2_cong_isPure; have _ := @sqrt2TermAsDyadic_isPure
  have _ := @predCong_isPure; have _ := @natLeCong_isPure; have _ := @sqrt2Radicand_isPure
  have _ := pow2_isPure; have _ := isqrt_isPure; have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure
  have _ := @validOfTtEntails_isPure; have _ := ratProj_isPure; have _ := intOfNatMor_isPure
  prove_pure

def sqrt2TermGeOne {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratOneT ≤ᵣ sqrt2Term n) :=
  let sTerm := sqrt2TermSubst n Mor.id ⟫ Proof.compCongR sqrt2TermMor (Protop.Proof.leftId n)
  let eqSub : ((ratOneT ≤ᵣ sqrt2Term (Mor.id (X := Ob.nat))) ∘ n) ≅ (ratOneT ≤ᵣ sqrt2Term n) :=
    ratLeSubst n ratOneT (sqrt2Term Mor.id) ⟫ ratLeCong (ratOneSubst n) sTerm
  entailsCong (Protop.Proof.refl θ) eqSub (entailsOfValid θ (validSubst n sqrt2TermGeOneUniv))

theorem sqrt2TermGeOne_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermGeOne θ n).isPure = Bool.true := by
  have _ := sqrt2TermGeOneUniv_isPure
  have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure; have _ := sqrt2TermMor_isPure
  have _ := @ratOneSubst_isPure; have _ := @sqrt2TermSubst_isPure
  prove_pure

def sqrt2TermLtTwo {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (sqrt2Term n <ᵣ ratOfNat (natNumT 2)) :=
  let twoP := natNumT 2 *ₙ natPow2T n
  let hPosPow : θ ⊢ₜ (natZeroT <ₙ natPow2T (n +ₙ n)) := pow2Pos θ (n +ₙ n)
  let hAddPos := natAddLtMonoL (natMulPosOfPos
    (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass Mor.suc (Mor.numeral 1) (Mor.bang Γ))))
      (natZeroLtSuc θ (natNumT 1))) hPosPow) (natLeRefl θ (sqrt2Radicand n))
  let hStrict : θ ⊢ₜ (sqrt2Radicand n <ₙ (natNumT 4 *ₙ natPow2T (n +ₙ n))) :=
    predCong (natLtCong (addZeroL_cong _)
      (addComm_cong (sqrt2Radicand n) (sqrt2Radicand n) ⟫
       natPoly1 (natPow2T (n +ₙ n)) (.add (.mul (.num 2) (.atom 0)) (.mul (.num 2) (.atom 0)))
         (.mul (.num 4) (.atom 0)))) hAddPos
  let hSqStrict : θ ⊢ₜ (sqrt2Radicand n <ₙ (twoP *ₙ twoP)) :=
    predCong (natLtCong (Protop.Proof.refl _)
      (binCong mul (Protop.Proof.refl (natNumT 4)) (pow2Add_cong n n) ⟫
       Protop.Proof.sym (natPoly1 (natPow2T n)
         (.mul (.mul (.num 2) (.atom 0)) (.mul (.num 2) (.atom 0)))
         (.mul (.num 4) (.mul (.atom 0) (.atom 0)))))) hStrict
  let hNumLt := natSqrtLtOfLtSq hSqStrict
  let hDy := iffValidBwd (ratDyadicLtIff (intOfNat (sqrt2Num n)) (intOfNat twoP) n)
    (iffValidBwd (intOfNatLtIff (sqrt2Num n) twoP) hNumLt)
  predCong (ratLtCong (Protop.Proof.sym (sqrt2TermAsDyadic n)) (ratDyadicOfNatMulPow2_cong (natNumT 2) n)) hDy

theorem sqrt2TermLtTwo_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermLtTwo θ n).isPure = Bool.true := by
  have _ := hθ; have _ := hn
  have _ := @pow2Pos_isPure; have _ := @natMulPosOfPos_isPure; have _ := @natZeroLtSuc_isPure
  have _ := @natAddLtMonoL_isPure; have _ := @natLeRefl_isPure; have _ := @pow2Add_cong_isPure
  have _ := @natPoly1_isPure; have _ := @natSqrtLtOfLtSq_isPure; have _ := @ratDyadicLtIff_isPure
  have _ := @intOfNatLtIff_isPure; have _ := @iffValidBwd_isPure; have _ := @sqrt2TermAsDyadic_isPure
  have _ := @ratDyadicOfNatMulPow2_cong_isPure; have _ := @predCong_isPure; have _ := @natLtCong_isPure
  have _ := @sqrt2Num_isPure; have _ := pow2_isPure; have _ := ratOfNatMor_isPure
  prove_pure

private def sqrt2TermMono {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    (hmn : θ ⊢ₜ (m ≤ₙ n)) : θ ⊢ₜ (sqrt2Term m ≤ᵣ sqrt2Term n) :=
  let d := n -ₙ m
  let hd : θ ⊢ₜ ((m +ₙ d) =ₜ n) := natAddSubOfLe hmn
  let prod := natPow2T d *ₙ sqrt2Num m
  let hSqLeM : θ ⊢ₜ ((sqrt2Num m *ₙ sqrt2Num m) ≤ₙ sqrt2Radicand m) :=
    andElim1Ctx (isqrtSpec θ (sqrt2Radicand m))
  let hSqMul : θ ⊢ₜ ((prod *ₙ prod) ≤ₙ (natNumT 2 *ₙ natPow2T ((m +ₙ d) +ₙ (m +ₙ d)))) :=
    let hScale := natMulLeMono (natLeRefl θ (natPow2T (d +ₙ d))) hSqLeM
    let eqL : (natPow2T (d +ₙ d) *ₙ (sqrt2Num m *ₙ sqrt2Num m)) ≅ (prod *ₙ prod) :=
      binCong mul (pow2Add_cong d d) (Protop.Proof.refl _) ⟫
      Protop.Proof.sym (natPoly2 (natPow2T d) (sqrt2Num m)
        (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
        (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))))
    let eqR : (natPow2T (d +ₙ d) *ₙ sqrt2Radicand m) ≅ (natNumT 2 *ₙ natPow2T ((m +ₙ d) +ₙ (m +ₙ d))) :=
      natPoly3 (natPow2T (d +ₙ d)) (natNumT 2) (natPow2T (m +ₙ m))
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
        (.mul (.atom 1) (.mul (.atom 2) (.atom 0))) ⟫
      binCong mul (Protop.Proof.refl (natNumT 2))
        (Protop.Proof.sym (pow2Add_cong (m +ₙ m) (d +ₙ d)) ⟫
         Proof.compCongR pow2 (natPoly2 m d (.add (.add (.atom 0) (.atom 0)) (.add (.atom 1) (.atom 1)))
           (.add (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))))
    predCong (natLeCong eqL eqR) hScale
  let hSqLeN : θ ⊢ₜ ((prod *ₙ prod) ≤ₙ sqrt2Radicand n) :=
    eqTrans
      (eqBinCong monus (eqReflEntails θ (prod *ₙ prod))
        (eqSymm (eqBinCong mul (eqReflEntails θ (natNumT 2)) (eqCong pow2 (eqBinCong add hd hd)))))
      hSqMul
  let hProdLe : θ ⊢ₜ (prod ≤ₙ sqrt2Num n) := natLeSqrtOfSqLe hSqLeN
  let hDy : θ ⊢ₜ (ratDyadic (intOfNat prod) n ≤ᵣ ratDyadic (intOfNat (sqrt2Num n)) n) :=
    iffValidBwd (ratDyadicLeIff (intOfNat prod) (intOfNat (sqrt2Num n)) n)
      (iffValidBwd (intOfNatLeIff prod (sqrt2Num n)) hProdLe)
  let hL1 : θ ⊢ₜ (ratDyadic (intOfNat prod) (d +ₙ m) =ₜ ratDyadic (intOfNat prod) n) :=
    eqBinCong ratProj (eqReflEntails θ (intOfNat prod))
      (eqCong predRaw (eqCong pow2 (eqTrans (entailsOfValid θ (eqOfProof (addComm_cong d m))) hd)))
  let hEqL : θ ⊢ₜ (sqrt2Term m =ₜ ratDyadic (intOfNat prod) n) :=
    let eq1 : sqrt2Term m ≅ (ratOneT *ᵣ sqrt2Term m) := Protop.Proof.sym (ratMulOneL_cong (sqrt2Term m))
    let eq2 : (ratOneT *ᵣ sqrt2Term m) ≅ ratDyadic (intOfNat prod) (d +ₙ m) :=
      binCong ratMul (Protop.Proof.sym (ratDyadicPow2_cong d)) (sqrt2TermAsDyadic m) ⟫
      ratDyadicMul_cong (intOfNat (natPow2T d)) (intOfNat (sqrt2Num m)) d m ⟫
      ratDyadicCong (intOfNatMul_cong (natPow2T d) (sqrt2Num m)) (Protop.Proof.refl _)
    eqTrans (entailsOfValid θ (eqOfProof (eq1 ⟫ eq2))) hL1
  predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym (sqrt2TermAsDyadic n)))
    (predEqCongL ratLeOp (eqSymm hEqL) (ratDyadic (intOfNat (sqrt2Num n)) n) hDy)

private theorem sqrt2TermMono_isPure {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    {hmn : θ ⊢ₜ (m ≤ₙ n)} (hh : hmn.isPure = Bool.true)
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2TermMono hmn).isPure = Bool.true := by
  have _ := hh; have _ := hm; have _ := hn
  have _ := @natAddSubOfLe_isPure; have _ := @isqrtSpec_isPure; have _ := @natMulLeMono_isPure
  have _ := @natLeRefl_isPure; have _ := @pow2Add_cong_isPure; have _ := @natPoly2_isPure
  have _ := @natPoly3_isPure; have _ := @natLeSqrtOfSqLe_isPure; have _ := @ratDyadicLeIff_isPure
  have _ := @intOfNatLeIff_isPure; have _ := @iffValidBwd_isPure; have _ := @ratDyadicPow2_cong_isPure
  have _ := @sqrt2TermAsDyadic_isPure; have _ := @ratDyadicMul_cong_isPure; have _ := @intOfNatMul_cong_isPure
  have _ := @ratDyadic_isPure; have _ := @ratDyadicCong_isPure; have _ := @predCong_isPure
  have _ := @predEqCongL_isPure; have _ := @sqrt2Num_isPure
  have _ := ratRingOps_isPure; have _ := @rMulOneL_cong_isPure
  have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratProj_isPure
  have _ := predRaw_isPure; have _ := ratLeOp_isPure; have _ := ratOneUniv_isPure; have _ := intOfNatMor_isPure
  prove_pure

private def sqrt2CauchyValid :
    Valid (isCauchyPred ∘ Mor.curry (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat)))) := Protop.Proof.delayFalse (fun () =>
  let f : (Ob.top ×ₜ Ob.nat) ⟶ ℚₜ := sqrt2Term Mor.snd
  let ctx := (Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat
  let m : ctx ⟶ Ob.nat := Mor.snd ∘ Mor.fst
  let n : ctx ⟶ Ob.nat := Mor.snd
  let θ := tt (Γ := ctx)
  let stepOrdered {C : Pred ctx} (a b : ctx ⟶ Ob.nat) (hab : C ⊢ₜ (a ≤ₙ b)) :
      C ⊢ₜ (ratAbsT (sqrt2Term a -ᵣ sqrt2Term b) ≤ᵣ (ratPow2InvT a +ᵣ ratPow2InvT b)) :=
    let hALeB := sqrt2TermMono hab
    let hA1 := ratLeTrans hALeB (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
      (ratAddLeMonoR (sqrt2Term b) (ratLeOfLt (ratAddPos (ratPow2InvPos C a) (ratPow2InvPos C b)))))
    let hBLtA1 : C ⊢ₜ ((sqrt2Term b *ᵣ sqrt2Term b) <ᵣ ((sqrt2Term a +ᵣ ratPow2InvT a) *ᵣ (sqrt2Term a +ᵣ ratPow2InvT a))) :=
      ratLtOfLeOfLt (sqrt2TermSqLe C b) (sqrt2TermSqLtSuc C a)
    let hBLt := ratLtOfSqLt (sqrt2TermNonneg C b)
      (ratLeTrans (sqrt2TermNonneg C a) (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
        (ratAddLeMonoR (sqrt2Term a) (ratLeOfLt (ratPow2InvPos C a))))) hBLtA1
    let hB1 : C ⊢ₜ (sqrt2Term b ≤ᵣ (sqrt2Term a +ᵣ (ratPow2InvT a +ᵣ ratPow2InvT b))) :=
      ratLeTrans (ratLeOfLt hBLt)
        (predCong
          (ratLeCong (ratAddZeroR_cong _)
            (ratPoly3 (sqrt2Term a) (ratPow2InvT a) (ratPow2InvT b)
              (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl))
          (ratAddLeMonoR (sqrt2Term a +ᵣ ratPow2InvT a) (ratLeOfLt (ratPow2InvPos C b))))
    iffValidBwd (ratAbsSubLeIff (sqrt2Term a) (sqrt2Term b) (ratPow2InvT a +ᵣ ratPow2InvT b))
      (andIntro hA1 hB1)
  let hPair : θ ⊢ₜ (ratAbsT (sqrt2Term m -ᵣ sqrt2Term n) ≤ᵣ (ratPow2InvT m +ᵣ ratPow2InvT n)) :=
    orElimCtx (entailsOfValid θ (natLeDecidable m n))
      (stepOrdered m n (andElim2 _ _))
      (let hNLeM := natLeOfLt (natNotLeToLt (andElim2 _ _))
       let hRes := stepOrdered n m hNLeM
       let eqAbs : ratAbsT (sqrt2Term n -ᵣ sqrt2Term m) ≅ ratAbsT (sqrt2Term m -ᵣ sqrt2Term n) :=
         Proof.compCongR ratAbs (ratPoly2 (sqrt2Term n) (sqrt2Term m)
           (.sub (.atom 0) (.atom 1)) (.neg (.sub (.atom 1) (.atom 0))) rfl) ⟫
         ratAbsNeg_cong (sqrt2Term m -ᵣ sqrt2Term n)
       predCong (ratLeCong eqAbs (ratAddComm_cong (ratPow2InvT n) (ratPow2InvT m))) hRes)
  let f1 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) m
  let f2 := f ∘ Mor.pair (Mor.fst ∘ Mor.fst) n
  let eqF1 : sqrt2Term m ≅ f1 :=
    Protop.Proof.sym (sqrt2TermSubst (Mor.pair (Mor.fst ∘ Mor.fst) m) Mor.snd ⟫
      sqrt2TermCong (Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) m))
  let eqF2 : sqrt2Term n ≅ f2 :=
    Protop.Proof.sym (sqrt2TermSubst (Mor.pair (Mor.fst ∘ Mor.fst) n) Mor.snd ⟫
      sqrt2TermCong (Protop.Proof.pair2 (Mor.fst ∘ Mor.fst) n))
  let hValid := validOfTtEntails (predCong
    (ratLeCong (Proof.compCongR ratAbs (binCong ratAdd eqF1 (Proof.compCongR ratNeg eqF2))) (Protop.Proof.refl _))
    hPair)
  cauchyLiftValid f hValid)
  (by dsimp only; exact cauchyLiftValid_extEq _ _)

private theorem sqrt2CauchyValid_isPure : sqrt2CauchyValid.isPure = Bool.true := by
  have _ := @sqrt2TermMono_isPure; have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @sqrt2TermSqLe_isPure; have _ := @sqrt2TermSqLtSuc_isPure
  have _ := @ratLtOfSqLt_isPure; have _ := @sqrt2TermNonneg_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @natLeDecidable_isPure; have _ := @natLeOfLt_isPure
  have _ := @natNotLeToLt_isPure; have _ := @ratAbsNeg_cong_isPure; have _ := @cauchyLiftValid_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rAddComm_cong_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := @validOfTtEntails_isPure; have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure
  have _ := sqrt2TermMor_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure
  prove_pure

def sqrt2Seq : Ob.top ⟶ CauchySeq :=
  cauchyLift (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) sqrt2CauchyValid

theorem sqrt2Seq_isPure : sqrt2Seq.isPure = Bool.true := by
  have _ := @cauchyLift_isPure; have _ := @sqrt2Term_isPure; have _ := sqrt2CauchyValid_isPure
  prove_pure

private def sqrt2SeqAt_cong {Γ : Ob} (g : Γ ⟶ Ob.top) (n : Γ ⟶ Ob.nat) :
    cauchyAt (sqrt2Seq ∘ g) n ≅ sqrt2Term n :=
  cauchyLiftAtComp (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) sqrt2CauchyValid g n ⟫
  sqrt2TermSubst (Mor.pair g n) Mor.snd ⟫
  sqrt2TermCong (Protop.Proof.pair2 g n)

private theorem sqrt2SeqAt_cong_isPure {Γ : Ob} {g : Γ ⟶ Ob.top} {n : Γ ⟶ Ob.nat}
    (hg : g.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2SeqAt_cong g n).isPure = Bool.true := by
  have _ := hg; have _ := hn
  have _ := @cauchyLiftAtComp_isPure; have _ := @sqrt2Term_isPure; have _ := sqrt2CauchyValid_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure
  prove_pure

def sqrt2C : Ob.top ⟶ ℝ_C := Mor.delayOther (fun () => realCProj ∘ sqrt2Seq)
  (Mor.comp_shape_other _ _ realCProj_shape)

theorem sqrt2C_isPure : sqrt2C.isPure = Bool.true := by
  have _ := realCProj_isPure; have _ := sqrt2Seq_isPure; prove_pure

def ratPow2InvHalfR_cong {Γ : Ob} (n : Nat) :
    (ratPow2InvT (Γ := Γ) (natNumT (n + 1)) +ᵣ ratPow2InvT (natNumT (n + 1))) ≅ ratPow2InvT (natNumT n) :=
  binCong ratAdd (Proof.compCongR ratPow2Inv (natNumSuc_cong n)) (Proof.compCongR ratPow2Inv (natNumSuc_cong n)) ⟫
  ratPow2InvHalf_cong (natNumT n)

theorem ratPow2InvHalfR_cong_isPure {Γ : Ob} {n : Nat} (hΓ : Γ.isPure = Bool.true) :
    (ratPow2InvHalfR_cong (Γ := Γ) n).isPure = Bool.true := by
  have _ := @natNumSuc_cong_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def ratHalfAddHalf_cong {Γ : Ob} :
    (ratPow2InvT (Γ := Γ) (natNumT 1) +ᵣ ratPow2InvT (natNumT 1)) ≅ ratOneT :=
  ratPow2InvHalfR_cong 0 ⟫ ratPow2InvZero_cong

theorem ratHalfAddHalf_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratHalfAddHalf_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := @ratPow2InvHalfR_cong_isPure; have _ := @ratPow2InvZero_cong_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def ratPow2InvTwoLtOneUniv :
    Valid (ratPow2InvT (Γ := Ob.top) (natNumT 2) <ᵣ ratPow2InvT (natNumT 1)) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := Ob.top)
    let hPos := ratPow2InvPos θ (natNumT 2)
    let hLt := ratLtOfLeOfLt
      (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratLeRefl θ (ratPow2InvT (natNumT 2) +ᵣ ratZeroT)))
      (predCong (ratLtCong (Protop.Proof.refl _) (ratPow2InvHalfR_cong 1)) (ratAddLtMonoR (ratPow2InvT (natNumT 2)) hPos))
    validOfTtEntails hLt)
  (by dsimp only [validOfTtEntails, ratLtOfLeOfLt]; exact validOfEntails_extEq_of_h _ _ (ratNotLeToLt_extEq _))

def ratPow2InvTwoLtOne {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (ratPow2InvT (natNumT 2) <ᵣ ratPow2InvT (natNumT 1)) :=
  let σ := Mor.bang Γ
  let eqSub : ((ratPow2InvT (Γ := Ob.top) (natNumT 2) <ᵣ ratPow2InvT (natNumT 1)) ∘ σ) ≅
      (ratPow2InvT (natNumT 2) <ᵣ ratPow2InvT (natNumT 1)) :=
    ratLtSubst σ _ _ ⟫ ratLtCong
      (ratPow2InvSubst σ (natNumT 2) ⟫ ratPow2InvCong (natNumSubst 2 σ))
      (ratPow2InvSubst σ (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 σ))
  entailsOfValid θ (validCong eqSub (validSubst σ ratPow2InvTwoLtOneUniv))

private def ratEighthLtQuarterUniv :
    Valid (ratPow2InvT (Γ := Ob.top) (natNumT 3) <ᵣ ratPow2InvT (natNumT 2)) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := Ob.top)
    validOfTtEntails
      (predCong (ratLtCong (ratAddZeroR_cong _) (ratPow2InvHalfR_cong 2))
        (ratAddLtMonoR (ratPow2InvT (natNumT 3)) (ratPow2InvPos θ (natNumT 3)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (predCong_extEq _ _ (ratAddLtMonoR_extEq _ _)))

def ratEighthLtQuarter {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (ratPow2InvT (natNumT 3) <ᵣ ratPow2InvT (natNumT 2)) :=
  let σ := Mor.bang Γ
  let eqSub : ((ratPow2InvT (Γ := Ob.top) (natNumT 3) <ᵣ ratPow2InvT (natNumT 2)) ∘ σ) ≅
      (ratPow2InvT (natNumT 3) <ᵣ ratPow2InvT (natNumT 2)) :=
    ratLtSubst σ _ _ ⟫ ratLtCong
      (ratPow2InvSubst σ (natNumT 3) ⟫ ratPow2InvCong (natNumSubst 3 σ))
      (ratPow2InvSubst σ (natNumT 2) ⟫ ratPow2InvCong (natNumSubst 2 σ))
  entailsOfValid θ (validCong eqSub (validSubst σ ratEighthLtQuarterUniv))

private def ratEighthLtHalfUniv :
    Valid (ratPow2InvT (Γ := Ob.top) (natNumT 3) <ᵣ ratPow2InvT (natNumT 1)) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := Ob.top)
    validOfTtEntails (ratLtTrans (ratEighthLtQuarter θ) (ratPow2InvTwoLtOne θ)))
  (by dsimp only [validOfTtEntails, ratLtTrans, ratLtOfLeOfLt]; exact validOfEntails_extEq_of_h _ _ (ratNotLeToLt_extEq _))

def ratEighthLtHalf {Γ : Ob} (θ : Pred Γ) :
    θ ⊢ₜ (ratPow2InvT (natNumT 3) <ᵣ ratPow2InvT (natNumT 1)) :=
  let σ := Mor.bang Γ
  let eqSub : ((ratPow2InvT (Γ := Ob.top) (natNumT 3) <ᵣ ratPow2InvT (natNumT 1)) ∘ σ) ≅
      (ratPow2InvT (natNumT 3) <ᵣ ratPow2InvT (natNumT 1)) :=
    ratLtSubst σ _ _ ⟫ ratLtCong
      (ratPow2InvSubst σ (natNumT 3) ⟫ ratPow2InvCong (natNumSubst 3 σ))
      (ratPow2InvSubst σ (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 σ))
  entailsOfValid θ (validCong eqSub (validSubst σ ratEighthLtHalfUniv))

private theorem ratPow2InvTwoLtOneUniv_isPure : ratPow2InvTwoLtOneUniv.isPure = Bool.true := by
  have _ := @ratPow2InvPos_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratPow2InvHalfR_cong_isPure
  have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratPow2InvTwoLtOne_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (ratPow2InvTwoLtOne θ).isPure = Bool.true := by
  have _ := ratPow2InvTwoLtOneUniv_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @natNumSubst_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

private theorem ratEighthLtQuarterUniv_isPure : ratEighthLtQuarterUniv.isPure = Bool.true := by
  have _ := @ratAddLtMonoR_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvHalfR_cong_isPure
  have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem ratEighthLtQuarter_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (ratEighthLtQuarter θ).isPure = Bool.true := by
  have _ := ratEighthLtQuarterUniv_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @natNumSubst_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

private theorem ratEighthLtHalfUniv_isPure : ratEighthLtHalfUniv.isPure = Bool.true := by
  have _ := @ratLtTrans_isPure; have _ := @ratEighthLtQuarter_isPure; have _ := @ratPow2InvTwoLtOne_isPure
  have _ := @validOfTtEntails_isPure
  prove_pure

theorem ratEighthLtHalf_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (ratEighthLtHalf θ).isPure = Bool.true := by
  have _ := ratEighthLtHalfUniv_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @natNumSubst_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

def sqrt2C_sq : (sqrt2C *c sqrt2C) ≅ realCOfNat (natNumT 2) := Protop.Proof.delayFalse (fun () =>
  let s0 := sqrt2Seq
  let ms := realCMulSeq ∘ Mor.pair s0 s0
  let t0 := realCOfRatSeqMor ∘ ratOfNat (natNumT 2)
  let ctx := Ob.top ×ₜ Ob.nat
  let θ := tt (Γ := ctx)
  let s := s0 ∘ (Mor.fst : ctx ⟶ Ob.top)
  let j : ctx ⟶ Ob.nat := Mor.snd
  let sh := mulShift s s
  let m := j +ₙ sh
  let B := cauchyBound s +ₙ cauchyBound s
  let h3LeExp : θ ⊢ₜ (natNumT 3 ≤ₙ expBoundT B) :=
    let h3LeCB : θ ⊢ₜ (natNumT 3 ≤ₙ cauchyBound s) :=
      predCong (natLeCong (addZeroL_cong _) (Protop.Proof.refl _))
        (natAddLeMono (natZeroLe θ (ratFloorNatT (ratAbsT (cauchyAt s natZeroT)))) (natLeRefl θ (natNumT 3)))
    let h6LeB : θ ⊢ₜ (natNumT 6 ≤ₙ B) :=
      predCong (natLeCong (natNumAdd_cong 3 3) (Protop.Proof.refl _))
        (natAddLeMono h3LeCB h3LeCB)
    let h7LeB1 : θ ⊢ₜ (natNumT 7 ≤ₙ natSucT B) :=
      predCong (natLeCong (natNumAdd_cong 6 1)
        (natPoly1 B (.add (.atom 0) (.num 1)) (.suc (.atom 0))))
        (natAddLeMono h6LeB (natLeRefl θ (natNumT 1)))
    predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 2)) (Protop.Proof.refl (expBoundT B)))
      (natNotLeToLt
        (notIntro
          (let ant := θ ∧ₜ (expBoundT B ≤ₙ natNumT 2)
           let hPowLe : ant ⊢ₜ (natPow2T (expBoundT B) ≤ₙ natPow2T (natNumT 2)) :=
             pow2Mono (andElim2 _ _)
           let eqP2 : natPow2T (natNumT (Γ := ctx) 2) ≅ natNumT 4 := natNumPow2_cong 2
           let h7Le4 : ant ⊢ₜ (natNumT 7 ≤ₙ natNumT 4) :=
             natLeTrans (entailsTrans (andElim1 _ _) h7LeB1)
               (natLeTrans (expBoundSpec ant B) (predCong (natLeCong (Protop.Proof.refl _) eqP2) hPowLe))
           natNumLeFalse 7 4 (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_add_one 4))) h7Le4)))
  let h4LeSh : θ ⊢ₜ (natNumT 4 ≤ₙ sh) :=
    predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 3)) (Protop.Proof.refl sh))
      (eqTrans (entailsOfValid θ (eqOfProof (monusSucSuc_cong (natNumT 3) (expBoundT B)))) h3LeExp)
  let h3JLeM : θ ⊢ₜ ((natNumT 3 +ₙ j) ≤ₙ m) :=
    natLeTrans (natAddLeMono (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSuc_cong 3)))
      (natLeOfLt (natLtSelfSuc θ (natNumT 3)))) (natLeRefl θ j))
      (predCong (natLeCong (Protop.Proof.refl _) (addComm_cong sh j)) (natAddLeMono h4LeSh (natLeRefl θ j)))
  let a := sqrt2Term m
  let e := ratPow2InvT m
  let hSqLe := sqrt2TermSqLe θ m
  let hSqLtSuc := sqrt2TermSqLtSuc θ m
  let hUpper : θ ⊢ₜ ((a *ᵣ a) ≤ᵣ (ratOfNat (natNumT 2) +ᵣ (ratPow2InvT j +ᵣ ratPow2InvT j))) :=
    ratLeTrans hSqLe (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
      (ratAddLeMonoR (ratOfNat (natNumT 2)) (ratLeOfLt (ratAddPos (ratPow2InvPos θ j) (ratPow2InvPos θ j)))))
  let hLower : θ ⊢ₜ (ratOfNat (natNumT 2) ≤ᵣ ((a *ᵣ a) +ᵣ (ratPow2InvT j +ᵣ ratPow2InvT j))) :=
    let hALt2 := sqrt2TermLtTwo θ m
    let hA2Le4 : θ ⊢ₜ ((a +ᵣ a) ≤ᵣ ratOfNat (natNumT 4)) :=
      ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _) (ratOfNatAdd_cong (natNumT 2) (natNumT 2) ⟫
        Proof.compCongR ratOfNatMor (natNumAdd_cong 2 2)))
        (ratAddLtMono hALt2 (ratLeOfLt hALt2)))
    let hTerm1 : θ ⊢ₜ (((a +ᵣ a) *ᵣ e) ≤ᵣ (ratOfNat (natNumT 4) *ᵣ e)) :=
      ratMulLeMonoR hA2Le4 (ratLeOfLt (ratPow2InvPos θ m))
    let hTerm2 : θ ⊢ₜ ((e *ᵣ e) ≤ᵣ (ratOneT *ᵣ e)) :=
      ratMulLeMonoR (ratPow2InvLeOne θ m) (ratLeOfLt (ratPow2InvPos θ m))
    let hSum5 : θ ⊢ₜ ((((a +ᵣ a) *ᵣ e) +ᵣ (e *ᵣ e)) ≤ᵣ (ratOfNat (natNumT 5) *ᵣ e)) :=
      let eqR5 : ((ratOfNat (natNumT 4) *ᵣ e) +ᵣ (ratOneT *ᵣ e)) ≅ (ratOfNat (natNumT 5) *ᵣ e) :=
        ratPoly3 (ratOfNat (natNumT 4)) ratOneT e
          (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
          (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
        binCong ratMul (binCong ratAdd (Protop.Proof.refl _) ratOne_eq_ratOfNatOne ⟫
          ratOfNatAdd_cong (natNumT 4) (natNumT 1) ⟫
          Proof.compCongR ratOfNatMor (natNumAdd_cong 4 1))
          (Protop.Proof.refl e)
      predCong (ratLeCong (Protop.Proof.refl _) eqR5) (ratAddLeMono hTerm1 hTerm2)
    let h5Le8 : θ ⊢ₜ (ratOfNat (natNumT 5) ≤ᵣ ratOfNat (natNumT 8)) :=
      iffValidBwd (ratOfNatLeIff (natNumT 5) (natNumT 8)) (natNumLeAdd θ 5 3)
    let h8LePow : θ ⊢ₜ ((ratOfNat (natNumT 8) *ᵣ e) ≤ᵣ ratPow2InvT j) :=
      let eq8P : ratOfNat (natNumT (Γ := ctx) 8) ≅ ratOfNat (natPow2T (natNumT 3)) :=
        Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumPow2_cong 3))
      let hMono := ratMulLeMonoL (ratOfNat (natNumT 8)) (ratOfNatNonneg θ (natNumT 8)) (ratPow2InvAnti h3JLeM)
      let eqPowJ : (ratOfNat (natNumT 8) *ᵣ ratPow2InvT (natNumT 3 +ₙ j)) ≅ ratPow2InvT j :=
        binCong ratMul eq8P (Protop.Proof.sym (ratPow2InvAdd_cong (natNumT 3) j)) ⟫
        ratPoly3 (ratOfNat (natPow2T (natNumT 3))) (ratPow2InvT (natNumT 3)) (ratPow2InvT j)
          (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
          (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
        binCong ratMul (ratMulComm_cong (ratOfNat (natPow2T (natNumT 3))) (ratPow2InvT (natNumT 3)) ⟫
          ratPow2InvMulPow2_cong (natNumT 3)) (Protop.Proof.refl (ratPow2InvT j)) ⟫
        ratMulOneL_cong (ratPow2InvT j)
      predCong (ratLeCong (Protop.Proof.refl _) eqPowJ) hMono
    let hRemLeJ : θ ⊢ₜ ((((a +ᵣ a) *ᵣ e) +ᵣ (e *ᵣ e)) ≤ᵣ ratPow2InvT j) :=
      ratLeTrans hSum5 (ratLeTrans (ratMulLeMonoR h5Le8 (ratLeOfLt (ratPow2InvPos θ m))) h8LePow)
    let eqExp : ((a +ᵣ e) *ᵣ (a +ᵣ e)) ≅ ((a *ᵣ a) +ᵣ (((a +ᵣ a) *ᵣ e) +ᵣ (e *ᵣ e))) :=
      ratPoly2 a e (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
        (.add (.mul (.atom 0) (.atom 0)) (.add (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) (.mul (.atom 1) (.atom 1)))) rfl
    let hStrictJ : θ ⊢ₜ (ratOfNat (natNumT 2) <ᵣ ((a *ᵣ a) +ᵣ ratPow2InvT j)) :=
      ratLtOfLtOfLe (predCong (ratLtCong (Protop.Proof.refl _) eqExp) hSqLtSuc)
        (ratAddLeMonoR (a *ᵣ a) hRemLeJ)
    ratLeTrans (ratLeOfLt hStrictJ)
      (ratAddLeMonoR (a *ᵣ a) (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
        (ratAddLeMonoR (ratPow2InvT j) (ratLeOfLt (ratPow2InvPos θ j)))))
  let hAbs := iffValidBwd (ratAbsSubLeIff (a *ᵣ a) (ratOfNat (natNumT 2)) (ratPow2InvT j +ᵣ ratPow2InvT j))
    (andIntro hUpper hLower)
  let eqAtL : cauchyAt (ms ∘ Mor.fst) j ≅ (a *ᵣ a) :=
    cauchyAtCong (Protop.Proof.ass realCMulSeq (Mor.pair s0 s0) Mor.fst ⟫
      Proof.compCongR realCMulSeq (Protop.Proof.pairComp s0 s0 Mor.fst)) (Protop.Proof.refl j) ⟫
    realCMulEval s s j ⟫
    binCong ratMul (sqrt2SeqAt_cong (Mor.fst : ctx ⟶ Ob.top) m) (sqrt2SeqAt_cong (Mor.fst : ctx ⟶ Ob.top) m)
  let eqAtR : cauchyAt (t0 ∘ Mor.fst) j ≅ ratOfNat (natNumT 2) :=
    cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (ratOfNat (natNumT 2)) Mor.fst ⟫
      Proof.compCongR realCOfRatSeqMor (Protop.Proof.ass ratOfNatMor (natNumT (Γ := Ob.top) 2) (Mor.fst : ctx ⟶ Ob.top) ⟫
        Proof.compCongR ratOfNatMor (natNumSubst 2 (Mor.fst : ctx ⟶ Ob.top))))
      (Protop.Proof.refl j) ⟫
    realCOfRatSeqAt_cong (ratOfNat (natNumT 2)) j
  let hRel := cauchyRelIntro (entailsCong (Protop.Proof.sym (ttSubst (Mor.fst : ctx ⟶ Ob.top)))
    (ratLeCong (Proof.compCongR ratAbs (binCong ratAdd (Protop.Proof.sym eqAtL)
      (Proof.compCongR ratNeg (Protop.Proof.sym eqAtR)))) (Protop.Proof.refl _)) hAbs)
  let hEq : Valid ((realCProj ∘ ms) =ₜ (realCProj ∘ t0)) := validOfTtEntails (realCSound hRel)
  realCMulProj_cong s0 s0 ⟫ proofOfEq hEq ⟫
    Protop.Proof.sym (realCOfRatAsProj (ratOfNat (natNumT 2))) ⟫
    Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2)))
  (by dsimp only; exact Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_left _ _ rfl (proofOfEq_extEq _ rfl)))

theorem sqrt2C_sq_isPure : sqrt2C_sq.isPure = Bool.true := by
  have _ := sqrt2Seq_isPure; have _ := @sqrt2SeqAt_cong_isPure
  have _ := realCMulSeq_isPure; have _ := @realCMulEval_isPure; have _ := @realCMulProj_cong_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := realCProj_isPure; have _ := @cauchyBound_isPure; have _ := @mulShift_isPure
  have _ := @cauchyRelIntro_isPure; have _ := @realCSound_isPure
  have _ := @sqrt2TermSqLe_isPure; have _ := @sqrt2TermSqLtSuc_isPure; have _ := @sqrt2TermLtTwo_isPure
  have _ := @natNumSuc_cong_isPure; have _ := @natNumAdd_cong_isPure; have _ := @natNumLeAdd_isPure
  have _ := @natNumPow2_cong_isPure; have _ := @natNumLeFalse_isPure; have _ := @natNumSubst_isPure
  have _ := @pow2Mono_isPure; have _ := @expBoundSpec_isPure
  have _ := @natZeroLe_isPure; have _ := @natLeRefl_isPure; have _ := @natAddLeMono_isPure
  have _ := @natLeTrans_isPure; have _ := @natNotLeToLt_isPure; have _ := @natLeOfLt_isPure
  have _ := @natLtSelfSuc_isPure; have _ := @natPoly1_isPure; have _ := @monusSucSuc_cong_isPure
  have _ := @ttSubst_isPure
  have _ := @addZeroL_cong_isPure; have _ := @addComm_cong_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratAddLtMono_isPure; have _ := @ratMulLeMonoL_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratAddPos_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @ratOfNatAdd_cong_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @ratOfNatNonneg_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := @predCong_isPure; have _ := @natLeCong_isPure; have _ := @cauchyAtCong_isPure
  have _ := @validOfTtEntails_isPure; have _ := @proofOfEq_isPure
  have _ := expBound_isPure; have _ := pow2_isPure; have _ := ratFloorNat_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratOfIntMor_isPure
  have _ := intOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCMul_isPure
  prove_pure

-- `awayFromGrid`, `floorAwayFromGrid`, `sqrt2C_scale_awayFromGrid`

def awayFromGrid {Γ : Ob} (x : Γ ⟶ ℝ_C) : Pred Γ :=
  forallₜ (((x ∘ Mor.fst) <c realCOfNat Mor.snd) ∨ₜ (realCOfNat Mor.snd <c (x ∘ Mor.fst)))

def awayFromGridSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_C) :
    (awayFromGrid x ∘ σ) ≅ awayFromGrid (x ∘ σ) :=
  forallSubst σ _ ⟫
  forallCong
    (orSubst (σ ×ₘ Mor.id) _ _ ⟫
     orCong
       (realCLtSubst (σ ×ₘ Mor.id) _ _ ⟫
        realCLtCong
          (Protop.Proof.ass x Mor.fst (σ ×ₘ Mor.id) ⟫ Proof.compCongR x (Proof.fstProdMap σ Mor.id) ⟫
            Protop.Proof.sym (Protop.Proof.ass x σ Mor.fst))
          (realCOfNatSubst (σ ×ₘ Mor.id) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
       (realCLtSubst (σ ×ₘ Mor.id) _ _ ⟫
        realCLtCong
          (realCOfNatSubst (σ ×ₘ Mor.id) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
          (Protop.Proof.ass x Mor.fst (σ ×ₘ Mor.id) ⟫ Proof.compCongR x (Proof.fstProdMap σ Mor.id) ⟫
            Protop.Proof.sym (Protop.Proof.ass x σ Mor.fst))))

def awayFromGridCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} (hx : x₁ ≅ x₂) :
    awayFromGrid x₁ ≅ awayFromGrid x₂ :=
  forallCong (orCong (realCLtCong (Proof.compCongL hx Mor.fst) (Protop.Proof.refl _))
    (realCLtCong (Protop.Proof.refl _) (Proof.compCongL hx Mor.fst)))

theorem awayFromGrid_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (awayFromGrid x).isPure = Bool.true := by
  have _ := realCLtOp_isPure; have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  prove_pure

theorem awayFromGridSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_C}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (awayFromGridSubst σ x).isPure = Bool.true := by
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := realCLtOp_isPure; have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  prove_pure

theorem awayFromGridCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {hx : x₁ ≅ x₂}
    (hhx : hx.isPure = Bool.true) :
    (awayFromGridCong hx).isPure = Bool.true := by
  have _ := @realCLtCong_isPure; have _ := realCLtOp_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  prove_pure

private def awayFromGridElim {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ awayFromGrid x) (m : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((x <c realCOfNat m) ∨ₜ (realCOfNat m <c x)) :=
  let eqP : ((((x ∘ Mor.fst) <c realCOfNat Mor.snd) ∨ₜ (realCOfNat Mor.snd <c (x ∘ Mor.fst))) ∘ Mor.pair Mor.id m) ≅
      ((x <c realCOfNat m) ∨ₜ (realCOfNat m <c x)) :=
    orSubst (Mor.pair Mor.id m) _ _ ⟫
    orCong
      (realCLtSubst (Mor.pair Mor.id m) _ _ ⟫
       realCLtCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId x)
         (realCOfNatSubst (Mor.pair Mor.id m) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 Mor.id m)))
      (realCLtSubst (Mor.pair Mor.id m) _ _ ⟫
       realCLtCong
         (realCOfNatSubst (Mor.pair Mor.id m) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 Mor.id m))
         (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId x))
  entailsCong (Protop.Proof.refl θ) eqP (forallElim h m)

private theorem awayFromGridElim_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ awayFromGrid x} {m : Γ ⟶ Ob.nat}
    (hh : h.isPure = Bool.true) (hm : m.isPure = Bool.true) :
    (awayFromGridElim h m).isPure = Bool.true := by
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := realCLtOp_isPure; have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  prove_pure

private def awayFromGridDom : Pred ℝ_C := Mor.delayOther (fun () =>
  (realCOfNat natZeroT ≤c Mor.id) ∧ₜ awayFromGrid Mor.id)
  (by dsimp only [Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private theorem awayFromGridDom_isPure : awayFromGridDom.isPure = Bool.true := by
  have _ := realCLeOp_isPure; have _ := realCOfNatMor_isPure; have _ := realCOb_isPure
  have _ := @awayFromGrid_isPure
  prove_pure

private def floorAwayInterval {Γ : Ob} (x : Γ ⟶ ℝ_C) (n : Γ ⟶ Ob.nat) : Pred Γ :=
  (realCOfNat n <c x) ∧ₜ (x <c realCOfNat (natSucT n))

private theorem floorAwayInterval_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (floorAwayInterval x n).isPure = Bool.true := by
  have _ := realCLtOp_isPure; have _ := realCOfNatMor_isPure
  prove_pure

private def cauchyAtRadiusUpperUniv :
    Valid ((realCProj ∘ Mor.fst) ≤c realCOfRat (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd +ᵣ ratPow2InvT Mor.snd)) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := CauchySeq ×ₜ Ob.nat)
    let s : (CauchySeq ×ₜ Ob.nat) ⟶ CauchySeq := Mor.fst
    let k : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let t := realCOfRatSeqMor ∘ (cauchyAt s k +ᵣ ratPow2InvT k)
    let θ1 := θ ∘ Mor.fst (Y := Ob.nat)
    let j := Mor.snd (X := CauchySeq ×ₜ Ob.nat) (Y := Ob.nat)
    let s1 := s ∘ Mor.fst (Y := Ob.nat)
    let k1 := k ∘ Mor.fst (Y := Ob.nat)
    let hMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ1 s1 j k1))
    let hUp : θ1 ⊢ₜ (cauchyAt s1 j ≤ᵣ
        (((cauchyAt s k +ᵣ ratPow2InvT k) ∘ Mor.fst) +ᵣ (ratPow2InvT j +ᵣ ratPow2InvT j))) :=
      let hAddJ := ratAddLeMonoR (ratPow2InvT j +ᵣ ratPow2InvT k1) (ratLeOfLt (ratPow2InvPos θ1 j))
      let pStep := ratLeTrans hMod (ratAddLeMonoR (cauchyAt s1 k1)
        (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) hAddJ))
      let eqR : (cauchyAt s1 k1 +ᵣ ((ratPow2InvT j +ᵣ ratPow2InvT k1) +ᵣ ratPow2InvT j)) ≅
          (((cauchyAt s k +ᵣ ratPow2InvT k) ∘ Mor.fst) +ᵣ (ratPow2InvT j +ᵣ ratPow2InvT j)) :=
        ratPoly3 (cauchyAt s1 k1) (ratPow2InvT j) (ratPow2InvT k1)
          (.add (.atom 0) (.add (.add (.atom 1) (.atom 2)) (.atom 1)))
          (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 1))) rfl ⟫
        binCong ratAdd
          (binCong ratAdd (Protop.Proof.sym (cauchyAtSubst Mor.fst s k)) (Protop.Proof.sym (ratPow2InvSubst Mor.fst k)) ⟫
           Protop.Proof.sym (binComp ratAdd Mor.fst (cauchyAt s k) (ratPow2InvT k)))
          (Protop.Proof.refl (ratPow2InvT j +ᵣ ratPow2InvT j))
      predCong (ratLeCong (Protop.Proof.refl _) eqR) pStep
    let hRaw := cauchyLeRelIntro (predCong (ratLeCong (Protop.Proof.refl _)
      (binCong ratAdd (Protop.Proof.sym (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (cauchyAt s k +ᵣ ratPow2InvT k) Mor.fst)
        (Protop.Proof.refl j) ⟫ realCOfRatSeqAt_cong _ j)) (Protop.Proof.refl _))) hUp)
    validOfTtEntails (entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realCLeCong (Protop.Proof.refl _) (realCOfRatAsProj _) ⟫ realCLeProj_cong s t)) hRaw))
  (by
    dsimp only [validOfTtEntails, cauchyLeRelIntro]
    exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _))))

def cauchyAtRadiusUpper {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((realCProj ∘ s) ≤c realCOfRat (cauchyAt s k +ᵣ ratPow2InvT k)) :=
  let σ : Γ ⟶ (CauchySeq ×ₜ Ob.nat) := Mor.pair s k
  let eqSub : (((realCProj ∘ Mor.fst) ≤c realCOfRat (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd +ᵣ ratPow2InvT Mor.snd)) ∘ σ) ≅
      ((realCProj ∘ s) ≤c realCOfRat (cauchyAt s k +ᵣ ratPow2InvT k)) :=
    realCLeSubst σ _ _ ⟫ realCLeCong
      (Protop.Proof.ass realCProj Mor.fst σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 s k))
      (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor
        (binComp ratAdd σ _ _ ⟫ binCong ratAdd
          (cauchyAtSubst σ Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 s k) (Protop.Proof.pair2 s k))
          (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 s k))))
  entailsOfValid θ (validCong eqSub (validSubst σ cauchyAtRadiusUpperUniv))

private def cauchyAtRadiusLowerUniv :
    Valid (realCOfRat (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd -ᵣ ratPow2InvT Mor.snd) ≤c (realCProj ∘ Mor.fst)) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := CauchySeq ×ₜ Ob.nat)
    let s : (CauchySeq ×ₜ Ob.nat) ⟶ CauchySeq := Mor.fst
    let k : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let t := realCOfRatSeqMor ∘ (cauchyAt s k -ᵣ ratPow2InvT k)
    let θ1 := θ ∘ Mor.fst (Y := Ob.nat)
    let j := Mor.snd (X := CauchySeq ×ₜ Ob.nat) (Y := Ob.nat)
    let s1 := s ∘ Mor.fst (Y := Ob.nat)
    let k1 := k ∘ Mor.fst (Y := Ob.nat)
    let hMod2 := andElim2Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus θ1 s1 j k1))
    let hSub := ratAddLeMonoL hMod2 (ratNegT (ratPow2InvT k1))
    let hShift : θ1 ⊢ₜ (((cauchyAt s k -ᵣ ratPow2InvT k) ∘ Mor.fst) ≤ᵣ (cauchyAt s1 j +ᵣ ratPow2InvT j)) :=
      predCong (ratLeCong
        (binCong ratAdd (Protop.Proof.sym (cauchyAtSubst Mor.fst s k))
          (Proof.compCongR ratNeg (Protop.Proof.sym (ratPow2InvSubst Mor.fst k)) ⟫
           Protop.Proof.sym (Protop.Proof.ass ratNeg (ratPow2InvT k) Mor.fst)) ⟫
         Protop.Proof.sym (binComp ratAdd Mor.fst (cauchyAt s k) (ratNegT (ratPow2InvT k))))
        (ratPoly3 (cauchyAt s1 j) (ratPow2InvT j) (ratPow2InvT k1)
          (.sub (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 2))
          (.add (.atom 0) (.atom 1)) rfl)) hSub
    let hPad := ratLeTrans hShift
      (ratAddLeMonoR (cauchyAt s1 j) (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
        (ratAddLeMonoR (ratPow2InvT j) (ratLeOfLt (ratPow2InvPos θ1 j)))))
    let hLow : θ1 ⊢ₜ (cauchyAt (t ∘ Mor.fst) j ≤ᵣ (cauchyAt s1 j +ᵣ (ratPow2InvT j +ᵣ ratPow2InvT j))) :=
      predCong (ratLeCong (Protop.Proof.sym (cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (cauchyAt s k -ᵣ ratPow2InvT k) Mor.fst)
        (Protop.Proof.refl j) ⟫ realCOfRatSeqAt_cong _ j))
        (ratPoly2 (cauchyAt s1 j) (ratPow2InvT j)
          (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl)) hPad
    let hRaw := cauchyLeRelIntro hLow
    validOfTtEntails (entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realCLeCong (realCOfRatAsProj _) (Protop.Proof.refl _) ⟫ realCLeProj_cong t s)) hRaw))
  (by
    dsimp only [validOfTtEntails, cauchyLeRelIntro]
    exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _))))

def cauchyAtRadiusLower {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchySeq) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCOfRat (cauchyAt s k -ᵣ ratPow2InvT k) ≤c (realCProj ∘ s)) :=
  let σ : Γ ⟶ (CauchySeq ×ₜ Ob.nat) := Mor.pair s k
  let eqSub : ((realCOfRat (cauchyAt (Mor.fst (X := CauchySeq) (Y := Ob.nat)) Mor.snd -ᵣ ratPow2InvT Mor.snd) ≤c (realCProj ∘ Mor.fst)) ∘ σ) ≅
      (realCOfRat (cauchyAt s k -ᵣ ratPow2InvT k) ≤c (realCProj ∘ s)) :=
    realCLeSubst σ _ _ ⟫ realCLeCong
      (realCOfRatSubst σ _ ⟫ Proof.compCongR realCOfRatMor
        (binComp ratAdd σ _ _ ⟫ binCong ratAdd
          (cauchyAtSubst σ Mor.fst Mor.snd ⟫ cauchyAtCong (Protop.Proof.pair1 s k) (Protop.Proof.pair2 s k))
          (Protop.Proof.ass ratNeg (ratPow2InvT Mor.snd) σ ⟫ Proof.compCongR ratNeg (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 s k)))))
      (Protop.Proof.ass realCProj Mor.fst σ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 s k))
  entailsOfValid θ (validCong eqSub (validSubst σ cauchyAtRadiusLowerUniv))

private theorem cauchyAtRadiusUpperUniv_isPure : cauchyAtRadiusUpperUniv.isPure = Bool.true := by
  have _ := @cauchyModulus_isPure; have _ := @iffValidFwd_isPure; have _ := @ratAbsSubLeIff_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @realCLeProj_cong_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @cauchyAtCong_isPure; have _ := @cauchyAtSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := ratRingOps_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @ratPoly3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := realCProj_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  have _ := ratLeOp_isPure; have _ := realCLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem cauchyAtRadiusUpper_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {k : Γ ⟶ Ob.nat}
    (hhθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (cauchyAtRadiusUpper θ s k).isPure = Bool.true := by
  have _ := cauchyAtRadiusUpperUniv_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := realCProj_isPure; have _ := realCOfRatMor_isPure; have _ := cauchyInc_isPure; have _ := cauchySeq_isPure
  have _ := ratAdd_isPure; have _ := ratPow2Inv_isPure; have _ := realCLeOp_isPure
  prove_pure

private theorem cauchyAtRadiusLowerUniv_isPure : cauchyAtRadiusLowerUniv.isPure = Bool.true := by
  have _ := @cauchyModulus_isPure; have _ := @iffValidFwd_isPure; have _ := @ratAbsSubLeIff_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure; have _ := @cauchyLeRelIntro_isPure
  have _ := @realCLeProj_cong_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @cauchyAtCong_isPure; have _ := @cauchyAtSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @predCong_isPure; have _ := @validOfTtEntails_isPure; have _ := ratRingOps_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := cauchySeq_isPure; have _ := cauchyInc_isPure; have _ := realCProj_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := realCLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

theorem cauchyAtRadiusLower_isPure {Γ : Ob} {θ : Pred Γ} {s : Γ ⟶ CauchySeq} {k : Γ ⟶ Ob.nat}
    (hhθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (cauchyAtRadiusLower θ s k).isPure = Bool.true := by
  have _ := cauchyAtRadiusLowerUniv_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := realCProj_isPure; have _ := realCOfRatMor_isPure; have _ := cauchyInc_isPure; have _ := cauchySeq_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure; have _ := realCLeOp_isPure
  prove_pure

private def floorAwayFromGridDomEx :
    Valid (awayFromGridDom ⇒ₜ existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let stepSeq : Valid ((awayFromGridDom ⇒ₜ
      existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd)) ∘ realCProj) :=
    let s := Mor.id (X := CauchySeq)
    let x := realCProj
    let θ : Pred CauchySeq := awayFromGridDom ∘ realCProj
    let hBoth := entailsCong (Protop.Proof.refl θ) (andSubst realCProj _ _) (entailsRefl θ)
    let hNN : θ ⊢ₜ (realCOfNat natZeroT ≤c x) :=
      entailsCong (Protop.Proof.refl θ)
        (realCLeSubst realCProj (realCOfNat natZeroT) Mor.id ⟫
         realCLeCong (realCOfNatSubst realCProj natZeroT ⟫ Proof.compCongR realCOfNatMor (natZeroSubst realCProj))
           (Protop.Proof.leftId realCProj))
        (andElim1Ctx hBoth)
    let hAway : θ ⊢ₜ awayFromGrid x :=
      entailsCong (Protop.Proof.refl θ)
        (awayFromGridSubst realCProj Mor.id ⟫ awayFromGridCong (Protop.Proof.leftId realCProj))
        (andElim2Ctx hBoth)
    let q := cauchyAt s (natNumT 3)
    let hHalf := ratPow2InvT (natNumT 1)
    let hEighth := ratPow2InvT (natNumT 3)
    let hQNonneg : θ ⊢ₜ (ratZeroT ≤ᵣ (q +ᵣ hHalf)) :=
      let hLeRaw := predCong (realCLeCong
        (Protop.Proof.ass realCOfRatMor ratOfNatMor natZeroT ⟫ realCOfRatAsProj (ratOfNat natZeroT))
        (Protop.Proof.sym (Protop.Proof.rightId realCProj)) ⟫
        realCLeProj_cong (realCOfRatSeqMor ∘ ratOfNat natZeroT) s) hNN
      let hAt3 := predCong (ratLeCong (realCOfRatSeqAt_cong (ratOfNat natZeroT) (natNumT 3) ⟫
        Protop.Proof.sym ratZero_eq_ratOfNatZero) (Protop.Proof.refl _))
        (cauchyLeRelElim hLeRaw (natNumT 3))
      let hE2LtHalf : θ ⊢ₜ ((hEighth +ᵣ hEighth) ≤ᵣ hHalf) :=
        predCong (ratLeCong (Protop.Proof.sym (ratPow2InvHalfR_cong 2)) (Protop.Proof.refl _))
          (ratLeOfLt (ratPow2InvTwoLtOne θ))
      ratLeTrans hAt3 (ratAddLeMonoR q hE2LtHalf)
    let hSp := ratFloorNatSpec hQNonneg
    let n := ratFloorNatT (q +ᵣ hHalf)
    let hLo : θ ⊢ₜ (realCOfRat (q -ᵣ hEighth) ≤c x) :=
      entailsCong (Protop.Proof.refl θ) (realCLeCong (Protop.Proof.refl _) (Protop.Proof.rightId realCProj))
        (cauchyAtRadiusLower θ s (natNumT 3))
    let hUp : θ ⊢ₜ (x ≤c realCOfRat (q +ᵣ hEighth)) :=
      entailsCong (Protop.Proof.refl θ) (realCLeCong (Protop.Proof.rightId realCProj) (Protop.Proof.refl _))
        (cauchyAtRadiusUpper θ s (natNumT 3))
    let hXLtSuc : θ ⊢ₜ (x <c realCOfNat (natSucT n)) :=
      let hQE1 := ratLtTrans (ratAddLtMonoR q (ratEighthLtHalf θ)) (andElim2Ctx hSp)
      let hC := iffValidBwd (realCOfRatLtIff (q +ᵣ hEighth) (ratOfNat (natSucT n))) hQE1
      realCLtOfLeOfLt hUp (predCong (realCLtCong (Protop.Proof.refl _)
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natSucT n)))) hC)
    let hExSubst {Γ : Ob} (C : Pred Γ) (x1 : Γ ⟶ ℝ_C) (m : Γ ⟶ Ob.nat)
        (hInt : C ⊢ₜ floorAwayInterval x1 m) :
        C ⊢ₜ (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) ∘ x1) :=
      let σ1 : Γ ⟶ (Γ ×ₜ Ob.nat) := Mor.pair Mor.id m
      let eqSub1 : (floorAwayInterval (x1 ∘ Mor.fst) Mor.snd ∘ σ1) ≅ floorAwayInterval x1 m :=
        andSubst σ1 _ _ ⟫ andCong
          (realCLtSubst σ1 _ _ ⟫ realCLtCong (realCOfNatSubst σ1 Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 Mor.id m))
            (Protop.Proof.ass x1 Mor.fst σ1 ⟫ Proof.compCongR x1 (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId x1))
          (realCLtSubst σ1 _ _ ⟫ realCLtCong
            (Protop.Proof.ass x1 Mor.fst σ1 ⟫ Proof.compCongR x1 (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId x1)
            (realCOfNatSubst σ1 (natSucT Mor.snd) ⟫ Proof.compCongR realCOfNatMor
              (Protop.Proof.ass Mor.suc Mor.snd σ1 ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 Mor.id m))))
      let hEx1 := existsIntroCtx m (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub1) hInt)
      let eqEx : (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) ∘ x1) ≅
          existsₜ (floorAwayInterval (x1 ∘ Mor.fst) Mor.snd) :=
        existsSubst x1 _ ⟫ existsCong (andSubst (x1 ×ₘ Mor.id) _ _ ⟫ andCong
          (realCLtSubst (x1 ×ₘ Mor.id) _ _ ⟫ realCLtCong
            (realCOfNatSubst (x1 ×ₘ Mor.id) Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap x1 Mor.id ⟫ Protop.Proof.leftId Mor.snd))
            (Proof.fstProdMap x1 Mor.id))
          (realCLtSubst (x1 ×ₘ Mor.id) _ _ ⟫ realCLtCong
            (Proof.fstProdMap x1 Mor.id)
            (realCOfNatSubst (x1 ×ₘ Mor.id) (natSucT Mor.snd) ⟫ Proof.compCongR realCOfNatMor
              (Protop.Proof.ass Mor.suc Mor.snd (x1 ×ₘ Mor.id) ⟫ Proof.compCongR Mor.suc (Proof.sndProdMap x1 Mor.id ⟫ Protop.Proof.leftId Mor.snd)))))
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx) hEx1
    let hBody : θ ⊢ₜ (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) ∘ x) :=
      natCaseAt n
        (let C0 := θ ∧ₜ (n =ₜ natZeroT)
         let hAtZ := awayFromGridElim (entailsTrans (andElim1 _ _) hAway) natZeroT
         orElimCtx hAtZ
           (ffElimCtx (realCLtIrrefl (realCLtOfLeOfLt
             (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hNN)) (andElim2 _ _))) _)
           (hExSubst (C0 ∧ₜ (realCOfNat natZeroT <c x)) x natZeroT
             (andIntro (andElim2 _ _)
               (predEqCongR realCLtOp x (eqCong realCOfNatMor (eqCong Mor.suc (entailsTrans (andElim1 _ _) (andElim2 _ _))))
                 (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hXLtSuc))))))
        (let CS := (θ ∘ Mor.fst) ∧ₜ ((n ∘ Mor.fst) =ₜ natSucT Mor.snd)
         let p : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
         let qF := q ∘ Mor.fst (Y := Ob.nat)
         let xF := x ∘ Mor.fst (Y := Ob.nat)
         let hHF := hHalf ∘ Mor.fst (Y := Ob.nat)
         let hH1 := ratPow2InvT (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 1)
         let hE1 := ratPow2InvT (Γ := CauchySeq ×ₜ Ob.nat) (natNumT 3)
         let eqH : hHF ≅ hH1 := ratPow2InvSubst Mor.fst (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 Mor.fst)
         let eqE : (hEighth ∘ Mor.fst (Y := Ob.nat)) ≅ hE1 :=
           ratPow2InvSubst Mor.fst (natNumT 3) ⟫ ratPow2InvCong (natNumSubst 3 Mor.fst)
         let hSp1 : CS ⊢ₜ (ratOfNat (natSucT p) ≤ᵣ (qF +ᵣ hHF)) :=
           predEqCongL ratLeOp
             (eqCong ratOfNatMor (andElim2 _ _)) (qF +ᵣ hHF)
             (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
               (ratLeSubst Mor.fst _ _ ⟫ ratLeCong (ratOfNatSubst Mor.fst n)
                 (binComp ratAdd Mor.fst q hHalf)) (entailsSubst Mor.fst (andElim1Ctx hSp))))
         let hPEH : CS ⊢ₜ ((ratOfNat p +ᵣ (hH1 +ᵣ hE1)) <ᵣ (qF +ᵣ hHF)) :=
           let hHalfLt := ratAddLtMonoR hH1 (ratEighthLtHalf CS)
           let hFull := ratAddLtMonoR (ratOfNat p) hHalfLt
           let eqOne : (hH1 +ᵣ hH1) ≅ (ratOneT (Γ := CauchySeq ×ₜ Ob.nat)) := ratHalfAddHalf_cong
           let hSumLt := predCong (ratLtCong (Protop.Proof.refl _)
             (binCong ratAdd (Protop.Proof.refl _) eqOne ⟫ Protop.Proof.sym (ratOfNatSuc_cong p))) hFull
           ratLtOfLtOfLe hSumLt hSp1
         let hPLtSub : CS ⊢ₜ (ratOfNat p <ᵣ (qF -ᵣ hE1)) :=
           let hPEH' := predCong (ratLtCong
             (ratPoly3 (ratOfNat p) hE1 hH1 (.add (.atom 0) (.add (.atom 2) (.atom 1)))
               (.add (.add (.atom 0) (.atom 1)) (.atom 2)) rfl)
             (binCong ratAdd (Protop.Proof.refl qF) eqH)) hPEH
           let hSub := ratAddLtMonoL (ratAddLtCancelR hPEH') (ratNegT hE1)
           predCong (ratLtCong (ratPoly2 (ratOfNat p) hE1 (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
             (Protop.Proof.refl _)) hSub
         let hLoF : CS ⊢ₜ (realCOfRat (qF -ᵣ hE1) ≤c xF) :=
           entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
             (realCLeSubst Mor.fst _ _ ⟫ realCLeCong
               (realCOfRatSubst Mor.fst (q -ᵣ hEighth) ⟫ Proof.compCongR realCOfRatMor
                 (binComp ratAdd Mor.fst q (ratNegT hEighth) ⟫
                  binCong ratAdd (Protop.Proof.refl qF) (Protop.Proof.ass ratNeg hEighth Mor.fst ⟫ Proof.compCongR ratNeg eqE)))
               (Protop.Proof.refl xF)) (entailsSubst Mor.fst hLo))
         let hPLtX : CS ⊢ₜ (realCOfNat p <c xF) :=
           realCLtOfLtOfLe (predCong (realCLtCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor p))
             (Protop.Proof.refl _)) (iffValidBwd (realCOfRatLtIff (ratOfNat p) (qF -ᵣ hE1)) hPLtSub)) hLoF
         let hXLtNSuc : CS ⊢ₜ (xF <c realCOfNat (natSucT (n ∘ Mor.fst))) :=
           entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
             (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.refl xF)
               (realCOfNatSubst Mor.fst (natSucT n) ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass Mor.suc n Mor.fst)))
             (entailsSubst Mor.fst hXLtSuc))
         let hAwayF : CS ⊢ₜ awayFromGrid xF :=
           entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (awayFromGridSubst Mor.fst x)
             (entailsSubst Mor.fst hAway))
         entailsCong (Protop.Proof.refl CS)
           (Protop.Proof.sym (Protop.Proof.ass (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd)) x Mor.fst))
           (orElimCtx (awayFromGridElim hAwayF (n ∘ Mor.fst))
             (let C1 := CS ∧ₜ (xF <c realCOfNat (n ∘ Mor.fst))
              let hLtSucP : C1 ⊢ₜ (xF <c realCOfNat (natSucT p)) :=
                predEqCongR realCLtOp xF (eqCong realCOfNatMor (entailsTrans (andElim1 _ _) (andElim2 _ _))) (andElim2 _ _)
              hExSubst C1 xF p (andIntro (entailsTrans (andElim1 _ _) hPLtX) hLtSucP))
             (let C2 := CS ∧ₜ (realCOfNat (n ∘ Mor.fst) <c xF)
              hExSubst C2 xF (n ∘ Mor.fst) (andIntro (andElim2 _ _) (entailsTrans (andElim1 _ _) hXLtNSuc)))))
    let eqImp : ((awayFromGridDom ⇒ₜ existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd)) ∘ realCProj) ≅
        (θ ⇒ₜ (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) ∘ x)) :=
      impSubst realCProj _ _
    validCong (Protop.Proof.sym eqImp) (impIntroValid hBody)
  quotInd cauchyEquiv _ stepSeq)
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem floorAwayFromGridDomEx_isPure : floorAwayFromGridDomEx.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := awayFromGridDom_isPure; have _ := @floorAwayInterval_isPure
  have _ := @quotInd_isPure; have _ := @awayFromGridSubst_isPure; have _ := @awayFromGridCong_isPure
  have _ := @awayFromGridElim_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCLeProj_cong_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @ratZero_eq_ratOfNatZero_isPure
  have _ := @cauchyLeRelElim_isPure; have _ := @ratPow2InvHalfR_cong_isPure
  have _ := @ratPow2InvTwoLtOne_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratFloorNatSpec_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratEighthLtHalf_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure
  have _ := @realCLtIrrefl_isPure; have _ := @natCaseAt_isPure
  have _ := @ratHalfAddHalf_cong_isPure; have _ := @ratOfNatSuc_cong_isPure
  have _ := @ratAddLtCancelR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @natNumSubst_isPure
  have _ := @cauchyAt_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := realCProj_isPure; have _ := realCOfRatSeqMor_isPure; have _ := realCOfRatMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := ratFloorNat_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def AFGDom : Ob := Comp awayFromGridDom
private def afgInc : AFGDom ⟶ ℝ_C := compInc awayFromGridDom

private def floorAwayRel : Pred (AFGDom ×ₜ Ob.nat) := Mor.delayOther (fun () =>
  floorAwayInterval (afgInc ∘ Mor.fst) Mor.snd)
  (by dsimp only [floorAwayInterval, Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private def floorAwayRelEx : Valid (existsₜ floorAwayRel) := Protop.Proof.delayFalse (fun () =>
  let eqSub : (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd) ∘ afgInc) ≅ existsₜ floorAwayRel :=
    existsSubst afgInc _ ⟫ existsCong (andSubst (afgInc ×ₘ Mor.id) _ _ ⟫ andCong
      (realCLtSubst (afgInc ×ₘ Mor.id) _ _ ⟫ realCLtCong
        (realCOfNatSubst (afgInc ×ₘ Mor.id) Mor.snd ⟫ Proof.compCongR realCOfNatMor
          (Proof.sndProdMap afgInc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
        (Proof.fstProdMap afgInc Mor.id))
      (realCLtSubst (afgInc ×ₘ Mor.id) _ _ ⟫ realCLtCong
        (Proof.fstProdMap afgInc Mor.id)
        (realCOfNatSubst (afgInc ×ₘ Mor.id) (natSucT Mor.snd) ⟫ Proof.compCongR realCOfNatMor
          (Protop.Proof.ass Mor.suc Mor.snd (afgInc ×ₘ Mor.id) ⟫ Proof.compCongR Mor.suc
            (Proof.sndProdMap afgInc Mor.id ⟫ Protop.Proof.leftId Mor.snd)))))
  validOfTtEntails (entailsCong (Protop.Proof.refl _) eqSub
    (impElim (entailsOfValid (tt (Γ := AFGDom))
      (validCong (impSubst afgInc awayFromGridDom (existsₜ (floorAwayInterval (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd)))
        (validSubst afgInc floorAwayFromGridDomEx)))
      (entailsOfValid (tt (Γ := AFGDom)) (compIncValid awayFromGridDom)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (impElim_extEq _ _)))

private def floorAwayRelUniq :
    ((floorAwayRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (floorAwayRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd (X := AFGDom) (Y := Ob.nat) ∘ Mor.fst) =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let n₁ := Mor.snd (X := AFGDom) (Y := Ob.nat) ∘ Mor.fst
  let n₂ := Mor.snd (X := AFGDom ×ₜ Ob.nat) (Y := Ob.nat)
  let x := afgInc ∘ (Mor.fst ∘ Mor.fst)
  let mkSide (n : ((AFGDom ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
      (floorAwayRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) n) ≅ floorAwayInterval x n :=
    andSubst (Mor.pair (Mor.fst ∘ Mor.fst) n) _ _ ⟫ andCong
      (realCLtSubst _ _ _ ⟫ realCLtCong
        (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 _ n))
        (Protop.Proof.ass afgInc Mor.fst _ ⟫ Proof.compCongR afgInc (Protop.Proof.pair1 _ n)))
      (realCLtSubst _ _ _ ⟫ realCLtCong
        (Protop.Proof.ass afgInc Mor.fst _ ⟫ Proof.compCongR afgInc (Protop.Proof.pair1 _ n))
        (realCOfNatSubst _ (natSucT Mor.snd) ⟫ Proof.compCongR realCOfNatMor
          (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 _ n))))
  let C := (floorAwayRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
    (floorAwayRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)
  let hI1 := entailsCong (Protop.Proof.refl _) (mkSide n₁) (andElim1Ctx (entailsRefl C))
  let hI2 := entailsCong (Protop.Proof.refl _) (mkSide n₂) (andElim2Ctx (entailsRefl C))
  let hLe {P : Pred ((AFGDom ×ₜ Ob.nat) ×ₜ Ob.nat)} (a b : _ ⟶ Ob.nat)
      (hA : P ⊢ₜ floorAwayInterval x a) (hB : P ⊢ₜ floorAwayInterval x b) : P ⊢ₜ (a ≤ₙ b) :=
    let hLt := realCLtTrans (andElim1Ctx hA) (andElim2Ctx hB)
    let hNLt := iffValidFwd (realCOfNatLtIff a (natSucT b)) hLt
    eqTrans (entailsOfValid P (eqOfProof (Protop.Proof.sym (monusSucSuc_cong a b)))) hNLt
  natLeAntisym (hLe n₁ n₂ hI1 hI2) (hLe n₂ n₁ hI2 hI1))
  (by exact natLeAntisym_extEq _ _)

private def floorAwayFromGridUniv : AFGDom ⟶ Ob.nat := Mor.delayOther (fun () =>
  the floorAwayRel floorAwayRelEx floorAwayRelUniq)
  (by dsimp only; exact the_shape _ _ _)

private theorem floorAwayFromGridUniv_isPure : floorAwayFromGridUniv.isPure = Bool.true := by
  have _ := awayFromGridDom_isPure; have _ := @floorAwayInterval_isPure
  have _ := floorAwayFromGridDomEx_isPure; have _ := @the_isPure
  have _ := @realCLtTrans_isPure; have _ := @realCOfNatLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @natLeAntisym_isPure; have _ := @validOfTtEntails_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := realCOfNatMor_isPure; have _ := realCLtOp_isPure
  prove_pure

def floorAwayFromGrid {Γ : Ob} (x : Γ ⟶ ℝ_C)
    (hNonneg : Valid (realCOfNat natZeroT ≤c x))
    (hAway : Valid (awayFromGrid x)) : Γ ⟶ Ob.nat :=
  let hDom : Valid (awayFromGridDom ∘ x) :=
    validCong (Protop.Proof.sym (andSubst x _ _ ⟫ andCong
      (realCLeSubst x (realCOfNat natZeroT) Mor.id ⟫
       realCLeCong (realCOfNatSubst x natZeroT ⟫ Proof.compCongR realCOfNatMor (natZeroSubst x)) (Protop.Proof.leftId x))
      (awayFromGridSubst x Mor.id ⟫ awayFromGridCong (Protop.Proof.leftId x))))
      (andIntroValid hNonneg hAway)
  floorAwayFromGridUniv ∘ compLift awayFromGridDom x hDom

def floorAwayFromGridSpec {Γ : Ob} (x : Γ ⟶ ℝ_C)
    (hNonneg : Valid (realCOfNat natZeroT ≤c x))
    (hAway : Valid (awayFromGrid x)) :
    Valid ((realCOfNat (floorAwayFromGrid x hNonneg hAway) <c x) ∧ₜ
           (x <c realCOfNat (natSucT (floorAwayFromGrid x hNonneg hAway)))) :=
  let hDom : Valid (awayFromGridDom ∘ x) :=
    validCong (Protop.Proof.sym (andSubst x _ _ ⟫ andCong
      (realCLeSubst x (realCOfNat natZeroT) Mor.id ⟫
       realCLeCong (realCOfNatSubst x natZeroT ⟫ Proof.compCongR realCOfNatMor (natZeroSubst x)) (Protop.Proof.leftId x))
      (awayFromGridSubst x Mor.id ⟫ awayFromGridCong (Protop.Proof.leftId x))))
      (andIntroValid hNonneg hAway)
  let l := compLift awayFromGridDom x hDom
  let n := floorAwayFromGridUniv ∘ l
  let hS := validSubst l (theSpec floorAwayRel floorAwayRelEx floorAwayRelUniq)
  let eqP : ((floorAwayRel ∘ Mor.pair Mor.id floorAwayFromGridUniv) ∘ l) ≅
      ((realCOfNat n <c x) ∧ₜ (x <c realCOfNat (natSucT n))) :=
    Protop.Proof.ass floorAwayRel _ l ⟫
    andSubst (Mor.pair Mor.id floorAwayFromGridUniv ∘ l) _ _ ⟫
    andCong
      (realCLtSubst _ _ _ ⟫ realCLtCong
        (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor
          (Proof.compCongR Mor.snd (Protop.Proof.pairComp Mor.id floorAwayFromGridUniv l) ⟫
           Protop.Proof.pair2 (Mor.id ∘ l) n))
        (Protop.Proof.ass afgInc Mor.fst _ ⟫ Proof.compCongR afgInc
          (Proof.compCongR Mor.fst (Protop.Proof.pairComp Mor.id floorAwayFromGridUniv l) ⟫
           Protop.Proof.pair1 (Mor.id ∘ l) n ⟫ Protop.Proof.leftId l) ⟫
         compLiftComm awayFromGridDom x hDom))
      (realCLtSubst _ _ _ ⟫ realCLtCong
        (Protop.Proof.ass afgInc Mor.fst _ ⟫ Proof.compCongR afgInc
          (Proof.compCongR Mor.fst (Protop.Proof.pairComp Mor.id floorAwayFromGridUniv l) ⟫
           Protop.Proof.pair1 (Mor.id ∘ l) n ⟫ Protop.Proof.leftId l) ⟫
         compLiftComm awayFromGridDom x hDom)
        (realCOfNatSubst _ (natSucT Mor.snd) ⟫ Proof.compCongR realCOfNatMor
          (Protop.Proof.ass Mor.suc Mor.snd _ ⟫ Proof.compCongR Mor.suc
            (Proof.compCongR Mor.snd (Protop.Proof.pairComp Mor.id floorAwayFromGridUniv l) ⟫
             Protop.Proof.pair2 (Mor.id ∘ l) n))))
  validCong eqP hS

theorem floorAwayFromGrid_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    {hNonneg : Valid (realCOfNat natZeroT ≤c x)} {hAway : Valid (awayFromGrid x)}
    (hx : x.isPure = Bool.true) (h1 : hNonneg.isPure = Bool.true) (h2 : hAway.isPure = Bool.true) :
    (floorAwayFromGrid x hNonneg hAway).isPure = Bool.true := by
  have _ := floorAwayFromGridUniv_isPure; have _ := @compLift_isPure; have _ := awayFromGridDom_isPure
  have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := @awayFromGridSubst_isPure; have _ := @awayFromGridCong_isPure
  have _ := realCOfNatMor_isPure; have _ := realCLeOp_isPure
  prove_pure

theorem floorAwayFromGridSpec_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    {hNonneg : Valid (realCOfNat natZeroT ≤c x)} {hAway : Valid (awayFromGrid x)}
    (hx : x.isPure = Bool.true) (h1 : hNonneg.isPure = Bool.true) (h2 : hAway.isPure = Bool.true) :
    (floorAwayFromGridSpec x hNonneg hAway).isPure = Bool.true := by
  have _ := floorAwayFromGridUniv_isPure; have _ := @compLift_isPure; have _ := awayFromGridDom_isPure
  have _ := @theSpec_isPure; have _ := @floorAwayInterval_isPure
  have _ := floorAwayFromGridDomEx_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := @realCOfNatSubst_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @awayFromGridSubst_isPure; have _ := @awayFromGridCong_isPure
  have _ := realCOfNatMor_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  prove_pure

private def PosNatPred : Pred Ob.nat := natZeroT <ₙ Mor.id

private theorem PosNatPred_isPure : PosNatPred.isPure = Bool.true := by
  prove_pure

private def PosNat : Ob := Comp PosNatPred

private theorem PosNat_isPure : PosNat.isPure = Bool.true := by
  have _ := PosNatPred_isPure; prove_pure

private def sqrt2C_scale_awayFromGridUniv :
    Valid (awayFromGrid (realCScaleNatT (compInc PosNatPred) (sqrt2C ∘ Mor.bang PosNat))) :=
  Protop.Proof.delayFalse (fun () =>
  let Γ := PosNat
  let k : Γ ⟶ Ob.nat := compInc PosNatPred
  let hk : Valid (natZeroT <ₙ k) :=
    validCong
      (natLtSubst k natZeroT Mor.id ⟫ natLtCong (natZeroSubst k) (Protop.Proof.leftId k))
      (compIncValid PosNatPred)
  let ctx := Γ ×ₜ Ob.nat
  let θ := tt (Γ := ctx)
  let k1 : ctx ⟶ Ob.nat := k ∘ Mor.fst
  let m : ctx ⟶ Ob.nat := Mor.snd
  let hk1 : θ ⊢ₜ (natZeroT <ₙ k1) :=
    entailsCong (Protop.Proof.refl θ) (natLtSubst Mor.fst natZeroT k ⟫ natLtCong (natZeroSubst Mor.fst) (Protop.Proof.refl k1))
      (entailsOfValid θ (validSubst Mor.fst hk))
  let s := realCScaleNatSeq ∘ Mor.pair k1 (sqrt2Seq ∘ Mor.bang ctx)
  let p := natNumT 4 +ₙ expBoundFastT m
  let q := p +ₙ expBoundT k1
  let pp := ratPow2InvT p
  let fourP := ratOfNat (natNumT 4) *ᵣ pp
  let hAtS : cauchyAt s p ≅ (ratOfNat k1 *ᵣ sqrt2Term q) :=
    realCScaleNatEval k1 (sqrt2Seq ∘ Mor.bang ctx) p ⟫
    binCong ratMul (Protop.Proof.refl (ratOfNat k1)) (sqrt2SeqAt_cong (Mor.bang ctx) q)
  let hSNonneg : θ ⊢ₜ (ratZeroT ≤ᵣ cauchyAt s p) :=
    predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym hAtS))
      (ratMulNonneg (ratOfNatNonneg θ k1) (sqrt2TermNonneg θ q))
  let h16Pow4 : natNumT (Γ := ctx) 16 ≅ natPow2T (natNumT 4) :=
    Protop.Proof.sym (natNumPow2_cong 4)
  let h16LePow : θ ⊢ₜ ((natNumT 16 *ₙ natSucT m) ≤ₙ natPow2T p) :=
    predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (pow2Add_cong (natNumT 4) (expBoundFastT m))))
      (natMulLeMono (predCong (natLeCong (Protop.Proof.sym h16Pow4) (Protop.Proof.refl _))
        (natLeRefl θ (natPow2T (natNumT 4)))) (expBoundFastSpec θ m))
  let h16MPow : θ ⊢ₜ ((ratOfNat (natNumT 16 *ₙ natSucT m) *ᵣ pp) ≤ᵣ ratOneT) :=
    let hR := ratMulLeMonoR (iffValidBwd (ratOfNatLeIff _ _) h16LePow) (ratLeOfLt (ratPow2InvPos θ p))
    predCong (ratLeCong (Protop.Proof.refl _) (ratMulComm_cong (ratOfNat (natPow2T p)) pp ⟫ ratPow2InvMulPow2_cong p)) hR
  let h16Pow : θ ⊢ₜ ((ratOfNat (natNumT 16) *ᵣ pp) ≤ᵣ ratOneT) :=
    let h1LeS := predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 0)) (Protop.Proof.refl (natSucT m)))
      (natZeroLtSuc θ m)
    let h16Le := natMulLeMono (natLeRefl θ (natNumT 16)) h1LeS
    let h16R := predCong (ratLeCong (Proof.compCongR ratOfNatMor (mulOneR_cong (natNumT 16))) (Protop.Proof.refl _))
      (iffValidBwd (ratOfNatLeIff (natNumT 16 *ₙ natNumT 1) (natNumT 16 *ₙ natSucT m)) h16Le)
    ratLeTrans (ratMulLeMonoR h16R (ratLeOfLt (ratPow2InvPos θ p))) h16MPow
  let eqFour : fourP ≅ ((pp +ᵣ (pp +ᵣ pp)) +ᵣ pp) :=
    binCong ratMul (Proof.compCongR ratOfNatMor (Protop.Proof.sym (
      binCong add (natNumAdd_cong 1 1) (natNumAdd_cong 1 1) ⟫ natNumAdd_cong 2 2)) ⟫
      Protop.Proof.sym (
        binCong ratAdd
          (binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
            ratOfNatAdd_cong (natNumT 1) (natNumT 1))
          (binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
            ratOfNatAdd_cong (natNumT 1) (natNumT 1)) ⟫
        ratOfNatAdd_cong (natNumT 1 +ₙ natNumT 1) (natNumT 1 +ₙ natNumT 1)))
      (Protop.Proof.refl pp) ⟫
    ratPoly2 ratOneT pp (.mul (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) (.atom 1))
      (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))) rfl ⟫
    binCong ratAdd (binCong ratAdd (ratMulOneL_cong pp) (ratMulOneL_cong pp))
      (binCong ratAdd (ratMulOneL_cong pp) (ratMulOneL_cong pp)) ⟫
    ratPoly1 pp (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0)))
      (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0)) rfl
  let h8mP : ((ratOfNat (natNumT 2) *ᵣ ratOfNat m) *ᵣ fourP) ≅ (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) :=
    ratPoly4 (ratOfNat (natNumT 2)) (ratOfNat m) (ratOfNat (natNumT 4)) pp
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl ⟫
    binCong ratMul (ratOfNatMul_cong (natNumT 2) (natNumT 4) ⟫
      Proof.compCongR ratOfNatMor (natNumMul_cong 2 4)) (Protop.Proof.refl _) ⟫
    ratPoly3 (ratOfNat (natNumT 8)) (ratOfNat m) pp
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
    binCong ratMul (ratOfNatMul_cong (natNumT 8) m) (Protop.Proof.refl pp)
  let h16Eq : (fourP *ᵣ fourP) ≅ ((ratOfNat (natNumT 16) *ᵣ pp) *ᵣ pp) :=
    ratPoly2 (ratOfNat (natNumT 4)) pp
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
      (.mul (.mul (.mul (.atom 0) (.atom 0)) (.atom 1)) (.atom 1)) rfl ⟫
    binCong ratMul (binCong ratMul (ratOfNatMul_cong (natNumT 4) (natNumT 4) ⟫
      Proof.compCongR ratOfNatMor (natNumMul_cong 4 4)) (Protop.Proof.refl pp)) (Protop.Proof.refl pp)
  let eqTwoMul {Δ : Ob} (y : Δ ⟶ ℚₜ) : (y +ᵣ y) ≅ (ratOfNat (natNumT 2) *ᵣ y) :=
    binCong ratAdd (Protop.Proof.sym (ratMulOneL_cong y)) (Protop.Proof.sym (ratMulOneL_cong y)) ⟫
    ratPoly2 ratOneT y (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
      (.mul (.add (.atom 0) (.atom 0)) (.atom 1)) rfl ⟫
    binCong ratMul (binCong ratAdd ratOne_eq_ratOfNatOne ratOne_eq_ratOfNatOne ⟫
      ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫ Proof.compCongR ratOfNatMor (natNumAdd_cong 1 1))
      (Protop.Proof.refl y)
  let hChoice : θ ⊢ₜ (((realCProj ∘ s) <c realCOfNat m) ∨ₜ (realCOfNat m <c (realCProj ∘ s))) :=
    orElimCtx (entailsOfValid θ (natLtDecidable (m *ₙ m) (natNumT 2 *ₙ (k1 *ₙ k1))))
      (Protop.Proof.delayFalse (fun () =>
       let C1 := θ ∧ₜ ((m *ₙ m) <ₙ (natNumT 2 *ₙ (k1 *ₙ k1)))
       let hM1 : C1 ⊢ₜ ((m *ₙ m +ₙ natNumT 1) ≤ₙ (natNumT 2 *ₙ (k1 *ₙ k1))) :=
         predCong (natLeCong (Protop.Proof.sym (binCong add (Protop.Proof.refl _) (natNumSuc_cong 0) ⟫
           addSucR_cong (m *ₙ m) natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong (m *ₙ m))))
           (Protop.Proof.refl _)) (andElim2 _ _)
       let hRM1 : C1 ⊢ₜ ((ratOfNat m *ᵣ ratOfNat m +ᵣ ratOneT) ≤ᵣ ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1))) :=
         predCong (ratLeCong (Protop.Proof.sym (binCong ratAdd (ratOfNatMul_cong m m) ratOne_eq_ratOfNatOne ⟫
           ratOfNatAdd_cong (m *ₙ m) (natNumT 1)))
           (Protop.Proof.refl _)) (iffValidBwd (ratOfNatLeIff _ _) hM1)
       let hFourSq : C1 ⊢ₜ ((fourP *ᵣ fourP) ≤ᵣ pp) :=
         predCong (ratLeCong (Protop.Proof.sym h16Eq) (ratMulOneL_cong pp))
           (ratMulLeMonoR (entailsTrans (andElim1 _ _) h16Pow) (ratLeOfLt (ratPow2InvPos C1 p)))
       let h8Plus1 : C1 ⊢ₜ ((ratOfNat (natNumT 8 *ₙ m +ₙ natNumT 1)) ≤ᵣ ratOfNat (natNumT 16 *ₙ natSucT m)) :=
         let h8Le16 : C1 ⊢ₜ (natNumT 8 ≤ₙ natNumT 16) := natNumLeAdd C1 8 8
         let h1Le16 : C1 ⊢ₜ (natNumT 1 ≤ₙ natNumT 16) := natNumLeAdd C1 1 15
         let hNat : C1 ⊢ₜ ((natNumT 8 *ₙ m +ₙ natNumT 1) ≤ₙ (natNumT 16 *ₙ natSucT m)) :=
           natLeTrans (natAddLeMono (natMulLeMono h8Le16 (natLeRefl C1 m)) h1Le16)
             (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (mulSucR_cong (natNumT 16) m)))
               (natLeRefl C1 (natNumT 16 *ₙ m +ₙ natNumT 16)))
         iffValidBwd (ratOfNatLeIff _ _) hNat
       let hRem : C1 ⊢ₜ (((((ratOfNat (natNumT 2) *ᵣ ratOfNat m) *ᵣ fourP)) +ᵣ (fourP *ᵣ fourP)) ≤ᵣ ratOneT) :=
         let hAdd := ratAddLeMono (ratLeRefl C1 (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp)) hFourSq
         let eqFact : ((ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) +ᵣ pp) ≅ (ratOfNat (natNumT 8 *ₙ m +ₙ natNumT 1) *ᵣ pp) :=
           binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym (ratMulOneL_cong pp)) ⟫
           ratPoly3 (ratOfNat (natNumT 8 *ₙ m)) ratOneT pp
             (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
             (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
           binCong ratMul (binCong ratAdd (Protop.Proof.refl _) ratOne_eq_ratOfNatOne ⟫
             ratOfNatAdd_cong (natNumT 8 *ₙ m) (natNumT 1)) (Protop.Proof.refl pp)
         ratLeTrans (predCong (ratLeCong (Protop.Proof.sym (binCong ratAdd h8mP (Protop.Proof.refl _))) eqFact) hAdd)
           (ratLeTrans (ratMulLeMonoR h8Plus1 (ratLeOfLt (ratPow2InvPos C1 p))) (entailsTrans (andElim1 _ _) h16MPow))
       let eqExp : ((ratOfNat m +ᵣ fourP) *ᵣ (ratOfNat m +ᵣ fourP)) ≅
           ((ratOfNat m *ᵣ ratOfNat m) +ᵣ (((ratOfNat (natNumT 2) *ᵣ ratOfNat m) *ᵣ fourP) +ᵣ (fourP *ᵣ fourP))) :=
         ratPoly2 (ratOfNat m) fourP (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
           (.add (.mul (.atom 0) (.atom 0)) (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 1) (.atom 1)))) rfl ⟫
         binCong ratAdd (Protop.Proof.refl _) (binCong ratAdd
           (eqTwoMul (ratOfNat m *ᵣ fourP) ⟫
            ratPoly3 (ratOfNat (natNumT 2)) (ratOfNat m) fourP
              (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl)
           (Protop.Proof.refl _))
       let hSqBound : C1 ⊢ₜ (((ratOfNat m +ᵣ fourP) *ᵣ (ratOfNat m +ᵣ fourP)) ≤ᵣ (ratOfNat m *ᵣ ratOfNat m +ᵣ ratOneT)) :=
         predCong (ratLeCong (Protop.Proof.sym eqExp) (Protop.Proof.refl _)) (ratAddLeMonoR (ratOfNat m *ᵣ ratOfNat m) hRem)
       let hKSqLt : C1 ⊢ₜ (ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1)) <ᵣ ((cauchyAt s p +ᵣ pp) *ᵣ (cauchyAt s p +ᵣ pp))) :=
         let hKRPos : C1 ⊢ₜ (ratZeroT <ᵣ ratOfNat k1) :=
           predCong (ratLtCong (Protop.Proof.sym ratZero_eq_ratOfNatZero) (Protop.Proof.refl _))
             (iffValidBwd (ratOfNatLtIff natZeroT k1) (entailsTrans (andElim1 _ _) hk1))
         let hKPos : C1 ⊢ₜ (ratZeroT <ᵣ (ratOfNat k1 *ᵣ ratOfNat k1)) := ratMulPos hKRPos hKRPos
         let hScaled := predCong (ratLtCong
           (binCong ratMul (Protop.Proof.refl (ratOfNat (natNumT 2))) (ratOfNatMul_cong k1 k1) ⟫
            ratOfNatMul_cong (natNumT 2) (k1 *ₙ k1))
           (ratPoly2 (ratOfNat k1) (sqrt2Term q +ᵣ ratPow2InvT q)
             (.mul (.mul (.atom 1) (.atom 1)) (.mul (.atom 0) (.atom 0)))
             (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl))
           (ratMulLtMonoR (sqrt2TermSqLtSuc C1 q) hKPos)
         let hKPow : C1 ⊢ₜ ((ratOfNat k1 *ᵣ ratPow2InvT q) ≤ᵣ pp) :=
           let pEq : (ratOfNat k1 *ᵣ ratPow2InvT q) ≅ ((ratOfNat k1 *ᵣ ratPow2InvT (expBoundT k1)) *ᵣ pp) :=
             binCong ratMul (Protop.Proof.refl _) (Protop.Proof.sym (ratPow2InvAdd_cong p (expBoundT k1))) ⟫
             ratPoly3 (ratOfNat k1) pp (ratPow2InvT (expBoundT k1))
               (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
           predCong (ratLeCong (Protop.Proof.sym pEq) (ratMulOneL_cong pp))
             (ratMulLeMonoR (ratMulPow2InvLeOne (ratOfNatNonneg C1 k1) (ratLeRefl C1 (ratOfNat k1)) (expBoundGe C1 k1))
               (ratLeOfLt (ratPow2InvPos C1 p)))
         let hBaseLe : C1 ⊢ₜ ((ratOfNat k1 *ᵣ (sqrt2Term q +ᵣ ratPow2InvT q)) ≤ᵣ (cauchyAt s p +ᵣ pp)) :=
           predCong (ratLeCong
             (Protop.Proof.sym (ratPoly3 (ratOfNat k1) (sqrt2Term q) (ratPow2InvT q)
               (.mul (.atom 0) (.add (.atom 1) (.atom 2)))
               (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl))
             (binCong ratAdd (Protop.Proof.sym hAtS) (Protop.Proof.refl pp)))
             (ratAddLeMonoR (ratOfNat k1 *ᵣ sqrt2Term q) hKPow)
         let hSqMono := ratMulLeMono hBaseLe hBaseLe
           (ratMulNonneg (ratOfNatNonneg C1 k1) (ratLeTrans (sqrt2TermNonneg C1 q)
             (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
               (ratAddLeMonoR (sqrt2Term q) (ratLeOfLt (ratPow2InvPos C1 q))))))
           (ratLeTrans (entailsTrans (andElim1 _ _) hSNonneg)
             (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
               (ratAddLeMonoR (cauchyAt s p) (ratLeOfLt (ratPow2InvPos C1 p)))))
         ratLtOfLtOfLe hScaled hSqMono
       let hSqLt := ratLtOfLeOfLt (ratLeTrans hSqBound hRM1) hKSqLt
       let hSumLt := ratLtOfSqLt
         (ratLeTrans (ratOfNatNonneg C1 m)
           (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
             (ratAddLeMonoR (ratOfNat m) (ratMulNonneg (ratOfNatNonneg C1 (natNumT 4)) (ratLeOfLt (ratPow2InvPos C1 p))))))
         (ratLeTrans (entailsTrans (andElim1 _ _) hSNonneg)
           (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
             (ratAddLeMonoR (cauchyAt s p) (ratLeOfLt (ratPow2InvPos C1 p))))) hSqLt
       let hWit := ratAddLtCancelR (predCong (ratLtCong
         (binCong ratAdd (Protop.Proof.refl (ratOfNat m)) eqFour ⟫
          ratPoly2 (ratOfNat m) pp
            (.add (.atom 0) (.add (.add (.atom 1) (.add (.atom 1) (.atom 1))) (.atom 1)))
            (.add (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) (.atom 1)) rfl)
         (Protop.Proof.refl _)) hSumLt)
       let hLtSeq : C1 ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ ratOfNat m) s) :=
         cauchyLtRelIntro p (predCong (ratLtCong
           (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong (ratOfNat m) p)) (Protop.Proof.refl _))
           (Protop.Proof.refl _)) hWit)
       orIntro2Ctx (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (realCLtCong
         (Protop.Proof.ass realCOfRatMor ratOfNatMor m ⟫ realCOfRatAsProj (ratOfNat m))
         (Protop.Proof.refl (realCProj ∘ s)))) (predCong (Protop.Proof.sym (realCLtProj_cong _ s)) hLtSeq)))
       (by dsimp only; exact orIntro2Ctx_extEq _))
      (Protop.Proof.delayFalse (fun () =>
       let C2 := θ ∧ₜ ¬ₜ ((m *ₙ m) <ₙ (natNumT 2 *ₙ (k1 *ₙ k1)))
       let hNe : C2 ⊢ₜ ¬ₜ ((natNumT 2 *ₙ (k1 *ₙ k1)) =ₜ (m *ₙ m)) :=
         twoMulSqNeSq C2 m k1 (entailsTrans (andElim1 _ _) hk1)
       let hSSqLe : C2 ⊢ₜ ((cauchyAt s p *ᵣ cauchyAt s p) ≤ᵣ ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1))) :=
         let pMul : (cauchyAt s p *ᵣ cauchyAt s p) ≅
             ((ratOfNat k1 *ᵣ ratOfNat k1) *ᵣ (sqrt2Term q *ᵣ sqrt2Term q)) :=
           binCong ratMul hAtS hAtS ⟫
           ratPoly2 (ratOfNat k1) (sqrt2Term q)
             (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
             (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl
         let hM := ratMulLeMonoL (ratOfNat k1 *ᵣ ratOfNat k1)
           (ratMulNonneg (ratOfNatNonneg C2 k1) (ratOfNatNonneg C2 k1)) (sqrt2TermSqLe C2 q)
         predCong (ratLeCong (Protop.Proof.sym pMul)
           (ratMulComm_cong (ratOfNat k1 *ᵣ ratOfNat k1) (ratOfNat (natNumT 2)) ⟫
            binCong ratMul (Protop.Proof.refl _) (ratOfNatMul_cong k1 k1) ⟫
            ratOfNatMul_cong (natNumT 2) (k1 *ₙ k1))) hM
       let hSqLe : C2 ⊢ₜ ((natNumT 2 *ₙ (k1 *ₙ k1)) ≤ₙ (m *ₙ m)) :=
         let hLtS := natNotLeToLt (andElim2 _ _)
         eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym (monusSucSuc_cong _ _)))) hLtS
       let hSqLt : C2 ⊢ₜ ((natNumT 2 *ₙ (k1 *ₙ k1)) <ₙ (m *ₙ m)) :=
         natNotLeToLt (notIntro
           (let hEq := natLeAntisym (entailsTrans (andElim1 _ _) hSqLe) (andElim2 _ _)
            notElim (entailsTrans (andElim1 _ _) hNe) hEq ff))
       let hSqAdd1 : C2 ⊢ₜ ((natNumT 2 *ₙ (k1 *ₙ k1) +ₙ natNumT 1) ≤ₙ (m *ₙ m)) :=
         predCong (natLeCong (Protop.Proof.sym (binCong add (Protop.Proof.refl _) (natNumSuc_cong 0) ⟫
           addSucR_cong (natNumT 2 *ₙ (k1 *ₙ k1)) natZeroT ⟫ Proof.compCongR Mor.suc (addZeroR_cong _)))
           (Protop.Proof.refl _)) hSqLt
       let h1LeM : C2 ⊢ₜ (natNumT 1 ≤ₙ m) :=
         predCong (natLeCong (Protop.Proof.sym (natNumSuc_cong 0)) (Protop.Proof.refl m))
           (natNotLeToLt (notIntro
             (let C2b := C2 ∧ₜ (m ≤ₙ natZeroT)
              let hm0 := natLeAntisym (andElim2 _ _) (natZeroLe C2b m)
              let hMulZ : C2b ⊢ₜ ((m *ₙ m) =ₜ natZeroT) :=
                eqTrans (eqBinCong mul hm0 hm0) (entailsOfValid C2b (eqOfProof (mulZeroR_cong natZeroT)))
              let hLtZ : C2b ⊢ₜ ((natNumT 2 *ₙ (k1 *ₙ k1)) <ₙ natZeroT) :=
                eqTrans (eqSymm (eqBinCong monus (eqReflEntails C2b (natSucT (natNumT 2 *ₙ (k1 *ₙ k1)))) hMulZ))
                  (entailsTrans (andElim1 _ _) hSqLt)
              natLtIrrefl (natLtOfLeOfLt (natZeroLe C2b (natNumT 2 *ₙ (k1 *ₙ k1))) hLtZ))))
       let h4Le16 : C2 ⊢ₜ (ratOfNat (natNumT 4) ≤ᵣ ratOfNat (natNumT 16)) :=
         iffValidBwd (ratOfNatLeIff (natNumT 4) (natNumT 16)) (natNumLeAdd C2 4 12)
       let hFourPLe1 : C2 ⊢ₜ (fourP ≤ᵣ ratOneT) :=
         ratLeTrans (ratMulLeMonoR h4Le16 (ratLeOfLt (ratPow2InvPos C2 p))) (entailsTrans (andElim1 _ _) h16Pow)
       let hFourPLeM : C2 ⊢ₜ (fourP ≤ᵣ ratOfNat m) :=
         ratLeTrans hFourPLe1 (predCong (ratLeCong (Protop.Proof.sym ratOne_eq_ratOfNatOne) (Protop.Proof.refl _))
           (iffValidBwd (ratOfNatLeIff (natNumT 1) m) h1LeM))
       let x := ratOfNat m -ᵣ fourP
       let hXNonneg : C2 ⊢ₜ (ratZeroT ≤ᵣ x) :=
         let hSub := ratAddLeMonoL hFourPLeM (ratNegT fourP)
         predCong (ratLeCong (ratPoly1 fourP (.sub (.atom 0) (.atom 0)) (.lit 0) rfl) (Protop.Proof.refl _)) hSub
       -- 8 * (m + 1) * pp > 0 and 8 * m * pp + 8 * (m + 1) * pp ≤ 16 * (m + 1) * pp ≤ 1, so 8 * m * pp < 1
       let h8mLt1 : C2 ⊢ₜ ((ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) <ᵣ ratOneT) :=
         let h8Pos : C2 ⊢ₜ (ratZeroT <ᵣ (ratOfNat (natNumT 8 *ₙ natSucT m) *ᵣ pp)) :=
           ratMulPos
             (predCong (ratLtCong (Protop.Proof.sym ratZero_eq_ratOfNatZero) (Protop.Proof.refl _))
               (iffValidBwd (ratOfNatLtIff natZeroT (natNumT 8 *ₙ natSucT m))
                 (natMulPosOfPos (natZeroLtSuc C2 (natNumT 7) |> fun h7 =>
                   predCong (natLtCong (Protop.Proof.refl natZeroT) (Protop.Proof.sym (natNumSuc_cong 7))) h7)
                   (natZeroLtSuc C2 m))))
             (ratPow2InvPos C2 p)
         let hSum16 : C2 ⊢ₜ (((ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) +ᵣ (ratOfNat (natNumT 8 *ₙ natSucT m) *ᵣ pp)) ≤ᵣ ratOneT) :=
           let eq16N : ((natNumT 8 *ₙ m) +ₙ (natNumT 8 *ₙ natSucT m)) ≅ ((natNumT 16 *ₙ m) +ₙ natNumT 8) :=
             binCong add (Protop.Proof.refl (natNumT 8 *ₙ m)) (mulSucR_cong (natNumT 8) m) ⟫
             Protop.Proof.sym (addAssoc_cong (natNumT 8 *ₙ m) (natNumT 8 *ₙ m) (natNumT 8)) ⟫
             binCong add (Protop.Proof.sym (mulDistribR_cong (natNumT 8) (natNumT 8) m) ⟫
               binCong mul (natNumAdd_cong 8 8) (Protop.Proof.refl m)) (Protop.Proof.refl (natNumT 8))
           let hAddN : C2 ⊢ₜ (((natNumT 8 *ₙ m) +ₙ (natNumT 8 *ₙ natSucT m)) ≤ₙ (natNumT 16 *ₙ natSucT m)) :=
             predCong (natLeCong (Protop.Proof.sym eq16N) (Protop.Proof.sym (mulSucR_cong (natNumT 16) m)))
               (natAddLeMono (natLeRefl C2 (natNumT 16 *ₙ m)) (natNumLeAdd C2 8 8))
           let hMul16 := ratMulLeMonoR (iffValidBwd (ratOfNatLeIff _ _) hAddN) (ratLeOfLt (ratPow2InvPos C2 p))
           let eqFact : ((ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) +ᵣ (ratOfNat (natNumT 8 *ₙ natSucT m) *ᵣ pp)) ≅
               (ratOfNat ((natNumT 8 *ₙ m) +ₙ (natNumT 8 *ₙ natSucT m)) *ᵣ pp) :=
             ratPoly3 (ratOfNat (natNumT 8 *ₙ m)) (ratOfNat (natNumT 8 *ₙ natSucT m)) pp
               (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
               (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
             binCong ratMul (ratOfNatAdd_cong _ _) (Protop.Proof.refl pp)
           ratLeTrans (predCong (ratLeCong (Protop.Proof.sym eqFact) (Protop.Proof.refl _)) hMul16)
             (entailsTrans (andElim1 _ _) h16MPow)
         ratLtOfLtOfLe (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
           (ratAddLtMonoR (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp) h8Pos)) hSum16
       let hSqX : C2 ⊢ₜ ((ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1))) <ᵣ (x *ᵣ x)) :=
         let h2KLeMSub1 : C2 ⊢ₜ (ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1)) ≤ᵣ ((ratOfNat m *ᵣ ratOfNat m) -ᵣ ratOneT)) :=
           let hAdd := ratAddLeMonoL (predCong (ratLeCong
             (Protop.Proof.sym (binCong ratAdd (Protop.Proof.refl _) ratOne_eq_ratOfNatOne ⟫
               ratOfNatAdd_cong (natNumT 2 *ₙ (k1 *ₙ k1)) (natNumT 1)))
             (Protop.Proof.sym (ratOfNatMul_cong m m))) (iffValidBwd (ratOfNatLeIff _ _) hSqAdd1)) (ratNegT ratOneT)
           predCong (ratLeCong
             (ratPoly2 (ratOfNat (natNumT 2 *ₙ (k1 *ₙ k1))) ratOneT (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
             (Protop.Proof.refl _)) hAdd
         let hNegLt : C2 ⊢ₜ (((ratOfNat m *ᵣ ratOfNat m) -ᵣ ratOneT) <ᵣ ((ratOfNat m *ᵣ ratOfNat m) -ᵣ (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp))) :=
           let t := ratOfNat (natNumT 8 *ₙ m) *ᵣ pp
           let hNeg : C2 ⊢ₜ (ratNegT ratOneT <ᵣ ratNegT t) :=
             iffValidFwd (ratNegLtIff t ratOneT) h8mLt1
           let hAdd := ratAddLtMonoR (ratOfNat m *ᵣ ratOfNat m) hNeg
           predCong (ratLtCong (Protop.Proof.refl _) (Protop.Proof.sym (ratPoly2 (ratOfNat m) t
             (.sub (.mul (.atom 0) (.atom 0)) (.atom 1)) (.sub (.mul (.atom 0) (.atom 0)) (.atom 1)) rfl))) hAdd
         let hLeX : C2 ⊢ₜ (((ratOfNat m *ᵣ ratOfNat m) -ᵣ (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp)) ≤ᵣ (x *ᵣ x)) :=
           let eqX : (x *ᵣ x) ≅ (((ratOfNat m *ᵣ ratOfNat m) -ᵣ (ratOfNat (natNumT 8 *ₙ m) *ᵣ pp)) +ᵣ (fourP *ᵣ fourP)) :=
             ratPoly2 (ratOfNat m) fourP (.mul (.sub (.atom 0) (.atom 1)) (.sub (.atom 0) (.atom 1)))
               (.add (.sub (.mul (.atom 0) (.atom 0)) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))) (.mul (.atom 1) (.atom 1))) rfl ⟫
             binCong ratAdd (binCong ratAdd (Protop.Proof.refl _) (Proof.compCongR ratNeg
               (eqTwoMul (ratOfNat m *ᵣ fourP) ⟫
                ratPoly3 (ratOfNat (natNumT 2)) (ratOfNat m) fourP
                  (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
                h8mP))) (Protop.Proof.refl _)
           let hFNN := ratMulNonneg (ratMulNonneg (ratOfNatNonneg C2 (natNumT 4)) (ratLeOfLt (ratPow2InvPos C2 p)))
             (ratMulNonneg (ratOfNatNonneg C2 (natNumT 4)) (ratLeOfLt (ratPow2InvPos C2 p)))
           predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.sym eqX))
             (ratAddLeMonoR _ hFNN)
         ratLtOfLeOfLt h2KLeMSub1 (ratLtOfLtOfLe hNegLt hLeX)
       let hSLtX := ratLtOfSqLt (entailsTrans (andElim1 _ _) hSNonneg) hXNonneg
         (ratLtOfLeOfLt hSSqLe hSqX)
       let hSAdd4 := ratAddLtMonoL hSLtX fourP
       let hSAdd3Lt : C2 ⊢ₜ ((cauchyAt s p +ᵣ (pp +ᵣ (pp +ᵣ pp))) <ᵣ ratOfNat m) :=
         let hS3LeS4 : C2 ⊢ₜ ((cauchyAt s p +ᵣ (pp +ᵣ (pp +ᵣ pp))) ≤ᵣ (cauchyAt s p +ᵣ fourP)) :=
           ratAddLeMonoR (cauchyAt s p) (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.sym eqFour))
             (ratAddLeMonoR (pp +ᵣ (pp +ᵣ pp)) (ratLeOfLt (ratPow2InvPos C2 p))))
         ratLtOfLeOfLt hS3LeS4 (predCong (ratLtCong (Protop.Proof.refl _)
           (ratPoly2 (ratOfNat m) fourP (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)) hSAdd4)
       let hLtSeq : C2 ⊢ₜ (cauchyLtRel ∘ Mor.pair s (realCOfRatSeqMor ∘ ratOfNat m)) :=
         cauchyLtRelIntro p (predCong (ratLtCong (Protop.Proof.refl _)
           (Protop.Proof.sym (realCOfRatSeqAt_cong (ratOfNat m) p))) hSAdd3Lt)
       orIntro1Ctx (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (realCLtCong
         (Protop.Proof.refl (realCProj ∘ s))
         (Protop.Proof.ass realCOfRatMor ratOfNatMor m ⟫ realCOfRatAsProj (ratOfNat m))))
         (predCong (Protop.Proof.sym (realCLtProj_cong s _)) hLtSeq)))
       (by dsimp only; exact orIntro1Ctx_extEq _))
  let xTarget := realCScaleNatT k (sqrt2C ∘ Mor.bang Γ)
  let eqLeft : (realCProj ∘ s) ≅ (xTarget ∘ Mor.fst) :=
    Protop.Proof.sym (
      Protop.Proof.ass realCScaleNat (Mor.pair k (sqrt2C ∘ Mor.bang Γ)) Mor.fst ⟫
      Proof.compCongR realCScaleNat (
        Protop.Proof.pairComp k (sqrt2C ∘ Mor.bang Γ) Mor.fst ⟫
        Protop.Proof.pairCong (Protop.Proof.refl k1)
          (Protop.Proof.ass sqrt2C (Mor.bang Γ) Mor.fst ⟫
           Proof.compCongR sqrt2C (Proof.bangComp (Mor.fst (Y := Ob.nat))) ⟫
           Protop.Proof.ass realCProj sqrt2Seq (Mor.bang ctx))) ⟫
      realCScaleNatProj_cong k1 (sqrt2Seq ∘ Mor.bang ctx))
  let eqFull : ((((xTarget ∘ Mor.fst) <c realCOfNat Mor.snd) ∨ₜ (realCOfNat Mor.snd <c (xTarget ∘ Mor.fst)))) ≅
      (((realCProj ∘ s) <c realCOfNat m) ∨ₜ (realCOfNat m <c (realCProj ∘ s))) :=
    orCong (realCLtCong (Protop.Proof.sym eqLeft) (Protop.Proof.refl _))
      (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqLeft))
  forallIntroValid (validCong (Protop.Proof.sym eqFull) (validOfTtEntails hChoice)))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem sqrt2C_scale_awayFromGridUniv_isPure :
    sqrt2C_scale_awayFromGridUniv.isPure = Bool.true := by
  have _ := PosNatPred_isPure; have _ := PosNat_isPure
  have _ := sqrt2Seq_isPure; have _ := @sqrt2SeqAt_cong_isPure; have _ := sqrt2C_isPure
  have _ := realCScaleNatSeq_isPure; have _ := @realCScaleNatEval_isPure; have _ := @realCScaleNatProj_cong_isPure
  have _ := realCScaleNat_isPure; have _ := realCProj_isPure
  have _ := realCOfRatSeqMor_isPure; have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCOfRatAsProj_isPure
  have _ := @realCLtProj_cong_isPure; have _ := @realCLtCong_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @sqrt2TermNonneg_isPure; have _ := @sqrt2TermSqLe_isPure; have _ := @sqrt2TermSqLtSuc_isPure
  have _ := @twoMulSqNeSq_isPure; have _ := @expBoundFastT_isPure; have _ := @expBoundFastSpec_isPure
  have _ := @expBoundGe_isPure; have _ := @natNumSuc_cong_isPure; have _ := @natNumAdd_cong_isPure
  have _ := @natNumMul_cong_isPure; have _ := @natNumLeAdd_isPure; have _ := @natNumPow2_cong_isPure
  have _ := @pow2Add_cong_isPure; have _ := @natLtDecidable_isPure
  have _ := @natNotLeToLt_isPure; have _ := @natLtIrrefl_isPure; have _ := @natLtOfLeOfLt_isPure
  have _ := @natLeTrans_isPure; have _ := @natLeAntisym_isPure; have _ := @natLeRefl_isPure
  have _ := @natZeroLe_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natAddLeMono_isPure
  have _ := @natMulLeMono_isPure; have _ := @natMulPosOfPos_isPure
  have _ := @natPoly1_isPure; have _ := @mulOneR_cong_isPure
  have _ := @addZeroR_cong_isPure; have _ := @addSucR_cong_isPure
  have _ := @mulSucR_cong_isPure; have _ := @addAssoc_cong_isPure; have _ := @mulDistribR_cong_isPure
  have _ := @monusSucSuc_cong_isPure; have _ := @ratAddLtCancelR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratAddLeMonoR_isPure; have _ := @ratMulLeMono_isPure; have _ := @ratMulLeMonoL_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratMulLtMonoR_isPure; have _ := @ratMulNonneg_isPure
  have _ := @ratMulPos_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratLtOfSqLt_isPure; have _ := @ratNegLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @ratPow2InvPos_isPure
  have _ := @ratPow2InvAdd_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @ratMulPow2InvLeOne_isPure; have _ := @ratOfNatNonneg_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @ratOfNatMul_cong_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @ratOfNatLtIff_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratZero_eq_ratOfNatZero_isPure
  have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := @natLeCong_isPure; have _ := @natLtCong_isPure; have _ := @natLtSubst_isPure
  have _ := @validOfTtEntails_isPure; have _ := ratRingOps_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := expBoundFast_isPure; have _ := expBound_isPure; have _ := pow2_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := realCOfRatMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCLtOp_isPure
  prove_pure

def sqrt2C_scale_awayFromGrid {Γ : Ob} (k : Γ ⟶ Ob.nat) (hk : Valid (natZeroT <ₙ k)) :
    Valid (awayFromGrid (realCScaleNatT k (sqrt2C ∘ Mor.bang Γ))) :=
  let eqK : (PosNatPred ∘ k) ≅ (natZeroT <ₙ k) :=
    natLtSubst k natZeroT Mor.id ⟫ natLtCong (natZeroSubst k) (Protop.Proof.leftId k)
  let hkSub : Valid (PosNatPred ∘ k) := validCong (Protop.Proof.sym eqK) hk
  let lft : Γ ⟶ PosNat := compLift PosNatPred k hkSub
  let comm : (compInc PosNatPred ∘ lft) ≅ k := compLiftComm PosNatPred k hkSub
  let eqArg : (realCScaleNatT (compInc PosNatPred) (sqrt2C ∘ Mor.bang PosNat) ∘ lft) ≅
      realCScaleNatT k (sqrt2C ∘ Mor.bang Γ) :=
    Protop.Proof.ass realCScaleNat (Mor.pair (compInc PosNatPred) (sqrt2C ∘ Mor.bang PosNat)) lft ⟫
    Proof.compCongR realCScaleNat
      (Protop.Proof.pairComp (compInc PosNatPred) (sqrt2C ∘ Mor.bang PosNat) lft ⟫
       Protop.Proof.pairCong comm
         (Protop.Proof.ass sqrt2C (Mor.bang PosNat) lft ⟫ Proof.compCongR sqrt2C (Proof.bangComp lft)))
  validCong (awayFromGridSubst lft _ ⟫ awayFromGridCong eqArg) (validSubst lft sqrt2C_scale_awayFromGridUniv)

def sqrt2C_scale_awayFromGridTop (k : Ob.top ⟶ Ob.nat) (hk : Valid (natZeroT <ₙ k)) :
    Valid (awayFromGrid (realCScaleNatT k sqrt2C)) := Protop.Proof.delayFalse (fun () =>
  validCong (awayFromGridCong (Proof.compCongR realCScaleNat
    (Protop.Proof.pairCong (Protop.Proof.refl k)
      (Proof.compCongR sqrt2C (Protop.Proof.term (Mor.bang Ob.top) Mor.id) ⟫ Protop.Proof.rightId sqrt2C))))
    (sqrt2C_scale_awayFromGrid k hk))
  (by dsimp only; exact validCong_extEq_of_h _ _ rfl)

theorem sqrt2C_scale_awayFromGrid_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {hk : Valid (natZeroT <ₙ k)}
    (hkP : k.isPure = Bool.true) (hhk : hk.isPure = Bool.true) :
    (sqrt2C_scale_awayFromGrid k hk).isPure = Bool.true := by
  have _ := sqrt2C_scale_awayFromGridUniv_isPure; have _ := PosNatPred_isPure; have _ := PosNat_isPure
  have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure
  have _ := @awayFromGridSubst_isPure; have _ := @awayFromGridCong_isPure
  have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure
  prove_pure

theorem sqrt2C_scale_awayFromGridTop_isPure {k : Ob.top ⟶ Ob.nat} {hk : Valid (natZeroT <ₙ k)}
    (hkP : k.isPure = Bool.true) (hhk : hk.isPure = Bool.true) :
    (sqrt2C_scale_awayFromGridTop k hk).isPure = Bool.true := by
  have _ := @sqrt2C_scale_awayFromGrid_isPure; have _ := @awayFromGridCong_isPure
  have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure
  prove_pure

-- `nearNat` and pure `roundNearInt`

def nearNat {Γ : Ob} (x : Γ ⟶ ℝ_C) (m : Γ ⟶ Ob.nat) : Pred Γ :=
  realCDistLe x (realCOfNat m) (ratPow2InvT (natNumT 2))

def nearNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_C) (m : Γ ⟶ Ob.nat) :
    (nearNat x m ∘ σ) ≅ nearNat (x ∘ σ) (m ∘ σ) :=
  realCDistLeSubst σ x (realCOfNat m) (ratPow2InvT (natNumT 2)) ⟫
  realCDistLeCong (Protop.Proof.refl (x ∘ σ)) (realCOfNatSubst σ m) (ratPow2InvSubst σ (natNumT 2) ⟫
    ratPow2InvCong (natNumSubst 2 σ))

def nearNatCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {m₁ m₂ : Γ ⟶ Ob.nat}
    (hx : x₁ ≅ x₂) (hm : m₁ ≅ m₂) : nearNat x₁ m₁ ≅ nearNat x₂ m₂ :=
  realCDistLeCong hx (Proof.compCongR realCOfNatMor hm) (Protop.Proof.refl _)

theorem nearNat_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {m : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) :
    (nearNat x m).isPure = Bool.true := by
  have _ := @realCDistLe_isPure; have _ := realCOfNatMor_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem nearNatSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_C} {m : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) :
    (nearNatSubst σ x m).isPure = Bool.true := by
  have _ := @realCDistLeSubst_isPure; have _ := @realCDistLeCong_isPure; have _ := @realCOfNatSubst_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := realCOfNatMor_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem nearNatCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_C} {m₁ m₂ : Γ ⟶ Ob.nat}
    {hx : x₁ ≅ x₂} {hm : m₁ ≅ m₂}
    (hhx : hx.isPure = Bool.true) (hhm : hm.isPure = Bool.true) :
    (nearNatCong hx hm).isPure = Bool.true := by
  have _ := @realCDistLeCong_isPure; have _ := realCOfNatMor_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def nearNatDom : Pred ℝ_C := Mor.delayOther (fun () =>
  existsₜ (nearNat (Mor.fst (X := ℝ_C) (Y := Ob.nat)) Mor.snd))
  (by dsimp only; exact existsₜ_shape _)

private theorem nearNatDom_isPure : nearNatDom.isPure = Bool.true := by
  have _ := @nearNat_isPure; have _ := realCOb_isPure; prove_pure

private def roundNearIntDomEx : Valid (nearNatDom ⇒ₜ nearNatDom) := Protop.Proof.delayFalse (fun () =>
  let stepSeq : Valid ((nearNatDom ⇒ₜ nearNatDom) ∘ realCProj) :=
    let s := Mor.id (X := CauchySeq)
    let x := realCProj
    let θ := nearNatDom ∘ realCProj
    let eqSubstEx : θ ≅ existsₜ (nearNat (x ∘ Mor.fst) Mor.snd) :=
      existsSubst realCProj _ ⟫ existsCong
        (nearNatSubst (realCProj ×ₘ Mor.id) Mor.fst Mor.snd ⟫
         nearNatCong (Proof.fstProdMap realCProj Mor.id) (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd))
    let hEx0 : θ ⊢ₜ existsₜ (nearNat (x ∘ Mor.fst) Mor.snd) :=
      entailsCong (Protop.Proof.refl θ) eqSubstEx (entailsRefl θ)
    let C := (θ ∘ Mor.fst) ∧ₜ nearNat (x ∘ Mor.fst) (Mor.snd (X := CauchySeq) (Y := Ob.nat))
    let s1 := Mor.fst (X := CauchySeq) (Y := Ob.nat)
    let m : (CauchySeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let q := cauchyAt s1 (natNumT 4)
    let hHalf := ratPow2InvT (natNumT 1)
    let hQuarter := ratPow2InvT (natNumT 2)
    let hDist : C ⊢ₜ (ratAbsT (q -ᵣ ratOfNat m) ≤ᵣ (hQuarter +ᵣ (ratPow2InvT (natNumT 4) +ᵣ ratPow2InvT (natNumT 4)))) :=
      realCProjDistLeElim (entailsCong (Protop.Proof.refl C) (realCDistLeCong (Protop.Proof.refl (realCProj ∘ s1))
        (Protop.Proof.ass realCOfRatMor ratOfNatMor m) (Protop.Proof.refl hQuarter)) (andElim2 _ _)) (natNumT 4)
    let hBoundLt : C ⊢ₜ ((hQuarter +ᵣ (ratPow2InvT (natNumT 4) +ᵣ ratPow2InvT (natNumT 4))) <ᵣ hHalf) :=
      let h4Lt2 : C ⊢ₜ ((ratPow2InvT (natNumT 4) +ᵣ ratPow2InvT (natNumT 4)) <ᵣ hQuarter) :=
        predCong (ratLtCong (Protop.Proof.sym (ratPow2InvHalfR_cong 3)) (Protop.Proof.refl _))
          (ratEighthLtQuarter C)
      predCong (ratLtCong (Protop.Proof.refl _) (ratPow2InvHalfR_cong 1)) (ratAddLtMonoR hQuarter h4Lt2)
    let hAbsLt := iffValidFwd (ratAbsSubLeIff q (ratOfNat m) (hQuarter +ᵣ (ratPow2InvT (natNumT 4) +ᵣ ratPow2InvT (natNumT 4))))
      hDist
    let hMLtQHalf : C ⊢ₜ (ratOfNat m <ᵣ (q +ᵣ hHalf)) :=
      ratLtOfLeOfLt (andElim2Ctx hAbsLt) (ratAddLtMonoR q hBoundLt)
    let hQHalfLtSuc : C ⊢ₜ ((q +ᵣ hHalf) <ᵣ ratOfNat (natSucT m)) :=
      let hQLt := ratLtOfLeOfLt (andElim1Ctx hAbsLt) (ratAddLtMonoR (ratOfNat m) hBoundLt)
      let hAdd := ratAddLtMonoL hQLt hHalf
      predCong (ratLtCong (Protop.Proof.refl _)
        (ratPoly2 (ratOfNat m) hHalf (.add (.add (.atom 0) (.atom 1)) (.atom 1))
          (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
         binCong ratAdd (Protop.Proof.refl (ratOfNat m)) ratHalfAddHalf_cong ⟫
         Protop.Proof.sym (ratOfNatSuc_cong m))) hAdd
    let hMEqW : C ⊢ₜ (m =ₜ ratFloorNatT (q +ᵣ hHalf)) :=
      ratFloorNatUnique (ratLeOfLt hMLtQHalf) hQHalfLtSuc
    let w : CauchySeq ⟶ Ob.nat := ratFloorNatT (cauchyAt s (natNumT 4) +ᵣ ratPow2InvT (natNumT 1))
    let eqW : (w ∘ Mor.fst) ≅ ratFloorNatT (q +ᵣ hHalf) :=
      ratFloorNatSubst Mor.fst _ ⟫ ratFloorNatCong (binComp ratAdd Mor.fst _ _ ⟫
        binCong ratAdd (cauchyAtSubst Mor.fst s (natNumT 4) ⟫ cauchyAtCong (Protop.Proof.leftId s1) (natNumSubst 4 Mor.fst))
          (ratPow2InvSubst Mor.fst (natNumT 1) ⟫ ratPow2InvCong (natNumSubst 1 Mor.fst)))
    let hMEqW' : C ⊢ₜ (m =ₜ (w ∘ Mor.fst)) :=
      eqTrans hMEqW (entailsOfValid C (eqOfProof (Protop.Proof.sym eqW)))
    let x1 := x ∘ Mor.fst (Y := Ob.nat)
    let hNearM := andElim2 _ _
    let eqAddU := eqBinCong realCAdd (eqCong realCOfNatMor hMEqW') (eqReflEntails C (realCOfRat (ratPow2InvT (natNumT 2))))
    let eqAddL := eqBinCong realCAdd (eqCong realCOfNatMor hMEqW') (eqReflEntails C (realCNegT (realCOfRat (ratPow2InvT (natNumT 2)))))
    let hNearW : C ⊢ₜ nearNat x1 (w ∘ Mor.fst) :=
      andIntro (predEqCongR realCLeOp x1 eqAddU (andElim1Ctx hNearM))
        (predEqCongL realCLeOp eqAddL x1 (andElim2Ctx hNearM))
    let eqSubEx1 : (nearNatDom ∘ x1) ≅ existsₜ (nearNat (x1 ∘ Mor.fst) Mor.snd) :=
      existsSubst x1 _ ⟫ existsCong
        (nearNatSubst (x1 ×ₘ Mor.id) Mor.fst Mor.snd ⟫
         nearNatCong (Proof.fstProdMap x1 Mor.id) (Proof.sndProdMap x1 Mor.id ⟫ Protop.Proof.leftId Mor.snd))
    let σW := Mor.pair (Mor.id (X := CauchySeq ×ₜ Ob.nat)) (w ∘ Mor.fst)
    let eqWEx : (nearNat (x1 ∘ Mor.fst) Mor.snd ∘ σW) ≅ nearNat x1 (w ∘ Mor.fst) :=
      nearNatSubst σW (x1 ∘ Mor.fst) Mor.snd ⟫ nearNatCong
        (Protop.Proof.ass x1 Mor.fst σW ⟫ Proof.compCongR x1 (Protop.Proof.pair1 Mor.id (w ∘ Mor.fst)) ⟫ Protop.Proof.rightId x1)
        (Protop.Proof.pair2 Mor.id (w ∘ Mor.fst))
    let hBody : C ⊢ₜ ((nearNatDom ∘ x) ∘ Mor.fst) :=
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSubEx1 ⟫ Protop.Proof.sym (Protop.Proof.ass nearNatDom x Mor.fst))
        (existsIntroCtx (w ∘ Mor.fst) (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqWEx) hNearW))
    validCong (Protop.Proof.sym (impSubst realCProj nearNatDom nearNatDom))
      (impIntroValid (existsElimCtx hEx0 hBody))
  quotInd cauchyEquiv _ stepSeq)
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem roundNearIntDomEx_isPure : roundNearIntDomEx.isPure = Bool.true := by
  have _ := cauchyEquiv_isPure; have _ := nearNatDom_isPure; have _ := @nearNat_isPure
  have _ := @nearNatSubst_isPure; have _ := @nearNatCong_isPure; have _ := @realCDistLeCong_isPure; have _ := @quotInd_isPure
  have _ := @realCProjDistLeElim_isPure; have _ := @ratPow2InvHalfR_cong_isPure
  have _ := @ratEighthLtQuarter_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @iffValidFwd_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratHalfAddHalf_cong_isPure; have _ := @ratOfNatSuc_cong_isPure
  have _ := @ratFloorNatUnique_isPure; have _ := @ratFloorNatSubst_isPure; have _ := @ratFloorNatCong_isPure
  have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratPow2InvCong_isPure; have _ := @predCong_isPure; have _ := @predEqCongL_isPure
  have _ := @predEqCongR_isPure; have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := @validOfTtEntails_isPure
  have _ := realCProj_isPure; have _ := cauchySeq_isPure; have _ := cauchyInc_isPure
  have _ := ratFloorNat_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratAbs_isPure; have _ := ratLtOp_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCLeOp_isPure
  prove_pure

private def NNDom : Ob := Comp nearNatDom
private def nnInc : NNDom ⟶ ℝ_C := compInc nearNatDom

private def roundNearRel : Pred (NNDom ×ₜ Ob.nat) := Mor.delayOther (fun () =>
  nearNat (nnInc ∘ Mor.fst) Mor.snd)
  (by dsimp only [nearNat, realCDistLe, Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private def roundNearRelEx : Valid (existsₜ roundNearRel) := Protop.Proof.delayFalse (fun () =>
  let eqSub : (nearNatDom ∘ nnInc) ≅ existsₜ roundNearRel :=
    existsSubst nnInc _ ⟫ existsCong
      (nearNatSubst (nnInc ×ₘ Mor.id) Mor.fst Mor.snd ⟫
       nearNatCong (Proof.fstProdMap nnInc Mor.id) (Proof.sndProdMap nnInc Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  validOfTtEntails (entailsCong (Protop.Proof.refl _) eqSub
    (impElim (entailsOfValid (tt (Γ := NNDom))
      (validCong (impSubst nnInc nearNatDom nearNatDom) (validSubst nnInc roundNearIntDomEx)))
      (entailsOfValid (tt (Γ := NNDom)) (compIncValid nearNatDom)))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (impElim_extEq _ _)))

private def roundNearRelUniq :
    ((roundNearRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (roundNearRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ⊢ₜ
    ((Mor.snd (X := NNDom) (Y := Ob.nat) ∘ Mor.fst) =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let n₁ := Mor.snd (X := NNDom) (Y := Ob.nat) ∘ Mor.fst
  let n₂ := Mor.snd (X := NNDom ×ₜ Ob.nat) (Y := Ob.nat)
  let x := nnInc ∘ (Mor.fst ∘ Mor.fst)
  let mkSide (n : ((NNDom ×ₜ Ob.nat) ×ₜ Ob.nat) ⟶ Ob.nat) :
      (roundNearRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) n) ≅ nearNat x n :=
    nearNatSubst (Mor.pair (Mor.fst ∘ Mor.fst) n) (nnInc ∘ Mor.fst) Mor.snd ⟫
    nearNatCong (Protop.Proof.ass nnInc Mor.fst _ ⟫ Proof.compCongR nnInc (Protop.Proof.pair1 _ n))
      (Protop.Proof.pair2 _ n)
  let C := (roundNearRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
    (roundNearRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)
  let hI1 := entailsCong (Protop.Proof.refl _) (mkSide n₁) (andElim1Ctx (entailsRefl C))
  let hI2 := entailsCong (Protop.Proof.refl _) (mkSide n₂) (andElim2Ctx (entailsRefl C))
  let q4 := ratPow2InvT (Γ := ((NNDom ×ₜ Ob.nat) ×ₜ Ob.nat)) (natNumT 2)
  let hHalf := ratPow2InvT (Γ := ((NNDom ×ₜ Ob.nat) ×ₜ Ob.nat)) (natNumT 1)
  let hLe {P : Pred ((NNDom ×ₜ Ob.nat) ×ₜ Ob.nat)} (a b : _ ⟶ Ob.nat)
      (hA : P ⊢ₜ nearNat x a) (hB : P ⊢ₜ nearNat x b) : P ⊢ₜ (a ≤ₙ b) :=
    let hSubLeAdd : P ⊢ₜ ((realCOfNat a -c realCOfRat q4) ≤c (realCOfNat b +c realCOfRat q4)) :=
      realCLeTrans (andElim2Ctx hA) (andElim1Ctx hB)
    let hRat := iffValidFwd (realCOfRatLeIff (ratOfNat a -ᵣ q4) (ratOfNat b +ᵣ q4))
      (predCong (realCLeCong
        (binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor a) (realCOfRatNeg_cong q4) ⟫
          realCOfRatAdd_cong (ratOfNat a) (ratNegT q4))
        (binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor b) (Protop.Proof.refl (realCOfRat q4)) ⟫
          realCOfRatAdd_cong (ratOfNat b) q4))
        hSubLeAdd)
    let hAAdd := ratAddLeMonoL hRat q4
    let hALeHalf : P ⊢ₜ (ratOfNat a ≤ᵣ (ratOfNat b +ᵣ hHalf)) :=
      predCong (ratLeCong
        (ratPoly2 (ratOfNat a) q4 (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
        (ratPoly2 (ratOfNat b) q4 (.add (.add (.atom 0) (.atom 1)) (.atom 1))
          (.add (.atom 0) (.add (.atom 1) (.atom 1))) rfl ⟫
         binCong ratAdd (Protop.Proof.refl (ratOfNat b)) (ratPow2InvHalfR_cong 1))) hAAdd
    let hALtSuc : P ⊢ₜ (ratOfNat a <ᵣ ratOfNat (natSucT b)) :=
      ratLtOfLeOfLt hALeHalf (predCong (ratLtCong (Protop.Proof.refl (ratOfNat b +ᵣ hHalf))
        (Protop.Proof.sym (ratOfNatSuc_cong b)))
        (ratAddLtMonoR (ratOfNat b)
          (predCong (ratLtCong (ratAddZeroR_cong _) ratHalfAddHalf_cong)
            (ratAddLtMonoR hHalf (ratPow2InvPos P (natNumT 1))))))
    let hNLt := iffValidFwd (ratOfNatLtIff a (natSucT b)) hALtSuc
    eqTrans (entailsOfValid P (eqOfProof (Protop.Proof.sym (monusSucSuc_cong a b)))) hNLt
  natLeAntisym (hLe n₁ n₂ hI1 hI2) (hLe n₂ n₁ hI2 hI1))
  (by exact natLeAntisym_extEq _ _)

private def roundNearIntUniv : NNDom ⟶ Ob.nat := Mor.delayOther (fun () =>
  the roundNearRel roundNearRelEx roundNearRelUniq)
  (by dsimp only; exact the_shape _ _ _)

private theorem roundNearIntUniv_isPure : roundNearIntUniv.isPure = Bool.true := by
  have _ := nearNatDom_isPure; have _ := @nearNat_isPure; have _ := @nearNatSubst_isPure
  have _ := @nearNatCong_isPure; have _ := roundNearIntDomEx_isPure; have _ := @the_isPure
  have _ := @realCLeTrans_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @realCLeCong_isPure; have _ := @realCOfRatNeg_cong_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratPow2InvHalfR_cong_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratLtTrans_isPure; have _ := @ratPow2InvTwoLtOne_isPure
  have _ := @ratHalfAddHalf_cong_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratOfNatLtIff_isPure
  have _ := @natLeAntisym_isPure; have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly2_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCLeOp_isPure
  have _ := realCAdd_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def nearNatLift {Γ : Ob} (x : Γ ⟶ ℝ_C)
    (h : Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd))) :
    Valid (nearNatDom ∘ x) :=
  let eqEx : (nearNatDom ∘ x) ≅ existsₜ (nearNat (x ∘ Mor.fst) Mor.snd) :=
    existsSubst x _ ⟫ existsCong
      (nearNatSubst (x ×ₘ Mor.id) Mor.fst Mor.snd ⟫
       nearNatCong (Proof.fstProdMap x Mor.id) (Proof.sndProdMap x Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  validCong (Protop.Proof.sym eqEx) h

def roundNearInt {Γ : Ob} (x : Γ ⟶ ℝ_C)
    (h : Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd))) : Γ ⟶ Ob.nat :=
  roundNearIntUniv ∘ compLift nearNatDom x (nearNatLift x h)

def roundNearIntSpec {Γ : Ob} (x : Γ ⟶ ℝ_C)
    (h : Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd))) :
    Valid (nearNat x (roundNearInt x h)) :=
  let l := compLift nearNatDom x (nearNatLift x h)
  let n := roundNearInt x h
  let hS := validSubst l (theSpec roundNearRel roundNearRelEx roundNearRelUniq)
  let eqP : ((roundNearRel ∘ Mor.pair Mor.id roundNearIntUniv) ∘ l) ≅ nearNat x n :=
    Protop.Proof.ass roundNearRel _ l ⟫
    nearNatSubst (Mor.pair Mor.id roundNearIntUniv ∘ l) (nnInc ∘ Mor.fst) Mor.snd ⟫
    nearNatCong
      (Protop.Proof.ass nnInc Mor.fst _ ⟫ Proof.compCongR nnInc
        (Proof.compCongR Mor.fst (Protop.Proof.pairComp Mor.id roundNearIntUniv l) ⟫
         Protop.Proof.pair1 (Mor.id ∘ l) n ⟫ Protop.Proof.leftId l) ⟫
       compLiftComm nearNatDom x (nearNatLift x h))
      (Proof.compCongR Mor.snd (Protop.Proof.pairComp Mor.id roundNearIntUniv l) ⟫
       Protop.Proof.pair2 (Mor.id ∘ l) n)
  validCong eqP hS

theorem roundNearInt_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    {h : Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd))}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (roundNearInt x h).isPure = Bool.true := by
  have _ := roundNearIntUniv_isPure; have _ := @compLift_isPure; have _ := nearNatDom_isPure
  have _ := @nearNatSubst_isPure; have _ := @nearNatCong_isPure; have _ := @nearNat_isPure
  have _ := realCOb_isPure
  prove_pure

theorem roundNearIntSpec_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C}
    {h : Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd))}
    (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (roundNearIntSpec x h).isPure = Bool.true := by
  have _ := roundNearIntUniv_isPure; have _ := @compLift_isPure; have _ := nearNatDom_isPure
  have _ := @theSpec_isPure; have _ := @nearNat_isPure; have _ := @nearNatSubst_isPure
  have _ := @nearNatCong_isPure; have _ := realCOb_isPure
  prove_pure

end Protop.Analysis



