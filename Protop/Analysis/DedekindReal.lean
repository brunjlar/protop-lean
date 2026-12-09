/-
  Protop/Analysis/DedekindReal.lean

  Constructive Dedekind real numbers ℝ_D inside Protop's pure free elementary topos:
  - Cuts `(L, U) : (Ob.omega ^ₜ ℚₜ) ×ₜ (Ob.omega ^ₜ ℚₜ)` satisfying inhabitedness,
    roundedness, orderedness, and locatedness.
  - Comprehension object `ℝ_D := Comp isDedekindPred`, constructor `realDMk`,
    eliminators, and cut extensionality `realDExt` / `realDExtL`.
  - Pure single-exponential integer trisection `dedekindBracketEx` producing
    rational brackets `q ∈ L(x)`, `r ∈ U(x)` with `(r - q) ≤ 2^(-n)`.
  - All constructions and proofs in this file are verified pure (zero axioms).
-/
import Protop.Analysis.CauchyReal

namespace Protop.Analysis

open Protop.Internal

-- ============================================================
-- 1. Dedekind Cuts `CutRaw`, `ℝ_D`, Eliminators, `realDMk`, Extensionality
-- ============================================================

def CutRaw : Ob := (Ob.omega ^ₜ ℚₜ) ×ₜ (Ob.omega ^ₜ ℚₜ)

theorem cutRaw_isPure : CutRaw.isPure = Bool.true := by
  have _ := ratOb_isPure
  prove_pure

private def cutInhabL {Γ : Ob} (L : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  existsₜ (X := ℚₜ) (Mor.snd ∈ₜ (L ∘ Mor.fst))

private def cutInhabU {Γ : Ob} (U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  existsₜ (X := ℚₜ) (Mor.snd ∈ₜ (U ∘ Mor.fst))

private def cutRoundL {Γ : Ob} (L : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  forallₜ (X := ℚₜ)
    ((Mor.snd ∈ₜ (L ∘ Mor.fst)) ⇔ₜ
      existsₜ (X := ℚₜ) (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (Mor.snd ∈ₜ ((L ∘ Mor.fst) ∘ Mor.fst))))

private def cutRoundU {Γ : Ob} (U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  forallₜ (X := ℚₜ)
    ((Mor.snd ∈ₜ (U ∘ Mor.fst)) ⇔ₜ
      existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (Mor.snd ∈ₜ ((U ∘ Mor.fst) ∘ Mor.fst))))

private def cutOrdered {Γ : Ob} (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  forallₜ (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd ∈ₜ (L ∘ Mor.fst)) ∧ₜ (Mor.snd ∘ Mor.snd ∈ₜ (U ∘ Mor.fst))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))

private def cutLocated {Γ : Ob} (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  forallₜ (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((Mor.fst ∘ Mor.snd ∈ₜ (L ∘ Mor.fst)) ∨ₜ (Mor.snd ∘ Mor.snd ∈ₜ (U ∘ Mor.fst))))

def isDedekindRaw {Γ : Ob} (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) : Pred Γ :=
  cutInhabL L ∧ₜ cutInhabU U ∧ₜ cutRoundL L ∧ₜ cutRoundU U ∧ₜ cutOrdered L U ∧ₜ cutLocated L U

private theorem andIntroValid_extEq {Γ : Ob} {φ ψ : Pred Γ} (hφ : Valid φ) (hψ : Valid ψ) :
    (andIntroValid hφ hψ).extEq = false := by
  dsimp only [andIntroValid]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _))))

def isDedekindPred : Pred CutRaw := Mor.delayOther (fun () =>
  isDedekindRaw (Mor.fst (X := Ob.omega ^ₜ ℚₜ) (Y := Ob.omega ^ₜ ℚₜ)) Mor.snd)
  (by dsimp only [isDedekindRaw, Internal.and, andOp]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private theorem isDedekindRaw_isPure {Γ : Ob} {L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true) :
    (isDedekindRaw L U).isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem isDedekindPred_isPure : isDedekindPred.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := @isDedekindRaw_isPure
  prove_pure

private def existsIntroSubst {Δ Γ X : Ob} {θ : Pred Δ} (σ : Δ ⟶ Γ) (φ : Pred (Γ ×ₜ X)) (t : Δ ⟶ X)
    (h : θ ⊢ₜ (φ ∘ Mor.pair σ t)) : θ ⊢ₜ (existsₜ φ ∘ σ) :=
  let τ := Mor.pair (Mor.id (X := Δ)) t
  let eqArg : ((φ ∘ (σ ×ₘ Mor.id)) ∘ τ) ≅ (φ ∘ Mor.pair σ t) :=
    Protop.Proof.ass φ (σ ×ₘ Mor.id) τ ⟫ Proof.compCongR φ
      (Proof.prodMapPair σ Mor.id Mor.id t ⟫ Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId t))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (existsSubst σ φ))
    (existsIntroCtx t (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqArg) h))

private theorem existsIntroSubst_isPure {Δ Γ X : Ob} {θ : Pred Δ} {σ : Δ ⟶ Γ} {φ : Pred (Γ ×ₜ X)} {t : Δ ⟶ X}
    {h : θ ⊢ₜ (φ ∘ Mor.pair σ t)} (hh : h.isPure = Bool.true) :
    (existsIntroSubst σ φ t h).isPure = Bool.true := by prove_pure

private def cutInhabLSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutInhabL L ∘ σ) ≅ cutInhabL (L ∘ σ) :=
  existsSubst σ _ ⟫ existsCong
    (memSubst (σ ×ₘ Mor.id) Mor.snd (L ∘ Mor.fst) ⟫
     memCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
       (Protop.Proof.ass L Mor.fst (σ ×ₘ Mor.id) ⟫ Proof.compCongR L (Proof.fstProdMap σ Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass L σ Mor.fst)))

private def cutInhabUSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutInhabU U ∘ σ) ≅ cutInhabU (U ∘ σ) :=
  cutInhabLSubst σ U

private def cutRoundLSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutRoundL L ∘ σ) ≅ cutRoundL (L ∘ σ) :=
  let m₁ := σ ×ₘ (Mor.id (X := ℚₜ))
  let m₂ := m₁ ×ₘ (Mor.id (X := ℚₜ))
  let eqL1 : ((L ∘ Mor.fst) ∘ m₁) ≅ ((L ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass L Mor.fst m₁ ⟫ Proof.compCongR L (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass L σ Mor.fst)
  forallSubst σ _ ⟫ forallCong
    (iffSubst m₁ _ _ ⟫ iffCong
      (memSubst m₁ Mor.snd (L ∘ Mor.fst) ⟫
       memCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) eqL1)
      (existsSubst m₁ _ ⟫ existsCong
        (andSubst m₂ _ _ ⟫ andCong
          (ratLtSubst m₂ (Mor.snd ∘ Mor.fst) Mor.snd ⟫ ratLtCong
            (Protop.Proof.ass Mor.snd Mor.fst m₂ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m₁ Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass Mor.snd m₁ Mor.fst) ⟫
             Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst)
            (Proof.sndProdMap m₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
          (memSubst m₂ Mor.snd ((L ∘ Mor.fst) ∘ Mor.fst) ⟫ memCong
            (Proof.sndProdMap m₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass (L ∘ Mor.fst) Mor.fst m₂ ⟫ Proof.compCongR (L ∘ Mor.fst) (Proof.fstProdMap m₁ Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass (L ∘ Mor.fst) m₁ Mor.fst) ⟫ Proof.compCongL eqL1 Mor.fst)))))

private def cutRoundUSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutRoundU U ∘ σ) ≅ cutRoundU (U ∘ σ) :=
  let m₁ := σ ×ₘ (Mor.id (X := ℚₜ))
  let m₂ := m₁ ×ₘ (Mor.id (X := ℚₜ))
  let eqU1 : ((U ∘ Mor.fst) ∘ m₁) ≅ ((U ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass U Mor.fst m₁ ⟫ Proof.compCongR U (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass U σ Mor.fst)
  forallSubst σ _ ⟫ forallCong
    (iffSubst m₁ _ _ ⟫ iffCong
      (memSubst m₁ Mor.snd (U ∘ Mor.fst) ⟫
       memCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) eqU1)
      (existsSubst m₁ _ ⟫ existsCong
        (andSubst m₂ _ _ ⟫ andCong
          (ratLtSubst m₂ Mor.snd (Mor.snd ∘ Mor.fst) ⟫ ratLtCong
            (Proof.sndProdMap m₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass Mor.snd Mor.fst m₂ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap m₁ Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass Mor.snd m₁ Mor.fst) ⟫
             Proof.compCongL (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst))
          (memSubst m₂ Mor.snd ((U ∘ Mor.fst) ∘ Mor.fst) ⟫ memCong
            (Proof.sndProdMap m₁ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass (U ∘ Mor.fst) Mor.fst m₂ ⟫ Proof.compCongR (U ∘ Mor.fst) (Proof.fstProdMap m₁ Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass (U ∘ Mor.fst) m₁ Mor.fst) ⟫ Proof.compCongL eqU1 Mor.fst)))))

private def cutOrderedSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutOrdered L U ∘ σ) ≅ cutOrdered (L ∘ σ) (U ∘ σ) :=
  let m := σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
  let eqSnd : (Mor.snd ∘ m) ≅ (Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ)) :=
    Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ (Mor.fst ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  let eqL : ((L ∘ Mor.fst) ∘ m) ≅ ((L ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass L Mor.fst m ⟫ Proof.compCongR L (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass L σ Mor.fst)
  let eqU : ((U ∘ Mor.fst) ∘ m) ≅ ((U ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass U Mor.fst m ⟫ Proof.compCongR U (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass U σ Mor.fst)
  forallSubst σ _ ⟫ forallCong
    (impSubst m _ _ ⟫ impCong
      (andSubst m _ _ ⟫ andCong (memSubst m _ _ ⟫ memCong eqQ eqL) (memSubst m _ _ ⟫ memCong eqR eqU))
      (ratLtSubst m _ _ ⟫ ratLtCong eqQ eqR))

private def cutLocatedSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (cutLocated L U ∘ σ) ≅ cutLocated (L ∘ σ) (U ∘ σ) :=
  let m := σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
  let eqSnd : (Mor.snd ∘ m) ≅ (Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ)) :=
    Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ (Mor.fst ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  let eqL : ((L ∘ Mor.fst) ∘ m) ≅ ((L ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass L Mor.fst m ⟫ Proof.compCongR L (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass L σ Mor.fst)
  let eqU : ((U ∘ Mor.fst) ∘ m) ≅ ((U ∘ σ) ∘ Mor.fst) :=
    Protop.Proof.ass U Mor.fst m ⟫ Proof.compCongR U (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass U σ Mor.fst)
  forallSubst σ _ ⟫ forallCong
    (impSubst m _ _ ⟫ impCong
      (ratLtSubst m _ _ ⟫ ratLtCong eqQ eqR)
      (orSubst m _ _ ⟫ orCong (memSubst m _ _ ⟫ memCong eqQ eqL) (memSubst m _ _ ⟫ memCong eqR eqU)))

private def isDedekindRawSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)) :
    (isDedekindRaw L U ∘ σ) ≅ isDedekindRaw (L ∘ σ) (U ∘ σ) :=
  andSubst σ _ _ ⟫ andCong (cutInhabLSubst σ L)
    (andSubst σ _ _ ⟫ andCong (cutInhabUSubst σ U)
      (andSubst σ _ _ ⟫ andCong (cutRoundLSubst σ L)
        (andSubst σ _ _ ⟫ andCong (cutRoundUSubst σ U)
          (andSubst σ _ _ ⟫ andCong (cutOrderedSubst σ L U) (cutLocatedSubst σ L U)))))

private theorem isDedekindRawSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {L U : Γ ⟶ (Ob.omega ^ₜ ℚₜ)}
    (hσ : σ.isPure = Bool.true) (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true) :
    (isDedekindRawSubst σ L U).isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

def ℝ_D : Ob := Comp isDedekindPred

theorem realDOb_isPure : ℝ_D.isPure = Bool.true := by
  have _ := isDedekindPred_isPure
  prove_pure

def realDInc : ℝ_D ⟶ CutRaw := compInc isDedekindPred

theorem realDInc_isPure : realDInc.isPure = Bool.true := by
  have _ := isDedekindPred_isPure
  prove_pure

def cutL {Γ : Ob} (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) : Pred Γ :=
  q ∈ₜ (Mor.fst ∘ (realDInc ∘ x))

def cutU {Γ : Ob} (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) : Pred Γ :=
  r ∈ₜ (Mor.snd ∘ (realDInc ∘ x))

theorem cutL_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (cutL x q).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

theorem cutU_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (cutU x r).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

def cutLSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (cutL x q ∘ σ) ≅ cutL (x ∘ σ) (q ∘ σ) :=
  memSubst σ q (Mor.fst ∘ (realDInc ∘ x)) ⟫
  memCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.fst (realDInc ∘ x) σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass realDInc x σ))

def cutUSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (cutU x r ∘ σ) ≅ cutU (x ∘ σ) (r ∘ σ) :=
  memSubst σ r (Mor.snd ∘ (realDInc ∘ x)) ⟫
  memCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.snd (realDInc ∘ x) σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass realDInc x σ))

def cutLCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ}
    (hx : x₁ ≅ x₂) (hq : q₁ ≅ q₂) : cutL x₁ q₁ ≅ cutL x₂ q₂ :=
  memCong hq (Proof.compCongR Mor.fst (Proof.compCongR realDInc hx))

def cutUCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ}
    (hx : x₁ ≅ x₂) (hr : r₁ ≅ r₂) : cutU x₁ r₁ ≅ cutU x₂ r₂ :=
  memCong hr (Proof.compCongR Mor.snd (Proof.compCongR realDInc hx))

theorem cutLSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (cutLSubst σ x q).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

theorem cutUSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (cutUSubst σ x r).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

theorem cutLCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ}
    {hx : x₁ ≅ x₂} {hq : q₁ ≅ q₂} (hhx : hx.isPure = Bool.true) (hhq : hq.isPure = Bool.true) :
    (cutLCong hx hq).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

theorem cutUCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ}
    {hx : x₁ ≅ x₂} {hr : r₁ ≅ r₂} (hhx : hx.isPure = Bool.true) (hhr : hr.isPure = Bool.true) :
    (cutUCong hx hr).isPure = Bool.true := by
  have _ := realDInc_isPure; prove_pure

private def realDAxiomsUniv :
    Valid (isDedekindPred ∘ realDInc) :=
  Protop.Proof.delayFalse (fun () => compIncValid isDedekindPred)
    (by
      dsimp only [compIncValid, entailsRefl]
      exact Protop.Proof.trans_extEq_of_left _ _ rfl rfl)

private theorem realDAxiomsUniv_isPure : realDAxiomsUniv.isPure = Bool.true := by
  have _ := isDedekindPred_isPure; have _ := realDInc_isPure
  prove_pure

private def realDAxioms {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) :
    θ ⊢ₜ isDedekindRaw (Mor.fst ∘ (realDInc ∘ x)) (Mor.snd ∘ (realDInc ∘ x)) :=
  entailsOfValid θ
    (validCong (Protop.Proof.ass isDedekindPred realDInc x ⟫ isDedekindRawSubst (realDInc ∘ x) Mor.fst Mor.snd)
      (validSubst x realDAxiomsUniv))

private theorem realDAxioms_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDAxioms θ x).isPure = Bool.true := by
  have _ := realDAxiomsUniv_isPure; have _ := isDedekindPred_isPure; have _ := realDInc_isPure
  have _ := @isDedekindRawSubst_isPure
  prove_pure

private def cutLAss1 {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    ((Mor.fst ∘ (realDInc ∘ x)) ∘ Mor.fst (X := Γ) (Y := ℚₜ)) ≅ (Mor.fst ∘ (realDInc ∘ (x ∘ Mor.fst))) :=
  Protop.Proof.ass Mor.fst (realDInc ∘ x) Mor.fst ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass realDInc x Mor.fst)

private def cutUAss1 {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    ((Mor.snd ∘ (realDInc ∘ x)) ∘ Mor.fst (X := Γ) (Y := ℚₜ)) ≅ (Mor.snd ∘ (realDInc ∘ (x ∘ Mor.fst))) :=
  Protop.Proof.ass Mor.snd (realDInc ∘ x) Mor.fst ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass realDInc x Mor.fst)

private def realDInhabitedLUniv :
    Valid (Γ := ℝ_D) (existsₜ (X := ℚₜ) (cutL Mor.fst Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let eqCut : (Mor.snd ∈ₜ ((Mor.fst ∘ realDInc) ∘ Mor.fst)) ≅ cutL Mor.fst Mor.snd :=
    memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.ass Mor.fst realDInc Mor.fst)
  validCong
    (existsCong eqCut)
    (andElim1Valid (validCong (isDedekindRawSubst realDInc Mor.fst Mor.snd) realDAxiomsUniv)))
  (by dsimp only; exact validCong_extEq_of_h _ _ (andElim1Valid_extEq _))

private def realDInhabitedUUniv :
    Valid (Γ := ℝ_D) (existsₜ (X := ℚₜ) (cutU Mor.fst Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let eqCut : (Mor.snd ∈ₜ ((Mor.snd ∘ realDInc) ∘ Mor.fst)) ≅ cutU Mor.fst Mor.snd :=
    memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.ass Mor.snd realDInc Mor.fst)
  validCong
    (existsCong eqCut)
    (andElim1Valid (andElim2Valid (validCong (isDedekindRawSubst realDInc Mor.fst Mor.snd) realDAxiomsUniv))))
  (by dsimp only; exact validCong_extEq_of_h _ _ (andElim1Valid_extEq _))

private theorem realDInhabitedLUniv_isPure : realDInhabitedLUniv.isPure = Bool.true := by
  have _ := realDAxiomsUniv_isPure; have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := @isDedekindRawSubst_isPure
  prove_pure

private theorem realDInhabitedUUniv_isPure : realDInhabitedUUniv.isPure = Bool.true := by
  have _ := realDAxiomsUniv_isPure; have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := @isDedekindRawSubst_isPure
  prove_pure

def realDInhabitedL {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) :
    θ ⊢ₜ existsₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd) :=
  let eqSub : (existsₜ (X := ℚₜ) (cutL Mor.fst Mor.snd) ∘ x) ≅
      existsₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd) :=
    existsSubst x _ ⟫ existsCong
      (cutLSubst (x ×ₘ Mor.id) Mor.fst Mor.snd ⟫
       cutLCong (Proof.fstProdMap x Mor.id) (Proof.sndProdMap x Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  entailsOfValid θ (validCong eqSub (validSubst x realDInhabitedLUniv))

def realDInhabitedU {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) :
    θ ⊢ₜ existsₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd) :=
  let eqSub : (existsₜ (X := ℚₜ) (cutU Mor.fst Mor.snd) ∘ x) ≅
      existsₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd) :=
    existsSubst x _ ⟫ existsCong
      (cutUSubst (x ×ₘ Mor.id) Mor.fst Mor.snd ⟫
       cutUCong (Proof.fstProdMap x Mor.id) (Proof.sndProdMap x Mor.id ⟫ Protop.Proof.leftId Mor.snd))
  entailsOfValid θ (validCong eqSub (validSubst x realDInhabitedUUniv))

theorem realDInhabitedL_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDInhabitedL θ x).isPure = Bool.true := by
  have _ := realDInhabitedLUniv_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDInhabitedU_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDInhabitedU θ x).isPure = Bool.true := by
  have _ := realDInhabitedUUniv_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

private def realDRoundLIff {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (cutL x q ⇔ₜ existsₜ (X := ℚₜ) (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)) :=
  let ax := andElim1Ctx (andElim2Ctx (andElim2Ctx (realDAxioms θ x)))
  let hElim := forallElim ax q
  let σ := Mor.pair (Mor.id (X := Γ)) q
  let m := σ ×ₘ (Mor.id (X := ℚₜ))
  let L := Mor.fst ∘ (realDInc ∘ x)
  let eqL : ((L ∘ Mor.fst) ∘ σ) ≅ L :=
    Protop.Proof.ass L Mor.fst σ ⟫ Proof.compCongR L (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId L
  let eqLHS : ((Mor.snd ∈ₜ (L ∘ Mor.fst)) ∘ σ) ≅ cutL x q :=
    memSubst σ Mor.snd (L ∘ Mor.fst) ⟫ memCong (Protop.Proof.pair2 Mor.id q) eqL
  let eqQ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (q ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 Mor.id q) Mor.fst
  let eqLM : (((L ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (Mor.fst ∘ (realDInc ∘ (x ∘ Mor.fst))) :=
    Protop.Proof.ass (L ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (L ∘ Mor.fst) (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (L ∘ Mor.fst) σ Mor.fst) ⟫ Proof.compCongL eqL Mor.fst ⟫ cutLAss1 x
  let eqRHS : (existsₜ (X := ℚₜ) (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (Mor.snd ∈ₜ ((L ∘ Mor.fst) ∘ Mor.fst))) ∘ σ) ≅
      existsₜ (X := ℚₜ) (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) :=
    existsSubst σ _ ⟫ existsCong
      (andSubst m _ _ ⟫ andCong
        (ratLtSubst m _ _ ⟫ ratLtCong eqQ (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
        (memSubst m _ _ ⟫ memCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) eqLM))
  entailsCong (Protop.Proof.refl θ) (iffSubst σ _ _ ⟫ iffCong eqLHS eqRHS) hElim

private def realDRoundUIff {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    θ ⊢ₜ (cutU x r ⇔ₜ existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)) :=
  let ax := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (realDAxioms θ x))))
  let hElim := forallElim ax r
  let σ := Mor.pair (Mor.id (X := Γ)) r
  let m := σ ×ₘ (Mor.id (X := ℚₜ))
  let U := Mor.snd ∘ (realDInc ∘ x)
  let eqU : ((U ∘ Mor.fst) ∘ σ) ≅ U :=
    Protop.Proof.ass U Mor.fst σ ⟫ Proof.compCongR U (Protop.Proof.pair1 Mor.id r) ⟫ Protop.Proof.rightId U
  let eqLHS : ((Mor.snd ∈ₜ (U ∘ Mor.fst)) ∘ σ) ≅ cutU x r :=
    memSubst σ Mor.snd (U ∘ Mor.fst) ⟫ memCong (Protop.Proof.pair2 Mor.id r) eqU
  let eqR : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 Mor.id r) Mor.fst
  let eqUM : (((U ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (Mor.snd ∘ (realDInc ∘ (x ∘ Mor.fst))) :=
    Protop.Proof.ass (U ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (U ∘ Mor.fst) (Proof.fstProdMap σ Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass (U ∘ Mor.fst) σ Mor.fst) ⟫ Proof.compCongL eqU Mor.fst ⟫ cutUAss1 x
  let eqRHS : (existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (Mor.snd ∈ₜ ((U ∘ Mor.fst) ∘ Mor.fst))) ∘ σ) ≅
      existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd) :=
    existsSubst σ _ ⟫ existsCong
      (andSubst m _ _ ⟫ andCong
        (ratLtSubst m _ _ ⟫ ratLtCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) eqR)
        (memSubst m _ _ ⟫ memCong (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd) eqUM))
  entailsCong (Protop.Proof.refl θ) (iffSubst σ _ _ ⟫ iffCong eqLHS eqRHS) hElim

def realDRoundedLFwd {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutL x q) :
    θ ⊢ₜ existsₜ (X := ℚₜ) (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) :=
  impElim (iffElim1 (realDRoundLIff x q)) h

def realDRoundedLBwd {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ existsₜ (X := ℚₜ) (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)) :
    θ ⊢ₜ cutL x q :=
  impElim (iffElim2 (realDRoundLIff x q)) h

def realDRoundedUFwd {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ cutU x r) :
    θ ⊢ₜ existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd) :=
  impElim (iffElim1 (realDRoundUIff x r)) h

def realDRoundedUBwd {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)) :
    θ ⊢ₜ cutU x r :=
  impElim (iffElim2 (realDRoundUIff x r)) h

private theorem realDRoundLIff_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDRoundLIff (θ := θ) x q).isPure = Bool.true := by
  have _ := @realDAxioms_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure
  prove_pure

private theorem realDRoundUIff_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDRoundUIff (θ := θ) x r).isPure = Bool.true := by
  have _ := @realDAxioms_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure
  prove_pure

theorem realDRoundedLFwd_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ cutL x q} (hh : h.isPure = Bool.true) :
    (realDRoundedLFwd h).isPure = Bool.true := by
  have _ := @realDRoundLIff_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDRoundedLBwd_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ existsₜ (X := ℚₜ) (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)}
    (hh : h.isPure = Bool.true) :
    (realDRoundedLBwd h).isPure = Bool.true := by
  have _ := @realDRoundLIff_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDRoundedUFwd_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ cutU x r} (hh : h.isPure = Bool.true) :
    (realDRoundedUFwd h).isPure = Bool.true := by
  have _ := @realDRoundUIff_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDRoundedUBwd_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)}
    (hh : h.isPure = Bool.true) :
    (realDRoundedUBwd h).isPure = Bool.true := by
  have _ := @realDRoundUIff_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDDownL {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ}
    (hle : θ ⊢ₜ (q₁ ≤ᵣ q₂)) (hq : θ ⊢ₜ cutL x q₂) : θ ⊢ₜ cutL x q₁ :=
  let hEx := realDRoundedLFwd hq
  let C := (θ ∘ Mor.fst) ∧ₜ (((q₂ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
  let hQ1LeQ2 : C ⊢ₜ ((q₁ ∘ Mor.fst) ≤ᵣ (q₂ ∘ Mor.fst)) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst q₁ q₂) (entailsSubst Mor.fst hle))
  let hQ1LtSnd : C ⊢ₜ ((q₁ ∘ Mor.fst) <ᵣ Mor.snd) :=
    ratLtOfLeOfLt hQ1LeQ2 (andElim1Ctx (andElim2 _ _))
  let hStep : C ⊢ₜ (existsₜ (X := ℚₜ) (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ∘ Mor.fst) :=
    let σ := Mor.pair (Mor.id (X := Γ ×ₜ ℚₜ)) Mor.snd
    let m := Mor.fst (X := Γ) (Y := ℚₜ) ×ₘ (Mor.id (X := ℚₜ))
    let eqEx : (existsₜ (X := ℚₜ) (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ∘ Mor.fst) ≅
        existsₜ (X := ℚₜ) ((((q₁ ∘ Mor.fst) ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd) :=
      existsSubst Mor.fst _ ⟫ existsCong
        (andSubst m _ _ ⟫ andCong
          (ratLtSubst m _ _ ⟫ ratLtCong
            (Protop.Proof.ass q₁ Mor.fst m ⟫ Proof.compCongR q₁ (Proof.fstProdMap Mor.fst Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass q₁ Mor.fst Mor.fst))
            (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd))
          (cutLSubst m (x ∘ Mor.fst) Mor.snd ⟫ cutLCong
            (Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x (Proof.fstProdMap Mor.fst Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
            (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
    let eqSub : (((((q₁ ∘ Mor.fst) ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ∘ σ) ≅
        (((q₁ ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong
          (Protop.Proof.ass (q₁ ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (q₁ ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
           Protop.Proof.rightId (q₁ ∘ Mor.fst))
          (Protop.Proof.pair2 Mor.id Mor.snd))
        (cutLSubst σ _ Mor.snd ⟫ cutLCong
          (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (x ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
           Protop.Proof.rightId (x ∘ Mor.fst))
          (Protop.Proof.pair2 Mor.id Mor.snd))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx)
      (existsIntroCtx Mor.snd (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub)
        (andIntro hQ1LtSnd (andElim2Ctx (andElim2 _ _)))))
  realDRoundedLBwd (existsElimCtx hEx hStep)

def realDUpU {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ}
    (hle : θ ⊢ₜ (r₁ ≤ᵣ r₂)) (hr : θ ⊢ₜ cutU x r₁) : θ ⊢ₜ cutU x r₂ :=
  let hEx := realDRoundedUFwd hr
  let C := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r₁ ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
  let hR1LeR2 : C ⊢ₜ ((r₁ ∘ Mor.fst) ≤ᵣ (r₂ ∘ Mor.fst)) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst r₁ r₂) (entailsSubst Mor.fst hle))
  let hSndLtR2 : C ⊢ₜ (Mor.snd <ᵣ (r₂ ∘ Mor.fst)) :=
    ratLtOfLtOfLe (andElim1Ctx (andElim2 _ _)) hR1LeR2
  let hStep : C ⊢ₜ (existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r₂ ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd) ∘ Mor.fst) :=
    let σ := Mor.pair (Mor.id (X := Γ ×ₜ ℚₜ)) Mor.snd
    let m := Mor.fst (X := Γ) (Y := ℚₜ) ×ₘ (Mor.id (X := ℚₜ))
    let eqEx : (existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r₂ ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd) ∘ Mor.fst) ≅
        existsₜ (X := ℚₜ) ((Mor.snd <ᵣ ((r₂ ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ cutU ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd) :=
      existsSubst Mor.fst _ ⟫ existsCong
        (andSubst m _ _ ⟫ andCong
          (ratLtSubst m _ _ ⟫ ratLtCong
            (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)
            (Protop.Proof.ass r₂ Mor.fst m ⟫ Proof.compCongR r₂ (Proof.fstProdMap Mor.fst Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass r₂ Mor.fst Mor.fst)))
          (cutUSubst m (x ∘ Mor.fst) Mor.snd ⟫ cutUCong
            (Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x (Proof.fstProdMap Mor.fst Mor.id) ⟫
             Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
            (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
    let eqSub : (((Mor.snd <ᵣ ((r₂ ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ cutU ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd) ∘ σ) ≅
        ((Mor.snd <ᵣ (r₂ ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.pair2 Mor.id Mor.snd)
          (Protop.Proof.ass (r₂ ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (r₂ ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
           Protop.Proof.rightId (r₂ ∘ Mor.fst)))
        (cutUSubst σ _ Mor.snd ⟫ cutUCong
          (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (x ∘ Mor.fst) (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
           Protop.Proof.rightId (x ∘ Mor.fst))
          (Protop.Proof.pair2 Mor.id Mor.snd))
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx)
      (existsIntroCtx Mor.snd (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub)
        (andIntro hSndLtR2 (andElim2Ctx (andElim2 _ _)))))
  realDRoundedUBwd (existsElimCtx hEx hStep)

theorem realDDownL_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q₁ q₂ : Γ ⟶ ℚₜ}
    {hle : θ ⊢ₜ (q₁ ≤ᵣ q₂)} {hq : θ ⊢ₜ cutL x q₂}
    (hhle : hle.isPure = Bool.true) (hhq : hq.isPure = Bool.true) :
    (realDDownL hle hq).isPure = Bool.true := by
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedLBwd_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDUpU_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {r₁ r₂ : Γ ⟶ ℚₜ}
    {hle : θ ⊢ₜ (r₁ ≤ᵣ r₂)} {hr : θ ⊢ₜ cutU x r₁}
    (hhle : hle.isPure = Bool.true) (hhr : hr.isPure = Bool.true) :
    (realDUpU hle hr).isPure = Bool.true := by
  have _ := @realDRoundedUFwd_isPure; have _ := @realDRoundedUBwd_isPure
  have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratOb_isPure
  prove_pure

private def realDOrderedUniv :
    Valid (Γ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ))
      ((cutL Mor.fst (Mor.fst ∘ Mor.snd) ∧ₜ cutU Mor.fst (Mor.snd ∘ Mor.snd)) ⇒ₜ
        ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)
  let x : Γ₀ ⟶ ℝ_D := Mor.fst
  let p : Γ₀ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.snd
  let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ p
  let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ p
  let ax : Valid (Γ := Γ₀) (cutOrdered (Mor.fst ∘ (realDInc ∘ x)) (Mor.snd ∘ (realDInc ∘ x))) :=
    andElim1Valid (andElim2Valid (andElim2Valid (andElim2Valid (andElim2Valid
      (validCong (Protop.Proof.ass isDedekindPred realDInc x ⟫ isDedekindRawSubst (realDInc ∘ x) Mor.fst Mor.snd)
        (validSubst x realDAxiomsUniv))))))
  let hElim := forallElimValid ax p
  let σ := Mor.pair (Mor.id (X := Γ₀)) p
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ q :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id p)
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id p)
  let eqL : (((Mor.fst ∘ (realDInc ∘ x)) ∘ Mor.fst) ∘ σ) ≅ (Mor.fst ∘ (realDInc ∘ x)) :=
    Protop.Proof.ass (Mor.fst ∘ (realDInc ∘ x)) Mor.fst σ ⟫
    Proof.compCongR (Mor.fst ∘ (realDInc ∘ x)) (Protop.Proof.pair1 Mor.id p) ⟫
    Protop.Proof.rightId _
  let eqU : (((Mor.snd ∘ (realDInc ∘ x)) ∘ Mor.fst) ∘ σ) ≅ (Mor.snd ∘ (realDInc ∘ x)) :=
    Protop.Proof.ass (Mor.snd ∘ (realDInc ∘ x)) Mor.fst σ ⟫
    Proof.compCongR (Mor.snd ∘ (realDInc ∘ x)) (Protop.Proof.pair1 Mor.id p) ⟫
    Protop.Proof.rightId _
  let eqImp :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (memSubst σ _ _ ⟫ memCong eqQ eqL) (memSubst σ _ _ ⟫ memCong eqR eqU))
      (ratLtSubst σ _ _ ⟫ ratLtCong eqQ eqR)
  validCong eqImp hElim)
  (by dsimp only; exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))

private theorem realDOrderedUniv_isPure : realDOrderedUniv.isPure = Bool.true := by
  have _ := realDAxiomsUniv_isPure; have _ := isDedekindPred_isPure; have _ := realDInc_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  have _ := @isDedekindRawSubst_isPure
  prove_pure

def realDOrdered {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q r : Γ ⟶ ℚₜ}
    (hq : θ ⊢ₜ cutL x q) (hr : θ ⊢ₜ cutU x r) : θ ⊢ₜ (q <ᵣ r) :=
  let m : Γ ⟶ (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.pair x (Mor.pair q r)
  let eqX : (Mor.fst (X := ℝ_D) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ x := Protop.Proof.pair1 x (Mor.pair q r)
  let eqP : (Mor.snd (X := ℝ_D) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ Mor.pair q r := Protop.Proof.pair2 x (Mor.pair q r)
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ q :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqP ⟫ Protop.Proof.pair1 q r
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqP ⟫ Protop.Proof.pair2 q r
  let eqImp :=
    impSubst m _ _ ⟫ impCong
      (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqX eqQ) (cutUSubst m _ _ ⟫ cutUCong eqX eqR))
      (ratLtSubst m _ _ ⟫ ratLtCong eqQ eqR)
  impElim (entailsOfValid θ (validCong eqImp (validSubst m realDOrderedUniv))) (andIntro hq hr)

theorem realDOrdered_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q r : Γ ⟶ ℚₜ}
    {hq : θ ⊢ₜ cutL x q} {hr : θ ⊢ₜ cutU x r}
    (hhq : hq.isPure = Bool.true) (hhr : hr.isPure = Bool.true) :
    (realDOrdered hq hr).isPure = Bool.true := by
  have _ := realDOrderedUniv_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure
  prove_pure

def realDDisjoint {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hqL : θ ⊢ₜ cutL x q) (hqU : θ ⊢ₜ cutU x q) : θ ⊢ₜ ff :=
  ratLtIrrefl (realDOrdered hqL hqU)

theorem realDDisjoint_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {hqL : θ ⊢ₜ cutL x q} {hqU : θ ⊢ₜ cutU x q}
    (hhL : hqL.isPure = Bool.true) (hhU : hqU.isPure = Bool.true) :
    (realDDisjoint hqL hqU).isPure = Bool.true := by
  have _ := @ratLtIrrefl_isPure; have _ := @realDOrdered_isPure
  prove_pure

private def realDLocatedUniv :
    Valid (Γ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ))
      (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
        (cutL Mor.fst (Mor.fst ∘ Mor.snd) ∨ₜ cutU Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)
  let x : Γ₀ ⟶ ℝ_D := Mor.fst
  let p : Γ₀ ⟶ (ℚₜ ×ₜ ℚₜ) := Mor.snd
  let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ p
  let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ p
  let ax : Valid (Γ := Γ₀) (cutLocated (Mor.fst ∘ (realDInc ∘ x)) (Mor.snd ∘ (realDInc ∘ x))) :=
    andElim2Valid (andElim2Valid (andElim2Valid (andElim2Valid (andElim2Valid
      (validCong (Protop.Proof.ass isDedekindPred realDInc x ⟫ isDedekindRawSubst (realDInc ∘ x) Mor.fst Mor.snd)
        (validSubst x realDAxiomsUniv))))))
  let hElim := forallElimValid ax p
  let σ := Mor.pair (Mor.id (X := Γ₀)) p
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ q :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id p)
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id p)
  let eqL : (((Mor.fst ∘ (realDInc ∘ x)) ∘ Mor.fst) ∘ σ) ≅ (Mor.fst ∘ (realDInc ∘ x)) :=
    Protop.Proof.ass (Mor.fst ∘ (realDInc ∘ x)) Mor.fst σ ⟫
    Proof.compCongR (Mor.fst ∘ (realDInc ∘ x)) (Protop.Proof.pair1 Mor.id p) ⟫
    Protop.Proof.rightId _
  let eqU : (((Mor.snd ∘ (realDInc ∘ x)) ∘ Mor.fst) ∘ σ) ≅ (Mor.snd ∘ (realDInc ∘ x)) :=
    Protop.Proof.ass (Mor.snd ∘ (realDInc ∘ x)) Mor.fst σ ⟫
    Proof.compCongR (Mor.snd ∘ (realDInc ∘ x)) (Protop.Proof.pair1 Mor.id p) ⟫
    Protop.Proof.rightId _
  let eqImp :=
    impSubst σ _ _ ⟫ impCong
      (ratLtSubst σ _ _ ⟫ ratLtCong eqQ eqR)
      (orSubst σ _ _ ⟫ orCong (memSubst σ _ _ ⟫ memCong eqQ eqL) (memSubst σ _ _ ⟫ memCong eqR eqU))
  validCong eqImp hElim)
  (by dsimp only; exact validCong_extEq_of_h _ _ (forallElimValid_extEq _ _))

private theorem realDLocatedUniv_isPure : realDLocatedUniv.isPure = Bool.true := by
  have _ := realDAxiomsUniv_isPure; have _ := isDedekindPred_isPure; have _ := realDInc_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  have _ := @isDedekindRawSubst_isPure
  prove_pure

def realDLocated {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_D) {q r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (q <ᵣ r)) : θ ⊢ₜ (cutL x q ∨ₜ cutU x r) :=
  let m : Γ ⟶ (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) := Mor.pair x (Mor.pair q r)
  let eqX : (Mor.fst (X := ℝ_D) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ x := Protop.Proof.pair1 x (Mor.pair q r)
  let eqP : (Mor.snd (X := ℝ_D) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ Mor.pair q r := Protop.Proof.pair2 x (Mor.pair q r)
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ q :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqP ⟫ Protop.Proof.pair1 q r
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ r :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqP ⟫ Protop.Proof.pair2 q r
  let eqImp :=
    impSubst m _ _ ⟫ impCong
      (ratLtSubst m _ _ ⟫ ratLtCong eqQ eqR)
      (orSubst m _ _ ⟫ orCong (cutLSubst m _ _ ⟫ cutLCong eqX eqQ) (cutUSubst m _ _ ⟫ cutUCong eqX eqR))
  impElim (entailsOfValid θ (validCong eqImp (validSubst m realDLocatedUniv))) h

theorem realDLocated_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {q r : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (q <ᵣ r)} (hx : x.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDLocated x h).isPure = Bool.true := by
  have _ := realDLocatedUniv_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure
  prove_pure

private def realDMkValid {Γ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    (hInhL : Valid (existsₜ L))
    (hInhU : Valid (existsₜ U))
    (hRoundL : Valid (forallₜ (L ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (L ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))))
    (hRoundU : Valid (forallₜ (U ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (U ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))))
    (hOrd : Valid (forallₜ (((L ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (U ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))))
    (hLoc : Valid (forallₜ (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ ((L ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (U ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))))) :
    Valid (isDedekindPred ∘ Mor.pair (Mor.curry L) (Mor.curry U)) := Protop.Proof.delayFalse (fun () =>
  let sL := Mor.curry L
  let sU := Mor.curry U
  let raw := Mor.pair sL sU
  let eqSub : (isDedekindPred ∘ raw) ≅ isDedekindRaw sL sU :=
    isDedekindRawSubst raw Mor.fst Mor.snd ⟫
    andCong (existsCong (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair1 sL sU) Mor.fst)))
      (andCong (existsCong (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 sL sU) Mor.fst)))
        (andCong (forallCong (iffCong
          (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair1 sL sU) Mor.fst))
          (existsCong (andCong (Protop.Proof.refl _)
            (memCong (Protop.Proof.refl _) (Proof.compCongL (Proof.compCongL (Protop.Proof.pair1 sL sU) Mor.fst) Mor.fst))))))
          (andCong (forallCong (iffCong
            (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 sL sU) Mor.fst))
            (existsCong (andCong (Protop.Proof.refl _)
              (memCong (Protop.Proof.refl _) (Proof.compCongL (Proof.compCongL (Protop.Proof.pair2 sL sU) Mor.fst) Mor.fst))))))
            (andCong (forallCong (impCong (andCong
              (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair1 sL sU) Mor.fst))
              (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 sL sU) Mor.fst))) (Protop.Proof.refl _)))
              (forallCong (impCong (Protop.Proof.refl _) (orCong
                (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair1 sL sU) Mor.fst))
                (memCong (Protop.Proof.refl _) (Proof.compCongL (Protop.Proof.pair2 sL sU) Mor.fst)))))))))
  let v1 : Valid (cutInhabL sL) :=
    validCong (Protop.Proof.sym (existsCong (memCurry L Mor.fst Mor.snd ⟫
      Proof.compCongR L (Proof.pairEta (X := Γ) (Y := ℚₜ)) ⟫ Protop.Proof.rightId L))) hInhL
  let v2 : Valid (cutInhabU sU) :=
    validCong (Protop.Proof.sym (existsCong (memCurry U Mor.fst Mor.snd ⟫
      Proof.compCongR U (Proof.pairEta (X := Γ) (Y := ℚₜ)) ⟫ Protop.Proof.rightId U))) hInhU
  let v3 : Valid (cutRoundL sL) :=
    let eqMem1 : (Mor.snd ∈ₜ (sL ∘ Mor.fst)) ≅ L :=
      memCurry L Mor.fst Mor.snd ⟫ Proof.compCongR L Proof.pairEta ⟫ Protop.Proof.rightId L
    let eqMem2 : (Mor.snd ∈ₜ ((sL ∘ Mor.fst) ∘ Mor.fst)) ≅ (L ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
      memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.ass sL Mor.fst Mor.fst) ⟫
      memCurry L (Mor.fst ∘ Mor.fst) Mor.snd
    validCong (Protop.Proof.sym (forallCong (iffCong eqMem1 (existsCong (andCong (Protop.Proof.refl _) eqMem2))))) hRoundL
  let v4 : Valid (cutRoundU sU) :=
    let eqMem1 : (Mor.snd ∈ₜ (sU ∘ Mor.fst)) ≅ U :=
      memCurry U Mor.fst Mor.snd ⟫ Proof.compCongR U Proof.pairEta ⟫ Protop.Proof.rightId U
    let eqMem2 : (Mor.snd ∈ₜ ((sU ∘ Mor.fst) ∘ Mor.fst)) ≅ (U ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) :=
      memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.ass sU Mor.fst Mor.fst) ⟫
      memCurry U (Mor.fst ∘ Mor.fst) Mor.snd
    validCong (Protop.Proof.sym (forallCong (iffCong eqMem1 (existsCong (andCong (Protop.Proof.refl _) eqMem2))))) hRoundU
  let eqMemOrdL := memCurry L (Mor.fst (X := Γ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.fst ∘ Mor.snd)
  let eqMemOrdU := memCurry U (Mor.fst (X := Γ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.snd ∘ Mor.snd)
  let v5 : Valid (cutOrdered sL sU) :=
    validCong (Protop.Proof.sym (forallCong (impCong (andCong eqMemOrdL eqMemOrdU) (Protop.Proof.refl _)))) hOrd
  let v6 : Valid (cutLocated sL sU) :=
    validCong (Protop.Proof.sym (forallCong (impCong (Protop.Proof.refl _) (orCong eqMemOrdL eqMemOrdU)))) hLoc
  validCong (Protop.Proof.sym eqSub) (andIntroValid v1 (andIntroValid v2 (andIntroValid v3 (andIntroValid v4 (andIntroValid v5 v6))))))
  (by dsimp only; exact validCong_extEq_of_h _ _ (andIntroValid_extEq _ _))

private theorem realDMkValid_isPure {Γ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMkValid L U hInhL hInhU hRoundL hRoundU hOrd hLoc).isPure = Bool.true := by
  have _ := isDedekindPred_isPure; have _ := @isDedekindRawSubst_isPure
  have _ := ratOb_isPure; have _ := ratLtOp_isPure
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realDMk {Γ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    (hInhL : Valid (existsₜ L))
    (hInhU : Valid (existsₜ U))
    (hRoundL : Valid (forallₜ (L ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (L ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))))
    (hRoundU : Valid (forallₜ (U ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (U ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))))
    (hOrd : Valid (forallₜ (((L ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (U ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))))
    (hLoc : Valid (forallₜ (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ ((L ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (U ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd)))))) :
    Γ ⟶ ℝ_D :=
  compLift isDedekindPred (Mor.pair (Mor.curry L) (Mor.curry U))
    (realDMkValid L U hInhL hInhU hRoundL hRoundU hOrd hLoc)

theorem realDMk_isPure {Γ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc).isPure = Bool.true := by
  have _ := @realDMkValid_isPure; have _ := @compLift_isPure
  have _ := isDedekindPred_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDMkL_cong {Γ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (q : Γ ⟶ ℚₜ) :
    cutL (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc) q ≅ (L ∘ Mor.pair Mor.id q) :=
  memCong (Protop.Proof.refl q)
    (Proof.compCongR Mor.fst (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair1 (Mor.curry L) (Mor.curry U) ⟫
     Protop.Proof.sym (Protop.Proof.rightId (Mor.curry L))) ⟫
  memCurry L Mor.id q

def realDMkU_cong {Γ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (r : Γ ⟶ ℚₜ) :
    cutU (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc) r ≅ (U ∘ Mor.pair Mor.id r) :=
  memCong (Protop.Proof.refl r)
    (Proof.compCongR Mor.snd (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair2 (Mor.curry L) (Mor.curry U) ⟫
     Protop.Proof.sym (Protop.Proof.rightId (Mor.curry U))) ⟫
  memCurry U Mor.id r

theorem realDMkL_cong_isPure {Γ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} {q : Γ ⟶ ℚₜ}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true) (hq : q.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMkL_cong L U q (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
      (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true := by
  have _ := @realDMkValid_isPure; have _ := @compLift_isPure
  have _ := isDedekindPred_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDMkU_cong_isPure {Γ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} {r : Γ ⟶ ℚₜ}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true) (hr : r.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMkU_cong L U r (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
      (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true := by
  have _ := @realDMkValid_isPure; have _ := @compLift_isPure
  have _ := isDedekindPred_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

def compIncCancel {Γ X : Ob} {φ : Pred X} {θ : Pred Γ} {x y : Γ ⟶ Comp φ}
    (h : θ ⊢ₜ ((compInc φ ∘ x) =ₜ (compInc φ ∘ y))) : θ ⊢ₜ (x =ₜ y) :=
  let i := compInc θ
  let hEq : (compInc φ ∘ (x ∘ i)) ≅ (compInc φ ∘ (y ∘ i)) :=
    Protop.Proof.sym (Protop.Proof.ass (compInc φ) x i) ⟫
    eqElim h ⟫
    Protop.Proof.ass (compInc φ) y i
  validCong (Protop.Proof.sym (eqSubstMap i x y)) (eqOfProof (compLiftUnique φ hEq))

theorem compIncCancel_isPure {Γ X : Ob} {φ : Pred X} {θ : Pred Γ} {x y : Γ ⟶ Comp φ}
    {h : θ ⊢ₜ ((compInc φ ∘ x) =ₜ (compInc φ ∘ y))} (hh : h.isPure = Bool.true) :
    (compIncCancel h).isPure = Bool.true := by
  have _ := @compLiftUnique_isPure
  prove_pure

def realDExt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hL : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd ⇔ₜ cutL (y ∘ Mor.fst) Mor.snd))
    (hU : θ ⊢ₜ forallₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd ⇔ₜ cutU (y ∘ Mor.fst) Mor.snd)) :
    θ ⊢ₜ (x =ₜ y) :=
  let eqL := powExtForall (entailsCong (Protop.Proof.refl θ)
    (forallCong (iffCong (memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.sym (cutLAss1 x)))
      (memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.sym (cutLAss1 y))))) hL)
  let eqU := powExtForall (entailsCong (Protop.Proof.refl θ)
    (forallCong (iffCong (memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.sym (cutUAss1 x)))
      (memCong (Protop.Proof.refl Mor.snd) (Protop.Proof.sym (cutUAss1 y))))) hU)
  let eqEta (z : Γ ⟶ CutRaw) : Mor.pair (Mor.fst ∘ z) (Mor.snd ∘ z) ≅ z :=
    Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd z) ⟫ Proof.compCongL Proof.pairEta z ⟫ Protop.Proof.leftId z
  let eqRaw : θ ⊢ₜ ((realDInc ∘ x) =ₜ (realDInc ∘ y)) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (eqEta (realDInc ∘ x)))))
      (eqTrans (eqPairIntro eqL eqU) (entailsOfValid θ (eqOfProof (eqEta (realDInc ∘ y)))))
  compIncCancel eqRaw

def realDExtL {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hL : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd ⇔ₜ cutL (y ∘ Mor.fst) Mor.snd)) :
    θ ⊢ₜ (x =ₜ y) :=
  let oneDir (a b : Γ ⟶ ℝ_D)
      (hAB : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (a ∘ Mor.fst) Mor.snd ⇔ₜ cutL (b ∘ Mor.fst) Mor.snd)) :
      ((θ ∘ Mor.fst) ∧ₜ cutU (a ∘ Mor.fst) Mor.snd) ⊢ₜ cutU (b ∘ Mor.fst) Mor.snd :=
    let C := (θ ∘ Mor.fst) ∧ₜ cutU (a ∘ Mor.fst) Mor.snd
    let r : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let a1 := a ∘ Mor.fst (Y := ℚₜ)
    let b1 := b ∘ Mor.fst (Y := ℚₜ)
    let hEx := realDRoundedUFwd (andElim2 _ _)
    let C2 := (C ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (a1 ∘ Mor.fst) Mor.snd)
    let s : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let hOrd : C2 ⊢ₜ (s <ᵣ (r ∘ Mor.fst)) := andElim1Ctx (andElim2 _ _)
    let hOr : C2 ⊢ₜ (cutL (b1 ∘ Mor.fst) s ∨ₜ cutU (b1 ∘ Mor.fst) (r ∘ Mor.fst)) :=
      realDLocated (b1 ∘ Mor.fst) hOrd
    let hU : C2 ⊢ₜ cutU (b1 ∘ Mor.fst) (r ∘ Mor.fst) :=
      orElimCtx hOr
        (let C3 := C2 ∧ₜ cutL (b1 ∘ Mor.fst) s
         let π : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ Γ := Mor.fst ∘ Mor.fst
         let hΘ : C3 ⊢ₜ (θ ∘ π) :=
           entailsTrans (andElim1 _ _)
             (entailsTrans (andElim1 _ _)
               (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (Protop.Proof.ass θ Mor.fst Mor.fst)
                 (entailsSubst Mor.fst (andElim1 _ _))))
         let hAll := entailsCong (Protop.Proof.refl C3) (forallSubst π _) (entailsTrans hΘ (entailsSubst π hAB))
         let m := π ×ₘ (Mor.id (X := ℚₜ))
         let eqFstZ (z : Γ ⟶ ℝ_D) : (((z ∘ Mor.fst) ∘ m) ∘ Mor.pair Mor.id s) ≅ (z ∘ π) :=
           Protop.Proof.ass (z ∘ Mor.fst) m (Mor.pair Mor.id s) ⟫
           Protop.Proof.ass z Mor.fst (m ∘ Mor.pair Mor.id s) ⟫
           Proof.compCongR z (Protop.Proof.sym (Protop.Proof.ass Mor.fst m (Mor.pair Mor.id s)) ⟫
             Proof.compCongL (Proof.fstProdMap π Mor.id) (Mor.pair Mor.id s) ⟫
             Protop.Proof.ass π Mor.fst (Mor.pair Mor.id s) ⟫
             Proof.compCongR π (Protop.Proof.pair1 Mor.id s) ⟫ Protop.Proof.rightId π)
         let eqSndS : ((Mor.snd (X := Γ) (Y := ℚₜ) ∘ m) ∘ Mor.pair Mor.id s) ≅ s :=
           Proof.compCongL (Proof.sndProdMap π Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Mor.pair Mor.id s) ⟫
           Protop.Proof.pair2 Mor.id s
         let eqBranch (z : Γ ⟶ ℝ_D) : ((cutL (z ∘ Mor.fst) Mor.snd ∘ m) ∘ Mor.pair Mor.id s) ≅ cutL (z ∘ π) s :=
           Protop.Proof.ass (cutL (z ∘ Mor.fst) Mor.snd) m (Mor.pair Mor.id s) ⟫
           cutLSubst (m ∘ Mor.pair Mor.id s) (z ∘ Mor.fst) Mor.snd ⟫
           cutLCong (Protop.Proof.sym (Protop.Proof.ass (z ∘ Mor.fst) m (Mor.pair Mor.id s)) ⟫ eqFstZ z)
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd m (Mor.pair Mor.id s)) ⟫ eqSndS)
         let hIff := entailsCong (Protop.Proof.refl C3)
           (Proof.compCongL (iffSubst m _ _) (Mor.pair Mor.id s) ⟫
            iffSubst (Mor.pair Mor.id s) _ _ ⟫
             iffCong (eqBranch a ⟫ cutLCong (Protop.Proof.sym (Protop.Proof.ass a Mor.fst Mor.fst)) (Protop.Proof.refl s))
               (eqBranch b ⟫ cutLCong (Protop.Proof.sym (Protop.Proof.ass b Mor.fst Mor.fst)) (Protop.Proof.refl s)))
           (forallElim hAll s)
         ffElimCtx (realDDisjoint (impElim (iffElim2 hIff) (andElim2 _ _))
           (entailsTrans (andElim1 _ _) (andElim2Ctx (andElim2 _ _)))) (cutU (b1 ∘ Mor.fst) (r ∘ Mor.fst)))
        (andElim2 _ _)
    existsElimCtx hEx (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (cutUSubst Mor.fst b1 r)) hU)
  let hU : θ ⊢ₜ forallₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd ⇔ₜ cutU (y ∘ Mor.fst) Mor.snd) :=
    let hRev : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (y ∘ Mor.fst) Mor.snd ⇔ₜ cutL (x ∘ Mor.fst) Mor.snd) :=
      forallIntro (let e := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst Mor.fst _) (entailsSubst Mor.fst hL)) Mor.snd
        let m := Mor.fst (X := Γ) (Y := ℚₜ) ×ₘ (Mor.id (X := ℚₜ))
        let eqSide (z : Γ ⟶ ℝ_D) : ((cutL (z ∘ Mor.fst) Mor.snd ∘ m) ∘ Mor.pair Mor.id Mor.snd) ≅ cutL (z ∘ Mor.fst) Mor.snd :=
          Protop.Proof.ass (cutL (z ∘ Mor.fst) Mor.snd) m (Mor.pair Mor.id Mor.snd) ⟫
          cutLSubst (m ∘ Mor.pair Mor.id Mor.snd) (z ∘ Mor.fst) Mor.snd ⟫ cutLCong
            (Protop.Proof.ass z Mor.fst (m ∘ Mor.pair Mor.id Mor.snd) ⟫ Proof.compCongR z
              (Protop.Proof.sym (Protop.Proof.ass Mor.fst m (Mor.pair Mor.id Mor.snd)) ⟫
               Proof.compCongL (Proof.fstProdMap Mor.fst Mor.id) (Mor.pair Mor.id Mor.snd) ⟫
               Protop.Proof.ass Mor.fst Mor.fst (Mor.pair Mor.id Mor.snd) ⟫
               Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id Mor.snd) ⟫
               Protop.Proof.rightId Mor.fst))
            (Protop.Proof.sym (Protop.Proof.ass Mor.snd m (Mor.pair Mor.id Mor.snd)) ⟫
             Proof.compCongL (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd) (Mor.pair Mor.id Mor.snd) ⟫
             Protop.Proof.pair2 Mor.id Mor.snd)
        let eClean := entailsCong (Protop.Proof.refl (θ ∘ Mor.fst))
          (Proof.compCongL (iffSubst m _ _) (Mor.pair Mor.id Mor.snd) ⟫
           iffSubst (Mor.pair Mor.id Mor.snd) _ _ ⟫ iffCong (eqSide x) (eqSide y)) e
        iffIntro (impElim (entailsTrans (andElim1 _ _) (iffElim2 eClean)) (andElim2 _ _))
          (impElim (entailsTrans (andElim1 _ _) (iffElim1 eClean)) (andElim2 _ _)))
    forallIntro (iffIntro (oneDir x y hL) (oneDir y x hRev))
  realDExt hL hU

theorem realDExt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hL : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd ⇔ₜ cutL (y ∘ Mor.fst) Mor.snd)}
    {hU : θ ⊢ₜ forallₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd ⇔ₜ cutU (y ∘ Mor.fst) Mor.snd)}
    (hhL : hL.isPure = Bool.true) (hhU : hU.isPure = Bool.true) :
    (realDExt hL hU).isPure = Bool.true := by
  have _ := @powExtForall_isPure; have _ := @compIncCancel_isPure
  have _ := isDedekindPred_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDExtL_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hL : θ ⊢ₜ forallₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd ⇔ₜ cutL (y ∘ Mor.fst) Mor.snd)}
    (hhL : hL.isPure = Bool.true) :
    (realDExtL hL).isPure = Bool.true := by
  have _ := @realDExt_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDLocated_isPure; have _ := @realDDisjoint_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure
  have _ := ratOb_isPure; have _ := realDInc_isPure
  prove_pure

-- ============================================================
-- 2. Single-Exponential Pure Integer Trisection `dedekindBracketEx`
-- ============================================================

private def intWidenBelow {Γ : Ob} (θ : Pred Γ) (p : Γ ⟶ ℚₜ) :
    θ ⊢ₜ existsₜ (X := ℤₜ) (ratOfInt Mor.snd ≤ᵣ (p ∘ Mor.fst)) :=
  orElimCtx (entailsOfValid θ (ratLeDecidable ratZeroT p))
    (let C1 := θ ∧ₜ (ratZeroT ≤ᵣ p)
     let w := intOfNat (ratFloorNatT p)
     let hLe : C1 ⊢ₜ (ratOfInt w ≤ᵣ p) :=
       predCong (ratLeCong (Protop.Proof.ass ratOfIntMor intOfNatMor (ratFloorNatT p)) (Protop.Proof.refl p))
         (andElim1Ctx (ratFloorNatSpec (andElim2 _ _)))
     let σ := Mor.pair (Mor.id (X := Γ)) w
     let eqSub : ((ratOfInt Mor.snd ≤ᵣ (p ∘ Mor.fst)) ∘ σ) ≅ (ratOfInt w ≤ᵣ p) :=
       ratLeSubst σ _ _ ⟫ ratLeCong (ratOfIntSubst σ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 Mor.id w))
         (Protop.Proof.ass p Mor.fst σ ⟫ Proof.compCongR p (Protop.Proof.pair1 Mor.id w) ⟫ Protop.Proof.rightId p)
     existsIntroCtx w (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqSub) hLe))
    (let C2 := θ ∧ₜ (¬ₜ (ratZeroT ≤ᵣ p))
     let hPLt0 : C2 ⊢ₜ (p <ᵣ ratZeroT) := ratNotLeToLt (andElim2 _ _)
     let np := ratNegT p
     let h0LtNp : C2 ⊢ₜ (ratZeroT <ᵣ np) :=
       predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl np)) (iffValidFwd (ratNegLtIff p ratZeroT) hPLt0)
     let k := natSucT (ratFloorNatT np)
     let hUp : C2 ⊢ₜ (np <ᵣ ratOfNat k) := ratUpperBound C2 np
     let w := intNegT (intOfNat k)
     let hNegNegP : (ratNegT np) ≅ p :=
       ratPoly1 p (.neg (.neg (.atom 0))) (.atom 0) rfl
     let hLe : C2 ⊢ₜ (ratOfInt w ≤ᵣ p) :=
       ratLeOfLt (predCong (ratLtCong
         (Protop.Proof.sym (ratOfIntNeg_cong (intOfNat k) ⟫
           Proof.compCongR ratNeg (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor k))))
         hNegNegP)
         (iffValidFwd (ratNegLtIff np (ratOfNat k)) hUp))
     let _ := h0LtNp
     let σ := Mor.pair (Mor.id (X := Γ)) w
     let eqSub : ((ratOfInt Mor.snd ≤ᵣ (p ∘ Mor.fst)) ∘ σ) ≅ (ratOfInt w ≤ᵣ p) :=
       ratLeSubst σ _ _ ⟫ ratLeCong (ratOfIntSubst σ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 Mor.id w))
         (Protop.Proof.ass p Mor.fst σ ⟫ Proof.compCongR p (Protop.Proof.pair1 Mor.id w) ⟫ Protop.Proof.rightId p)
     existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) hLe))

private def intWidenAbove {Γ : Ob} (θ : Pred Γ) (r : Γ ⟶ ℚₜ) :
    θ ⊢ₜ existsₜ (X := ℤₜ) ((r ∘ Mor.fst) ≤ᵣ ratOfInt Mor.snd) :=
  orElimCtx (entailsOfValid θ (ratLeDecidable ratZeroT r))
    (let C1 := θ ∧ₜ (ratZeroT ≤ᵣ r)
     let k := natSucT (ratFloorNatT r)
     let w := intOfNat k
     let hLe : C1 ⊢ₜ (r ≤ᵣ ratOfInt w) :=
       ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl r)
         (Protop.Proof.ass ratOfIntMor intOfNatMor k)) (ratUpperBound C1 r))
     let σ := Mor.pair (Mor.id (X := Γ)) w
     let eqSub : (((r ∘ Mor.fst) ≤ᵣ ratOfInt Mor.snd) ∘ σ) ≅ (r ≤ᵣ ratOfInt w) :=
       ratLeSubst σ _ _ ⟫ ratLeCong
         (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 Mor.id w) ⟫ Protop.Proof.rightId r)
         (ratOfIntSubst σ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 Mor.id w))
     existsIntroCtx w (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym eqSub) hLe))
    (let C2 := θ ∧ₜ (¬ₜ (ratZeroT ≤ᵣ r))
     let hRLt0 : C2 ⊢ₜ (r <ᵣ ratZeroT) := ratNotLeToLt (andElim2 _ _)
     let nr := ratNegT r
     let h0LeNr : C2 ⊢ₜ (ratZeroT ≤ᵣ nr) :=
       ratLeOfLt (predCong (ratLtCong ratNegZero_cong (Protop.Proof.refl nr)) (iffValidFwd (ratNegLtIff r ratZeroT) hRLt0))
     let m := ratFloorNatT nr
     let hFl : C2 ⊢ₜ (ratOfNat m ≤ᵣ nr) := andElim1Ctx (ratFloorNatSpec h0LeNr)
     let hNegNegR : (ratNegT nr) ≅ r :=
       ratPoly1 r (.neg (.neg (.atom 0))) (.atom 0) rfl
     let w := intNegT (intOfNat m)
     let hLe : C2 ⊢ₜ (r ≤ᵣ ratOfInt w) :=
       predCong (ratLeCong hNegNegR
         (Protop.Proof.sym (ratOfIntNeg_cong (intOfNat m) ⟫
           Proof.compCongR ratNeg (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor m)))))
         (iffValidFwd (ratNegLeIff (ratOfNat m) nr) hFl)
     let σ := Mor.pair (Mor.id (X := Γ)) w
     let eqSub : (((r ∘ Mor.fst) ≤ᵣ ratOfInt Mor.snd) ∘ σ) ≅ (r ≤ᵣ ratOfInt w) :=
       ratLeSubst σ _ _ ⟫ ratLeCong
         (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 Mor.id w) ⟫ Protop.Proof.rightId r)
         (ratOfIntSubst σ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 Mor.id w))
     existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) hLe))

private theorem intWidenBelow_isPure {Γ : Ob} {θ : Pred Γ} {p : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (intWidenBelow θ p).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratFloorNatSpec_isPure
  have _ := @ratNotLeToLt_isPure; have _ := @ratNegLtIff_isPure; have _ := @ratUpperBound_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratOfIntNeg_cong_isPure; have _ := @rNegZero_cong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @predCong_isPure
  have _ := intOb_isPure; have _ := intOfNatMor_isPure; have _ := intNeg_isPure
  have _ := ratOfIntMor_isPure; have _ := ratFloorNat_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private theorem intWidenAbove_isPure {Γ : Ob} {θ : Pred Γ} {r : Γ ⟶ ℚₜ}
    (hθ : θ.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (intWidenAbove θ r).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratFloorNatSpec_isPure
  have _ := @ratNotLeToLt_isPure; have _ := @ratNegLtIff_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratUpperBound_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratOfIntNeg_cong_isPure; have _ := @rNegZero_cong_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @predCong_isPure
  have _ := intOb_isPure; have _ := intOfNatMor_isPure; have _ := intNeg_isPure
  have _ := ratOfIntMor_isPure; have _ := ratFloorNat_isPure; have _ := ratNeg_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratDenPow3Cong {Γ : Ob} (θ : Pred Γ) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratDen (natPredT (natPow3T k)) =ₜ intOfNat (natPow3T k)) :=
  eqCong intOfNatMor (natPosToSucPred (pow3Pos θ k))

private def ratDenPow2Cong {Γ : Ob} (θ : Pred Γ) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratDen (natPredT (natPow2T k)) =ₜ intOfNat (natPow2T k)) :=
  eqCong intOfNatMor (natPosToSucPred (pow2Pos θ k))

private theorem ratDenPow3Cong_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDenPow3Cong θ k).isPure = Bool.true := by
  have _ := @natPosToSucPred_isPure; have _ := @pow3Pos_isPure
  have _ := intOfNatMor_isPure; have _ := pow3_isPure; have _ := predRaw_isPure
  prove_pure

private theorem ratDenPow2Cong_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratDenPow2Cong θ k).isPure = Bool.true := by
  have _ := @natPosToSucPred_isPure; have _ := @pow2Pos_isPure
  have _ := intOfNatMor_isPure; have _ := pow2_isPure; have _ := predRaw_isPure
  prove_pure

private def ratPairScaleThree {Γ : Ob} (θ : Pred Γ) (A : Γ ⟶ ℤₜ) (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (ratPair (intNumT 3 *ᵢ A) (natPredT (natPow3T (natSucT k))) =ₜ
          ratPair A (natPredT (natPow3T k))) :=
  let d' := natPredT (natPow3T k)
  let d₁' := natPredT (natPow3T (natSucT k))
  let hD := ratDenPow3Cong θ k
  let hD1 := ratDenPow3Cong θ (natSucT k)
  let eqP3 : intOfNat (natPow3T (natSucT k)) ≅ (intNumT 3 *ᵢ intOfNat (natPow3T k)) :=
    Proof.compCongR intOfNatMor (pow3Suc_cong k) ⟫ Protop.Proof.sym (intOfNatMul_cong (natNumT 3) (natPow3T k))
  let hD1Mul : θ ⊢ₜ (ratDen d₁' =ₜ (intNumT 3 *ᵢ ratDen d')) :=
    eqTrans hD1 (eqTrans (entailsOfValid θ (eqOfProof eqP3)) (eqBinCong intMul (eqReflEntails θ (intNumT 3)) (eqSymm hD)))
  let hCross : θ ⊢ₜ (((intNumT 3 *ᵢ A) *ᵢ ratDen d') =ₜ (A *ᵢ ratDen d₁')) :=
    eqTrans
      (entailsOfValid θ (eqOfProof (intPoly3 (intNumT 3) A (ratDen d')
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl)))
      (eqBinCong intMul (eqReflEntails θ A) (eqSymm hD1Mul))
  ratPairSound hCross

private theorem ratPairScaleThree_isPure {Γ : Ob} {θ : Pred Γ} {A : Γ ⟶ ℤₜ} {k : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hA : A.isPure = Bool.true) (hk : k.isPure = Bool.true) :
    (ratPairScaleThree θ A k).isPure = Bool.true := by
  have _ := @ratDenPow3Cong_isPure; have _ := @pow3Suc_cong_isPure; have _ := @intOfNatMul_cong_isPure
  have _ := @ratPairSound_isPure; have _ := intRingOps_isPure; have _ := @intPoly3_isPure
  have _ := pow3_isPure; have _ := predRaw_isPure; have _ := intOfNatMor_isPure; have _ := intMul_isPure
  prove_pure

private def ratPairDiff {Γ : Ob} (A B : Γ ⟶ ℤₜ) (d' : Γ ⟶ Ob.nat) :
    (ratPair B d' -ᵣ ratPair A d') ≅ ratPair (B -ᵢ A) d' :=
  let eqAdd : (ratPair B d' -ᵣ ratPair A d') ≅
      ratPair ((B *ᵢ ratDen d') +ᵢ (intNegT A *ᵢ ratDen d')) (dProd d' d') :=
    binCong ratAdd (Protop.Proof.refl (ratPair B d')) (ratNegPair_cong A d') ⟫
    ratAddPair_cong B d' (intNegT A) d'
  let pCross : (((B *ᵢ ratDen d') +ᵢ (intNegT A *ᵢ ratDen d')) *ᵢ ratDen d') ≅
      ((B -ᵢ A) *ᵢ (ratDen d' *ᵢ ratDen d')) :=
    intPoly3 B (ratDen d') (intNegT A)
      (.mul (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 1))) (.atom 1))
      (.mul (.add (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 1))) rfl
  let hSound : Valid (ratPair ((B *ᵢ ratDen d') +ᵢ (intNegT A *ᵢ ratDen d')) (dProd d' d') =ₜ ratPair (B -ᵢ A) d') :=
    validOfTt (ratPairSound (eqTrans
      (entailsOfValid (tt (Γ := Γ)) (eqOfProof pCross))
      (eqBinCong intMul (eqReflEntails (tt (Γ := Γ)) (B -ᵢ A))
        (entailsOfValid (tt (Γ := Γ)) (eqOfProof (Protop.Proof.sym (ratDen_dProd_cong d' d')))))))
  eqAdd ⟫ proofOfEq hSound

private theorem ratPairDiff_isPure {Γ : Ob} {A B : Γ ⟶ ℤₜ} {d' : Γ ⟶ Ob.nat}
    (hA : A.isPure = Bool.true) (hB : B.isPure = Bool.true) (hd' : d'.isPure = Bool.true) :
    (ratPairDiff A B d').isPure = Bool.true := by
  have _ := @ratNegPair_cong_isPure; have _ := @ratAddPair_cong_isPure; have _ := @ratDen_dProd_cong_isPure
  have _ := @ratPairSound_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTt_isPure
  have _ := intRingOps_isPure; have _ := @intPoly3_isPure; have _ := @dProd_isPure
  have _ := ratProj_isPure; have _ := ratAdd_isPure; have _ := intAdd_isPure
  have _ := intNeg_isPure; have _ := intMul_isPure; have _ := intOfNatMor_isPure
  prove_pure

private def trisectBody {Δ : Ob} (x : Δ ⟶ ℝ_D) (W₀ : Δ ⟶ Ob.nat) :
    Pred ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)) :=
  let k : (Δ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let d' := natPredT (natPow3T k)
  let x1 := x ∘ Mor.fst (Y := Ob.nat)
  let A := Mor.fst ∘ (Mor.snd : ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)) ⟶ (ℤₜ ×ₜ ℤₜ))
  let B := Mor.snd ∘ (Mor.snd : ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)) ⟶ (ℤₜ ×ₜ ℤₜ))
  cutL (x1 ∘ Mor.fst) (ratPair A (d' ∘ Mor.fst)) ∧ₜ
  cutU (x1 ∘ Mor.fst) (ratPair B (d' ∘ Mor.fst)) ∧ₜ
  ((B -ᵢ A) ≤ᵢ intOfNat ((natPow2T k *ₙ (W₀ ∘ Mor.fst)) ∘ Mor.fst))

private theorem trisectBody_isPure {Δ : Ob} {x : Δ ⟶ ℝ_D} {W₀ : Δ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hW : W₀.isPure = Bool.true) :
    (trisectBody x W₀).isPure = Bool.true := by
  have _ := @cutL_isPure; have _ := @cutU_isPure
  have _ := pow3_isPure; have _ := pow2_isPure; have _ := predRaw_isPure
  have _ := ratProj_isPure; have _ := intOb_isPure; have _ := intOfNatMor_isPure
  have _ := intAdd_isPure; have _ := intNeg_isPure; have _ := intLeOp_isPure
  prove_pure

def intOne_eq_intOfNatOne {Γ : Ob} :
    (intOneT (Γ := Γ)) ≅ intOfNat (natNumT 1) :=
  Protop.Proof.ass intOfNatMor (Mor.numeral 1) (Mor.bang Γ)

theorem intOne_eq_intOfNatOne_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intOne_eq_intOfNatOne (Γ := Γ)).isPure = Bool.true := by
  have _ := intOfNatMor_isPure; prove_pure

def intThreeMul_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) :
    (intNumT 3 *ᵢ a) ≅ ((a +ᵢ a) +ᵢ a) :=
  let eqThree : intNumT (Γ := Γ) 3 ≅ ((intOneT +ᵢ intOneT) +ᵢ intOneT) :=
    Protop.Proof.sym
      (binCong intAdd
        (binCong intAdd intOne_eq_intOfNatOne intOne_eq_intOfNatOne ⟫
         intOfNatAdd_cong (natNumT 1) (natNumT 1))
        intOne_eq_intOfNatOne ⟫
       intOfNatAdd_cong (natNumT 1 +ₙ natNumT 1) (natNumT 1) ⟫
       Proof.compCongR intOfNatMor (binCong add (natNumAdd_cong 1 1) (Protop.Proof.refl _) ⟫ natNumAdd_cong 2 1))
  binCong intMul eqThree (Protop.Proof.refl a) ⟫
  intPoly2 intOneT a
    (.mul (.add (.add (.atom 0) (.atom 0)) (.atom 0)) (.atom 1))
    (.add (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) (.mul (.atom 0) (.atom 1))) rfl ⟫
  binCong intAdd (binCong intAdd (intMulOneL_cong a) (intMulOneL_cong a)) (intMulOneL_cong a)

theorem intThreeMul_cong_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intThreeMul_cong a).isPure = Bool.true := by
  have _ := @intOne_eq_intOfNatOne_isPure; have _ := @intOfNatAdd_cong_isPure
  have _ := @natNumAdd_cong_isPure; have _ := intRingOps_isPure
  have _ := @intPoly2_isPure; have _ := @rMulOneL_cong_isPure
  have _ := intOfNatMor_isPure; have _ := intOneUniv_isPure
  have _ := intMul_isPure; have _ := intAdd_isPure
  prove_pure

def expBoundTight : Ob.nat ⟶ Ob.nat :=
  Protop.expBoundLin

def expBoundTightT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  expBoundTight ∘ n

def expBoundTightSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (expBoundTightT n ∘ σ) ≅ expBoundTightT (n ∘ σ) :=
  Protop.Proof.ass expBoundTight n σ

def expBoundTightCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (h : n₁ ≅ n₂) :
    expBoundTightT n₁ ≅ expBoundTightT n₂ :=
  Proof.compCongR expBoundTight h

theorem expBoundTight_isPure : expBoundTight.isPure = Bool.true :=
  Protop.expBoundLin_isPure

theorem expBoundTightT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (expBoundTightT n).isPure = Bool.true := by
  have _ := expBoundTight_isPure; prove_pure

theorem expBoundTightSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundTightSubst σ n).isPure = Bool.true := by
  have _ := expBoundTight_isPure; prove_pure

theorem expBoundTightCong_isPure {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {h : n₁ ≅ n₂}
    (hh : h.isPure = Bool.true) :
    (expBoundTightCong h).isPure = Bool.true := by
  have _ := expBoundTight_isPure; prove_pure

def expBoundTightGe {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (n ≤ₙ natPow2T (expBoundTightT n)) :=
  expBoundLinGe θ n

theorem expBoundTightGe_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (expBoundTightGe θ n).isPure = Bool.true :=
  expBoundLinGe_isPure hθ hn

def ratPow2InvWitnessFast {Γ : Ob} (ε : Γ ⟶ ℚₜ) : Γ ⟶ Ob.nat :=
  expBoundTightT (natSucT (ratFloorNatT (ratInvTotalT ε)))

def ratPow2InvWitnessFastSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (ε : Γ ⟶ ℚₜ) :
    (ratPow2InvWitnessFast ε ∘ σ) ≅ ratPow2InvWitnessFast (ε ∘ σ) :=
  expBoundTightSubst σ _ ⟫
  expBoundTightCong (Protop.Proof.ass Mor.suc _ σ ⟫
    Proof.compCongR Mor.suc (ratFloorNatSubst σ _ ⟫ ratFloorNatCong (Protop.Proof.ass ratInvTotal ε σ)))

def ratPow2InvWitnessFastCong {Γ : Ob} {ε₁ ε₂ : Γ ⟶ ℚₜ} (h : ε₁ ≅ ε₂) :
    ratPow2InvWitnessFast ε₁ ≅ ratPow2InvWitnessFast ε₂ :=
  expBoundTightCong (Proof.compCongR Mor.suc (ratFloorNatCong (Proof.compCongR ratInvTotal h)))

theorem ratPow2InvWitnessFast_isPure {Γ : Ob} {ε : Γ ⟶ ℚₜ} (hε : ε.isPure = Bool.true) :
    (ratPow2InvWitnessFast ε).isPure = Bool.true := by
  have _ := expBoundTight_isPure; have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  prove_pure

theorem ratPow2InvWitnessFastSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {ε : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (ratPow2InvWitnessFastSubst σ ε).isPure = Bool.true := by
  have _ := expBoundTight_isPure; have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  have _ := @expBoundTightSubst_isPure; have _ := @expBoundTightCong_isPure
  have _ := @ratFloorNatSubst_isPure; have _ := @ratFloorNatCong_isPure
  prove_pure

theorem ratPow2InvWitnessFastCong_isPure {Γ : Ob} {ε₁ ε₂ : Γ ⟶ ℚₜ} {h : ε₁ ≅ ε₂}
    (hh : h.isPure = Bool.true) :
    (ratPow2InvWitnessFastCong h).isPure = Bool.true := by
  have _ := expBoundTight_isPure; have _ := ratFloorNat_isPure; have _ := ratInvTotal_isPure
  have _ := @expBoundTightCong_isPure; have _ := @ratFloorNatCong_isPure
  prove_pure

def ratPow2InvLtFast {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (ratZeroT <ᵣ ε)) :
    θ ⊢ₜ (ratPow2InvT (ratPow2InvWitnessFast ε) <ᵣ ε) :=
  let k := ratPow2InvWitnessFast ε
  let n := natSucT (ratFloorNatT (ratInvTotalT ε))
  let hNe : θ ⊢ₜ (¬ₜ (ε =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) h)))
  let hInvProd : θ ⊢ₜ ((ε *ᵣ ratInvTotalT ε) =ₜ ratOneT) := ratMulInvR hNe
  let hInvLtN : θ ⊢ₜ (ratInvTotalT ε <ᵣ ratOfNat n) := ratUpperBound θ (ratInvTotalT ε)
  let hNLePow : θ ⊢ₜ (ratOfNat n ≤ᵣ ratOfNat (natPow2T k)) :=
    iffValidBwd (ratOfNatLeIff n (natPow2T k)) (expBoundTightGe θ n)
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
    (binCong ratMul (ratPow2InvMulPow2_cong k) (Protop.Proof.refl ε) ⟫ ratMulOneL_cong ε)) hRew2

theorem ratPow2InvLtFast_isPure {Γ : Ob} {θ : Pred Γ} {ε : Γ ⟶ ℚₜ} {h : θ ⊢ₜ (ratZeroT <ᵣ ε)}
    (hh : h.isPure = Bool.true) :
    (ratPow2InvLtFast h).isPure = Bool.true := by
  have _ := @ratPow2InvWitnessFast_isPure; have _ := @expBoundTightGe_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @predEqCongR_isPure; have _ := @predEqCongL_isPure
  have _ := @ratMulInvR_isPure; have _ := @ratUpperBound_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @iffValidBwd_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratMulPos_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratMulLtMonoR_isPure; have _ := @ratPoly3_isPure
  have _ := ratRingOps_isPure; have _ := @rMulOneL_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @predCong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratInvTotal_isPure; have _ := ratFloorNat_isPure
  have _ := ratOfNatMor_isPure; have _ := ratLtOp_isPure; have _ := ratMul_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := pow2_isPure
  prove_pure

private def dedekindTrisectInt {Δ : Ob} (θ : Pred Δ) (x : Δ ⟶ ℝ_D)
    (A₀ B₀ : Δ ⟶ ℤₜ) (W₀ k : Δ ⟶ Ob.nat)
    (hL : θ ⊢ₜ cutL x (ratOfInt A₀))
    (hU : θ ⊢ₜ cutU x (ratOfInt B₀))
    (hW : θ ⊢ₜ (intOfNat W₀ =ₜ (B₀ -ᵢ A₀))) :
    θ ⊢ₜ (existsₜ (trisectBody x W₀) ∘ Mor.pair Mor.id k) :=
  let φ : Pred (Δ ×ₜ Ob.nat) := existsₜ (trisectBody x W₀)
  let pZ := Mor.pair (Mor.id (X := Δ)) (natZeroT (Γ := Δ))
  let hZero : θ ⊢ₜ (φ ∘ pZ) :=
    let eqEx : (φ ∘ pZ) ≅ existsₜ (trisectBody x W₀ ∘ (pZ ×ₘ (Mor.id (X := ℤₜ ×ₜ ℤₜ)))) :=
      existsSubst pZ _
    let σ := Mor.pair (Mor.id (X := Δ)) (Mor.pair A₀ B₀)
    let m := pZ ×ₘ (Mor.id (X := ℤₜ ×ₜ ℤₜ))
    let q := m ∘ σ
    let eqQ1 : ((Mor.fst ∘ m) ∘ σ) ≅ pZ :=
      Proof.compCongL (Proof.fstProdMap pZ Mor.id) σ ⟫
      Protop.Proof.ass pZ Mor.fst σ ⟫
      Proof.compCongR pZ (Protop.Proof.pair1 Mor.id (Mor.pair A₀ B₀)) ⟫ Protop.Proof.rightId pZ
    let eqQ2 : ((Mor.snd ∘ m) ∘ σ) ≅ Mor.pair A₀ B₀ :=
      Proof.compCongL (Proof.sndProdMap pZ Mor.id ⟫ Protop.Proof.leftId Mor.snd) σ ⟫
      Protop.Proof.pair2 Mor.id (Mor.pair A₀ B₀)
    let eqQ1q : (Mor.fst ∘ q) ≅ pZ := Protop.Proof.sym (Protop.Proof.ass Mor.fst m σ) ⟫ eqQ1
    let eqQ2q : (Mor.snd ∘ q) ≅ Mor.pair A₀ B₀ := Protop.Proof.sym (Protop.Proof.ass Mor.snd m σ) ⟫ eqQ2
    let eqFst1 : (Mor.fst ∘ (Mor.fst ∘ q)) ≅ Mor.id (X := Δ) :=
      Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst q) ⟫
      Protop.Proof.ass Mor.fst Mor.fst q ⟫ Proof.compCongR Mor.fst eqQ1q ⟫ Protop.Proof.pair1 Mor.id natZeroT
    let eqK0 : (Mor.snd ∘ (Mor.fst ∘ q)) ≅ natZeroT :=
      Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst q) ⟫
      Protop.Proof.ass Mor.snd Mor.fst q ⟫ Proof.compCongR Mor.snd eqQ1q ⟫ Protop.Proof.pair2 Mor.id natZeroT
    let eqD0 : (natPredT (natPow3T (Mor.snd (X := Δ) (Y := Ob.nat))) ∘ (Mor.fst ∘ q)) ≅ natZeroT :=
      Protop.Proof.ass predRaw _ (Mor.fst ∘ q) ⟫ Proof.compCongR predRaw
        (Protop.Proof.ass pow3 Mor.snd (Mor.fst ∘ q) ⟫ Proof.compCongR pow3 eqK0 ⟫ pow3Zero_cong ⟫
          natNumSuc_cong 0) ⟫ predSuc_cong natZeroT
    let eqA0 : ((Mor.fst ∘ Mor.snd) ∘ q) ≅ A₀ := Protop.Proof.ass Mor.fst Mor.snd q ⟫ Proof.compCongR Mor.fst eqQ2q ⟫ Protop.Proof.pair1 A₀ B₀
    let eqB0 : ((Mor.snd ∘ Mor.snd) ∘ q) ≅ B₀ := Protop.Proof.ass Mor.snd Mor.snd q ⟫ Proof.compCongR Mor.snd eqQ2q ⟫ Protop.Proof.pair2 A₀ B₀
    let eqPow0 : (((natPow2T Mor.snd *ₙ (W₀ ∘ Mor.fst)) ∘ Mor.fst) ∘ q) ≅ W₀ :=
      Protop.Proof.ass (natPow2T Mor.snd *ₙ (W₀ ∘ Mor.fst)) Mor.fst q ⟫
      binComp mul (Mor.fst ∘ q) _ _ ⟫
      binCong mul (Protop.Proof.ass pow2 Mor.snd (Mor.fst ∘ q) ⟫ Proof.compCongR pow2 eqK0 ⟫ pow2Zero_cong)
        (Protop.Proof.ass W₀ Mor.fst (Mor.fst ∘ q) ⟫ Proof.compCongR W₀ eqFst1 ⟫ Protop.Proof.rightId W₀) ⟫
      mulOneL_cong W₀
    let eqBody : ((trisectBody x W₀ ∘ m) ∘ σ) ≅
        (cutL x (ratPair A₀ natZeroT) ∧ₜ cutU x (ratPair B₀ natZeroT) ∧ₜ ((B₀ -ᵢ A₀) ≤ᵢ intOfNat W₀)) :=
      Protop.Proof.ass (trisectBody x W₀) m σ ⟫
      andSubst q _ _ ⟫ andCong
        (cutLSubst q _ _ ⟫ cutLCong (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst q ⟫ Protop.Proof.ass x Mor.fst (Mor.fst ∘ q) ⟫ Proof.compCongR x eqFst1 ⟫ Protop.Proof.rightId x)
          (ratPairComp q _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong eqA0 (Protop.Proof.ass (natPredT (natPow3T Mor.snd)) Mor.fst q ⟫ eqD0))))
        (andSubst q _ _ ⟫ andCong
          (cutUSubst q _ _ ⟫ cutUCong (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst q ⟫ Protop.Proof.ass x Mor.fst (Mor.fst ∘ q) ⟫ Proof.compCongR x eqFst1 ⟫ Protop.Proof.rightId x)
            (ratPairComp q _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong eqB0 (Protop.Proof.ass (natPredT (natPow3T Mor.snd)) Mor.fst q ⟫ eqD0))))
          (intLeSubst q _ _ ⟫ intLeCong (binComp intAdd q _ _ ⟫ binCong intAdd eqB0 (Protop.Proof.ass intNeg _ q ⟫ Proof.compCongR intNeg eqA0))
            (intOfNatSubst q _ ⟫ Proof.compCongR intOfNatMor eqPow0)))
    let hL0 := entailsCong (Protop.Proof.refl θ) (cutLCong (Protop.Proof.refl x) (ratOfIntPair_cong A₀)) hL
    let hU0 := entailsCong (Protop.Proof.refl θ) (cutUCong (Protop.Proof.refl x) (ratOfIntPair_cong B₀)) hU
    let hW0 : θ ⊢ₜ ((B₀ -ᵢ A₀) ≤ᵢ intOfNat W₀) :=
      predEqCongR intLeOp (B₀ -ᵢ A₀) (eqSymm hW) (intLeRefl θ (B₀ -ᵢ A₀))
    entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqEx)
      (existsIntroCtx (Mor.pair A₀ B₀) (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqBody)
        (andIntro hL0 (andIntro hU0 hW0))))
  let mStep := Mor.id (X := Δ) ×ₘ Mor.suc
  let hStep : ((θ ∘ Mor.fst) ∧ₜ φ) ⊢ₜ (φ ∘ mStep) :=
    let C := (((θ ∘ Mor.fst) ∧ₜ φ) ∘ Mor.fst) ∧ₜ trisectBody x W₀
    let xC := (x ∘ Mor.fst) ∘ Mor.fst (X := Δ ×ₜ Ob.nat) (Y := ℤₜ ×ₜ ℤₜ)
    let kC : ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)) ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let W₀C : ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)) ⟶ Ob.nat := (W₀ ∘ Mor.fst) ∘ Mor.fst
    let AC : _ ⟶ ℤₜ := Mor.fst ∘ Mor.snd
    let BC : _ ⟶ ℤₜ := Mor.snd ∘ Mor.snd
    let dC' := natPredT (natPow3T kC)
    let dC1' := natPredT (natPow3T (natSucT kC))
    let eqDC' : (natPredT (natPow3T (Mor.snd (X := Δ) (Y := Ob.nat))) ∘ Mor.fst (Y := ℤₜ ×ₜ ℤₜ)) ≅ dC' :=
      Protop.Proof.ass predRaw _ Mor.fst ⟫ Proof.compCongR predRaw (Protop.Proof.ass pow3 Mor.snd Mor.fst)
    let hCL : C ⊢ₜ cutL xC (ratPair AC dC') :=
      entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.refl xC)
        (Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.refl AC) eqDC')))
        (andElim1Ctx (andElim2 _ _))
    let hCU : C ⊢ₜ cutU xC (ratPair BC dC') :=
      entailsCong (Protop.Proof.refl C) (cutUCong (Protop.Proof.refl xC)
        (Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.refl BC) eqDC')))
        (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
    let hCW : C ⊢ₜ ((BC -ᵢ AC) ≤ᵢ intOfNat (natPow2T kC *ₙ W₀C)) :=
      entailsCong (Protop.Proof.refl C)
        (intLeCong (Protop.Proof.refl (BC -ᵢ AC)) (Proof.compCongR intOfNatMor
          (binComp mul Mor.fst _ _ ⟫ binCong mul (Protop.Proof.ass pow2 Mor.snd Mor.fst) (Protop.Proof.refl W₀C))))
        (andElim2Ctx (andElim2Ctx (andElim2 _ _)))
    let hALtB : C ⊢ₜ (AC <ᵢ BC) :=
      let hPos : C ⊢ₜ (intZeroT <ᵢ ratDen dC') := ratDenPos C dC'
      intMulLtCancelR hPos (predCong (ratLtPair_cong AC dC' BC dC') (realDOrdered hCL hCU))
    let n₁ := (AC +ᵢ AC) +ᵢ BC
    let n₂ := AC +ᵢ (BC +ᵢ BC)
    let m₁ := ratPair n₁ dC1'
    let m₂ := ratPair n₂ dC1'
    let hn1Lt2 : C ⊢ₜ (n₁ <ᵢ n₂) :=
      let hPosDiff : C ⊢ₜ (intZeroT <ᵢ (n₂ -ᵢ n₁)) :=
        predCong (intLtCong (Protop.Proof.refl intZeroT)
          (intPoly2 AC BC (.sub (.atom 1) (.atom 0))
            (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.add (.atom 0) (.atom 0)) (.atom 1))) rfl))
          (iffValidFwd (intSubPosIff AC BC) hALtB)
      iffValidBwd (intSubPosIff n₁ n₂) hPosDiff
    let hm1Lt2 : C ⊢ₜ (m₁ <ᵣ m₂) :=
      predCong (Protop.Proof.sym (ratLtPair_cong n₁ dC1' n₂ dC1')) (intMulLtMonoR hn1Lt2 (ratDenPos C dC1'))
    let hWidth2 {P : Pred ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ))}
        (hP : P ⊢ₜ ((BC -ᵢ AC) ≤ᵢ intOfNat (natPow2T kC *ₙ W₀C)))
        (A' B' : _ ⟶ ℤₜ) (eqDiff : (B' -ᵢ A') ≅ ((BC -ᵢ AC) +ᵢ (BC -ᵢ AC))) :
        P ⊢ₜ ((B' -ᵢ A') ≤ᵢ intOfNat (natPow2T (natSucT kC) *ₙ W₀C)) :=
      let eqR : (natPow2T kC *ₙ W₀C) +ₙ (natPow2T kC *ₙ W₀C) ≅ (natPow2T (natSucT kC) *ₙ W₀C) :=
        Protop.Proof.sym
          (binCong mul (pow2Suc_cong kC) (Protop.Proof.refl W₀C) ⟫
           mulDistribR_cong (natPow2T kC) (natPow2T kC) W₀C)
      predCong (intLeCong (Protop.Proof.sym eqDiff)
        (intOfNatAdd_cong _ _ ⟫ Proof.compCongR intOfNatMor eqR)) (intAddLeMono hP hP)
    let mkBranch {C' : Pred _} (A' B' : _ ⟶ ℤₜ)
        (hL' : C' ⊢ₜ cutL xC (ratPair A' dC1'))
        (hU' : C' ⊢ₜ cutU xC (ratPair B' dC1'))
        (hW' : C' ⊢ₜ ((B' -ᵢ A') ≤ᵢ intOfNat (natPow2T (natSucT kC) *ₙ W₀C))) :
        C' ⊢ₜ ((φ ∘ mStep) ∘ Mor.fst) :=
      let m := (mStep ∘ Mor.fst) ×ₘ (Mor.id (X := ℤₜ ×ₜ ℤₜ))
      let eqEx : ((φ ∘ mStep) ∘ Mor.fst) ≅ existsₜ (trisectBody x W₀ ∘ m) :=
        Protop.Proof.ass φ mStep Mor.fst ⟫ existsSubst (mStep ∘ Mor.fst) _
      let σ := Mor.pair (Mor.id (X := ((Δ ×ₜ Ob.nat) ×ₜ (ℤₜ ×ₜ ℤₜ)))) (Mor.pair A' B')
      let q := m ∘ σ
      let eqQ1q : (Mor.fst ∘ q) ≅ (mStep ∘ Mor.fst) :=
        Protop.Proof.sym (Protop.Proof.ass Mor.fst m σ) ⟫
        Proof.compCongL (Proof.fstProdMap (mStep ∘ Mor.fst) Mor.id) σ ⟫
        Protop.Proof.ass (mStep ∘ Mor.fst) Mor.fst σ ⟫
        Proof.compCongR (mStep ∘ Mor.fst) (Protop.Proof.pair1 Mor.id (Mor.pair A' B')) ⟫ Protop.Proof.rightId _
      let eqQ2q : (Mor.snd ∘ q) ≅ Mor.pair A' B' :=
        Protop.Proof.sym (Protop.Proof.ass Mor.snd m σ) ⟫
        Proof.compCongL (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd) σ ⟫
        Protop.Proof.pair2 Mor.id (Mor.pair A' B')
      let eqFst : (Mor.fst ∘ (Mor.fst ∘ q)) ≅ (Mor.fst ∘ Mor.fst) :=
        Proof.compCongR Mor.fst eqQ1q ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.fst mStep Mor.fst) ⟫
        Proof.compCongL (Proof.fstProdMap Mor.id Mor.suc ⟫ Protop.Proof.leftId Mor.fst) Mor.fst
      let eqKS : (Mor.snd ∘ (Mor.fst ∘ q)) ≅ natSucT kC :=
        Proof.compCongR Mor.snd eqQ1q ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd mStep Mor.fst) ⟫
        Proof.compCongL (Proof.sndProdMap Mor.id Mor.suc) Mor.fst ⟫ Protop.Proof.ass Mor.suc Mor.snd Mor.fst
      let eqDS : ((natPredT (natPow3T (Mor.snd (X := Δ) (Y := Ob.nat))) ∘ Mor.fst) ∘ q) ≅ dC1' :=
        Protop.Proof.ass (natPredT (natPow3T Mor.snd)) Mor.fst q ⟫
        Protop.Proof.ass predRaw _ (Mor.fst ∘ q) ⟫ Proof.compCongR predRaw
          (Protop.Proof.ass pow3 Mor.snd (Mor.fst ∘ q) ⟫ Proof.compCongR pow3 eqKS)
      let eqA' : ((Mor.fst ∘ Mor.snd) ∘ q) ≅ A' := Protop.Proof.ass Mor.fst Mor.snd q ⟫ Proof.compCongR Mor.fst eqQ2q ⟫ Protop.Proof.pair1 A' B'
      let eqB' : ((Mor.snd ∘ Mor.snd) ∘ q) ≅ B' := Protop.Proof.ass Mor.snd Mor.snd q ⟫ Proof.compCongR Mor.snd eqQ2q ⟫ Protop.Proof.pair2 A' B'
      let eqPowS : (((natPow2T Mor.snd *ₙ (W₀ ∘ Mor.fst)) ∘ Mor.fst) ∘ q) ≅ (natPow2T (natSucT kC) *ₙ W₀C) :=
        Protop.Proof.ass (natPow2T Mor.snd *ₙ (W₀ ∘ Mor.fst)) Mor.fst q ⟫
        binComp mul (Mor.fst ∘ q) _ _ ⟫
        binCong mul (Protop.Proof.ass pow2 Mor.snd (Mor.fst ∘ q) ⟫ Proof.compCongR pow2 eqKS)
          (Protop.Proof.ass W₀ Mor.fst (Mor.fst ∘ q) ⟫ Proof.compCongR W₀ eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass W₀ Mor.fst Mor.fst))
      let eqBody : ((trisectBody x W₀ ∘ m) ∘ σ) ≅
          (cutL xC (ratPair A' dC1') ∧ₜ cutU xC (ratPair B' dC1') ∧ₜ ((B' -ᵢ A') ≤ᵢ intOfNat (natPow2T (natSucT kC) *ₙ W₀C))) :=
        Protop.Proof.ass (trisectBody x W₀) m σ ⟫
        andSubst q _ _ ⟫ andCong
          (cutLSubst q _ _ ⟫ cutLCong
            (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst q ⟫ Protop.Proof.ass x Mor.fst (Mor.fst ∘ q) ⟫
             Proof.compCongR x eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
            (ratPairComp q _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong eqA' eqDS)))
          (andSubst q _ _ ⟫ andCong
            (cutUSubst q _ _ ⟫ cutUCong
              (Protop.Proof.ass (x ∘ Mor.fst) Mor.fst q ⟫ Protop.Proof.ass x Mor.fst (Mor.fst ∘ q) ⟫
               Proof.compCongR x eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst))
              (ratPairComp q _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong eqB' eqDS)))
            (intLeSubst q _ _ ⟫ intLeCong (binComp intAdd q _ _ ⟫ binCong intAdd eqB' (Protop.Proof.ass intNeg _ q ⟫ Proof.compCongR intNeg eqA'))
              (intOfNatSubst q _ ⟫ Proof.compCongR intOfNatMor eqPowS)))
      entailsCong (Protop.Proof.refl C') (Protop.Proof.sym eqEx)
        (existsIntroCtx (Mor.pair A' B') (entailsCong (Protop.Proof.refl C') (Protop.Proof.sym eqBody)
          (andIntro hL' (andIntro hU' hW'))))
    let hBody : C ⊢ₜ ((φ ∘ mStep) ∘ Mor.fst) :=
      orElimCtx (realDLocated xC hm1Lt2)
        (let C1 := C ∧ₜ cutL xC m₁
         let B' := intNumT 3 *ᵢ BC
         let hU' : C1 ⊢ₜ cutU xC (ratPair B' dC1') :=
           predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ xC))
             (eqSymm (ratPairScaleThree C1 BC kC))
             (entailsTrans (andElim1 _ _) hCU)
         let eqDiff1 : (B' -ᵢ n₁) ≅ ((BC -ᵢ AC) +ᵢ (BC -ᵢ AC)) :=
           binCong intAdd (intThreeMul_cong BC) (Protop.Proof.refl (intNegT n₁)) ⟫
           intPoly2 AC BC
             (.sub (.add (.add (.atom 1) (.atom 1)) (.atom 1)) (.add (.add (.atom 0) (.atom 0)) (.atom 1)))
             (.add (.sub (.atom 1) (.atom 0)) (.sub (.atom 1) (.atom 0))) rfl
         let hW' := hWidth2 (entailsTrans (andElim1 _ _) hCW) n₁ B' eqDiff1
         mkBranch n₁ B' (andElim2 _ _) hU' hW')
        (let C2 := C ∧ₜ cutU xC m₂
         let A' := intNumT 3 *ᵢ AC
         let hL' : C2 ⊢ₜ cutL xC (ratPair A' dC1') :=
           predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ xC))
             (eqSymm (ratPairScaleThree C2 AC kC))
             (entailsTrans (andElim1 _ _) hCL)
         let eqDiff2 : (n₂ -ᵢ A') ≅ ((BC -ᵢ AC) +ᵢ (BC -ᵢ AC)) :=
           binCong intAdd (Protop.Proof.refl n₂) (Proof.compCongR intNeg (intThreeMul_cong AC)) ⟫
           intPoly2 AC BC
             (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.add (.add (.atom 0) (.atom 0)) (.atom 0)))
             (.add (.sub (.atom 1) (.atom 0)) (.sub (.atom 1) (.atom 0))) rfl
         let hW' := hWidth2 (entailsTrans (andElim1 _ _) hCW) A' n₂ eqDiff2
         mkBranch A' n₂ hL' (andElim2 _ _) hW')
    existsElimCtx (andElim2 _ _) hBody
  natIndAt φ hZero hStep k

private theorem dedekindTrisectInt_isPure {Δ : Ob} {θ : Pred Δ} {x : Δ ⟶ ℝ_D}
    {A₀ B₀ : Δ ⟶ ℤₜ} {W₀ k : Δ ⟶ Ob.nat}
    {hL : θ ⊢ₜ cutL x (ratOfInt A₀)} {hU : θ ⊢ₜ cutU x (ratOfInt B₀)}
    {hW : θ ⊢ₜ (intOfNat W₀ =ₜ (B₀ -ᵢ A₀))}
    (hhL : hL.isPure = Bool.true) (hhU : hU.isPure = Bool.true) (hhW : hW.isPure = Bool.true)
    (hk : k.isPure = Bool.true) :
    (dedekindTrisectInt θ x A₀ B₀ W₀ k hL hU hW).isPure = Bool.true := by
  have _ := @trisectBody_isPure; have _ := @natIndAt_isPure
  have _ := @pow3Zero_cong_isPure; have _ := @pow2Zero_cong_isPure
  have _ := @pow2Suc_cong_isPure; have _ := @predSuc_cong_isPure; have _ := @natNumSuc_cong_isPure
  have _ := @mulOneL_cong_isPure; have _ := @mulDistribR_cong_isPure
  have _ := @ratOfIntPair_cong_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure; have _ := @ratPairComp_isPure
  have _ := @intLeRefl_isPure; have _ := @predEqCongR_isPure; have _ := @ratDenPos_isPure
  have _ := @intMulLtCancelR_isPure; have _ := @ratLtPair_cong_isPure; have _ := @realDOrdered_isPure
  have _ := @intSubPosIff_isPure; have _ := @intMulLtMonoR_isPure
  have _ := @intAddLeMono_isPure; have _ := @intOfNatAdd_cong_isPure; have _ := @realDLocated_isPure
  have _ := @ratPairScaleThree_isPure; have _ := @intThreeMul_cong_isPure; have _ := @intPoly2_isPure
  have _ := intRingOps_isPure; have _ := ratProj_isPure; have _ := pow3_isPure; have _ := pow2_isPure
  have _ := predRaw_isPure; have _ := intOfNatMor_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := intLeOp_isPure; have _ := intLtOp_isPure; have _ := realDInc_isPure
  prove_pure

def bracketTarget {Γ : Ob} (x : Γ ⟶ ℝ_D) (n : Γ ⟶ Ob.nat) : Pred (Γ ×ₜ (ℚₜ ×ₜ ℚₜ)) :=
  cutL (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ
  cutU (x ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
  (((Mor.snd ∘ Mor.snd) -ᵣ (Mor.fst ∘ Mor.snd)) ≤ᵣ ratPow2InvT (n ∘ Mor.fst))

theorem bracketTarget_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {n : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (bracketTarget x n).isPure = Bool.true := by
  have _ := @cutL_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratLeOp_isPure
  prove_pure

def bracketTargetSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x : Γ ⟶ ℝ_D) (n : Γ ⟶ Ob.nat) :
    (bracketTarget x n ∘ (σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ)))) ≅ bracketTarget (x ∘ σ) (n ∘ σ) :=
  let m := σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
  let eqFst : (Mor.fst (X := Γ) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqSnd : (Mor.snd (X := Γ) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqQ : ((Mor.fst ∘ Mor.snd) ∘ m) ≅ (Mor.fst ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqR : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ Mor.snd : (Δ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ) :=
    Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  andSubst m _ _ ⟫ andCong
    (cutLSubst m _ _ ⟫ cutLCong (Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass x σ Mor.fst)) eqQ)
    (andSubst m _ _ ⟫ andCong
      (cutUSubst m _ _ ⟫ cutUCong (Protop.Proof.ass x Mor.fst m ⟫ Proof.compCongR x eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass x σ Mor.fst)) eqR)
      (ratLeSubst m _ _ ⟫ ratLeCong (binComp ratAdd m _ _ ⟫ binCong ratAdd eqR (Protop.Proof.ass ratNeg _ m ⟫ Proof.compCongR ratNeg eqQ))
        (ratPow2InvSubst m _ ⟫ ratPow2InvCong (Protop.Proof.ass n Mor.fst m ⟫ Proof.compCongR n eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass n σ Mor.fst)))))

theorem bracketTargetSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x : Γ ⟶ ℝ_D} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (bracketTargetSubst σ x n).isPure = Bool.true := by
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := ratOb_isPure; have _ := realDOb_isPure; have _ := ratPow2Inv_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure
  prove_pure

def bracketTargetCong {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hx : x₁ ≅ x₂) (hn : n₁ ≅ n₂) : bracketTarget x₁ n₁ ≅ bracketTarget x₂ n₂ :=
  andCong (cutLCong (Proof.compCongL hx Mor.fst) (Protop.Proof.refl _))
    (andCong (cutUCong (Proof.compCongL hx Mor.fst) (Protop.Proof.refl _))
      (ratLeCong (Protop.Proof.refl _) (ratPow2InvCong (Proof.compCongL hn Mor.fst))))

theorem bracketTargetCong_isPure {Γ : Ob} {x₁ x₂ : Γ ⟶ ℝ_D} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hx : x₁ ≅ x₂} {hn : n₁ ≅ n₂} (hhx : hx.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (bracketTargetCong hx hn).isPure = Bool.true := by
  have _ := @cutLCong_isPure; have _ := @cutUCong_isPure
  have _ := @ratPow2InvCong_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratOb_isPure
  prove_pure

private def trisectWidthClose {Γ : Ob} (θ : Pred Γ) (A B : Γ ⟶ ℤₜ) (W₀ n : Γ ⟶ Ob.nat)
    (hWPos : θ ⊢ₜ (natZeroT <ₙ W₀))
    (hW : θ ⊢ₜ ((B -ᵢ A) ≤ᵢ intOfNat (natPow2T (natNumT 2 *ₙ (n +ₙ expBoundTightT (natPredT W₀))) *ₙ W₀))) :
    let d' := natPredT (natPow3T (natNumT 2 *ₙ (n +ₙ expBoundTightT (natPredT W₀))))
    θ ⊢ₜ ((ratPair B d' -ᵣ ratPair A d') ≤ᵣ ratPow2InvT n) :=
  let wPred := natPredT W₀
  let e := expBoundTightT wPred
  let kHalf := n +ₙ e
  let k := natNumT 2 *ₙ kHalf
  let d' := natPredT (natPow3T k)
  let dn' := natPredT (natPow2T n)
  let hWLePow : θ ⊢ₜ (W₀ ≤ₙ natPow2T e) :=
    eqTrans (eqBinCong monus (eqSymm (natPosToSucPred hWPos)) (eqReflEntails θ (natPow2T e)))
      (expBoundLinSpec θ wPred)
  let hProdPow : θ ⊢ₜ ((W₀ *ₙ natPow2T n) ≤ₙ (natPow2T e *ₙ natPow2T n)) :=
    natMulLeMono hWLePow (natLeRefl θ (natPow2T n))
  let hProdHalf : θ ⊢ₜ ((W₀ *ₙ natPow2T n) ≤ₙ natPow2T kHalf) :=
    predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (pow2Add_cong e n) ⟫ Proof.compCongR pow2 (addComm_cong e n))) hProdPow
  let hNatBound : θ ⊢ₜ (((natPow2T k *ₙ W₀) *ₙ natPow2T n) ≤ₙ natPow3T k) :=
    let h1 := natMulLeMono hProdHalf (natLeRefl θ (natPow2T k))
    let pL : ((W₀ *ₙ natPow2T n) *ₙ natPow2T k) ≅ ((natPow2T k *ₙ W₀) *ₙ natPow2T n) :=
      natPoly3 W₀ (natPow2T n) (natPow2T k)
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
        (.mul (.mul (.atom 2) (.atom 0)) (.atom 1))
    natLeTrans (predCong (natLeCong pL (Protop.Proof.refl _)) h1) (pow8LePow9 θ kHalf)
  let hIntMul : θ ⊢ₜ (((B -ᵢ A) *ᵢ intOfNat (natPow2T n)) ≤ᵢ (intOfNat (natPow2T k *ₙ W₀) *ᵢ intOfNat (natPow2T n))) :=
    intMulLeMonoR hW (intOfNatNonneg θ (natPow2T n))
  let hIntPow3 : θ ⊢ₜ (((B -ᵢ A) *ᵢ intOfNat (natPow2T n)) ≤ᵢ intOfNat (natPow3T k)) :=
    intLeTrans
      (predCong (intLeCong (Protop.Proof.refl _) (intOfNatMul_cong (natPow2T k *ₙ W₀) (natPow2T n))) hIntMul)
      (iffValidBwd (intOfNatLeIff ((natPow2T k *ₙ W₀) *ₙ natPow2T n) (natPow3T k)) hNatBound)
  let hCross1 : θ ⊢ₜ (((B -ᵢ A) *ᵢ ratDen dn') ≤ᵢ intOfNat (natPow3T k)) :=
    predEqCongL intLeOp (eqBinCong intMul (eqReflEntails θ (B -ᵢ A)) (eqSymm (ratDenPow2Cong θ n))) _ hIntPow3
  let hCross2 : θ ⊢ₜ (((B -ᵢ A) *ᵢ ratDen dn') ≤ᵢ (intOneT *ᵢ ratDen d')) :=
    predEqCongR intLeOp ((B -ᵢ A) *ᵢ ratDen dn')
      (eqTrans (eqSymm (ratDenPow3Cong θ k)) (entailsOfValid θ (eqOfProof (Protop.Proof.sym (intMulOneL_cong (ratDen d'))))))
      hCross1
  predCong (ratLeCong (Protop.Proof.sym (ratPairDiff A B d')) (Protop.Proof.sym (ratPow2InvPair_cong n)))
    (predCong (Protop.Proof.sym (ratLePair_cong (B -ᵢ A) d' intOneT dn')) hCross2)

private theorem trisectWidthClose_isPure {Γ : Ob} {θ : Pred Γ} {A B : Γ ⟶ ℤₜ} {W₀ n : Γ ⟶ Ob.nat}
    {hWPos : θ ⊢ₜ (natZeroT <ₙ W₀)}
    {hW : θ ⊢ₜ ((B -ᵢ A) ≤ᵢ intOfNat (natPow2T (natNumT 2 *ₙ (n +ₙ expBoundTightT (natPredT W₀))) *ₙ W₀))}
    (hhWPos : hWPos.isPure = Bool.true) (hhW : hW.isPure = Bool.true) :
    (trisectWidthClose θ A B W₀ n hWPos hW).isPure = Bool.true := by
  have _ := @natPosToSucPred_isPure; have _ := @expBoundLinSpec_isPure
  have _ := @natMulLeMono_isPure; have _ := @pow2Add_cong_isPure
  have _ := @pow8LePow9_isPure; have _ := @natPoly3_isPure; have _ := @natLeTrans_isPure
  have _ := @intMulLeMonoR_isPure; have _ := @intOfNatNonneg_isPure; have _ := @intOfNatMul_cong_isPure
  have _ := @intOfNatLeIff_isPure; have _ := @iffValidBwd_isPure; have _ := @intLeTrans_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @ratDenPow2Cong_isPure
  have _ := @ratDenPow3Cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @ratPairDiff_isPure
  have _ := @ratPow2InvPair_cong_isPure; have _ := @ratLePair_cong_isPure
  have _ := intRingOps_isPure; have _ := ratLeOp_isPure; have _ := intLeOp_isPure; have _ := ratAdd_isPure
  have _ := expBoundTight_isPure; have _ := pow2_isPure; have _ := pow3_isPure; have _ := predRaw_isPure
  have _ := intOfNatMor_isPure; have _ := intOneUniv_isPure; have _ := ratProj_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def dedekindBracketEx {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ existsₜ (bracketTarget x n) :=
  let hExL := realDInhabitedL θ x
  let Γ₁ := Γ ×ₜ ℚₜ
  let C₁ := (θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd
  let x₁ : Γ₁ ⟶ ℝ_D := x ∘ Mor.fst
  let q₁ : Γ₁ ⟶ ℚₜ := Mor.snd
  let n₁ : Γ₁ ⟶ Ob.nat := n ∘ Mor.fst
  let hL₁ : C₁ ⊢ₜ cutL x₁ q₁ := andElim2 _ _
  let hExU : C₁ ⊢ₜ existsₜ (X := ℚₜ) (cutU (x₁ ∘ Mor.fst) Mor.snd) := realDInhabitedU C₁ x₁
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let C₂ := (C₁ ∘ Mor.fst) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd
  let x₂ : Γ₂ ⟶ ℝ_D := x₁ ∘ Mor.fst
  let q₂ : Γ₂ ⟶ ℚₜ := q₁ ∘ Mor.fst
  let r₂ : Γ₂ ⟶ ℚₜ := Mor.snd
  let n₂ : Γ₂ ⟶ Ob.nat := n₁ ∘ Mor.fst
  let hL₂ : C₂ ⊢ₜ cutL x₂ q₂ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₁ ∘ Mor.fst)) (cutLSubst Mor.fst x₁ q₁) (entailsSubst Mor.fst hL₁))
  let hU₂ : C₂ ⊢ₜ cutU x₂ r₂ := andElim2 _ _
  let hFast : (C₂ ∧ₜ ((r₂ -ᵣ q₂) ≤ᵣ ratPow2InvT n₂)) ⊢ₜ existsₜ (bracketTarget x₂ n₂) :=
    let CF := C₂ ∧ₜ ((r₂ -ᵣ q₂) ≤ᵣ ratPow2InvT n₂)
    let wit := Mor.pair q₂ r₂
    let σ := Mor.pair (Mor.id (X := Γ₂)) wit
    let eqSub : (bracketTarget x₂ n₂ ∘ σ) ≅ (cutL x₂ q₂ ∧ₜ cutU x₂ r₂ ∧ₜ ((r₂ -ᵣ q₂) ≤ᵣ ratPow2InvT n₂)) :=
      andSubst σ _ _ ⟫ andCong
        (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass x₂ Mor.fst σ ⟫ Proof.compCongR x₂ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId x₂)
          (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair1 q₂ r₂))
        (andSubst σ _ _ ⟫ andCong
          (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.ass x₂ Mor.fst σ ⟫ Proof.compCongR x₂ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId x₂)
            (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair2 q₂ r₂))
          (ratLeSubst σ _ _ ⟫ ratLeCong
            (binComp ratAdd σ _ _ ⟫ binCong ratAdd
              (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair2 q₂ r₂)
              (Protop.Proof.ass ratNeg _ σ ⟫ Proof.compCongR ratNeg (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair1 q₂ r₂)))
            (ratPow2InvSubst σ _ ⟫ ratPow2InvCong (Protop.Proof.ass n₂ Mor.fst σ ⟫ Proof.compCongR n₂ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId n₂))))
    existsIntroCtx wit (entailsCong (Protop.Proof.refl CF) (Protop.Proof.sym eqSub)
      (andIntro (entailsTrans (andElim1 _ _) hL₂) (andIntro (entailsTrans (andElim1 _ _) hU₂) (andElim2 _ _))))
  let hSlow : (C₂ ∧ₜ (¬ₜ ((r₂ -ᵣ q₂) ≤ᵣ ratPow2InvT n₂))) ⊢ₜ existsₜ (bracketTarget x₂ n₂) := Protop.Proof.delayFalse (fun () =>
    let C₂' := C₂ ∧ₜ (¬ₜ ((r₂ -ᵣ q₂) ≤ᵣ ratPow2InvT n₂))
    let hL₂' : C₂' ⊢ₜ cutL x₂ q₂ := entailsTrans (andElim1 _ _) hL₂
    let hU₂' : C₂' ⊢ₜ cutU x₂ r₂ := entailsTrans (andElim1 _ _) hU₂
    let hExA : C₂' ⊢ₜ existsₜ (X := ℤₜ) (ratOfInt Mor.snd ≤ᵣ (q₂ ∘ Mor.fst)) := intWidenBelow C₂' q₂
    let Γ₃ := Γ₂ ×ₜ ℤₜ
    let C₃ := (C₂' ∘ Mor.fst) ∧ₜ (ratOfInt Mor.snd ≤ᵣ (q₂ ∘ Mor.fst))
    let x₃ : Γ₃ ⟶ ℝ_D := x₂ ∘ Mor.fst
    let r₃ : Γ₃ ⟶ ℚₜ := r₂ ∘ Mor.fst
    let n₃ : Γ₃ ⟶ Ob.nat := n₂ ∘ Mor.fst
    let A₃ : Γ₃ ⟶ ℤₜ := Mor.snd
    let hLA₃ : C₃ ⊢ₜ cutL x₃ (ratOfInt A₃) :=
      realDDownL (andElim2 _ _) (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₂' ∘ Mor.fst)) (cutLSubst Mor.fst x₂ q₂) (entailsSubst Mor.fst hL₂')))
    let hU₃ : C₃ ⊢ₜ cutU x₃ r₃ :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₂' ∘ Mor.fst)) (cutUSubst Mor.fst x₂ r₂) (entailsSubst Mor.fst hU₂'))
    let hExB : C₃ ⊢ₜ existsₜ (X := ℤₜ) ((r₃ ∘ Mor.fst) ≤ᵣ ratOfInt Mor.snd) := intWidenAbove C₃ r₃
    let Γ₄ := Γ₃ ×ₜ ℤₜ
    let C₄ := (C₃ ∘ Mor.fst) ∧ₜ ((r₃ ∘ Mor.fst) ≤ᵣ ratOfInt Mor.snd)
    let x₄ : Γ₄ ⟶ ℝ_D := x₃ ∘ Mor.fst
    let n₄ : Γ₄ ⟶ Ob.nat := n₃ ∘ Mor.fst
    let A₄ : Γ₄ ⟶ ℤₜ := A₃ ∘ Mor.fst
    let B₄ : Γ₄ ⟶ ℤₜ := Mor.snd
    let hL₄ : C₄ ⊢ₜ cutL x₄ (ratOfInt A₄) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₃ ∘ Mor.fst))
        (cutLSubst Mor.fst x₃ (ratOfInt A₃) ⟫ cutLCong (Protop.Proof.refl x₄) (ratOfIntSubst Mor.fst A₃))
        (entailsSubst Mor.fst hLA₃))
    let hU₄ : C₄ ⊢ₜ cutU x₄ (ratOfInt B₄) :=
      realDUpU (andElim2 _ _) (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C₃ ∘ Mor.fst)) (cutUSubst Mor.fst x₃ r₃) (entailsSubst Mor.fst hU₃)))
    let hALtB : C₄ ⊢ₜ (A₄ <ᵢ B₄) :=
      iffValidFwd (ratOfIntLtIff A₄ B₄) (realDOrdered hL₄ hU₄)
    let hPosDiff : C₄ ⊢ₜ (intZeroT <ᵢ (B₄ -ᵢ A₄)) :=
      iffValidFwd (intSubPosIff A₄ B₄) hALtB
    let W₀ : Γ₄ ⟶ Ob.nat := intPosGapT (B₄ -ᵢ A₄)
    let hW₀Pos : C₄ ⊢ₜ (natZeroT <ₙ W₀) := intPosGapPosOfPos hPosDiff
    let hW₀ : C₄ ⊢ₜ (intOfNat W₀ =ₜ (B₄ -ᵢ A₄)) :=
      andElim1Ctx (intNonnegToNat (intLeOfLt hPosDiff))
    let k₄ : Γ₄ ⟶ Ob.nat := natNumT 2 *ₙ (n₄ +ₙ expBoundTightT (natPredT W₀))
    let hTrisect : C₄ ⊢ₜ (existsₜ (trisectBody x₄ W₀) ∘ Mor.pair Mor.id k₄) :=
      dedekindTrisectInt C₄ x₄ A₄ B₄ W₀ k₄ hL₄ hU₄ hW₀
    let m₄ := Mor.pair (Mor.id (X := Γ₄)) k₄ ×ₘ (Mor.id (X := ℤₜ ×ₜ ℤₜ))
    let hTrisectSub : C₄ ⊢ₜ existsₜ (trisectBody x₄ W₀ ∘ m₄) :=
      entailsCong (Protop.Proof.refl C₄) (existsSubst (Mor.pair Mor.id k₄) (trisectBody x₄ W₀)) hTrisect
    let Γ₅ := Γ₄ ×ₜ (ℤₜ ×ₜ ℤₜ)
    let C₅ := (C₄ ∘ Mor.fst) ∧ₜ (trisectBody x₄ W₀ ∘ m₄)
    let eqFst1 : (Mor.fst (X := Γ₄) (Y := Ob.nat) ∘ (Mor.fst ∘ m₄)) ≅ (Mor.fst (X := Γ₄) (Y := ℤₜ ×ₜ ℤₜ)) :=
      Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair Mor.id k₄) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair Mor.id k₄) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair1 Mor.id k₄) Mor.fst ⟫ Protop.Proof.leftId Mor.fst
    let k₅ : Γ₅ ⟶ Ob.nat := k₄ ∘ Mor.fst
    let eqK5 : (Mor.snd (X := Γ₄) (Y := Ob.nat) ∘ (Mor.fst ∘ m₄)) ≅ k₅ :=
      Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair Mor.id k₄) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair Mor.id k₄) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.pair2 Mor.id k₄) Mor.fst
    let eqSnd5 : (Mor.snd (X := Γ₄ ×ₜ Ob.nat) (Y := ℤₜ ×ₜ ℤₜ) ∘ m₄) ≅ Mor.snd :=
      Proof.sndProdMap (Mor.pair Mor.id k₄) Mor.id ⟫ Protop.Proof.leftId Mor.snd
    let x₅ := x₄ ∘ Mor.fst (Y := ℤₜ ×ₜ ℤₜ)
    let n₅ := n₄ ∘ Mor.fst (Y := ℤₜ ×ₜ ℤₜ)
    let W₀₅ := W₀ ∘ Mor.fst (Y := ℤₜ ×ₜ ℤₜ)
    let A₅ : Γ₅ ⟶ ℤₜ := Mor.fst ∘ Mor.snd
    let B₅ : Γ₅ ⟶ ℤₜ := Mor.snd ∘ Mor.snd
    let d₅' := natPredT (natPow3T k₅)
    let eqBody5 : (trisectBody x₄ W₀ ∘ m₄) ≅
        (cutL x₅ (ratPair A₅ d₅') ∧ₜ cutU x₅ (ratPair B₅ d₅') ∧ₜ ((B₅ -ᵢ A₅) ≤ᵢ intOfNat (natPow2T k₅ *ₙ W₀₅))) :=
      andSubst m₄ _ _ ⟫ andCong
        (cutLSubst m₄ _ _ ⟫ cutLCong
          (Protop.Proof.ass (x₄ ∘ Mor.fst) Mor.fst m₄ ⟫ Protop.Proof.ass x₄ Mor.fst (Mor.fst ∘ m₄) ⟫ Proof.compCongR x₄ eqFst1)
          (ratPairComp m₄ _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong
            (Protop.Proof.ass Mor.fst Mor.snd m₄ ⟫ Proof.compCongR Mor.fst eqSnd5)
            (Protop.Proof.ass (natPredT (natPow3T Mor.snd)) Mor.fst m₄ ⟫
             Protop.Proof.ass predRaw _ (Mor.fst ∘ m₄) ⟫ Proof.compCongR predRaw (Protop.Proof.ass pow3 Mor.snd (Mor.fst ∘ m₄) ⟫ Proof.compCongR pow3 eqK5)))))
        (andSubst m₄ _ _ ⟫ andCong
          (cutUSubst m₄ _ _ ⟫ cutUCong
            (Protop.Proof.ass (x₄ ∘ Mor.fst) Mor.fst m₄ ⟫ Protop.Proof.ass x₄ Mor.fst (Mor.fst ∘ m₄) ⟫ Proof.compCongR x₄ eqFst1)
            (ratPairComp m₄ _ _ ⟫ Proof.compCongR ratProj (Protop.Proof.pairCong
              (Protop.Proof.ass Mor.snd Mor.snd m₄ ⟫ Proof.compCongR Mor.snd eqSnd5)
              (Protop.Proof.ass (natPredT (natPow3T Mor.snd)) Mor.fst m₄ ⟫
               Protop.Proof.ass predRaw _ (Mor.fst ∘ m₄) ⟫ Proof.compCongR predRaw (Protop.Proof.ass pow3 Mor.snd (Mor.fst ∘ m₄) ⟫ Proof.compCongR pow3 eqK5)))))
          (intLeSubst m₄ _ _ ⟫ intLeCong
            (binComp intAdd m₄ _ _ ⟫ binCong intAdd (Protop.Proof.ass Mor.snd Mor.snd m₄ ⟫ Proof.compCongR Mor.snd eqSnd5)
              (Protop.Proof.ass intNeg _ m₄ ⟫ Proof.compCongR intNeg (Protop.Proof.ass Mor.fst Mor.snd m₄ ⟫ Proof.compCongR Mor.fst eqSnd5)))
            (intOfNatSubst m₄ _ ⟫ Proof.compCongR intOfNatMor
              (Protop.Proof.ass (natPow2T Mor.snd *ₙ (W₀ ∘ Mor.fst)) Mor.fst m₄ ⟫
               binComp mul (Mor.fst ∘ m₄) _ _ ⟫ binCong mul
                 (Protop.Proof.ass pow2 Mor.snd (Mor.fst ∘ m₄) ⟫ Proof.compCongR pow2 eqK5)
                 (Protop.Proof.ass W₀ Mor.fst (Mor.fst ∘ m₄) ⟫ Proof.compCongR W₀ eqFst1)))))
    let hB5 := entailsCong (Protop.Proof.refl C₅) eqBody5 (andElim2 _ _)
    let hL₅ := andElim1Ctx hB5
    let hU₅ := andElim1Ctx (andElim2Ctx hB5)
    let hW₅ := andElim2Ctx (andElim2Ctx hB5)
    let hW₀Pos5 : C₅ ⊢ₜ (natZeroT <ₙ W₀₅) :=
      entailsTrans (andElim1 _ _)
        (entailsCong (Protop.Proof.refl (C₄ ∘ Mor.fst))
          (natLtSubst Mor.fst natZeroT W₀ ⟫ natLtCong (natZeroSubst Mor.fst) (Protop.Proof.refl W₀₅))
          (entailsSubst Mor.fst hW₀Pos))
    let eqK5Exp : k₅ ≅ (natNumT 2 *ₙ (n₅ +ₙ expBoundTightT (natPredT W₀₅))) :=
      binComp mul Mor.fst (natNumT 2) _ ⟫ binCong mul (natNumSubst 2 Mor.fst)
        (binComp add Mor.fst n₄ (expBoundTightT (natPredT W₀)) ⟫
         binCong add (Protop.Proof.refl n₅)
           (expBoundTightSubst Mor.fst (natPredT W₀) ⟫ expBoundTightCong (Protop.Proof.ass predRaw W₀ Mor.fst)))
    let hW₅Clean : C₅ ⊢ₜ ((B₅ -ᵢ A₅) ≤ᵢ intOfNat (natPow2T (natNumT 2 *ₙ (n₅ +ₙ expBoundTightT (natPredT W₀₅))) *ₙ W₀₅)) :=
      predCong (intLeCong (Protop.Proof.refl _) (Proof.compCongR intOfNatMor (binCong mul (Proof.compCongR pow2 eqK5Exp) (Protop.Proof.refl W₀₅)))) hW₅
    let hEps₅Raw := trisectWidthClose C₅ A₅ B₅ W₀₅ n₅ hW₀Pos5 hW₅Clean
    let p₅ := ratPair A₅ d₅'
    let r₅ := ratPair B₅ d₅'
    let hEps₅ : C₅ ⊢ₜ ((r₅ -ᵣ p₅) ≤ᵣ ratPow2InvT n₅) :=
      let eqD := Proof.compCongR predRaw (Proof.compCongR pow3 eqK5Exp)
      predCong (ratLeCong (binCong ratAdd (Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.refl B₅) (Protop.Proof.sym eqD)))
        (Proof.compCongR ratNeg (Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.refl A₅) (Protop.Proof.sym eqD)))))
        (Protop.Proof.refl (ratPow2InvT n₅))) hEps₅Raw
    let wit := Mor.pair p₅ r₅
    let σ₅ := Mor.pair (Mor.id (X := Γ₅)) wit
    let eqSub5 : (bracketTarget x₅ n₅ ∘ σ₅) ≅ (cutL x₅ p₅ ∧ₜ cutU x₅ r₅ ∧ₜ ((r₅ -ᵣ p₅) ≤ᵣ ratPow2InvT n₅)) :=
      andSubst σ₅ _ _ ⟫ andCong
        (cutLSubst σ₅ _ _ ⟫ cutLCong (Protop.Proof.ass x₅ Mor.fst σ₅ ⟫ Proof.compCongR x₅ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId x₅)
          (Protop.Proof.ass Mor.fst Mor.snd σ₅ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair1 p₅ r₅))
        (andSubst σ₅ _ _ ⟫ andCong
          (cutUSubst σ₅ _ _ ⟫ cutUCong (Protop.Proof.ass x₅ Mor.fst σ₅ ⟫ Proof.compCongR x₅ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId x₅)
            (Protop.Proof.ass Mor.snd Mor.snd σ₅ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair2 p₅ r₅))
          (ratLeSubst σ₅ _ _ ⟫ ratLeCong
            (binComp ratAdd σ₅ _ _ ⟫ binCong ratAdd
              (Protop.Proof.ass Mor.snd Mor.snd σ₅ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair2 p₅ r₅)
              (Protop.Proof.ass ratNeg _ σ₅ ⟫ Proof.compCongR ratNeg (Protop.Proof.ass Mor.fst Mor.snd σ₅ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id wit) ⟫ Protop.Proof.pair1 p₅ r₅)))
            (ratPow2InvSubst σ₅ _ ⟫ ratPow2InvCong (Protop.Proof.ass n₅ Mor.fst σ₅ ⟫ Proof.compCongR n₅ (Protop.Proof.pair1 Mor.id wit) ⟫ Protop.Proof.rightId n₅))))
    let hStep4 : C₅ ⊢ₜ (existsₜ (bracketTarget x₄ n₄) ∘ Mor.fst) :=
      entailsCong (Protop.Proof.refl C₅)
        (Protop.Proof.sym (existsSubst Mor.fst (bracketTarget x₄ n₄) ⟫ existsCong (bracketTargetSubst Mor.fst x₄ n₄)))
        (existsIntroCtx wit (entailsCong (Protop.Proof.refl C₅) (Protop.Proof.sym eqSub5) (andIntro hL₅ (andIntro hU₅ hEps₅))))
    let hC4 : C₄ ⊢ₜ existsₜ (bracketTarget x₄ n₄) := existsElimCtx hTrisectSub hStep4
    let hC3 : C₃ ⊢ₜ existsₜ (bracketTarget x₃ n₃) :=
      existsElimCtx hExB (entailsCong (Protop.Proof.refl C₄)
        (Protop.Proof.sym (existsSubst Mor.fst (bracketTarget x₃ n₃) ⟫ existsCong (bracketTargetSubst Mor.fst x₃ n₃))) hC4)
    existsElimCtx hExA (entailsCong (Protop.Proof.refl C₃)
      (Protop.Proof.sym (existsSubst Mor.fst (bracketTarget x₂ n₂) ⟫ existsCong (bracketTargetSubst Mor.fst x₂ n₂))) hC3))
    (by dsimp only; exact existsElimCtx_extEq _ _)
  let hC2 : C₂ ⊢ₜ existsₜ (bracketTarget x₂ n₂) :=
    orElimCtx (entailsOfValid C₂ (ratLeDecidable (r₂ -ᵣ q₂) (ratPow2InvT n₂))) hFast hSlow
  let hC1 : C₁ ⊢ₜ existsₜ (bracketTarget x₁ n₁) :=
    existsElimCtx hExU (entailsCong (Protop.Proof.refl C₂)
      (Protop.Proof.sym (existsSubst Mor.fst (bracketTarget x₁ n₁) ⟫ existsCong (bracketTargetSubst Mor.fst x₁ n₁))) hC2)
  existsElimCtx hExL (entailsCong (Protop.Proof.refl C₁)
    (Protop.Proof.sym (existsSubst Mor.fst (bracketTarget x n) ⟫ existsCong (bracketTargetSubst Mor.fst x n))) hC1)

theorem dedekindBracketEx_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (dedekindBracketEx θ x n).isPure = Bool.true := by
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @intWidenBelow_isPure; have _ := @intWidenAbove_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure
  have _ := @realDOrdered_isPure; have _ := @ratOfIntLtIff_isPure; have _ := @iffValidFwd_isPure
  have _ := @intSubPosIff_isPure; have _ := @intNonnegToNat_isPure; have _ := @intLeOfLt_isPure
  have _ := @intPosGapPosOfPos_isPure; have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure; have _ := @natZeroSubst_isPure
  have _ := @dedekindTrisectInt_isPure; have _ := @trisectWidthClose_isPure
  have _ := @bracketTarget_isPure; have _ := @bracketTargetSubst_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratPairComp_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratOfIntSubst_isPure
  have _ := @expBoundTightSubst_isPure; have _ := @expBoundTightCong_isPure; have _ := expBoundTight_isPure
  have _ := realDOb_isPure; have _ := intOb_isPure; have _ := ratOb_isPure
  have _ := pow3_isPure; have _ := pow2_isPure; have _ := predRaw_isPure
  have _ := intOfNatMor_isPure; have _ := intPosGap_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := intLeOp_isPure; have _ := ratProj_isPure; have _ := ratOfIntMor_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratLeOp_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratLeDecidable_isPure
  prove_pure

-- ============================================================
-- 3. Order and Arithmetic on `ℝ_D`
-- ============================================================

private def pairEtaComp {Γ A B : Ob} (f : Γ ⟶ (A ×ₜ B)) :
    f ≅ Mor.pair (Mor.fst ∘ f) (Mor.snd ∘ f) :=
  Protop.Proof.sym (Protop.Proof.leftId f) ⟫
  Proof.compCongL (Protop.Proof.sym Proof.pairEta) f ⟫
  Protop.Proof.pairComp Mor.fst Mor.snd f

private theorem pairEtaComp_isPure {Γ A B : Ob} {f : Γ ⟶ (A ×ₜ B)}
    (hf : f.isPure = Bool.true) : (pairEtaComp f).isPure = Bool.true := by
  prove_pure

def realDLeOp : (ℝ_D ×ₜ ℝ_D) ⟶ Ob.omega := Mor.delayOther (fun () =>
  forallₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ)
    (cutL (Mor.fst ∘ Mor.fst) Mor.snd ⇒ₜ cutL (Mor.snd ∘ Mor.fst) Mor.snd))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

def realDLe {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Pred Γ :=
  realDLeOp ∘ Mor.pair x y

scoped infix:50 " ≤d " => realDLe

theorem realDLeOp_isPure : realDLeOp.isPure = Bool.true := by
  have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLe_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x ≤d y).isPure = Bool.true := by
  have _ := realDLeOp_isPure; prove_pure

def realDLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x ≤d y) ∘ σ) ≅ ((x ∘ σ) ≤d (y ∘ σ)) :=
  binComp realDLeOp σ x y

def realDLeCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) :
    (x₁ ≤d y₁) ≅ (x₂ ≤d y₂) :=
  binCong realDLeOp hx hy

private def realDLeBodySubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    (x ≤d y) ≅ forallₜ (X := ℚₜ) (cutL (x ∘ Mor.fst) Mor.snd ⇒ₜ cutL (y ∘ Mor.fst) Mor.snd) :=
  let m := Mor.pair x y ×ₘ (Mor.id (X := ℚₜ))
  let eqFstX : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ x ∘ Mor.fst :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair x y) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair x y) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 x y) Mor.fst
  let eqFstY : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ y ∘ Mor.fst :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair x y) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair x y) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 x y) Mor.fst
  let eqSndQ : (Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ) ∘ m) ≅ Mor.snd :=
    Proof.sndProdMap (Mor.pair x y) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  forallSubst (Mor.pair x y) _ ⟫ forallCong
    (impSubst m _ _ ⟫ impCong
      (cutLSubst m _ _ ⟫ cutLCong (Protop.Proof.ass Mor.fst Mor.fst m |> fun _ =>
        Protop.Proof.ass Mor.fst (Mor.fst) m |> fun _ => eqFstX) eqSndQ)
      (cutLSubst m _ _ ⟫ cutLCong eqFstY eqSndQ))

private theorem realDLeBodySubst_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (realDLeBodySubst x y).isPure = Bool.true := by
  have _ := realDLeOp_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

def realDLeIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : ((θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ⊢ₜ cutL (y ∘ Mor.fst) Mor.snd) :
    θ ⊢ₜ (x ≤d y) :=
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDLeBodySubst x y)) (forallIntro (impIntro h))

def realDLeElim {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (x ≤d y)) (hq : θ ⊢ₜ cutL x q) : θ ⊢ₜ cutL y q :=
  let hEl := forallElim (entailsCong (Protop.Proof.refl θ) (realDLeBodySubst x y) h) q
  let σ := Mor.pair (Mor.id (X := Γ)) q
  let eqImp : ((cutL (x ∘ Mor.fst) Mor.snd ⇒ₜ cutL (y ∘ Mor.fst) Mor.snd) ∘ σ) ≅ (cutL x q ⇒ₜ cutL y q) :=
    impSubst σ _ _ ⟫ impCong
      (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId x) (Protop.Proof.pair2 Mor.id q))
      (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId y) (Protop.Proof.pair2 Mor.id q))
  impElim (entailsCong (Protop.Proof.refl θ) eqImp hEl) hq

theorem realDLeIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : ((θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd) ⊢ₜ cutL (y ∘ Mor.fst) Mor.snd}
    (hh : h.isPure = Bool.true) : (realDLeIntro h).isPure = Bool.true := by
  have _ := @realDLeBodySubst_isPure; have _ := realDLeOp_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLeElim_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (x ≤d y)} {hq : θ ⊢ₜ cutL x q}
    (hh : h.isPure = Bool.true) (hhq : hq.isPure = Bool.true) :
    (realDLeElim h hq).isPure = Bool.true := by
  have _ := @realDLeBodySubst_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := realDLeOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

def realDLeElimU {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (h : θ ⊢ₜ (x ≤d y)) (hr : θ ⊢ₜ cutU y r) : θ ⊢ₜ cutU x r :=
  let hEx := realDRoundedUFwd hr
  let C := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (y ∘ Mor.fst) Mor.snd)
  let s : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let hOrd : C ⊢ₜ (s <ᵣ (r ∘ Mor.fst)) := andElim1Ctx (andElim2 _ _)
  let hOr := realDLocated (x ∘ Mor.fst) hOrd
  let hU : C ⊢ₜ cutU (x ∘ Mor.fst) (r ∘ Mor.fst) :=
    orElimCtx hOr
      (let C1 := C ∧ₜ cutL (x ∘ Mor.fst) s
       let hLX : C1 ⊢ₜ cutL (x ∘ Mor.fst) s := andElim2 _ _
       let hXY : C1 ⊢ₜ ((x ∘ Mor.fst) ≤d (y ∘ Mor.fst)) :=
         entailsCong (Protop.Proof.refl C1) (realDLeSubst Mor.fst x y)
           (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst h)))
       let hLY : C1 ⊢ₜ cutL (y ∘ Mor.fst) s := realDLeElim hXY hLX
       ffElimCtx (realDDisjoint hLY (entailsTrans (andElim1 _ _) (andElim2Ctx (andElim2 _ _))))
         (cutU (x ∘ Mor.fst) (r ∘ Mor.fst)))
      (andElim2 _ _)
  existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cutUSubst Mor.fst x r)) hU)

theorem realDLeElimU_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    {h : θ ⊢ₜ (x ≤d y)} {hr : θ ⊢ₜ cutU y r}
    (hh : h.isPure = Bool.true) (hhr : hr.isPure = Bool.true) :
    (realDLeElimU h hr).isPure = Bool.true := by
  have _ := @realDRoundedUFwd_isPure; have _ := @realDLocated_isPure
  have _ := @realDLeElim_isPure; have _ := @realDDisjoint_isPure; have _ := @cutUSubst_isPure
  have _ := realDLeOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

def realDLeRefl {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_D) : θ ⊢ₜ (x ≤d x) :=
  realDLeIntro (andElim2 _ _)

def realDLeTrans {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    (hxy : θ ⊢ₜ (x ≤d y)) (hyz : θ ⊢ₜ (y ≤d z)) : θ ⊢ₜ (x ≤d z) :=
  realDLeIntro
    (let C := (θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd
     let hxy' : C ⊢ₜ ((x ∘ Mor.fst) ≤d (y ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst x y) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hxy))
     let hyz' : C ⊢ₜ ((y ∘ Mor.fst) ≤d (z ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst y z) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hyz))
     realDLeElim hyz' (realDLeElim hxy' (andElim2 _ _)))

def realDLeAntisym {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (hxy : θ ⊢ₜ (x ≤d y)) (hyx : θ ⊢ₜ (y ≤d x)) : θ ⊢ₜ (x =ₜ y) :=
  realDExtL (forallIntro
    (let C := θ ∘ Mor.fst (Y := ℚₜ)
     let hxy' : C ⊢ₜ ((x ∘ Mor.fst) ≤d (y ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst x y) (entailsSubst Mor.fst hxy)
     let hyx' : C ⊢ₜ ((y ∘ Mor.fst) ≤d (x ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst y x) (entailsSubst Mor.fst hyx)
     iffIntro
       (realDLeElim (entailsTrans (andElim1 _ _) hxy') (andElim2 _ _))
       (realDLeElim (entailsTrans (andElim1 _ _) hyx') (andElim2 _ _))))

theorem realDLeRefl_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDLeRefl θ x).isPure = Bool.true := by
  have _ := @realDLeIntro_isPure; have _ := @cutL_isPure
  prove_pure

theorem realDLeTrans_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    {hxy : θ ⊢ₜ (x ≤d y)} {hyz : θ ⊢ₜ (y ≤d z)}
    (h1 : hxy.isPure = Bool.true) (h2 : hyz.isPure = Bool.true) :
    (realDLeTrans hxy hyz).isPure = Bool.true := by
  have _ := @realDLeIntro_isPure; have _ := @realDLeElim_isPure; have _ := realDLeOp_isPure
  prove_pure

theorem realDLeAntisym_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {hxy : θ ⊢ₜ (x ≤d y)} {hyx : θ ⊢ₜ (y ≤d x)}
    (h1 : hxy.isPure = Bool.true) (h2 : hyx.isPure = Bool.true) :
    (realDLeAntisym hxy hyx).isPure = Bool.true := by
  have _ := @realDExtL_isPure; have _ := @realDLeElim_isPure
  have _ := realDLeOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

def realDLtOp : (ℝ_D ×ₜ ℝ_D) ⟶ Ob.omega := Mor.delayOther (fun () =>
  existsₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ)
    (cutU (Mor.fst ∘ Mor.fst) Mor.snd ∧ₜ cutL (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

def realDLt {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Pred Γ :=
  realDLtOp ∘ Mor.pair x y

scoped infix:50 " <d " => realDLt

theorem realDLtOp_isPure : realDLtOp.isPure = Bool.true := by
  have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLt_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x <d y).isPure = Bool.true := by
  have _ := realDLtOp_isPure; prove_pure

def realDLtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) :
    ((x <d y) ∘ σ) ≅ ((x ∘ σ) <d (y ∘ σ)) :=
  binComp realDLtOp σ x y

def realDLtCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) :
    (x₁ <d y₁) ≅ (x₂ <d y₂) :=
  binCong realDLtOp hx hy

private def realDLtBodySubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) :
    (x <d y) ≅ existsₜ (X := ℚₜ) (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd) :=
  let m := Mor.pair x y ×ₘ (Mor.id (X := ℚₜ))
  let eqFstX : ((Mor.fst ∘ Mor.fst) ∘ m) ≅ x ∘ Mor.fst :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (Mor.pair x y) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.pair x y) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 x y) Mor.fst
  let eqFstY : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ y ∘ Mor.fst :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair x y) Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair x y) Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 x y) Mor.fst
  let eqSndQ : (Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ) ∘ m) ≅ Mor.snd :=
    Proof.sndProdMap (Mor.pair x y) Mor.id ⟫ Protop.Proof.leftId Mor.snd
  existsSubst (Mor.pair x y) _ ⟫ existsCong
    (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqFstX eqSndQ) (cutLSubst m _ _ ⟫ cutLCong eqFstY eqSndQ))

private theorem realDLtBodySubst_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (realDLtBodySubst x y).isPure = Bool.true := by
  have _ := realDLtOp_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

def realDLtIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} (q : Γ ⟶ ℚₜ)
    (hqU : θ ⊢ₜ cutU x q) (hqL : θ ⊢ₜ cutL y q) : θ ⊢ₜ (x <d y) :=
  let σ := Mor.pair (Mor.id (X := Γ)) q
  let eqSub : ((cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd) ∘ σ) ≅ (cutU x q ∧ₜ cutL y q) :=
    andSubst σ _ _ ⟫ andCong
      (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId x) (Protop.Proof.pair2 Mor.id q))
      (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId y) (Protop.Proof.pair2 Mor.id q))
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDLtBodySubst x y))
    (existsIntroCtx q (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro hqU hqL)))

def realDLtElim {Γ : Ob} {θ ψ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d y))
    (hStep : ((θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)) :
    θ ⊢ₜ ψ :=
  existsElimCtx (entailsCong (Protop.Proof.refl θ) (realDLtBodySubst x y) h) hStep

theorem realDLtIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {hqU : θ ⊢ₜ cutU x q} {hqL : θ ⊢ₜ cutL y q}
    (h1 : hqU.isPure = Bool.true) (h2 : hqL.isPure = Bool.true) :
    (realDLtIntro q hqU hqL).isPure = Bool.true := by
  have _ := @realDLtBodySubst_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := realDLtOp_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLtElim_isPure {Γ : Ob} {θ ψ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d y)}
    {hStep : ((θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd)) ⊢ₜ (ψ ∘ Mor.fst)}
    (hh : h.isPure = Bool.true) (hs : hStep.isPure = Bool.true) :
    (realDLtElim h hStep).isPure = Bool.true := by
  have _ := @realDLtBodySubst_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

def realDLtIntroPair {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q r : Γ ⟶ ℚₜ}
    (hqr : θ ⊢ₜ (q <ᵣ r)) (hqU : θ ⊢ₜ cutU x q) (hrL : θ ⊢ₜ cutL y r) : θ ⊢ₜ (x <d y) :=
  let m := ratMid q r
  let hm := ratMidSpec hqr
  realDLtIntro m (realDUpU (ratLeOfLt (andElim1Ctx hm)) hqU) (realDDownL (ratLeOfLt (andElim2Ctx hm)) hrL)

theorem realDLtIntroPair_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q r : Γ ⟶ ℚₜ}
    {hqr : θ ⊢ₜ (q <ᵣ r)} {hqU : θ ⊢ₜ cutU x q} {hrL : θ ⊢ₜ cutL y r}
    (h1 : hqr.isPure = Bool.true) (h2 : hqU.isPure = Bool.true) (h3 : hrL.isPure = Bool.true) :
    (realDLtIntroPair hqr hqU hrL).isPure = Bool.true := by
  have _ := @realDLtIntro_isPure; have _ := @realDUpU_isPure; have _ := @realDDownL_isPure
  have _ := @ratMidSpec_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratMid_isPure
  prove_pure

def realDLeOfLt {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d y)) : θ ⊢ₜ (x ≤d y) :=
  realDLeIntro
    (let C := (θ ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd
     let x1 := x ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ); let q1 := Mor.snd (X := Γ) (Y := ℚₜ)
     let hLt1 : C ⊢ₜ (x1 <d y1) :=
       entailsCong (Protop.Proof.refl C) (realDLtSubst Mor.fst x y) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst h))
     realDLtElim hLt1
       (let C2 := (C ∘ Mor.fst) ∧ₜ (cutU (x1 ∘ Mor.fst) Mor.snd ∧ₜ cutL (y1 ∘ Mor.fst) Mor.snd)
        let s : (Γ ×ₜ ℚₜ) ×ₜ ℚₜ ⟶ ℚₜ := Mor.snd
        let hQ : C2 ⊢ₜ cutL (x1 ∘ Mor.fst) (q1 ∘ Mor.fst) :=
          entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (cutLSubst Mor.fst x1 q1) (entailsSubst Mor.fst (andElim2 _ _)))
        let hQltS : C2 ⊢ₜ ((q1 ∘ Mor.fst) <ᵣ s) := realDOrdered hQ (andElim1Ctx (andElim2 _ _))
        let hYL : C2 ⊢ₜ cutL (y1 ∘ Mor.fst) (q1 ∘ Mor.fst) :=
          realDDownL (ratLeOfLt hQltS) (andElim2Ctx (andElim2 _ _))
        entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (cutLSubst Mor.fst y1 q1)) hYL))

def realDLtIrrefl {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    (h : θ ⊢ₜ (x <d x)) : θ ⊢ₜ ff :=
  realDLtElim h
    (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (ffSubst Mor.fst))
      (realDDisjoint (andElim2Ctx (andElim2 _ _)) (andElim1Ctx (andElim2 _ _))))

def realDLtOfLtOfLe {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    (hxy : θ ⊢ₜ (x <d y)) (hyz : θ ⊢ₜ (y ≤d z)) : θ ⊢ₜ (x <d z) :=
  realDLtElim hxy
    (let C := (θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd)
     let hyz' : C ⊢ₜ ((y ∘ Mor.fst) ≤d (z ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst y z) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hyz))
     let hLt' : C ⊢ₜ ((x ∘ Mor.fst) <d (z ∘ Mor.fst)) :=
       realDLtIntro Mor.snd (andElim1Ctx (andElim2 _ _)) (realDLeElim hyz' (andElim2Ctx (andElim2 _ _)))
     entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDLtSubst Mor.fst x z)) hLt')

def realDLtOfLeOfLt {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    (hxy : θ ⊢ₜ (x ≤d y)) (hyz : θ ⊢ₜ (y <d z)) : θ ⊢ₜ (x <d z) :=
  realDLtElim hyz
    (let C := (θ ∘ Mor.fst) ∧ₜ (cutU (y ∘ Mor.fst) Mor.snd ∧ₜ cutL (z ∘ Mor.fst) Mor.snd)
     let hxy' : C ⊢ₜ ((x ∘ Mor.fst) ≤d (y ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C) (realDLeSubst Mor.fst x y) (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst hxy))
     let hLt' : C ⊢ₜ ((x ∘ Mor.fst) <d (z ∘ Mor.fst)) :=
       realDLtIntro Mor.snd (realDLeElimU hxy' (andElim1Ctx (andElim2 _ _))) (andElim2Ctx (andElim2 _ _))
     entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDLtSubst Mor.fst x z)) hLt')

def realDLtTrans {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    (hxy : θ ⊢ₜ (x <d y)) (hyz : θ ⊢ₜ (y <d z)) : θ ⊢ₜ (x <d z) :=
  realDLtOfLtOfLe hxy (realDLeOfLt hyz)

def realDLtLocated {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} (z : Γ ⟶ ℝ_D)
    (h : θ ⊢ₜ (x <d y)) : θ ⊢ₜ ((x <d z) ∨ₜ (z <d y)) :=
  realDLtElim h
    (let C := (θ ∘ Mor.fst) ∧ₜ (cutU (x ∘ Mor.fst) Mor.snd ∧ₜ cutL (y ∘ Mor.fst) Mor.snd)
     let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let hExS := realDRoundedUFwd (andElim1Ctx (andElim2 _ _))
     let C2 := (C ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (q ∘ Mor.fst)) ∧ₜ cutU ((x ∘ Mor.fst) ∘ Mor.fst) Mor.snd)
     let s : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let x2 := (x ∘ Mor.fst) ∘ Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ)
     let y2 := (y ∘ Mor.fst) ∘ Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ)
     let z2 := (z ∘ Mor.fst) ∘ Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ)
     let hOrd := andElim1Ctx (andElim2 _ _)
     let hStep : C2 ⊢ₜ ((x2 <d z2) ∨ₜ (z2 <d y2)) :=
       orElimCtx (realDLocated z2 hOrd)
         (orIntro1Ctx (realDLtIntro s (entailsTrans (andElim1 _ _) (andElim2Ctx (andElim2 _ _))) (andElim2 _ _)))
         (orIntro2Ctx (realDLtIntro (q ∘ Mor.fst) (andElim2 _ _)
           (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _)
             (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (cutLSubst Mor.fst (y ∘ Mor.fst) q)
               (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))))))
     let eqOut : (((x <d z) ∨ₜ (z <d y)) ∘ (Mor.fst ∘ Mor.fst)) ≅ ((x2 <d z2) ∨ₜ (z2 <d y2)) :=
       orSubst (Mor.fst ∘ Mor.fst) _ _ ⟫ orCong
         (realDLtSubst _ x z ⟫ realDLtCong (Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst)))
         (realDLtSubst _ z y ⟫ realDLtCong (Protop.Proof.sym (Protop.Proof.ass z Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst)))
     existsElimCtx hExS (entailsCong (Protop.Proof.refl C2)
       (Protop.Proof.sym (Protop.Proof.ass ((x <d z) ∨ₜ (z <d y)) Mor.fst Mor.fst ⟫ eqOut)) hStep))

theorem realDLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d y)} (hh : h.isPure = Bool.true) :
    (realDLeOfLt h).isPure = Bool.true := by
  have _ := @realDLeIntro_isPure; have _ := @realDLtElim_isPure; have _ := @realDOrdered_isPure
  have _ := @realDDownL_isPure; have _ := @ratLeOfLt_isPure; have _ := @cutLSubst_isPure
  have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLtIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d x)} (hh : h.isPure = Bool.true) :
    (realDLtIrrefl h).isPure = Bool.true := by
  have _ := @realDLtElim_isPure; have _ := @realDDisjoint_isPure
  have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLtOfLtOfLe_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    {hxy : θ ⊢ₜ (x <d y)} {hyz : θ ⊢ₜ (y ≤d z)}
    (h1 : hxy.isPure = Bool.true) (h2 : hyz.isPure = Bool.true) :
    (realDLtOfLtOfLe hxy hyz).isPure = Bool.true := by
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure; have _ := @realDLeElim_isPure
  have _ := realDLeOp_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLtOfLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    {hxy : θ ⊢ₜ (x ≤d y)} {hyz : θ ⊢ₜ (y <d z)}
    (h1 : hxy.isPure = Bool.true) (h2 : hyz.isPure = Bool.true) :
    (realDLtOfLeOfLt hxy hyz).isPure = Bool.true := by
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure; have _ := @realDLeElimU_isPure
  have _ := realDLeOp_isPure; have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLtTrans_isPure {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D}
    {hxy : θ ⊢ₜ (x <d y)} {hyz : θ ⊢ₜ (y <d z)}
    (h1 : hxy.isPure = Bool.true) (h2 : hyz.isPure = Bool.true) :
    (realDLtTrans hxy hyz).isPure = Bool.true := by
  have _ := @realDLtOfLtOfLe_isPure; have _ := @realDLeOfLt_isPure; prove_pure

theorem realDLtLocated_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {z : Γ ⟶ ℝ_D}
    {h : θ ⊢ₜ (x <d y)} (hz : z.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (realDLtLocated z h).isPure = Bool.true := by
  have _ := @realDLtElim_isPure; have _ := @realDRoundedUFwd_isPure; have _ := @realDLocated_isPure
  have _ := @realDLtIntro_isPure; have _ := @cutLSubst_isPure
  have _ := realDLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

-- Canonical rational embedding `realDOfRat : ℚₜ ⟶ ℝ_D`
private def ofRatCutL : Pred (ℚₜ ×ₜ ℚₜ) := Mor.delayOther (fun () => Mor.snd <ᵣ Mor.fst)
  (by dsimp only [ratLt]; exact Mor.comp_shape_other _ _ (by dsimp only [ratLtOp]; exact Mor.delayOther_shape _ _))
private def ofRatCutU : Pred (ℚₜ ×ₜ ℚₜ) := Mor.delayOther (fun () => Mor.fst <ᵣ Mor.snd)
  (by dsimp only [ratLt]; exact Mor.comp_shape_other _ _ (by dsimp only [ratLtOp]; exact Mor.delayOther_shape _ _))

private def ofRatInhL : Valid (existsₜ ofRatCutL) := Protop.Proof.delayFalse (fun () =>
  let w : ℚₜ ⟶ ℚₜ := Mor.id -ᵣ ratOneT
  let pId : (w +ᵣ ratOneT) ≅ Mor.id (X := ℚₜ) :=
    ratPoly2 (Mor.id (X := ℚₜ)) ratOneT (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let hW : (tt (Γ := ℚₜ)) ⊢ₜ (w <ᵣ Mor.id) :=
    predCong (ratLtCong (ratAddZeroR_cong w) pId) (ratAddLtMonoR w (ratZeroLtOne (tt (Γ := ℚₜ))))
  let hSub : Valid (ofRatCutL ∘ Mor.pair Mor.id w) :=
    validCong (Protop.Proof.sym (ratLtSubst (Mor.pair Mor.id w) Mor.snd Mor.fst ⟫
      ratLtCong (Protop.Proof.pair2 Mor.id w) (Protop.Proof.pair1 Mor.id w)))
      (validOfTtEntails hW)
  existsIntroValid w hSub)
  (by dsimp only; exact existsIntroValid_extEq _ _)

private def ofRatInhU : Valid (existsₜ ofRatCutU) := Protop.Proof.delayFalse (fun () =>
  let w : ℚₜ ⟶ ℚₜ := Mor.id +ᵣ ratOneT
  let hW : (tt (Γ := ℚₜ)) ⊢ₜ (Mor.id <ᵣ w) :=
    predCong (ratLtCong (ratAddZeroR_cong Mor.id) (Protop.Proof.refl w))
      (ratAddLtMonoR (Mor.id (X := ℚₜ)) (ratZeroLtOne (tt (Γ := ℚₜ))))
  let hSub : Valid (ofRatCutU ∘ Mor.pair Mor.id w) :=
    validCong (Protop.Proof.sym (ratLtSubst (Mor.pair Mor.id w) Mor.fst Mor.snd ⟫
      ratLtCong (Protop.Proof.pair1 Mor.id w) (Protop.Proof.pair2 Mor.id w)))
      (validOfTtEntails hW)
  existsIntroValid w hSub)
  (by dsimp only; exact existsIntroValid_extEq _ _)

private def ofRatRoundL : Valid (forallₜ (ofRatCutL ⇔ₜ
    existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst
  let q : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (Mor.fst (X := ℚₜ) (Y := ℚₜ) ∘ Mor.fst) (Mor.snd (X := ℚₜ ×ₜ ℚₜ) (Y := ℚₜ))
  let eqBody : (ofRatCutL ∘ m) ≅ (Mor.snd <ᵣ (x ∘ Mor.fst)) :=
    ratLtSubst m Mor.snd Mor.fst ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.pair1 _ _)
  let hFwd : ofRatCutL ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ m)) :=
    let C := ofRatCutL
    let s := ratMid q x
    let hs := ratMidSpec (predCong (Protop.Proof.refl (q <ᵣ x)) (entailsRefl C))
    let σ := Mor.pair (Mor.id (X := ℚₜ ×ₜ ℚₜ)) s
    let eqSub : ((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ m)) ∘ σ) ≅ ((q <ᵣ s) ∧ₜ (s <ᵣ x)) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 Mor.id s) ⟫ Protop.Proof.rightId q) (Protop.Proof.pair2 Mor.id s))
        (Proof.compCongL eqBody σ ⟫ ratLtSubst σ Mor.snd (x ∘ Mor.fst) ⟫
          ratLtCong (Protop.Proof.pair2 Mor.id s) (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id s) ⟫ Protop.Proof.rightId x))
    existsIntroCtx s (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) hs)
  let hBwd : existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ m)) ⊢ₜ ofRatCutL :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ m)) ∘ Mor.fst) ∧ₜ
          (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (ofRatCutL ∘ m))
       let h1 := andElim1Ctx (andElim2 _ _)
       let h2 := entailsCong (Protop.Proof.refl C) eqBody (andElim2Ctx (andElim2 _ _))
       let eqOut : (ofRatCutL ∘ Mor.fst (Y := ℚₜ)) ≅ ((q ∘ Mor.fst) <ᵣ (x ∘ Mor.fst)) :=
         ratLtSubst Mor.fst q x
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) (ratLtTrans h1 h2))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def ofRatRoundU : Valid (forallₜ (ofRatCutU ⇔ₜ
    existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.fst
  let r : (ℚₜ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (Mor.fst (X := ℚₜ) (Y := ℚₜ) ∘ Mor.fst) (Mor.snd (X := ℚₜ ×ₜ ℚₜ) (Y := ℚₜ))
  let eqBody : (ofRatCutU ∘ m) ≅ ((x ∘ Mor.fst) <ᵣ Mor.snd) :=
    ratLtSubst m Mor.fst Mor.snd ⟫ ratLtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _)
  let hFwd : ofRatCutU ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ m)) :=
    let C := ofRatCutU
    let s := ratMid x r
    let hs := ratMidSpec (predCong (Protop.Proof.refl (x <ᵣ r)) (entailsRefl C))
    let σ := Mor.pair (Mor.id (X := ℚₜ ×ₜ ℚₜ)) s
    let eqSub : (((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ m)) ∘ σ) ≅ ((s <ᵣ r) ∧ₜ (x <ᵣ s)) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.pair2 Mor.id s) (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 Mor.id s) ⟫ Protop.Proof.rightId r))
        (Proof.compCongL eqBody σ ⟫ ratLtSubst σ (x ∘ Mor.fst) Mor.snd ⟫
          ratLtCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id s) ⟫ Protop.Proof.rightId x) (Protop.Proof.pair2 Mor.id s))
    existsIntroCtx s (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andIntro (andElim2Ctx hs) (andElim1Ctx hs)))
  let hBwd : existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ m)) ⊢ₜ ofRatCutU :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ m)) ∘ Mor.fst) ∧ₜ
          ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (ofRatCutU ∘ m))
       let h1 := andElim1Ctx (andElim2 _ _)
       let h2 := entailsCong (Protop.Proof.refl C) eqBody (andElim2Ctx (andElim2 _ _))
       let eqOut : (ofRatCutU ∘ Mor.fst (Y := ℚₜ)) ≅ ((x ∘ Mor.fst) <ᵣ (r ∘ Mor.fst)) :=
         ratLtSubst Mor.fst x r
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) (ratLtTrans h2 h1))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def ofRatOrd : Valid (forallₜ (Γ := ℚₜ) (X := ℚₜ ×ₜ ℚₜ)
    (((ofRatCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (ofRatCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let eqL : (ofRatCutL ∘ Mor.pair (Mor.fst (X := ℚₜ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.fst ∘ Mor.snd)) ≅ ((Mor.fst ∘ Mor.snd) <ᵣ Mor.fst) :=
    ratLtSubst _ Mor.snd Mor.fst ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.pair1 _ _)
  let eqU : (ofRatCutU ∘ Mor.pair (Mor.fst (X := ℚₜ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.snd ∘ Mor.snd)) ≅ (Mor.fst <ᵣ (Mor.snd ∘ Mor.snd)) :=
    ratLtSubst _ Mor.fst Mor.snd ⟫ ratLtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _)
  forallIntroValid (impIntroValid
    (ratLtTrans
      (entailsCong (Protop.Proof.refl _) eqL (andElim1Ctx (entailsRefl _)))
      (entailsCong (Protop.Proof.refl _) eqU (andElim2Ctx (entailsRefl _))))))
  (by dsimp only; exact forallIntroValid_extEq _)

private def ofRatLoc : Valid (forallₜ (Γ := ℚₜ) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((ofRatCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (ofRatCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℚₜ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst
  let q : (ℚₜ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : (ℚₜ ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let eqL : (ofRatCutL ∘ Mor.pair x q) ≅ (q <ᵣ x) := ratLtSubst _ _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.pair1 _ _)
  let eqU : (ofRatCutU ∘ Mor.pair x r) ≅ (x <ᵣ r) := ratLtSubst _ _ _ ⟫ ratLtCong (Protop.Proof.pair1 _ _) (Protop.Proof.pair2 _ _)
  forallIntroValid (impIntroValid
    (orElimCtx (entailsOfValid (q <ᵣ r) (ratLeDecidable x q))
      (orIntro2Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqU)
        (ratLtOfLeOfLt (andElim2 _ _) (andElim1 _ _))))
      (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqL)
        (ratNotLeToLt (andElim2 _ _)))))))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem ofRatValid_isPure :
    (ofRatInhL.isPure = Bool.true) ∧ (ofRatInhU.isPure = Bool.true) ∧
    (ofRatRoundL.isPure = Bool.true) ∧ (ofRatRoundU.isPure = Bool.true) ∧
    (ofRatOrd.isPure = Bool.true) ∧ (ofRatLoc.isPure = Bool.true) := by
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratMidSpec_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLeTotality_isPure; have _ := @ratLeDecidable_isPure
  have _ := @ratNotLeToLt_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := ratRingOps_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := @ratMid_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDOfRatMor : ℚₜ ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk ofRatCutL ofRatCutU ofRatInhL ofRatInhU ofRatRoundL ofRatRoundU ofRatOrd ofRatLoc)
  (by dsimp only [realDMk, compLift]; rfl)

private theorem realDOfRatMor_shape : realDOfRatMor.shape = .other :=
  Mor.delayOther_shape _ _

def realDOfRat {Γ : Ob} (q : Γ ⟶ ℚₜ) : Γ ⟶ ℝ_D :=
  realDOfRatMor ∘ q

def realDOfNatMor : Ob.nat ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDOfRatMor ∘ ratOfNatMor)
  (Mor.comp_shape_other _ _ realDOfRatMor_shape)

def realDOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_D :=
  realDOfNatMor ∘ n

def realDZeroUniv : Ob.top ⟶ ℝ_D := Mor.delayOther (fun () => realDOfRatMor ∘ ratZeroUniv)
  (Mor.comp_shape_other _ _ realDOfRatMor_shape)
def realDOneUniv  : Ob.top ⟶ ℝ_D := Mor.delayOther (fun () => realDOfRatMor ∘ ratOneUniv)
  (Mor.comp_shape_other _ _ realDOfRatMor_shape)
def realDZeroT {Γ : Ob} : Γ ⟶ ℝ_D := realDZeroUniv ∘ Mor.bang Γ
def realDOneT  {Γ : Ob} : Γ ⟶ ℝ_D := realDOneUniv ∘ Mor.bang Γ
def realDNumT  {Γ : Ob} (n : Nat) : Γ ⟶ ℝ_D := realDOfNat (natNumT n)

theorem realDOfRatMor_isPure : realDOfRatMor.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := ofRatValid_isPure
  have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDOfRat_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (realDOfRat q).isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; prove_pure

theorem realDOfNatMor_isPure : realDOfNatMor.isPure = Bool.true := by
  have _ := realDOfRatMor_isPure; have _ := ratOfNatMor_isPure; prove_pure

theorem realDOfNat_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (realDOfNat n).isPure = Bool.true := by
  have _ := realDOfNatMor_isPure; prove_pure

private def realDMkCompL_cong {Γ Δ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (σ : Δ ⟶ Γ) (q : Δ ⟶ ℚₜ) :
    cutL (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) q ≅ (L ∘ Mor.pair σ q) :=
  memCong (Protop.Proof.refl q)
    (Proof.compCongR Mor.fst (Protop.Proof.sym (Protop.Proof.ass realDInc _ σ)) ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.fst (realDInc ∘ _) σ) ⟫
     Proof.compCongL
       (Proof.compCongR Mor.fst (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair1 _ _) σ) ⟫
  memCurry L σ q

private def realDMkCompU_cong {Γ Δ : Ob} (L U : Pred (Γ ×ₜ ℚₜ))
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} (σ : Δ ⟶ Γ) (r : Δ ⟶ ℚₜ) :
    cutU (realDMk L U hInhL hInhU hRoundL hRoundU hOrd hLoc ∘ σ) r ≅ (U ∘ Mor.pair σ r) :=
  memCong (Protop.Proof.refl r)
    (Proof.compCongR Mor.snd (Protop.Proof.sym (Protop.Proof.ass realDInc _ σ)) ⟫
     Protop.Proof.sym (Protop.Proof.ass Mor.snd (realDInc ∘ _) σ) ⟫
     Proof.compCongL
       (Proof.compCongR Mor.snd (compLiftComm isDedekindPred _ _) ⟫ Protop.Proof.pair2 _ _) σ) ⟫
  memCurry U σ r

private theorem realDMkCompL_cong_isPure {Γ Δ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} {σ : Δ ⟶ Γ} {q : Δ ⟶ ℚₜ}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true)
    (hσ : σ.isPure = Bool.true) (hq : q.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMkCompL_cong L U σ q (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
      (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true := by
  have _ := @realDMkValid_isPure; have _ := @compLiftComm_isPure; have _ := isDedekindPred_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

private theorem realDMkCompU_cong_isPure {Γ Δ : Ob} {L U : Pred (Γ ×ₜ ℚₜ)}
    {hInhL hInhU hRoundL hRoundU hOrd hLoc} {σ : Δ ⟶ Γ} {r : Δ ⟶ ℚₜ}
    (hL : L.isPure = Bool.true) (hU : U.isPure = Bool.true)
    (hσ : σ.isPure = Bool.true) (hr : r.isPure = Bool.true)
    (h1 : hInhL.isPure = Bool.true) (h2 : hInhU.isPure = Bool.true)
    (h3 : hRoundL.isPure = Bool.true) (h4 : hRoundU.isPure = Bool.true)
    (h5 : hOrd.isPure = Bool.true) (h6 : hLoc.isPure = Bool.true) :
    (realDMkCompU_cong L U σ r (hInhL := hInhL) (hInhU := hInhU) (hRoundL := hRoundL) (hRoundU := hRoundU)
      (hOrd := hOrd) (hLoc := hLoc)).isPure = Bool.true := by
  have _ := @realDMkValid_isPure; have _ := @compLiftComm_isPure; have _ := isDedekindPred_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

def realDOfRatL_cong {Γ : Ob} (q r : Γ ⟶ ℚₜ) :
    cutL (realDOfRat q) r ≅ (r <ᵣ q) :=
  realDMkCompL_cong ofRatCutL ofRatCutU q r ⟫
  ratLtSubst (Mor.pair q r) Mor.snd Mor.fst ⟫
  ratLtCong (Protop.Proof.pair2 q r) (Protop.Proof.pair1 q r)

def realDOfRatU_cong {Γ : Ob} (q r : Γ ⟶ ℚₜ) :
    cutU (realDOfRat q) r ≅ (q <ᵣ r) :=
  realDMkCompU_cong ofRatCutL ofRatCutU q r ⟫
  ratLtSubst (Mor.pair q r) Mor.fst Mor.snd ⟫
  ratLtCong (Protop.Proof.pair1 q r) (Protop.Proof.pair2 q r)

theorem realDOfRatL_cong_isPure {Γ : Ob} {q r : Γ ⟶ ℚₜ}
    (hq : q.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDOfRatL_cong q r).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := ofRatValid_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

theorem realDOfRatU_cong_isPure {Γ : Ob} {q r : Γ ⟶ ℚₜ}
    (hq : q.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDOfRatU_cong q r).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := ofRatValid_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDOfRatLeIff {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    Valid ((realDOfRat p ≤d realDOfRat q) ⇔ₜ (p ≤ᵣ q)) :=
  let hFwd : (realDOfRat p ≤d realDOfRat q) ⊢ₜ (p ≤ᵣ q) :=
    let C := (realDOfRat p ≤d realDOfRat q) ∧ₜ (¬ₜ (p ≤ᵣ q))
    orElimCtx (entailsOfValid _ (ratLeDecidable p q)) (andElim2 _ _)
      (let hQLtP : C ⊢ₜ (q <ᵣ p) := ratNotLeToLt (andElim2 _ _)
       let m := ratMid q p
       let hm := ratMidSpec hQLtP
       let hMInL : C ⊢ₜ cutL (realDOfRat p) m :=
         entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDOfRatL_cong p m)) (andElim2Ctx hm)
       let hMInLQ : C ⊢ₜ cutL (realDOfRat q) m := realDLeElim (andElim1 _ _) hMInL
       let hQLtM : C ⊢ₜ (m <ᵣ q) :=
         entailsCong (Protop.Proof.refl C) (realDOfRatL_cong q m) hMInLQ
       ffElimCtx (ratLtIrrefl (ratLtTrans (andElim1Ctx hm) hQLtM)) (p ≤ᵣ q))
  let hBwd : (p ≤ᵣ q) ⊢ₜ (realDOfRat p ≤d realDOfRat q) :=
    realDLeIntro
      (let C := ((p ≤ᵣ q) ∘ Mor.fst) ∧ₜ cutL (realDOfRat p ∘ Mor.fst) Mor.snd
       let p1 := p ∘ Mor.fst (Y := ℚₜ); let q1 := q ∘ Mor.fst (Y := ℚₜ); let r : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let hPLeQ : C ⊢ₜ (p1 ≤ᵣ q1) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLeSubst Mor.fst p q) (entailsRefl _))
       let hRLtP : C ⊢ₜ (r <ᵣ p1) :=
         entailsCong (Protop.Proof.refl C) (realDOfRatL_cong p1 r)
           (entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.ass realDOfRatMor p Mor.fst) (Protop.Proof.refl r)) (andElim2 _ _))
       let hRLtQ := ratLtOfLtOfLe hRLtP hPLeQ
       entailsCong (Protop.Proof.refl C)
         (cutLCong (Protop.Proof.sym (Protop.Proof.ass realDOfRatMor q Mor.fst)) (Protop.Proof.refl r))
         (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDOfRatL_cong q1 r)) hRLtQ))
  iffIntroValid hFwd hBwd

def realDOfRatLtIff {Γ : Ob} (p q : Γ ⟶ ℚₜ) :
    Valid ((realDOfRat p <d realDOfRat q) ⇔ₜ (p <ᵣ q)) :=
  let hFwd : (realDOfRat p <d realDOfRat q) ⊢ₜ (p <ᵣ q) :=
    realDLtElim (entailsRefl _)
      (let h1 : _ ⊢ₜ ((p ∘ Mor.fst) <ᵣ Mor.snd) :=
         entailsCong (Protop.Proof.refl _) (cutUCong (Protop.Proof.ass realDOfRatMor p Mor.fst) (Protop.Proof.refl _) ⟫ realDOfRatU_cong (p ∘ Mor.fst) Mor.snd) (andElim1Ctx (andElim2 _ _))
       let h2 : _ ⊢ₜ (Mor.snd <ᵣ (q ∘ Mor.fst)) :=
         entailsCong (Protop.Proof.refl _) (cutLCong (Protop.Proof.ass realDOfRatMor q Mor.fst) (Protop.Proof.refl _) ⟫ realDOfRatL_cong (q ∘ Mor.fst) Mor.snd) (andElim2Ctx (andElim2 _ _))
       entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (ratLtSubst Mor.fst p q)) (ratLtTrans h1 h2))
  let hBwd : (p <ᵣ q) ⊢ₜ (realDOfRat p <d realDOfRat q) :=
    let m := ratMid p q
    let hm := ratMidSpec (entailsRefl (p <ᵣ q))
    realDLtIntro m
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realDOfRatU_cong p m)) (andElim1Ctx hm))
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realDOfRatL_cong q m)) (andElim2Ctx hm))
  iffIntroValid hFwd hBwd

theorem realDOfRatLeIff_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDOfRatLeIff p q).isPure = Bool.true := by
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratMidSpec_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDLeElim_isPure; have _ := @ratLtIrrefl_isPure
  have _ := @ratLtTrans_isPure; have _ := @realDLeIntro_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure; have _ := @ratMid_isPure
  have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDOfRatLtIff_isPure {Γ : Ob} {p q : Γ ⟶ ℚₜ}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDOfRatLtIff p q).isPure = Bool.true := by
  have _ := @realDLtElim_isPure; have _ := @realDOfRatU_cong_isPure; have _ := @realDOfRatL_cong_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratMidSpec_isPure; have _ := @realDLtIntro_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLtOp_isPure; have _ := @ratMid_isPure
  have _ := ratLtOp_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

-- Max/Min lattice helpers and cut closure lemmas
def ratMaxLeL {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) : θ ⊢ₜ (a ≤ᵣ ratMax a b) :=
  andElim1Ctx (andElim1Ctx (ratMaxSpec θ a b))

def ratMaxLeR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) : θ ⊢ₜ (b ≤ᵣ ratMax a b) :=
  andElim2Ctx (andElim1Ctx (ratMaxSpec θ a b))

def ratMaxLub {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (a ≤ᵣ c)) (hb : θ ⊢ₜ (b ≤ᵣ c)) : θ ⊢ₜ (ratMax a b ≤ᵣ c) :=
  let hAll := andElim2Ctx (ratMaxSpec θ a b)
  let σ := Mor.pair (Mor.id (X := Γ)) c
  let eqSub : (((((a ∘ Mor.fst) ≤ᵣ Mor.snd) ∧ₜ ((b ∘ Mor.fst) ≤ᵣ Mor.snd)) ⇒ₜ ((ratMax a b ∘ Mor.fst) ≤ᵣ Mor.snd)) ∘ σ) ≅
      (((a ≤ᵣ c) ∧ₜ (b ≤ᵣ c)) ⇒ₜ (ratMax a b ≤ᵣ c)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong
        (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.ass a Mor.fst σ ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId a) (Protop.Proof.pair2 Mor.id c))
        (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.ass b Mor.fst σ ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId b) (Protop.Proof.pair2 Mor.id c)))
      (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.ass (ratMax a b) Mor.fst σ ⟫ Proof.compCongR (ratMax a b) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (ratMax a b)) (Protop.Proof.pair2 Mor.id c))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub (forallElim hAll c)) (andIntro ha hb)

def ratMinLeL {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) : θ ⊢ₜ (ratMin a b ≤ᵣ a) :=
  andElim1Ctx (andElim1Ctx (ratMinSpec θ a b))

def ratMinLeR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℚₜ) : θ ⊢ₜ (ratMin a b ≤ᵣ b) :=
  andElim2Ctx (andElim1Ctx (ratMinSpec θ a b))

def ratMinGlb {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (c ≤ᵣ a)) (hb : θ ⊢ₜ (c ≤ᵣ b)) : θ ⊢ₜ (c ≤ᵣ ratMin a b) :=
  let hAll := andElim2Ctx (ratMinSpec θ a b)
  let σ := Mor.pair (Mor.id (X := Γ)) c
  let eqSub : ((((Mor.snd ≤ᵣ (a ∘ Mor.fst)) ∧ₜ (Mor.snd ≤ᵣ (b ∘ Mor.fst))) ⇒ₜ (Mor.snd ≤ᵣ (ratMin a b ∘ Mor.fst))) ∘ σ) ≅
      (((c ≤ᵣ a) ∧ₜ (c ≤ᵣ b)) ⇒ₜ (c ≤ᵣ ratMin a b)) :=
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong
        (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.pair2 Mor.id c) (Protop.Proof.ass a Mor.fst σ ⟫ Proof.compCongR a (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId a))
        (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.pair2 Mor.id c) (Protop.Proof.ass b Mor.fst σ ⟫ Proof.compCongR b (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId b)))
      (ratLeSubst σ _ _ ⟫ ratLeCong (Protop.Proof.pair2 Mor.id c) (Protop.Proof.ass (ratMin a b) Mor.fst σ ⟫ Proof.compCongR (ratMin a b) (Protop.Proof.pair1 Mor.id c) ⟫ Protop.Proof.rightId (ratMin a b)))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub (forallElim hAll c)) (andIntro ha hb)

theorem ratMaxLub_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (a ≤ᵣ c)} {hb : θ ⊢ₜ (b ≤ᵣ c)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMaxLub ha hb).isPure = Bool.true := by
  have _ := @ratMaxSpec_isPure; have _ := @ratMax_isPure; have _ := ratLeOp_isPure; prove_pure

theorem ratMinGlb_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (c ≤ᵣ a)} {hb : θ ⊢ₜ (c ≤ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMinGlb ha hb).isPure = Bool.true := by
  have _ := @ratMinSpec_isPure; have _ := @ratMin_isPure; have _ := ratLeOp_isPure; prove_pure

private def realDMaxL {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ cutL x a) (hb : θ ⊢ₜ cutL x b) : θ ⊢ₜ cutL x (ratMax a b) :=
  orElimCtx (entailsOfValid θ (ratLeTotality a b))
    (let C1 := θ ∧ₜ (a ≤ᵣ b)
     let hEq : C1 ⊢ₜ (ratMax a b =ₜ b) :=
       ratLeAntisym (ratMaxLub (andElim2 _ _) (ratLeRefl C1 b)) (ratMaxLeR C1 a b)
     predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ x)) (eqSymm hEq) (entailsTrans (andElim1 _ _) hb))
    (let C2 := θ ∧ₜ (b ≤ᵣ a)
     let hEq : C2 ⊢ₜ (ratMax a b =ₜ a) :=
       ratLeAntisym (ratMaxLub (ratLeRefl C2 a) (andElim2 _ _)) (ratMaxLeL C2 a b)
     predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ x)) (eqSymm hEq) (entailsTrans (andElim1 _ _) ha))

private def realDMinU {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ cutU x a) (hb : θ ⊢ₜ cutU x b) : θ ⊢ₜ cutU x (ratMin a b) :=
  orElimCtx (entailsOfValid θ (ratLeTotality a b))
    (let C1 := θ ∧ₜ (a ≤ᵣ b)
     let hEq : C1 ⊢ₜ (ratMin a b =ₜ a) :=
       ratLeAntisym (ratMinLeL C1 a b) (ratMinGlb (ratLeRefl C1 a) (andElim2 _ _))
     predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ x)) (eqSymm hEq) (entailsTrans (andElim1 _ _) ha))
    (let C2 := θ ∧ₜ (b ≤ᵣ a)
     let hEq : C2 ⊢ₜ (ratMin a b =ₜ b) :=
       ratLeAntisym (ratMinLeR C2 a b) (ratMinGlb (andElim2 _ _) (ratLeRefl C2 b))
     predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ x)) (eqSymm hEq) (entailsTrans (andElim1 _ _) hb))

private theorem realDMaxL_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ cutL x a} {hb : θ ⊢ₜ cutL x b}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realDMaxL ha hb).isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratLeAntisym_isPure; have _ := @ratMaxLub_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMaxSpec_isPure; have _ := @predEqCongR_isPure
  have _ := @ratMax_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

private theorem realDMinU_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_D} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ cutU x a} {hb : θ ⊢ₜ cutU x b}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realDMinU ha hb).isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratLeAntisym_isPure; have _ := @ratMinGlb_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMinSpec_isPure; have _ := @predEqCongR_isPure
  have _ := @ratMin_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

-- Negation `realDNeg : ℝ_D ⟶ ℝ_D`
private def negCutL : Pred (ℝ_D ×ₜ ℚₜ) := Mor.delayOther (fun () => cutU Mor.fst (ratNegT Mor.snd))
  (by dsimp only [cutU, mem]; exact Mor.comp_shape_other_flags _ _ rfl rfl rfl)
private def negCutU : Pred (ℝ_D ×ₜ ℚₜ) := Mor.delayOther (fun () => cutL Mor.fst (ratNegT Mor.snd))
  (by dsimp only [cutL, mem]; exact Mor.comp_shape_other_flags _ _ rfl rfl rfl)

private def negInhL : Valid (existsₜ negCutL) := Protop.Proof.delayFalse (fun () =>
  let hEx := realDInhabitedU (tt (Γ := ℝ_D)) (Mor.id (X := ℝ_D))
  let C := (tt (Γ := ℝ_D) ∘ Mor.fst) ∧ₜ cutU (Mor.id ∘ Mor.fst) Mor.snd
  let w : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := ratNegT Mor.snd
  let M := (Mor.fst (X := ℝ_D) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ Mor.pair Mor.id w
  let eqSub : ((negCutL ∘ (Mor.fst (X := ℝ_D) (Y := ℚₜ) ×ₘ Mor.id)) ∘ Mor.pair Mor.id w) ≅
      cutU (Mor.id ∘ Mor.fst) Mor.snd :=
    Protop.Proof.ass negCutL _ _ ⟫ cutUSubst M _ _ ⟫ cutUCong
      (Proof.compCongR Mor.fst (Proof.prodMapPair Mor.fst Mor.id Mor.id w) ⟫
       Protop.Proof.pair1 _ _ ⟫ Protop.Proof.rightId Mor.fst ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.fst))
      (Protop.Proof.ass ratNeg Mor.snd M ⟫ Proof.compCongR ratNeg
        (Proof.compCongR Mor.snd (Proof.prodMapPair Mor.fst Mor.id Mor.id w) ⟫
         Protop.Proof.pair2 _ _ ⟫ Protop.Proof.leftId w) ⟫
        ratNegNeg_cong Mor.snd)
  validOfTtEntails (existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst negCutL))
    (existsIntroCtx w (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andElim2 _ _))))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def negInhU : Valid (existsₜ negCutU) := Protop.Proof.delayFalse (fun () =>
  let hEx := realDInhabitedL (tt (Γ := ℝ_D)) (Mor.id (X := ℝ_D))
  let C := (tt (Γ := ℝ_D) ∘ Mor.fst) ∧ₜ cutL (Mor.id ∘ Mor.fst) Mor.snd
  let w : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := ratNegT Mor.snd
  let M := (Mor.fst (X := ℝ_D) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ Mor.pair Mor.id w
  let eqSub : ((negCutU ∘ (Mor.fst (X := ℝ_D) (Y := ℚₜ) ×ₘ Mor.id)) ∘ Mor.pair Mor.id w) ≅
      cutL (Mor.id ∘ Mor.fst) Mor.snd :=
    Protop.Proof.ass negCutU _ _ ⟫ cutLSubst M _ _ ⟫ cutLCong
      (Proof.compCongR Mor.fst (Proof.prodMapPair Mor.fst Mor.id Mor.id w) ⟫
       Protop.Proof.pair1 _ _ ⟫ Protop.Proof.rightId Mor.fst ⟫ Protop.Proof.sym (Protop.Proof.leftId Mor.fst))
      (Protop.Proof.ass ratNeg Mor.snd M ⟫ Proof.compCongR ratNeg
        (Proof.compCongR Mor.snd (Proof.prodMapPair Mor.fst Mor.id Mor.id w) ⟫
         Protop.Proof.pair2 _ _ ⟫ Protop.Proof.leftId w) ⟫
        ratNegNeg_cong Mor.snd)
  validOfTtEntails (existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst negCutU))
    (existsIntroCtx w (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andElim2 _ _))))))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def negRoundL : Valid (forallₜ (negCutL ⇔ₜ
    existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℝ_D ×ₜ ℚₜ) ⟶ ℝ_D := Mor.fst; let q : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (Mor.fst (X := ℝ_D) (Y := ℚₜ) ∘ Mor.fst) (Mor.snd (X := ℝ_D ×ₜ ℚₜ) (Y := ℚₜ))
  let eqBody : (negCutL ∘ m) ≅ cutU (x ∘ Mor.fst) (ratNegT Mor.snd) :=
    cutUSubst m Mor.fst (ratNegT Mor.snd) ⟫ cutUCong (Protop.Proof.pair1 _ _) (Protop.Proof.ass ratNeg Mor.snd m ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 _ _))
  let hFwd : negCutL ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m)) :=
    let hEx := realDRoundedUFwd (entailsRefl negCutL)
    let C := (negCutL ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (ratNegT q ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
    let w : ((ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := ratNegT Mor.snd
    let hNegLt : C ⊢ₜ ((q ∘ Mor.fst) <ᵣ w) :=
      predCong (ratLtCong (ratNegNeg_cong (q ∘ Mor.fst)) (Protop.Proof.refl w))
        (iffValidFwd (ratNegLtIff Mor.snd (ratNegT (q ∘ Mor.fst)))
          (predCong (ratLtCong (Protop.Proof.refl Mor.snd) (Protop.Proof.ass ratNeg q Mor.fst)) (andElim1Ctx (andElim2 _ _))))
    let hU : C ⊢ₜ cutU (x ∘ Mor.fst) (ratNegT w) :=
      entailsCong (Protop.Proof.refl C) (cutUCong (Protop.Proof.refl _) (Protop.Proof.sym (ratNegNeg_cong Mor.snd)))
        (andElim2Ctx (andElim2 _ _))
    let σ := Mor.pair (Mor.id (X := (ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ)) w
    let M := (Mor.fst (X := ℝ_D ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
    let eqM : M ≅ Mor.pair Mor.fst w :=
      Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
    let eqMM : (m ∘ M) ≅ Mor.pair (x ∘ Mor.fst) w :=
      Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (x ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst w) ⟫
      Protop.Proof.pairCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _)
    let eqSub : (((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m)) ∘ (Mor.fst ×ₘ Mor.id)) ∘ σ) ≅
        (((q ∘ Mor.fst) <ᵣ w) ∧ₜ cutU (x ∘ Mor.fst) (ratNegT w)) :=
      Protop.Proof.ass (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m)) _ σ ⟫
      andSubst M _ _ ⟫ andCong
        (ratLtSubst M _ _ ⟫ ratLtCong
          (Protop.Proof.ass q Mor.fst M ⟫ Proof.compCongR q (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 Mor.fst w))
          (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 Mor.fst w))
        (Protop.Proof.ass negCutL m M ⟫ cutUSubst (m ∘ M) Mor.fst (ratNegT Mor.snd) ⟫ cutUCong
          (Proof.compCongR Mor.fst eqMM ⟫ Protop.Proof.pair1 (x ∘ Mor.fst) w)
          (Protop.Proof.ass ratNeg Mor.snd (m ∘ M) ⟫ Proof.compCongR ratNeg (Proof.compCongR Mor.snd eqMM ⟫ Protop.Proof.pair2 _ _)))
    existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andIntro hNegLt hU))))
  let hBwd : existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m)) ⊢ₜ negCutL :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m)) ∘ Mor.fst) ∧ₜ
          (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (negCutL ∘ m))
       let hLt := iffValidFwd (ratNegLtIff (q ∘ Mor.fst) Mor.snd) (andElim1Ctx (andElim2 _ _))
       let hU := entailsCong (Protop.Proof.refl C) eqBody (andElim2Ctx (andElim2 _ _))
       let hRes := realDUpU (ratLeOfLt (predCong (ratLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass ratNeg q Mor.fst))) hLt)) hU
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cutUSubst Mor.fst x (ratNegT q))) hRes)
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def negRoundU : Valid (forallₜ (negCutU ⇔ₜ
    existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (negCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℝ_D ×ₜ ℚₜ) ⟶ ℝ_D := Mor.fst; let r : (ℝ_D ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (Mor.fst (X := ℝ_D) (Y := ℚₜ) ∘ Mor.fst) (Mor.snd (X := ℝ_D ×ₜ ℚₜ) (Y := ℚₜ))
  let eqBody : (negCutU ∘ m) ≅ cutL (x ∘ Mor.fst) (ratNegT Mor.snd) :=
    cutLSubst m Mor.fst (ratNegT Mor.snd) ⟫ cutLCong (Protop.Proof.pair1 _ _) (Protop.Proof.ass ratNeg Mor.snd m ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 _ _))
  let hFwd : negCutU ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m)) :=
    let hEx := realDRoundedLFwd (entailsRefl negCutU)
    let C := (negCutU ∘ Mor.fst) ∧ₜ (((ratNegT r ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
    let w : ((ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := ratNegT Mor.snd
    let hNegLt : C ⊢ₜ (w <ᵣ (r ∘ Mor.fst)) :=
      predCong (ratLtCong (Protop.Proof.refl w) (ratNegNeg_cong (r ∘ Mor.fst)))
        (iffValidFwd (ratNegLtIff (ratNegT (r ∘ Mor.fst)) Mor.snd)
          (predCong (ratLtCong (Protop.Proof.ass ratNeg r Mor.fst) (Protop.Proof.refl Mor.snd)) (andElim1Ctx (andElim2 _ _))))
    let hL : C ⊢ₜ cutL (x ∘ Mor.fst) (ratNegT w) :=
      entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.refl _) (Protop.Proof.sym (ratNegNeg_cong Mor.snd)))
        (andElim2Ctx (andElim2 _ _))
    let σ := Mor.pair (Mor.id (X := (ℝ_D ×ₜ ℚₜ) ×ₜ ℚₜ)) w
    let M := (Mor.fst (X := ℝ_D ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
    let eqM : M ≅ Mor.pair Mor.fst w :=
      Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
    let eqMM : (m ∘ M) ≅ Mor.pair (x ∘ Mor.fst) w :=
      Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (x ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst w) ⟫
      Protop.Proof.pairCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _)
    let eqSub : ((((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m)) ∘ (Mor.fst ×ₘ Mor.id)) ∘ σ) ≅
        ((w <ᵣ (r ∘ Mor.fst)) ∧ₜ cutL (x ∘ Mor.fst) (ratNegT w)) :=
      Protop.Proof.ass ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m)) _ σ ⟫
      andSubst M _ _ ⟫ andCong
        (ratLtSubst M _ _ ⟫ ratLtCong
          (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 Mor.fst w)
          (Protop.Proof.ass r Mor.fst M ⟫ Proof.compCongR r (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 Mor.fst w)))
        (Protop.Proof.ass negCutU m M ⟫ cutLSubst (m ∘ M) Mor.fst (ratNegT Mor.snd) ⟫ cutLCong
          (Proof.compCongR Mor.fst eqMM ⟫ Protop.Proof.pair1 (x ∘ Mor.fst) w)
          (Protop.Proof.ass ratNeg Mor.snd (m ∘ M) ⟫ Proof.compCongR ratNeg (Proof.compCongR Mor.snd eqMM ⟫ Protop.Proof.pair2 _ _)))
    existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andIntro hNegLt hL))))
  let hBwd : existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m)) ⊢ₜ negCutU :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m)) ∘ Mor.fst) ∧ₜ
          ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (negCutU ∘ m))
       let hLt := iffValidFwd (ratNegLtIff Mor.snd (r ∘ Mor.fst)) (andElim1Ctx (andElim2 _ _))
       let hL := entailsCong (Protop.Proof.refl C) eqBody (andElim2Ctx (andElim2 _ _))
       let hRes := realDDownL (ratLeOfLt (predCong (ratLtCong (Protop.Proof.sym (Protop.Proof.ass ratNeg r Mor.fst)) (Protop.Proof.refl _)) hLt)) hL
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cutLSubst Mor.fst x (ratNegT r))) hRes)
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def negOrd : Valid (forallₜ (Γ := ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((negCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (negCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℝ_D := Mor.fst
  let q := Mor.fst ∘ (Mor.snd : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let eqL : (negCutL ∘ Mor.pair x q) ≅ cutU x (ratNegT q) :=
    cutUSubst (Mor.pair x q) Mor.fst (ratNegT Mor.snd) ⟫ cutUCong (Protop.Proof.pair1 x q) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x q) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x q))
  let eqU : (negCutU ∘ Mor.pair x r) ≅ cutL x (ratNegT r) :=
    cutLSubst (Mor.pair x r) Mor.fst (ratNegT Mor.snd) ⟫ cutLCong (Protop.Proof.pair1 x r) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x r) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x r))
  forallIntroValid (impIntroValid
    (let C := (negCutL ∘ Mor.pair x q) ∧ₜ (negCutU ∘ Mor.pair x r)
     let hOrd := realDOrdered
       (entailsCong (Protop.Proof.refl C) eqU (andElim2 _ _))
       (entailsCong (Protop.Proof.refl C) eqL (andElim1 _ _))
     predCong (ratLtCong (ratNegNeg_cong q) (ratNegNeg_cong r)) (iffValidFwd (ratNegLtIff (ratNegT r) (ratNegT q)) hOrd))))
  (by dsimp only; exact forallIntroValid_extEq _)

private def negLoc : Valid (forallₜ (Γ := ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((negCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (negCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℝ_D := Mor.fst
  let q := Mor.fst ∘ (Mor.snd : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : (ℝ_D ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let eqL : (negCutL ∘ Mor.pair x q) ≅ cutU x (ratNegT q) :=
    cutUSubst (Mor.pair x q) Mor.fst (ratNegT Mor.snd) ⟫ cutUCong (Protop.Proof.pair1 x q) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x q) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x q))
  let eqU : (negCutU ∘ Mor.pair x r) ≅ cutL x (ratNegT r) :=
    cutLSubst (Mor.pair x r) Mor.fst (ratNegT Mor.snd) ⟫ cutLCong (Protop.Proof.pair1 x r) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x r) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x r))
  forallIntroValid (impIntroValid
    (let hDisj := realDLocated x (iffValidFwd (ratNegLtIff q r) (entailsRefl (q <ᵣ r)))
     orElimCtx hDisj
       (orIntro2Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqU) (andElim2 _ _)))
       (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqL) (andElim2 _ _))))))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem negValid_isPure :
    (negInhL.isPure = Bool.true) ∧ (negInhU.isPure = Bool.true) ∧
    (negRoundL.isPure = Bool.true) ∧ (negRoundU.isPure = Bool.true) ∧
    (negOrd.isPure = Bool.true) ∧ (negLoc.isPure = Bool.true) := by
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure
  have _ := @realDOrdered_isPure; have _ := @realDLocated_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratNegLtIff_isPure; have _ := @ratLeOfLt_isPure; have _ := @rNegNeg_cong_isPure
  have _ := @iffValidFwd_isPure; have _ := ratRingOps_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := ratNeg_isPure; have _ := ratLtOp_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDNeg : ℝ_D ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk negCutL negCutU negInhL negInhU negRoundL negRoundU negOrd negLoc)
  (by dsimp only [realDMk, compLift]; rfl)

def realDNegT {Γ : Ob} (x : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D :=
  realDNeg ∘ x

theorem realDNeg_isPure : realDNeg.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := negValid_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure; have _ := ratNeg_isPure
  prove_pure

theorem realDNegT_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} (hx : x.isPure = Bool.true) :
    (realDNegT x).isPure = Bool.true := by
  have _ := realDNeg_isPure; prove_pure

def realDNegL_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    cutL (realDNegT x) q ≅ cutU x (ratNegT q) :=
  realDMkCompL_cong negCutL negCutU x q ⟫
  cutUSubst (Mor.pair x q) Mor.fst (ratNegT Mor.snd) ⟫
  cutUCong (Protop.Proof.pair1 x q) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x q) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x q))

def realDNegU_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    cutU (realDNegT x) r ≅ cutL x (ratNegT r) :=
  realDMkCompU_cong negCutL negCutU x r ⟫
  cutLSubst (Mor.pair x r) Mor.fst (ratNegT Mor.snd) ⟫
  cutLCong (Protop.Proof.pair1 x r) (Protop.Proof.ass ratNeg Mor.snd (Mor.pair x r) ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x r))

theorem realDNegL_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDNegL_cong x q).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := negValid_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure; have _ := ratNeg_isPure
  prove_pure

theorem realDNegU_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDNegU_cong x r).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := negValid_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure; have _ := ratNeg_isPure
  prove_pure

def realDNegNeg_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    realDNegT (realDNegT x) ≅ x :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let x1 := x ∘ Mor.fst (Y := ℚₜ)
     let eqNN : cutL (realDNegT (realDNegT x) ∘ Mor.fst) q ≅ cutL x1 q :=
       cutLCong (Protop.Proof.ass realDNeg (realDNegT x) Mor.fst ⟫ Proof.compCongR realDNeg (Protop.Proof.ass realDNeg x Mor.fst)) (Protop.Proof.refl q) ⟫
       realDNegL_cong (realDNegT x1) q ⟫
       realDNegU_cong x1 (ratNegT q) ⟫
       cutLCong (Protop.Proof.refl x1) (ratNegNeg_cong q)
     iffIntro
       (entailsCong (Protop.Proof.refl _) eqNN (andElim2 _ _))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqNN) (andElim2 _ _))))))

theorem realDNegNeg_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} (hx : x.isPure = Bool.true) :
    (realDNegNeg_cong x).isPure = Bool.true := by
  have _ := @realDExtL_isPure; have _ := @realDNegL_cong_isPure; have _ := @realDNegU_cong_isPure
  have _ := @cutLCong_isPure; have _ := @rNegNeg_cong_isPure; have _ := ratRingOps_isPure
  have _ := realDNeg_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := ratNeg_isPure
  prove_pure

-- Addition `realDAdd : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D`
private def addCutLBody {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ (ℚₜ ×ₜ ℚₜ)) :=
  cutL (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
  ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))

private def addCutUBody {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ (ℚₜ ×ₜ ℚₜ)) :=
  cutU (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutU (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
  (((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)) <ᵣ (r ∘ Mor.fst))

private def addCutL : Pred ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

private def addCutU : Pred ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutUBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

private def addCutLSubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (addCutL ∘ Mor.pair (Mor.pair x y) q) ≅ existsₜ (addCutLBody x y q) :=
  let σ := Mor.pair (Mor.pair x y) q
  let m := σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
  let eqFst : (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqX : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (x ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair1 x y) Mor.fst
  let eqY : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (y ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair2 x y) Mor.fst
  let eqQ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (q ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ q) Mor.fst
  let eqSnd : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqA := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqB := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  existsSubst σ _ ⟫ existsCong
    (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqX eqA)
      (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqY eqB)
        (ratLtSubst m _ _ ⟫ ratLtCong eqQ (binComp ratAdd m _ _ ⟫ binCong ratAdd eqA eqB))))

private def addCutUSubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (addCutU ∘ Mor.pair (Mor.pair x y) r) ≅ existsₜ (addCutUBody x y r) :=
  let σ := Mor.pair (Mor.pair x y) r
  let m := σ ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
  let eqFst : (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqX : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (x ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair1 x y) Mor.fst
  let eqY : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (y ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair2 x y) Mor.fst
  let eqR : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ r) Mor.fst
  let eqSnd : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqA := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqB := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  existsSubst σ _ ⟫ existsCong
    (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqX eqA)
      (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqY eqB)
        (ratLtSubst m _ _ ⟫ ratLtCong (binComp ratAdd m _ _ ⟫ binCong ratAdd eqA eqB) eqR)))

private def addCutLBodyIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ cutL x a) (hb : θ ⊢ₜ cutL y b) (hlt : θ ⊢ₜ (q <ᵣ (a +ᵣ b))) :
    θ ⊢ₜ existsₜ (addCutLBody x y q) :=
  let σ := Mor.pair (Mor.id (X := Γ)) (Mor.pair a b)
  let eqSub : (addCutLBody x y q ∘ σ) ≅ (cutL x a ∧ₜ cutL y b ∧ₜ (q <ᵣ (a +ᵣ b))) :=
    andSubst σ _ _ ⟫ andCong
      (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
        (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a b))
      (andSubst σ _ _ ⟫ andCong
        (cutLSubst σ _ _ ⟫ cutLCong (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y)
          (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a b))
        (ratLtSubst σ _ _ ⟫ ratLtCong
          (Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q)
          (binComp ratAdd σ _ _ ⟫ binCong ratAdd
            (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a b)
            (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a b))))
  existsIntroCtx (Mor.pair a b) (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro ha (andIntro hb hlt)))

private def addCutUBodyIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ cutU x a) (hb : θ ⊢ₜ cutU y b) (hlt : θ ⊢ₜ ((a +ᵣ b) <ᵣ r)) :
    θ ⊢ₜ existsₜ (addCutUBody x y r) :=
  let σ := Mor.pair (Mor.id (X := Γ)) (Mor.pair a b)
  let eqSub : (addCutUBody x y r ∘ σ) ≅ (cutU x a ∧ₜ cutU y b ∧ₜ ((a +ᵣ b) <ᵣ r)) :=
    andSubst σ _ _ ⟫ andCong
      (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
        (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a b))
      (andSubst σ _ _ ⟫ andCong
        (cutUSubst σ _ _ ⟫ cutUCong (Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y)
          (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a b))
        (ratLtSubst σ _ _ ⟫ ratLtCong
          (binComp ratAdd σ _ _ ⟫ binCong ratAdd
            (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a b)
            (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a b))
          (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r)))
  existsIntroCtx (Mor.pair a b) (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro ha (andIntro hb hlt)))

private theorem addCutHelpers_isPure :
    (addCutL.isPure = Bool.true) ∧ (addCutU.isPure = Bool.true) := by
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private theorem addCutSubstHelpers_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    ((addCutLBody x y q).isPure = Bool.true) ∧ ((addCutUBody x y q).isPure = Bool.true) ∧
    ((addCutLSubst x y q).isPure = Bool.true) ∧ ((addCutUSubst x y q).isPure = Bool.true) := by
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private theorem addCutLBodyIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ cutL x a} {hb : θ ⊢ₜ cutL y b} {hlt : θ ⊢ₜ (q <ᵣ (a +ᵣ b))}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) (h3 : hlt.isPure = Bool.true) :
    (addCutLBodyIntro ha hb hlt).isPure = Bool.true := by
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := ratOb_isPure; have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := realDInc_isPure
  prove_pure

private theorem addCutUBodyIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ cutU x a} {hb : θ ⊢ₜ cutU y b} {hlt : θ ⊢ₜ ((a +ᵣ b) <ᵣ r)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) (h3 : hlt.isPure = Bool.true) :
    (addCutUBodyIntro ha hb hlt).isPure = Bool.true := by
  have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := ratOb_isPure; have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := realDInc_isPure
  prove_pure

private def addInhL : Valid (existsₜ addCutL) := Protop.Proof.delayFalse (fun () =>
  let hExA := realDInhabitedL (tt (Γ := ℝ_D ×ₜ ℝ_D)) Mor.fst
  let C1 := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ cutL (Mor.fst ∘ Mor.fst) Mor.snd
  let a₁ := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let y₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let hExB := realDInhabitedL C1 y₁
  let C2 := (C1 ∘ Mor.fst) ∧ₜ cutL (y₁ ∘ Mor.fst) Mor.snd
  let a₂ := a₁ ∘ Mor.fst; let b₂ := Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₂ := x₁ ∘ Mor.fst; let y₂ := y₁ ∘ Mor.fst
  let w := (a₂ +ᵣ b₂) -ᵣ ratOneT
  let hA₂ := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x₁ a₁) (entailsSubst Mor.fst (andElim2 _ _)))
  let hB₂ := andElim2 _ _
  let hWLt : C2 ⊢ₜ (w <ᵣ (a₂ +ᵣ b₂)) :=
    predCong (ratLtCong (ratAddZeroR_cong w) (ratPoly2 (a₂ +ᵣ b₂) ratOneT (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoR w (ratZeroLtOne C2))
  let hBody : C2 ⊢ₜ ((existsₜ addCutL) ∘ (Mor.fst ∘ Mor.fst)) :=
    let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
    let M := ((Mor.fst (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ) ∘ Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
    let eqM : M ≅ Mor.pair (Mor.fst ∘ Mor.fst) w :=
      Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
    let eqSub : ((addCutL ∘ ((Mor.fst ∘ Mor.fst) ×ₘ Mor.id)) ∘ σ) ≅ existsₜ (addCutLBody x₂ y₂ w) :=
      Protop.Proof.ass addCutL _ σ ⟫ Proof.compCongR addCutL (eqM ⟫
        Protop.Proof.pairCong (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫ Protop.Proof.pairCong
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst))) (Protop.Proof.refl w)) ⟫
      addCutLSubst x₂ y₂ w
    entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst (Mor.fst ∘ Mor.fst) addCutL))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) (addCutLBodyIntro hA₂ hB₂ hWLt)))
  let hC1 := existsElimCtx hExB (entailsCong (Protop.Proof.refl C2)
    (Protop.Proof.sym (Protop.Proof.ass (existsₜ addCutL) Mor.fst Mor.fst)) hBody)
  validOfTtEntails (existsElimCtx hExA hC1))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def addInhU : Valid (existsₜ addCutU) := Protop.Proof.delayFalse (fun () =>
  let hExA := realDInhabitedU (tt (Γ := ℝ_D ×ₜ ℝ_D)) Mor.fst
  let C1 := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ cutU (Mor.fst ∘ Mor.fst) Mor.snd
  let a₁ := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.fst ∘ Mor.fst
  let y₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let hExB := realDInhabitedU C1 y₁
  let C2 := (C1 ∘ Mor.fst) ∧ₜ cutU (y₁ ∘ Mor.fst) Mor.snd
  let a₂ := a₁ ∘ Mor.fst; let b₂ := Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₂ := x₁ ∘ Mor.fst; let y₂ := y₁ ∘ Mor.fst
  let w := (a₂ +ᵣ b₂) +ᵣ ratOneT
  let hA₂ := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutUSubst Mor.fst x₁ a₁) (entailsSubst Mor.fst (andElim2 _ _)))
  let hB₂ := andElim2 _ _
  let hLtW : C2 ⊢ₜ ((a₂ +ᵣ b₂) <ᵣ w) :=
    predCong (ratLtCong (ratAddZeroR_cong (a₂ +ᵣ b₂)) (Protop.Proof.refl w)) (ratAddLtMonoR (a₂ +ᵣ b₂) (ratZeroLtOne C2))
  let hBody : C2 ⊢ₜ ((existsₜ addCutU) ∘ (Mor.fst ∘ Mor.fst)) :=
    let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
    let M := ((Mor.fst (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ) ∘ Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
    let eqM : M ≅ Mor.pair (Mor.fst ∘ Mor.fst) w :=
      Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
    let eqSub : ((addCutU ∘ ((Mor.fst ∘ Mor.fst) ×ₘ Mor.id)) ∘ σ) ≅ existsₜ (addCutUBody x₂ y₂ w) :=
      Protop.Proof.ass addCutU _ σ ⟫ Proof.compCongR addCutU (eqM ⟫
        Protop.Proof.pairCong (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫ Protop.Proof.pairCong
          (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
          (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst))) (Protop.Proof.refl w)) ⟫
      addCutUSubst x₂ y₂ w
    entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst (Mor.fst ∘ Mor.fst) addCutU))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) (addCutUBodyIntro hA₂ hB₂ hLtW)))
  let hC1 := existsElimCtx hExB (entailsCong (Protop.Proof.refl C2)
    (Protop.Proof.sym (Protop.Proof.ass (existsₜ addCutU) Mor.fst Mor.fst)) hBody)
  validOfTtEntails (existsElimCtx hExA hC1))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def addRoundL : Valid (forallₜ (addCutL ⇔ₜ
    existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let p : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst; let q := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x := Mor.fst ∘ p; let y := Mor.snd ∘ p
  let m := Mor.pair (p ∘ Mor.fst) (Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let hFwd : addCutL ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m)) :=
    let hEx : addCutL ⊢ₜ existsₜ (addCutLBody x y q) := entailsRefl addCutL
    existsElimCtx hEx
      (let C := (addCutL ∘ Mor.fst) ∧ₜ addCutLBody x y q
       let a := Mor.fst ∘ (Mor.snd : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
       let b := Mor.snd ∘ (Mor.snd : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
       let q1 := q ∘ Mor.fst
       let hLt := andElim2Ctx (andElim2Ctx (andElim2 _ _))
       let s := ratMid q1 (a +ᵣ b)
       let hs := ratMidSpec hLt
       let hL := addCutLBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _))) (andElim2Ctx hs)
       let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ))) s
       let M := (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst s :=
         Proof.prodMapPair _ Mor.id Mor.id s ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId s)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair (x ∘ Mor.fst) (y ∘ Mor.fst)) s :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst s) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass p Mor.fst _ ⟫ Proof.compCongR p (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : ((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m)) ∘ ((Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ)) ≅
           ((q1 <ᵣ s) ∧ₜ existsₜ (addCutLBody (x ∘ Mor.fst) (y ∘ Mor.fst) s)) :=
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Protop.Proof.ass q Mor.fst M ⟫ Proof.compCongR q (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _))
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _))
           (Protop.Proof.ass addCutL m M ⟫ Proof.compCongR addCutL eqMM ⟫ addCutLSubst (x ∘ Mor.fst) (y ∘ Mor.fst) s)
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx s (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (Protop.Proof.ass (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m)) _ σ ⟫ eqSub)) (andIntro (andElim1Ctx hs) hL))))
  let hBwd : existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m)) ⊢ₜ addCutL :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m)) ∘ Mor.fst) ∧ₜ
          (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (addCutL ∘ m))
       let s : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let x1 := x ∘ Mor.fst; let y1 := y ∘ Mor.fst; let q1 := q ∘ Mor.fst
       let eqMIn : m ≅ Mor.pair (Mor.pair x1 y1) s :=
         Protop.Proof.pairCong (pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst))) (Protop.Proof.refl s)
       let hEx2 := entailsCong (Protop.Proof.refl C)
         (Proof.compCongR addCutL eqMIn ⟫ addCutLSubst x1 y1 s)
         (andElim2Ctx (andElim2 _ _))
       existsElimCtx hEx2
         (let C2 := (C ∘ Mor.fst) ∧ₜ addCutLBody x1 y1 s
          let hQltS : C2 ⊢ₜ ((q1 ∘ Mor.fst) <ᵣ (s ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (ratLtSubst Mor.fst q1 s) (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
          let hQltAB := ratLtTrans hQltS (andElim2Ctx (andElim2Ctx (andElim2 _ _)))
          let hRes := addCutLBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _))) hQltAB
          let eqOut : (addCutL ∘ (Mor.fst ∘ Mor.fst)) ≅ existsₜ (addCutLBody (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (q1 ∘ Mor.fst)) :=
            Proof.compCongR addCutL (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
              Protop.Proof.pairCong (pairEtaComp (p ∘ (Mor.fst ∘ Mor.fst)) ⟫ Protop.Proof.pairCong
                (Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.fst p (Mor.fst ∘ Mor.fst)))
                (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.snd p (Mor.fst ∘ Mor.fst))))
                (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))) ⟫
            addCutLSubst (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (q1 ∘ Mor.fst)
          entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass addCutL Mor.fst Mor.fst ⟫ eqOut)) hRes))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def addRoundU : Valid (forallₜ (addCutU ⇔ₜ
    existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (addCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let p : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst; let r := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x := Mor.fst ∘ p; let y := Mor.snd ∘ p
  let m := Mor.pair (p ∘ Mor.fst) (Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let hFwd : addCutU ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m)) :=
    let hEx : addCutU ⊢ₜ existsₜ (addCutUBody x y r) := entailsRefl addCutU
    existsElimCtx hEx
      (let C := (addCutU ∘ Mor.fst) ∧ₜ addCutUBody x y r
       let a := Mor.fst ∘ (Mor.snd : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
       let b := Mor.snd ∘ (Mor.snd : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
       let r1 := r ∘ Mor.fst
       let hLt := andElim2Ctx (andElim2Ctx (andElim2 _ _))
       let s := ratMid (a +ᵣ b) r1
       let hs := ratMidSpec hLt
       let hU := addCutUBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _))) (andElim1Ctx hs)
       let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ))) s
       let M := (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst s :=
         Proof.prodMapPair _ Mor.id Mor.id s ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId s)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair (x ∘ Mor.fst) (y ∘ Mor.fst)) s :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst s) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass p Mor.fst _ ⟫ Proof.compCongR p (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : ((((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m)) ∘ (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ×ₘ Mor.id (X := ℚₜ))) ∘ σ) ≅
           ((s <ᵣ r1) ∧ₜ existsₜ (addCutUBody (x ∘ Mor.fst) (y ∘ Mor.fst) s)) :=
         Protop.Proof.ass ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m)) _ σ ⟫
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _)
             (Protop.Proof.ass r Mor.fst M ⟫ Proof.compCongR r (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _)))
           (Protop.Proof.ass addCutU m M ⟫ Proof.compCongR addCutU eqMM ⟫ addCutUSubst (x ∘ Mor.fst) (y ∘ Mor.fst) s)
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx s (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqSub) (andIntro (andElim2Ctx hs) hU))))
  let hBwd : existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m)) ⊢ₜ addCutU :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m)) ∘ Mor.fst) ∧ₜ
          ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (addCutU ∘ m))
       let s : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let x1 := x ∘ Mor.fst; let y1 := y ∘ Mor.fst; let r1 := r ∘ Mor.fst
       let eqMIn : m ≅ Mor.pair (Mor.pair x1 y1) s :=
         Protop.Proof.pairCong (pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst))) (Protop.Proof.refl s)
       let hEx2 := entailsCong (Protop.Proof.refl C) (Proof.compCongR addCutU eqMIn ⟫ addCutUSubst x1 y1 s)
         (andElim2Ctx (andElim2 _ _))
       existsElimCtx hEx2
         (let C2 := (C ∘ Mor.fst) ∧ₜ addCutUBody x1 y1 s
          let hSltR : C2 ⊢ₜ ((s ∘ Mor.fst) <ᵣ (r1 ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (ratLtSubst Mor.fst s r1) (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
          let hABltR := ratLtTrans (andElim2Ctx (andElim2Ctx (andElim2 _ _))) hSltR
          let hRes := addCutUBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _))) hABltR
          let eqOut : (addCutU ∘ (Mor.fst ∘ Mor.fst)) ≅ existsₜ (addCutUBody (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (r1 ∘ Mor.fst)) :=
            Proof.compCongR addCutU (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
              Protop.Proof.pairCong (pairEtaComp (p ∘ (Mor.fst ∘ Mor.fst)) ⟫ Protop.Proof.pairCong
                (Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.fst p (Mor.fst ∘ Mor.fst)))
                (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.snd p (Mor.fst ∘ Mor.fst))))
                (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst))) ⟫
            addCutUSubst (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (r1 ∘ Mor.fst)
          entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass addCutU Mor.fst Mor.fst ⟫ eqOut)) hRes))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def addOrd : Valid (forallₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((addCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (addCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let xy : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst
  let x := Mor.fst ∘ xy; let y := Mor.snd ∘ xy
  let q := Mor.fst ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let ant := (addCutL ∘ Mor.pair xy q) ∧ₜ (addCutU ∘ Mor.pair xy r)
  let eqAnt1 : (addCutL ∘ Mor.pair xy q) ≅ existsₜ (addCutLBody x y q) :=
    Proof.compCongR addCutL (Protop.Proof.pairCong (pairEtaComp xy) (Protop.Proof.refl q)) ⟫ addCutLSubst x y q
  let hEx1 : ant ⊢ₜ existsₜ (addCutLBody x y q) :=
    entailsCong (Protop.Proof.refl ant) eqAnt1 (andElim1 _ _)
  let hStep : ((ant ∘ Mor.fst) ∧ₜ addCutLBody x y q) ⊢ₜ ((q <ᵣ r) ∘ Mor.fst) :=
    let C1 := (ant ∘ Mor.fst) ∧ₜ addCutLBody x y q
    let a₁ : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let b₁ : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let x1 := x ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let q1 := q ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let r1 := r ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let xy1 := xy ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let hEx2 : C1 ⊢ₜ existsₜ (addCutUBody x1 y1 r1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (ant ∘ Mor.fst))
        (Protop.Proof.ass addCutU (Mor.pair xy r) Mor.fst ⟫
         Proof.compCongR addCutU (Protop.Proof.pairComp xy r Mor.fst ⟫
          Protop.Proof.pairCong (pairEtaComp xy1 ⟫ Protop.Proof.pairCong
            (Protop.Proof.sym (Protop.Proof.ass Mor.fst xy Mor.fst))
            (Protop.Proof.sym (Protop.Proof.ass Mor.snd xy Mor.fst))) (Protop.Proof.refl r1)) ⟫
         addCutUSubst x1 y1 r1)
        (entailsSubst Mor.fst (andElim2 _ _)))
    existsElimCtx hEx2
      (let C2 := (C1 ∘ Mor.fst) ∧ₜ addCutUBody x1 y1 r1
       let a₂ : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let b₂ : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
       let x2 := x1 ∘ Mor.fst; let y2 := y1 ∘ Mor.fst
       let a₁₂ := a₁ ∘ Mor.fst; let b₁₂ := b₁ ∘ Mor.fst
       let hAL₁ : C2 ⊢ₜ cutL x2 a₁₂ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x1 a₁)
           (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
       let hBL₁ : C2 ⊢ₜ cutL y2 b₁₂ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst y1 b₁)
           (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2 _ _)))))
       let hAU₂ : C2 ⊢ₜ cutU x2 a₂ := andElim1Ctx (andElim2 _ _)
       let hBU₂ : C2 ⊢ₜ cutU y2 b₂ := andElim1Ctx (andElim2Ctx (andElim2 _ _))
       let hA := realDOrdered hAL₁ hAU₂
       let hB := realDOrdered hBL₁ hBU₂
       let hSum := ratLtTrans (ratAddLtMonoL hA b₁₂) (ratAddLtMonoR a₂ hB)
       let hQlt : C2 ⊢ₜ ((q1 ∘ Mor.fst) <ᵣ (a₁₂ +ᵣ b₁₂)) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
           (ratLtSubst Mor.fst q1 (a₁ +ᵣ b₁) ⟫ ratLtCong (Protop.Proof.refl _) (binComp ratAdd Mor.fst a₁ b₁))
           (entailsSubst Mor.fst (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))
       let hLtR := andElim2Ctx (andElim2Ctx (andElim2 _ _))
       let hFin := ratLtTrans hQlt (ratLtTrans hSum hLtR)
       entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (q <ᵣ r) Mor.fst Mor.fst ⟫
         ratLtSubst (Mor.fst ∘ Mor.fst) q r ⟫
         ratLtCong (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst)))) hFin)
  forallIntroValid (impIntroValid (existsElimCtx hEx1 hStep)))
  (by dsimp only; exact forallIntroValid_extEq _)

private def addLoc : Valid (forallₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((addCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (addCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let xy : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst
  let x := Mor.fst ∘ xy; let y := Mor.snd ∘ xy
  let q := Mor.fst ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let hyp := q <ᵣ r
  let eps := r -ᵣ q
  let k₀ := ratPow2InvWitnessFast eps
  let k := natSucT k₀
  let hBrX := dedekindBracketEx hyp x k
  let hStep1 : ((hyp ∘ Mor.fst) ∧ₜ bracketTarget x k) ⊢ₜ (((addCutL ∘ Mor.pair xy q) ∨ₜ (addCutU ∘ Mor.pair xy r)) ∘ Mor.fst) :=
    let C1 := (hyp ∘ Mor.fst) ∧ₜ bracketTarget x k
    let a₁ : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let a₂ : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let y1 := y ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let k1 := k ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let hBrY := dedekindBracketEx C1 y1 k1
    let C2 := (C1 ∘ Mor.fst) ∧ₜ bracketTarget y1 k1
    let b₁ : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let b₂ : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let x2 := x ∘ (Mor.fst ∘ Mor.fst); let y2 := y1 ∘ Mor.fst
    let q2 := q ∘ (Mor.fst ∘ Mor.fst); let r2 := r ∘ (Mor.fst ∘ Mor.fst)
    let k02 := k₀ ∘ (Mor.fst ∘ Mor.fst); let k2 := k1 ∘ Mor.fst
    let a₁₂ := a₁ ∘ Mor.fst; let a₂₂ := a₂ ∘ Mor.fst
    let hQltR : C2 ⊢ₜ (q2 <ᵣ r2) :=
      entailsTrans (andElim1 _ _)
        (entailsCong (Protop.Proof.refl _) (Protop.Proof.ass (q <ᵣ r) Mor.fst Mor.fst ⟫ ratLtSubst (Mor.fst ∘ Mor.fst) q r)
          (entailsSubst Mor.fst (andElim1 _ _)))
    let hEpsPos : C2 ⊢ₜ (ratZeroT <ᵣ (r2 -ᵣ q2)) := iffValidFwd (ratSubPosIff q2 r2) hQltR
    let hPow0Lt : C2 ⊢ₜ (ratPow2InvT k02 <ᵣ (r2 -ᵣ q2)) :=
      predCong (ratLtCong (ratPow2InvCong (Protop.Proof.sym (ratPow2InvWitnessFastSubst (Mor.fst ∘ Mor.fst) eps ⟫
        ratPow2InvWitnessFastCong (binComp ratAdd (Mor.fst ∘ Mor.fst) r (ratNegT q) ⟫
          binCong ratAdd (Protop.Proof.refl r2) (Protop.Proof.ass ratNeg q (Mor.fst ∘ Mor.fst))))))
        (Protop.Proof.refl (r2 -ᵣ q2)))
        (ratPow2InvLtFast hEpsPos)
    let hLX : C2 ⊢ₜ cutL x2 a₁₂ :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst (x ∘ Mor.fst) a₁ ⟫ cutLCong (Protop.Proof.ass x Mor.fst Mor.fst) (Protop.Proof.refl _))
        (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
    let hUX : C2 ⊢ₜ cutU x2 a₂₂ :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutUSubst Mor.fst (x ∘ Mor.fst) a₂ ⟫ cutUCong (Protop.Proof.ass x Mor.fst Mor.fst) (Protop.Proof.refl _))
        (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2 _ _)))))
    let hWX : C2 ⊢ₜ ((a₂₂ -ᵣ a₁₂) ≤ᵣ ratPow2InvT k2) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
        (ratLeSubst Mor.fst _ _ ⟫ ratLeCong (binComp ratAdd Mor.fst a₂ (ratNegT a₁) ⟫
          binCong ratAdd (Protop.Proof.refl a₂₂) (Protop.Proof.ass ratNeg a₁ Mor.fst)) (ratPow2InvSubst Mor.fst k1))
        (entailsSubst Mor.fst (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))
    let hLY : C2 ⊢ₜ cutL y2 b₁ := andElim1Ctx (andElim2 _ _)
    let hUY : C2 ⊢ₜ cutU y2 b₂ := andElim1Ctx (andElim2Ctx (andElim2 _ _))
    let hWY : C2 ⊢ₜ ((b₂ -ᵣ b₁) ≤ᵣ ratPow2InvT k2) := andElim2Ctx (andElim2Ctx (andElim2 _ _))
    let hK2Eq : k2 ≅ natSucT k02 :=
      Protop.Proof.ass (Mor.suc ∘ k₀) Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.suc k₀ (Mor.fst ∘ Mor.fst)
    let eqSumHalf : (ratPow2InvT k2 +ᵣ ratPow2InvT k2) ≅ ratPow2InvT k02 :=
      binCong ratAdd (ratPow2InvCong hK2Eq) (ratPow2InvCong hK2Eq) ⟫ ratPow2InvHalf_cong k02
    let hSumLt : C2 ⊢ₜ (((a₂₂ +ᵣ b₂) -ᵣ (a₁₂ +ᵣ b₁)) <ᵣ (r2 -ᵣ q2)) :=
      let pSum := ratPoly4 a₁₂ a₂₂ b₁ b₂
        (.sub (.add (.atom 1) (.atom 3)) (.add (.atom 0) (.atom 2)))
        (.add (.sub (.atom 1) (.atom 0)) (.sub (.atom 3) (.atom 2))) rfl
      ratLtOfLeOfLt
        (predCong (ratLeCong (Protop.Proof.sym pSum) eqSumHalf) (ratAddLeMono hWX hWY))
        hPow0Lt
    let hRes : C2 ⊢ₜ ((addCutL ∘ Mor.pair (Mor.pair x2 y2) q2) ∨ₜ (addCutU ∘ Mor.pair (Mor.pair x2 y2) r2)) :=
      orElimCtx (entailsOfValid C2 (ratLtDecidable q2 (a₁₂ +ᵣ b₁)))
        (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (addCutLSubst x2 y2 q2))
          (addCutLBodyIntro (entailsTrans (andElim1 _ _) hLX) (entailsTrans (andElim1 _ _) hLY) (andElim2 _ _))))
        (let C3 := C2 ∧ₜ (¬ₜ (q2 <ᵣ (a₁₂ +ᵣ b₁)))
         let hLe : C3 ⊢ₜ ((a₁₂ +ᵣ b₁) ≤ᵣ q2) :=
           orElimCtx (entailsOfValid C3 (ratLeDecidable (a₁₂ +ᵣ b₁) q2)) (andElim2 _ _)
             (ffElimCtx (notElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) (ratNotLeToLt (andElim2 _ _)) ff) ((a₁₂ +ᵣ b₁) ≤ᵣ q2))
         let hSum := ratLtOfLeOfLt (ratAddLeMonoL hLe ((a₂₂ +ᵣ b₂) -ᵣ (a₁₂ +ᵣ b₁)))
           (ratAddLtMonoR q2 (entailsTrans (andElim1 _ _) hSumLt))
         let pL : ((a₁₂ +ᵣ b₁) +ᵣ ((a₂₂ +ᵣ b₂) -ᵣ (a₁₂ +ᵣ b₁))) ≅ (a₂₂ +ᵣ b₂) :=
           ratPoly2 (a₁₂ +ᵣ b₁) (a₂₂ +ᵣ b₂) (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl
         let pR : (q2 +ᵣ (r2 -ᵣ q2)) ≅ r2 :=
           ratPoly2 q2 r2 (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl
         let hLtR := predCong (ratLtCong pL pR) hSum
         orIntro2Ctx (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (addCutUSubst x2 y2 r2))
           (addCutUBodyIntro (entailsTrans (andElim1 _ _) hUX) (entailsTrans (andElim1 _ _) hUY) hLtR)))
    let eqXY2 : (xy ∘ (Mor.fst ∘ Mor.fst)) ≅ Mor.pair x2 y2 :=
      pairEtaComp (xy ∘ (Mor.fst ∘ Mor.fst)) ⟫ Protop.Proof.pairCong
        (Protop.Proof.sym (Protop.Proof.ass Mor.fst xy (Mor.fst ∘ Mor.fst)))
        (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.snd xy (Mor.fst ∘ Mor.fst)))
    existsElimCtx hBrY (entailsCong (Protop.Proof.refl C2)
      (Protop.Proof.sym (Protop.Proof.ass ((addCutL ∘ Mor.pair xy q) ∨ₜ (addCutU ∘ Mor.pair xy r)) Mor.fst Mor.fst ⟫
        orSubst (Mor.fst ∘ Mor.fst) _ _ ⟫ orCong
          (Protop.Proof.ass addCutL _ _ ⟫ Proof.compCongR addCutL (Protop.Proof.pairComp xy q (Mor.fst ∘ Mor.fst) ⟫
            Protop.Proof.pairCong eqXY2 (Protop.Proof.refl q2)))
          (Protop.Proof.ass addCutU _ _ ⟫ Proof.compCongR addCutU (Protop.Proof.pairComp xy r (Mor.fst ∘ Mor.fst) ⟫
            Protop.Proof.pairCong eqXY2 (Protop.Proof.refl r2))))) hRes)
  forallIntroValid (impIntroValid (existsElimCtx hBrX hStep1)))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem addValid_isPure :
    (addInhL.isPure = Bool.true) ∧ (addInhU.isPure = Bool.true) ∧
    (addRoundL.isPure = Bool.true) ∧ (addRoundU.isPure = Bool.true) ∧
    (addOrd.isPure = Bool.true) ∧ (addLoc.isPure = Bool.true) := by
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDOrdered_isPure; have _ := @dedekindBracketEx_isPure; have _ := @bracketTarget_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly4_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratMidSpec_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratSubPosIff_isPure
  have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvWitnessFastSubst_isPure
  have _ := @ratPow2InvWitnessFastCong_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @ratLtDecidable_isPure; have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @iffValidFwd_isPure
  have _ := @pairEtaComp_isPure
  have _ := @addCutSubstHelpers_isPure (Γ := Ob.top); have _ := @addCutLBodyIntro_isPure; have _ := @addCutUBodyIntro_isPure
  have _ := ratRingOps_isPure; have _ := @ratPow2InvWitnessFast_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratMid_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDAdd : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk addCutL addCutU addInhL addInhU addRoundL addRoundU addOrd addLoc)
  (by dsimp only [realDMk, compLift]; rfl)

def realDAddT {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D :=
  realDAdd ∘ Mor.pair x y

def realDSubT {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D :=
  realDAddT x (realDNegT y)

scoped infixl:65 " +d " => realDAddT
scoped infixl:65 " -d " => realDSubT

def realDDistLe {Γ : Ob} (x y : Γ ⟶ ℝ_D) (ε : Γ ⟶ ℚₜ) : Pred Γ :=
  ((x -d y) ≤d realDOfRat ε) ∧ₜ ((y -d x) ≤d realDOfRat ε)

theorem realDAdd_isPure : realDAdd.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := addValid_isPure
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDAddT_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x +d y).isPure = Bool.true := by
  have _ := realDAdd_isPure; prove_pure

theorem realDSubT_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x -d y).isPure = Bool.true := by
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; prove_pure

theorem realDDistLe_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {ε : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (realDDistLe x y ε).isPure = Bool.true := by
  have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  prove_pure

def realDDistLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ ℝ_D) (ε : Γ ⟶ ℚₜ) :
    (realDDistLe x y ε ∘ σ) ≅ realDDistLe (x ∘ σ) (y ∘ σ) (ε ∘ σ) :=
  andSubst σ _ _ ⟫ andCong
    (realDLeSubst σ _ _ ⟫ realDLeCong (Protop.Proof.ass realDAdd (Mor.pair x _) σ ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp x (realDNegT y) σ ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.ass realDNeg y σ))) (Protop.Proof.ass realDOfRatMor ε σ))
    (realDLeSubst σ _ _ ⟫ realDLeCong (Protop.Proof.ass realDAdd (Mor.pair y _) σ ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp y (realDNegT x) σ ⟫ Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.ass realDNeg x σ))) (Protop.Proof.ass realDOfRatMor ε σ))

def realDDistLeCong {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    (hx : x₁ ≅ x₂) (hy : y₁ ≅ y₂) (hε : ε₁ ≅ ε₂) :
    realDDistLe x₁ y₁ ε₁ ≅ realDDistLe x₂ y₂ ε₂ :=
  andCong
    (realDLeCong (Proof.compCongR realDAdd (Protop.Proof.pairCong hx (Proof.compCongR realDNeg hy))) (Proof.compCongR realDOfRatMor hε))
    (realDLeCong (Proof.compCongR realDAdd (Protop.Proof.pairCong hy (Proof.compCongR realDNeg hx))) (Proof.compCongR realDOfRatMor hε))

theorem realDDistLeSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ ℝ_D} {ε : Γ ⟶ ℚₜ}
    (hσ : σ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (realDDistLeSubst σ x y ε).isPure = Bool.true := by
  have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  prove_pure

theorem realDDistLeCong_isPure {Γ : Ob} {x₁ x₂ y₁ y₂ : Γ ⟶ ℝ_D} {ε₁ ε₂ : Γ ⟶ ℚₜ}
    {hx : x₁ ≅ x₂} {hy : y₁ ≅ y₂} {hε : ε₁ ≅ ε₂}
    (hhx : hx.isPure = Bool.true) (hhy : hy.isPure = Bool.true) (hhε : hε.isPure = Bool.true) :
    (realDDistLeCong hx hy hε).isPure = Bool.true := by
  have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  prove_pure

def realDAddL_cong {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    cutL (x +d y) q ≅ existsₜ (X := ℚₜ ×ₜ ℚₜ)
      (cutL (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
       ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) :=
  realDMkCompL_cong addCutL addCutU (Mor.pair x y) q ⟫ addCutLSubst x y q

def realDAddU_cong {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    cutU (x +d y) r ≅ existsₜ (X := ℚₜ ×ₜ ℚₜ)
      (cutU (x ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutU (y ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
       (((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)) <ᵣ (r ∘ Mor.fst))) :=
  realDMkCompU_cong addCutL addCutU (Mor.pair x y) r ⟫ addCutUSubst x y r

theorem realDAddL_cong_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDAddL_cong x y q).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := addValid_isPure
  have ⟨_, _⟩ := addCutHelpers_isPure
  have ⟨_, _, hSL, _⟩ := addCutSubstHelpers_isPure hx hy hq
  have _ := @realDMkCompL_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDAddU_cong_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDAddU_cong x y r).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := addValid_isPure
  have ⟨_, _⟩ := addCutHelpers_isPure
  have ⟨_, _, _, hSU⟩ := addCutSubstHelpers_isPure hx hy hr
  have _ := @realDMkCompU_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure




-- Natural scalar multiplication `realDScaleNat : (Ob.nat ×ₜ ℝ_D) ⟶ ℝ_D`
private def ratMulDivSelf {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℚₜ) {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) :
    θ ⊢ₜ (((x *ᵣ a) *ᵣ ratInvTotalT a) =ₜ x) :=
  let hNe : θ ⊢ₜ (¬ₜ (a =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) ha)))
  let hInv := ratMulInvR hNe
  let pRe : ((x *ᵣ a) *ᵣ ratInvTotalT a) ≅ (x *ᵣ (a *ᵣ ratInvTotalT a)) := ratMulAssoc_cong x a (ratInvTotalT a)
  eqTrans (entailsOfValid θ (eqOfProof pRe))
    (eqTrans (eqBinCong ratMul (eqReflEntails θ x) hInv)
      (entailsOfValid θ (eqOfProof (ratMulOneR_cong x))))

private theorem ratMulDivSelf_isPure {Γ : Ob} {θ : Pred Γ} {x a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hx : x.isPure = Bool.true) (hha : ha.isPure = Bool.true) :
    (ratMulDivSelf x ha).isPure = Bool.true := by
  have _ := @ratLtIrrefl_isPure; have _ := @predEqCongR_isPure; have _ := @ratMulInvR_isPure
  have _ := ratRingOps_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def ratDivMulSelf {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℚₜ) {a : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) :
    θ ⊢ₜ (((x *ᵣ ratInvTotalT a) *ᵣ a) =ₜ x) :=
  let pComm : ((x *ᵣ ratInvTotalT a) *ᵣ a) ≅ ((x *ᵣ a) *ᵣ ratInvTotalT a) :=
    ratPoly3 x a (ratInvTotalT a)
      (.mul (.mul (.atom 0) (.atom 2)) (.atom 1))
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  eqTrans (entailsOfValid θ (eqOfProof pComm)) (ratMulDivSelf x ha)

private theorem ratDivMulSelf_isPure {Γ : Ob} {θ : Pred Γ} {x a : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} (hx : x.isPure = Bool.true) (hha : ha.isPure = Bool.true) :
    (ratDivMulSelf x ha).isPure = Bool.true := by
  have _ := @ratMulDivSelf_isPure; have _ := @ratPoly3_isPure
  have _ := ratRingOps_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  prove_pure

private def scaleNatCutLBody {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) : Pred Γ :=
  ((k =ₜ natZeroT) ∧ₜ (q <ᵣ ratZeroT)) ∨ₜ
  ((natZeroT <ₙ k) ∧ₜ cutL x (q *ᵣ ratInvTotalT (ratOfNat k)))

private def scaleNatCutUBody {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) : Pred Γ :=
  ((k =ₜ natZeroT) ∧ₜ (ratZeroT <ᵣ r)) ∨ₜ
  ((natZeroT <ₙ k) ∧ₜ cutU x (r *ᵣ ratInvTotalT (ratOfNat k)))

private def scaleNatCutL : Pred ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  scaleNatCutLBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd)
  (by dsimp only [scaleNatCutLBody, Internal.or, orOp, forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

private def scaleNatCutU : Pred ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  scaleNatCutUBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd)
  (by dsimp only [scaleNatCutUBody, Internal.or, orOp, forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

private def scaleNatCutLSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (scaleNatCutLBody k x q ∘ σ) ≅ scaleNatCutLBody (k ∘ σ) (x ∘ σ) (q ∘ σ) :=
  let eqArg := binComp ratMul σ q (ratInvTotalT (ratOfNat k)) ⟫
    binCong ratMul (Protop.Proof.refl (q ∘ σ))
      (Protop.Proof.ass ratInvTotal (ratOfNat k) σ ⟫ Proof.compCongR ratInvTotal (Protop.Proof.ass ratOfNatMor k σ))
  orSubst σ _ _ ⟫ orCong
    (andSubst σ _ _ ⟫ andCong
      (eqSubstMap σ k natZeroT ⟫ eqCongTerm (Protop.Proof.refl (k ∘ σ)) (natZeroSubst σ))
      (ratLtSubst σ q ratZeroT ⟫ ratLtCong (Protop.Proof.refl (q ∘ σ)) (ratZeroSubst σ)))
    (andSubst σ _ _ ⟫ andCong
      (natLtSubst σ natZeroT k ⟫ natLtCong (natZeroSubst σ) (Protop.Proof.refl (k ∘ σ)))
      (cutLSubst σ x _ ⟫ cutLCong (Protop.Proof.refl (x ∘ σ)) eqArg))

private def scaleNatCutUSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (scaleNatCutUBody k x r ∘ σ) ≅ scaleNatCutUBody (k ∘ σ) (x ∘ σ) (r ∘ σ) :=
  let eqArg := binComp ratMul σ r (ratInvTotalT (ratOfNat k)) ⟫
    binCong ratMul (Protop.Proof.refl (r ∘ σ))
      (Protop.Proof.ass ratInvTotal (ratOfNat k) σ ⟫ Proof.compCongR ratInvTotal (Protop.Proof.ass ratOfNatMor k σ))
  orSubst σ _ _ ⟫ orCong
    (andSubst σ _ _ ⟫ andCong
      (eqSubstMap σ k natZeroT ⟫ eqCongTerm (Protop.Proof.refl (k ∘ σ)) (natZeroSubst σ))
      (ratLtSubst σ ratZeroT r ⟫ ratLtCong (ratZeroSubst σ) (Protop.Proof.refl (r ∘ σ))))
    (andSubst σ _ _ ⟫ andCong
      (natLtSubst σ natZeroT k ⟫ natLtCong (natZeroSubst σ) (Protop.Proof.refl (k ∘ σ)))
      (cutUSubst σ x _ ⟫ cutUCong (Protop.Proof.refl (x ∘ σ)) eqArg))

private def natZeroLtOfEqSuc {Γ : Ob} {θ : Pred Γ} {k m : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (k =ₜ natSucT m)) : θ ⊢ₜ (natZeroT <ₙ k) :=
  eqTrans (eqSymm (eqBinCong monus (eqReflEntails θ (natSucT natZeroT)) (eqSymm h))) (natZeroLtSuc θ m)

private def natLtContraZero {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    (h0 : θ ⊢ₜ (k =ₜ natZeroT)) (hpos : θ ⊢ₜ (natZeroT <ₙ k)) : θ ⊢ₜ ff :=
  natLtIrrefl (eqTrans (eqSymm (eqBinCong monus (eqReflEntails θ (natSucT natZeroT)) h0)) hpos)

private def scaleNatCutLPair {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (scaleNatCutL ∘ Mor.pair (Mor.pair k x) q) ≅ scaleNatCutLBody k x q :=
  let σ := Mor.pair (Mor.pair k x) q
  scaleNatCutLSubst σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd ⟫
  orCong
    (andCong (eqCongTerm (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair1 k x) (Protop.Proof.refl _))
      (ratLtCong (Protop.Proof.pair2 _ q) (Protop.Proof.refl _)))
    (andCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair1 k x))
      (cutLCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair2 k x)
        (binCong ratMul (Protop.Proof.pair2 _ q) (Proof.compCongR ratInvTotal (Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair1 k x))))))

private def scaleNatCutUPair {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (scaleNatCutU ∘ Mor.pair (Mor.pair k x) r) ≅ scaleNatCutUBody k x r :=
  let σ := Mor.pair (Mor.pair k x) r
  scaleNatCutUSubst σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd ⟫
  orCong
    (andCong (eqCongTerm (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair1 k x) (Protop.Proof.refl _))
      (ratLtCong (Protop.Proof.refl _) (Protop.Proof.pair2 _ r)))
    (andCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair1 k x))
      (cutUCong (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair2 k x)
        (binCong ratMul (Protop.Proof.pair2 _ r) (Proof.compCongR ratInvTotal (Proof.compCongR ratOfNatMor (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair1 k x))))))

private theorem scaleNatHelpers_isPure :
    (scaleNatCutL.isPure = Bool.true) ∧ (scaleNatCutU.isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {k m : Γ ⟶ Ob.nat} {h : θ ⊢ₜ (k =ₜ natSucT m)},
      h.isPure = Bool.true → (natZeroLtOfEqSuc h).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {h0 : θ ⊢ₜ (k =ₜ natZeroT)} {hpos : θ ⊢ₜ (natZeroT <ₙ k)},
      h0.isPure = Bool.true → hpos.isPure = Bool.true → (natLtContraZero h0 hpos).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ},
      σ.isPure = Bool.true → k.isPure = Bool.true → x.isPure = Bool.true → q.isPure = Bool.true →
      (scaleNatCutLSubst σ k x q).isPure = Bool.true ∧ (scaleNatCutUSubst σ k x q).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ},
      k.isPure = Bool.true → x.isPure = Bool.true → q.isPure = Bool.true →
      (scaleNatCutLPair k x q).isPure = Bool.true ∧ (scaleNatCutUPair k x q).isPure = Bool.true) := by
  have _ := @natZeroSubst_isPure; have _ := @ratZeroSubst_isPure
  have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @natLtIrrefl_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratMul_isPure
  have _ := ratInvTotal_isPure; have _ := ratOfNatMor_isPure
  refine ⟨by prove_pure, by prove_pure, ?_, ?_, ?_, ?_⟩
  · intro Γ θ k m h hh; prove_pure
  · intro Γ θ k h0 hpos h1 h2; prove_pure
  · intro Δ Γ σ k x q hσ hk hx hq; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ k x q hk hx hq
    have _ := @ratZeroSubst_isPure
    exact ⟨by prove_pure, by prove_pure⟩

private def scaleInhL : Valid (existsₜ scaleNatCutL) := Protop.Proof.delayFalse (fun () =>
  let k : (Ob.nat ×ₜ ℝ_D) ⟶ Ob.nat := Mor.fst
  let x : (Ob.nat ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  validOfTtEntails (natCaseAt k
    (let C0 := (tt (Γ := Ob.nat ×ₜ ℝ_D)) ∧ₜ (k =ₜ natZeroT)
     let w : (Ob.nat ×ₜ ℝ_D) ⟶ ℚₜ := ratNegT ratOneT
     let hWNeg : C0 ⊢ₜ (w <ᵣ ratZeroT) :=
       predCong (ratLtCong (Protop.Proof.refl w) ratNegZero_cong)
         (iffValidFwd (ratNegLtIff ratZeroT ratOneT) (ratZeroLtOne C0))
     let eqσ : Mor.pair (Mor.id (X := Ob.nat ×ₜ ℝ_D)) w ≅ Mor.pair (Mor.pair k x) w :=
       Protop.Proof.pairCong (pairEtaComp Mor.id ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.rightId x)) (Protop.Proof.refl w)
     let eqSub : (scaleNatCutL ∘ Mor.pair (Mor.id (X := Ob.nat ×ₜ ℝ_D)) w) ≅ scaleNatCutLBody k x w :=
       Proof.compCongR scaleNatCutL eqσ ⟫ scaleNatCutLPair k x w
     existsIntroCtx w (entailsCong (Protop.Proof.refl C0) (Protop.Proof.sym eqSub)
       (orIntro1Ctx (andIntro (andElim2 _ _) hWNeg))))
    (let C1 := (tt (Γ := Ob.nat ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ ((k ∘ Mor.fst) =ₜ natSucT Mor.snd)
     let k1 := k ∘ Mor.fst (Y := Ob.nat); let x1 := x ∘ Mor.fst (Y := Ob.nat)
     let hEx := realDInhabitedL C1 x1
     let C2 := (C1 ∘ Mor.fst) ∧ₜ cutL (x1 ∘ Mor.fst) Mor.snd
     let k2 := k1 ∘ Mor.fst; let x2 := x1 ∘ Mor.fst
     let a : ((Ob.nat ×ₜ ℝ_D) ×ₜ Ob.nat) ×ₜ ℚₜ ⟶ ℚₜ := Mor.snd
     let hEqSuc : C2 ⊢ₜ (k2 =ₜ natSucT (Mor.snd ∘ Mor.fst)) :=
       entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
         (eqSubstMap Mor.fst (k ∘ Mor.fst) (natSucT Mor.snd) ⟫ eqCongTerm (Protop.Proof.refl k2) (Protop.Proof.ass Mor.suc Mor.snd Mor.fst))
         (entailsSubst Mor.fst (andElim2 _ _)))
     let hPosK : C2 ⊢ₜ (natZeroT <ₙ k2) := natZeroLtOfEqSuc hEqSuc
     let hPosC : C2 ⊢ₜ (ratZeroT <ᵣ ratOfNat k2) := ratOfNatPosOfPos hPosK
     let w := a *ᵣ ratOfNat k2
     let hCutW : C2 ⊢ₜ cutL x2 (w *ᵣ ratInvTotalT (ratOfNat k2)) :=
       predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ x2)) (eqSymm (ratMulDivSelf a hPosC)) (andElim2 _ _)
     let eqSub : ((scaleNatCutL ∘ ((Mor.fst ∘ Mor.fst) ×ₘ Mor.id)) ∘ Mor.pair Mor.id w) ≅ scaleNatCutLBody k2 x2 w :=
       Protop.Proof.ass scaleNatCutL _ (Mor.pair Mor.id w) ⟫
       Proof.compCongR scaleNatCutL (Proof.prodMapPair _ Mor.id Mor.id w ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId _ ⟫ pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
           Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst))) (Protop.Proof.leftId w)) ⟫
       scaleNatCutLPair k2 x2 w
     let hBody : C2 ⊢ₜ ((existsₜ scaleNatCutL) ∘ (Mor.fst ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst (Mor.fst ∘ Mor.fst) scaleNatCutL))
         (existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) (orIntro2Ctx (andIntro hPosK hCutW))))
     existsElimCtx hEx (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (existsₜ scaleNatCutL) Mor.fst Mor.fst)) hBody))))
  (by dsimp only [validOfTtEntails, natCaseAt]; exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

private def scaleInhU : Valid (existsₜ scaleNatCutU) := Protop.Proof.delayFalse (fun () =>
  let k : (Ob.nat ×ₜ ℝ_D) ⟶ Ob.nat := Mor.fst
  let x : (Ob.nat ×ₜ ℝ_D) ⟶ ℝ_D := Mor.snd
  validOfTtEntails (natCaseAt k
    (let C0 := (tt (Γ := Ob.nat ×ₜ ℝ_D)) ∧ₜ (k =ₜ natZeroT)
     let w : (Ob.nat ×ₜ ℝ_D) ⟶ ℚₜ := ratOneT
     let eqσ : Mor.pair (Mor.id (X := Ob.nat ×ₜ ℝ_D)) w ≅ Mor.pair (Mor.pair k x) w :=
       Protop.Proof.pairCong (pairEtaComp Mor.id ⟫ Protop.Proof.pairCong (Protop.Proof.rightId k) (Protop.Proof.rightId x)) (Protop.Proof.refl w)
     let eqSub : (scaleNatCutU ∘ Mor.pair (Mor.id (X := Ob.nat ×ₜ ℝ_D)) w) ≅ scaleNatCutUBody k x w :=
       Proof.compCongR scaleNatCutU eqσ ⟫ scaleNatCutUPair k x w
     existsIntroCtx w (entailsCong (Protop.Proof.refl C0) (Protop.Proof.sym eqSub)
       (orIntro1Ctx (andIntro (andElim2 _ _) (ratZeroLtOne C0)))))
    (let C1 := (tt (Γ := Ob.nat ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ ((k ∘ Mor.fst) =ₜ natSucT Mor.snd)
     let k1 := k ∘ Mor.fst (Y := Ob.nat); let x1 := x ∘ Mor.fst (Y := Ob.nat)
     let hEx := realDInhabitedU C1 x1
     let C2 := (C1 ∘ Mor.fst) ∧ₜ cutU (x1 ∘ Mor.fst) Mor.snd
     let k2 := k1 ∘ Mor.fst; let x2 := x1 ∘ Mor.fst
     let b : ((Ob.nat ×ₜ ℝ_D) ×ₜ Ob.nat) ×ₜ ℚₜ ⟶ ℚₜ := Mor.snd
     let hEqSuc : C2 ⊢ₜ (k2 =ₜ natSucT (Mor.snd ∘ Mor.fst)) :=
       entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
         (eqSubstMap Mor.fst (k ∘ Mor.fst) (natSucT Mor.snd) ⟫ eqCongTerm (Protop.Proof.refl k2) (Protop.Proof.ass Mor.suc Mor.snd Mor.fst))
         (entailsSubst Mor.fst (andElim2 _ _)))
     let hPosK : C2 ⊢ₜ (natZeroT <ₙ k2) := natZeroLtOfEqSuc hEqSuc
     let hPosC : C2 ⊢ₜ (ratZeroT <ᵣ ratOfNat k2) := ratOfNatPosOfPos hPosK
     let w := b *ᵣ ratOfNat k2
     let hCutW : C2 ⊢ₜ cutU x2 (w *ᵣ ratInvTotalT (ratOfNat k2)) :=
       predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ x2)) (eqSymm (ratMulDivSelf b hPosC)) (andElim2 _ _)
     let eqSub : ((scaleNatCutU ∘ ((Mor.fst ∘ Mor.fst) ×ₘ Mor.id)) ∘ Mor.pair Mor.id w) ≅ scaleNatCutUBody k2 x2 w :=
       Protop.Proof.ass scaleNatCutU _ (Mor.pair Mor.id w) ⟫
       Proof.compCongR scaleNatCutU (Proof.prodMapPair _ Mor.id Mor.id w ⟫
         Protop.Proof.pairCong (Protop.Proof.rightId _ ⟫ pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
           Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst))) (Protop.Proof.leftId w)) ⟫
       scaleNatCutUPair k2 x2 w
     let hBody : C2 ⊢ₜ ((existsₜ scaleNatCutU) ∘ (Mor.fst ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst (Mor.fst ∘ Mor.fst) scaleNatCutU))
         (existsIntroCtx w (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqSub) (orIntro2Ctx (andIntro hPosK hCutW))))
     existsElimCtx hEx (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (existsₜ scaleNatCutU) Mor.fst Mor.fst)) hBody))))
  (by dsimp only [validOfTtEntails, natCaseAt]; exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

private def scaleRoundL : Valid (forallₜ (scaleNatCutL ⇔ₜ
    existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let kx : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (Ob.nat ×ₜ ℝ_D) := Mor.fst
  let k := Mor.fst ∘ kx; let x := Mor.snd ∘ kx
  let q : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (kx ∘ Mor.fst) (Mor.snd (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let mkExStep {θ : Pred ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ)} (w : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℚₜ)
      (hLt : θ ⊢ₜ (q <ᵣ w)) (hSc : θ ⊢ₜ scaleNatCutLBody k x w) :
      θ ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) :=
    let σ := Mor.pair (Mor.id (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ)) w
    let eqM : (m ∘ σ) ≅ Mor.pair (Mor.pair k x) w :=
      Protop.Proof.pairComp (kx ∘ Mor.fst) Mor.snd σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass kx Mor.fst σ ⟫ Proof.compCongR kx (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId kx ⟫ pairEtaComp kx)
        (Protop.Proof.pair2 _ _)
    let eqSub : ((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) ∘ σ) ≅ ((q <ᵣ w) ∧ₜ scaleNatCutLBody k x w) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q) (Protop.Proof.pair2 _ _))
        (Protop.Proof.ass scaleNatCutL m σ ⟫ Proof.compCongR scaleNatCutL eqM ⟫ scaleNatCutLPair k x w)
    existsIntroCtx w (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro hLt hSc))
  let hFwd : scaleNatCutL ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) :=
    orElimCtx (entailsRefl scaleNatCutL)
      (let _h0 := andElim1Ctx (andElim2 _ _)
       let hLt := andElim2Ctx (andElim2 _ _)
       let s := ratMid q ratZeroT
       let hs := ratMidSpec hLt
       mkExStep s (andElim1Ctx hs)
         (orIntro1Ctx (andIntro _h0 (andElim2Ctx hs))))
      (let C1 := scaleNatCutL ∧ₜ ((natZeroT <ₙ k) ∧ₜ cutL x (q *ᵣ ratInvTotalT (ratOfNat k)))
       let hPosK := andElim1Ctx (andElim2 _ _)
       let hCut := andElim2Ctx (andElim2 _ _)
       let hExT := realDRoundedLFwd hCut
       let C2 := (C1 ∘ Mor.fst) ∧ₜ (((q *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd)
       let c2 := ratOfNat (k ∘ Mor.fst (Y := ℚₜ)); let invC2 := ratInvTotalT c2
       let q2 := q ∘ Mor.fst (Y := ℚₜ); let k2 := k ∘ Mor.fst (Y := ℚₜ); let x2 := x ∘ Mor.fst (Y := ℚₜ)
       let t : (((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let hPosK2 : C2 ⊢ₜ (natZeroT <ₙ k2) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
           (natLtSubst Mor.fst natZeroT k ⟫ natLtCong (natZeroSubst Mor.fst) (Protop.Proof.refl k2))
           (entailsSubst Mor.fst hPosK))
       let hPosC2 : C2 ⊢ₜ (ratZeroT <ᵣ c2) := ratOfNatPosOfPos hPosK2
       let hQInvLtT : C2 ⊢ₜ ((q2 *ᵣ invC2) <ᵣ t) :=
         predCong (ratLtCong (binComp ratMul Mor.fst q (ratInvTotalT (ratOfNat k)) ⟫
           binCong ratMul (Protop.Proof.refl q2) (Protop.Proof.ass ratInvTotal (ratOfNat k) Mor.fst ⟫
             Proof.compCongR ratInvTotal (Protop.Proof.ass ratOfNatMor k Mor.fst))) (Protop.Proof.refl t))
           (andElim1Ctx (andElim2 _ _))
       let w := t *ᵣ c2
       let hQLtW : C2 ⊢ₜ (q2 <ᵣ w) :=
         predEqCongL ratLtOp (ratDivMulSelf q2 hPosC2) w (ratMulLtMonoR hQInvLtT hPosC2)
       let hCutW : C2 ⊢ₜ cutL x2 (w *ᵣ invC2) :=
         predEqCongR Mor.eval (Mor.fst ∘ (realDInc ∘ x2)) (eqSymm (ratMulDivSelf t hPosC2)) (andElim2Ctx (andElim2 _ _))
       let σ := Mor.pair (Mor.id (X := ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
       let M := (Mor.fst (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst w :=
         Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair k2 x2) w :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (kx ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst w) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass kx Mor.fst _ ⟫ Proof.compCongR kx (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : ((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) ∘ ((Mor.fst (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ)) ≅
           ((q2 <ᵣ w) ∧ₜ scaleNatCutLBody k2 x2 w) :=
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Protop.Proof.ass q Mor.fst M ⟫ Proof.compCongR q (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _))
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _))
           (Protop.Proof.ass scaleNatCutL m M ⟫ Proof.compCongR scaleNatCutL eqMM ⟫ scaleNatCutLPair k2 x2 w)
       existsElimCtx hExT (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx w (entailsCong (Protop.Proof.refl C2)
           (Protop.Proof.sym (Protop.Proof.ass (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) _ σ ⟫ eqSub))
           (andIntro hQLtW (orIntro2Ctx (andIntro hPosK2 hCutW)))))))
  let hBwd : existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) ⊢ₜ scaleNatCutL :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m)) ∘ Mor.fst) ∧ₜ
          (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (scaleNatCutL ∘ m))
       let k1 := k ∘ Mor.fst; let x1 := x ∘ Mor.fst; let q1 := q ∘ Mor.fst
       let s : (((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let eqMIn : m ≅ Mor.pair (Mor.pair k1 x1) s :=
         Protop.Proof.pairCong (pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst))) (Protop.Proof.refl s)
       let hScS : C ⊢ₜ scaleNatCutLBody k1 x1 s :=
         entailsCong (Protop.Proof.refl C) (Proof.compCongR scaleNatCutL eqMIn ⟫ scaleNatCutLPair k1 x1 s) (andElim2Ctx (andElim2 _ _))
       let hQLtS := andElim1Ctx (andElim2 _ _)
       let hRes1 : C ⊢ₜ scaleNatCutLBody k1 x1 q1 :=
         orElimCtx hScS
           (orIntro1Ctx (andIntro (andElim1Ctx (andElim2 _ _))
             (ratLtTrans (entailsTrans (andElim1 _ _) hQLtS) (andElim2Ctx (andElim2 _ _)))))
           (let hPosK := andElim1Ctx (andElim2 _ _)
            let hInvPos := ratInvPos (ratOfNatPosOfPos hPosK)
            let hScaled := ratMulLtMonoR (entailsTrans (andElim1 _ _) hQLtS) hInvPos
            let hCutQ := realDDownL (ratLeOfLt hScaled) (andElim2Ctx (andElim2 _ _))
            orIntro2Ctx (andIntro hPosK hCutQ))
       entailsCong (Protop.Proof.refl C)
         (Protop.Proof.sym (scaleNatCutLSubst Mor.fst k x q)) hRes1)
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def scaleRoundU : Valid (forallₜ (scaleNatCutU ⇔ₜ
    existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let kx : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (Ob.nat ×ₜ ℝ_D) := Mor.fst
  let k := Mor.fst ∘ kx; let x := Mor.snd ∘ kx
  let r : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let m := Mor.pair (kx ∘ Mor.fst) (Mor.snd (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let mkExStep {θ : Pred ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ)} (w : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℚₜ)
      (hLt : θ ⊢ₜ (w <ᵣ r)) (hSc : θ ⊢ₜ scaleNatCutUBody k x w) :
      θ ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) :=
    let σ := Mor.pair (Mor.id (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ)) w
    let eqM : (m ∘ σ) ≅ Mor.pair (Mor.pair k x) w :=
      Protop.Proof.pairComp (kx ∘ Mor.fst) Mor.snd σ ⟫
      Protop.Proof.pairCong (Protop.Proof.ass kx Mor.fst σ ⟫ Proof.compCongR kx (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId kx ⟫ pairEtaComp kx)
        (Protop.Proof.pair2 _ _)
    let eqSub : (((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) ∘ σ) ≅ ((w <ᵣ r) ∧ₜ scaleNatCutUBody k x w) :=
      andSubst σ _ _ ⟫ andCong
        (ratLtSubst σ _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r))
        (Protop.Proof.ass scaleNatCutU m σ ⟫ Proof.compCongR scaleNatCutU eqM ⟫ scaleNatCutUPair k x w)
    existsIntroCtx w (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub) (andIntro hLt hSc))
  let hFwd : scaleNatCutU ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) :=
    orElimCtx (entailsRefl scaleNatCutU)
      (let _h0 := andElim1Ctx (andElim2 _ _)
       let hLt := andElim2Ctx (andElim2 _ _)
       let s := ratMid ratZeroT r
       let hs := ratMidSpec hLt
       mkExStep s (andElim2Ctx hs)
         (orIntro1Ctx (andIntro _h0 (andElim1Ctx hs))))
      (let C1 := scaleNatCutU ∧ₜ ((natZeroT <ₙ k) ∧ₜ cutU x (r *ᵣ ratInvTotalT (ratOfNat k)))
       let hPosK := andElim1Ctx (andElim2 _ _)
       let hCut := andElim2Ctx (andElim2 _ _)
       let hExT := realDRoundedUFwd hCut
       let C2 := (C1 ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ ((r *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
       let c2 := ratOfNat (k ∘ Mor.fst (Y := ℚₜ)); let invC2 := ratInvTotalT c2
       let r2 := r ∘ Mor.fst (Y := ℚₜ); let k2 := k ∘ Mor.fst (Y := ℚₜ); let x2 := x ∘ Mor.fst (Y := ℚₜ)
       let t : (((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let hPosK2 : C2 ⊢ₜ (natZeroT <ₙ k2) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
           (natLtSubst Mor.fst natZeroT k ⟫ natLtCong (natZeroSubst Mor.fst) (Protop.Proof.refl k2))
           (entailsSubst Mor.fst hPosK))
       let hPosC2 : C2 ⊢ₜ (ratZeroT <ᵣ c2) := ratOfNatPosOfPos hPosK2
       let hTLtRInv : C2 ⊢ₜ (t <ᵣ (r2 *ᵣ invC2)) :=
         predCong (ratLtCong (Protop.Proof.refl t) (binComp ratMul Mor.fst r (ratInvTotalT (ratOfNat k)) ⟫
           binCong ratMul (Protop.Proof.refl r2) (Protop.Proof.ass ratInvTotal (ratOfNat k) Mor.fst ⟫
             Proof.compCongR ratInvTotal (Protop.Proof.ass ratOfNatMor k Mor.fst))))
           (andElim1Ctx (andElim2 _ _))
       let w := t *ᵣ c2
       let hWLtR : C2 ⊢ₜ (w <ᵣ r2) :=
         predEqCongR ratLtOp w (ratDivMulSelf r2 hPosC2) (ratMulLtMonoR hTLtRInv hPosC2)
       let hCutW : C2 ⊢ₜ cutU x2 (w *ᵣ invC2) :=
         predEqCongR Mor.eval (Mor.snd ∘ (realDInc ∘ x2)) (eqSymm (ratMulDivSelf t hPosC2)) (andElim2Ctx (andElim2 _ _))
       let σ := Mor.pair (Mor.id (X := ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
       let M := (Mor.fst (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst w :=
         Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair k2 x2) w :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (kx ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst w) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass kx Mor.fst _ ⟫ Proof.compCongR kx (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : (((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) ∘ ((Mor.fst (X := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ) ×ₘ Mor.id (X := ℚₜ)) ∘ σ)) ≅
           ((w <ᵣ r2) ∧ₜ scaleNatCutUBody k2 x2 w) :=
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _)
             (Protop.Proof.ass r Mor.fst M ⟫ Proof.compCongR r (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _)))
           (Protop.Proof.ass scaleNatCutU m M ⟫ Proof.compCongR scaleNatCutU eqMM ⟫ scaleNatCutUPair k2 x2 w)
       existsElimCtx hExT (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx w (entailsCong (Protop.Proof.refl C2)
           (Protop.Proof.sym (Protop.Proof.ass ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) _ σ ⟫ eqSub))
           (andIntro hWLtR (orIntro2Ctx (andIntro hPosK2 hCutW)))))))
  let hBwd : existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) ⊢ₜ scaleNatCutU :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m)) ∘ Mor.fst) ∧ₜ
          ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (scaleNatCutU ∘ m))
       let k1 := k ∘ Mor.fst; let x1 := x ∘ Mor.fst; let r1 := r ∘ Mor.fst
       let s : (((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let eqMIn : m ≅ Mor.pair (Mor.pair k1 x1) s :=
         Protop.Proof.pairCong (pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst))) (Protop.Proof.refl s)
       let hScS : C ⊢ₜ scaleNatCutUBody k1 x1 s :=
         entailsCong (Protop.Proof.refl C) (Proof.compCongR scaleNatCutU eqMIn ⟫ scaleNatCutUPair k1 x1 s) (andElim2Ctx (andElim2 _ _))
       let hSLtR := andElim1Ctx (andElim2 _ _)
       let hRes1 : C ⊢ₜ scaleNatCutUBody k1 x1 r1 :=
         orElimCtx hScS
           (orIntro1Ctx (andIntro (andElim1Ctx (andElim2 _ _))
             (ratLtTrans (andElim2Ctx (andElim2 _ _)) (entailsTrans (andElim1 _ _) hSLtR))))
           (let hPosK := andElim1Ctx (andElim2 _ _)
            let hInvPos := ratInvPos (ratOfNatPosOfPos hPosK)
            let hScaled := ratMulLtMonoR (entailsTrans (andElim1 _ _) hSLtR) hInvPos
            let hCutR := realDUpU (ratLeOfLt hScaled) (andElim2Ctx (andElim2 _ _))
            orIntro2Ctx (andIntro hPosK hCutR))
       entailsCong (Protop.Proof.refl C)
         (Protop.Proof.sym (scaleNatCutUSubst Mor.fst k x r)) hRes1)
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def scaleOrd : Valid (forallₜ (Γ := Ob.nat ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((scaleNatCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (scaleNatCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let kx : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (Ob.nat ×ₜ ℝ_D) := Mor.fst
  let k := Mor.fst ∘ kx; let x := Mor.snd ∘ kx
  let q := Mor.fst ∘ (Mor.snd : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let ant := (scaleNatCutL ∘ Mor.pair kx q) ∧ₜ (scaleNatCutU ∘ Mor.pair kx r)
  let eqL : (scaleNatCutL ∘ Mor.pair kx q) ≅ scaleNatCutLBody k x q :=
    Proof.compCongR scaleNatCutL (Protop.Proof.pairCong (pairEtaComp kx) (Protop.Proof.refl q)) ⟫ scaleNatCutLPair k x q
  let eqU : (scaleNatCutU ∘ Mor.pair kx r) ≅ scaleNatCutUBody k x r :=
    Proof.compCongR scaleNatCutU (Protop.Proof.pairCong (pairEtaComp kx) (Protop.Proof.refl r)) ⟫ scaleNatCutUPair k x r
  let hL := entailsCong (Protop.Proof.refl ant) eqL (andElim1 _ _)
  let hU := entailsCong (Protop.Proof.refl ant) eqU (andElim2 _ _)
  forallIntroValid (impIntroValid
    (orElimCtx hL
      (orElimCtx (entailsTrans (andElim1 _ _) hU)
         (ratLtTrans (entailsTrans (andElim1 _ _) (andElim2Ctx (andElim2 _ _))) (andElim2Ctx (andElim2 _ _)))
         (ffElimCtx (natLtContraZero (entailsTrans (andElim1 _ _) (andElim1Ctx (andElim2 _ _))) (andElim1Ctx (andElim2 _ _))) (q <ᵣ r)))
      (orElimCtx (entailsTrans (andElim1 _ _) hU)
         (ffElimCtx (natLtContraZero (andElim1Ctx (andElim2 _ _)) (entailsTrans (andElim1 _ _) (andElim1Ctx (andElim2 _ _)))) (q <ᵣ r))
         (let hPosK := andElim1Ctx (andElim2 _ _)
          let hInvPos := ratInvPos (ratOfNatPosOfPos hPosK)
          let hOrd := realDOrdered (entailsTrans (andElim1 _ _) (andElim2Ctx (andElim2 _ _))) (andElim2Ctx (andElim2 _ _))
          ratMulLtCancelR hInvPos hOrd)))))
  (by dsimp only; exact forallIntroValid_extEq _)

private def scaleLoc : Valid (forallₜ (Γ := Ob.nat ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((scaleNatCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (scaleNatCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let kx : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (Ob.nat ×ₜ ℝ_D) := Mor.fst
  let k := Mor.fst ∘ kx; let x := Mor.snd ∘ kx
  let q := Mor.fst ∘ (Mor.snd : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((Ob.nat ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let eqL : (scaleNatCutL ∘ Mor.pair kx q) ≅ scaleNatCutLBody k x q :=
    Proof.compCongR scaleNatCutL (Protop.Proof.pairCong (pairEtaComp kx) (Protop.Proof.refl q)) ⟫ scaleNatCutLPair k x q
  let eqU : (scaleNatCutU ∘ Mor.pair kx r) ≅ scaleNatCutUBody k x r :=
    Proof.compCongR scaleNatCutU (Protop.Proof.pairCong (pairEtaComp kx) (Protop.Proof.refl r)) ⟫ scaleNatCutUPair k x r
  forallIntroValid (impIntroValid
    (natCaseAt k
      (orElimCtx (entailsOfValid ((q <ᵣ r) ∧ₜ (k =ₜ natZeroT)) (ratLtDecidable q ratZeroT))
        (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqL)
          (orIntro1Ctx (andIntro (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _)))))
        (let C0 := ((q <ᵣ r) ∧ₜ (k =ₜ natZeroT)) ∧ₜ (¬ₜ (q <ᵣ ratZeroT))
         let hZeroLeQ : C0 ⊢ₜ (ratZeroT ≤ᵣ q) :=
           orElimCtx (entailsOfValid C0 (ratLeDecidable ratZeroT q)) (andElim2 _ _)
             (ffElimCtx (notElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) (ratNotLeToLt (andElim2 _ _)) ff) (ratZeroT ≤ᵣ q))
         let hZeroLtR := ratLtOfLeOfLt hZeroLeQ (entailsTrans (andElim1 _ _) (andElim1 _ _))
         orIntro2Ctx (entailsCong (Protop.Proof.refl C0) (Protop.Proof.sym eqU)
           (orIntro1Ctx (andIntro (entailsTrans (andElim1 _ _) (andElim2 _ _)) hZeroLtR)))))
      (let C1 := ((q <ᵣ r) ∘ Mor.fst) ∧ₜ ((k ∘ Mor.fst) =ₜ natSucT Mor.snd)
       let k1 := k ∘ Mor.fst (Y := Ob.nat); let x1 := x ∘ Mor.fst (Y := Ob.nat)
       let q1 := q ∘ Mor.fst (Y := Ob.nat); let r1 := r ∘ Mor.fst (Y := Ob.nat)
       let hQltR : C1 ⊢ₜ (q1 <ᵣ r1) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (ratLtSubst Mor.fst q r) (entailsRefl _))
       let hPosK : C1 ⊢ₜ (natZeroT <ₙ k1) := natZeroLtOfEqSuc (andElim2 _ _)
       let hInvPos := ratInvPos (ratOfNatPosOfPos hPosK)
       let hScaled := ratMulLtMonoR hQltR hInvPos
       let hStep : C1 ⊢ₜ (((scaleNatCutL ∘ Mor.pair kx q) ∨ₜ (scaleNatCutU ∘ Mor.pair kx r)) ∘ Mor.fst) :=
         entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (orSubst Mor.fst _ _ ⟫
           orCong
             (Protop.Proof.ass scaleNatCutL (Mor.pair kx q) Mor.fst ⟫
              Proof.compCongR scaleNatCutL (Protop.Proof.pairComp kx q Mor.fst ⟫
                Protop.Proof.pairCong (pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
                  (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst))
                  (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst))) (Protop.Proof.refl q1)) ⟫
              scaleNatCutLPair k1 x1 q1)
             (Protop.Proof.ass scaleNatCutU (Mor.pair kx r) Mor.fst ⟫
              Proof.compCongR scaleNatCutU (Protop.Proof.pairComp kx r Mor.fst ⟫
                Protop.Proof.pairCong (pairEtaComp (kx ∘ Mor.fst) ⟫ Protop.Proof.pairCong
                  (Protop.Proof.sym (Protop.Proof.ass Mor.fst kx Mor.fst))
                  (Protop.Proof.sym (Protop.Proof.ass Mor.snd kx Mor.fst))) (Protop.Proof.refl r1)) ⟫
              scaleNatCutUPair k1 x1 r1)))
           (orElimCtx (realDLocated x1 hScaled)
             (orIntro1Ctx (orIntro2Ctx (andIntro (entailsTrans (andElim1 _ _) hPosK) (andElim2 _ _))))
             (orIntro2Ctx (orIntro2Ctx (andIntro (entailsTrans (andElim1 _ _) hPosK) (andElim2 _ _)))))
       hStep))))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem scaleNatValid_isPure :
    (scaleInhL.isPure = Bool.true) ∧ (scaleInhU.isPure = Bool.true) ∧
    (scaleRoundL.isPure = Bool.true) ∧ (scaleRoundU.isPure = Bool.true) ∧
    (scaleOrd.isPure = Bool.true) ∧ (scaleLoc.isPure = Bool.true) := by
  have ⟨_, _, hZ, hC, hSub, hPair⟩ := @scaleNatHelpers_isPure
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure
  have _ := @realDOrdered_isPure; have _ := @realDLocated_isPure
  have _ := @natCaseAt_isPure; have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure; have _ := @natZeroSubst_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @ratInvPos_isPure
  have _ := @ratMulDivSelf_isPure; have _ := @ratDivMulSelf_isPure
  have _ := @ratMulLtMonoR_isPure; have _ := @ratMulLtCancelR_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratNegLtIff_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratMidSpec_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratLtDecidable_isPure; have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @iffValidFwd_isPure; have _ := @predEqCongR_isPure; have _ := @predEqCongL_isPure
  have _ := @predCong_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure; have _ := @pairEtaComp_isPure
  have _ := @ratZeroSubst_isPure; have _ := ratRingOps_isPure
  have _ := @ratMid_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratOfNatMor_isPure
  have _ := ratLtOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDScaleNat : (Ob.nat ×ₜ ℝ_D) ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk scaleNatCutL scaleNatCutU scaleInhL scaleInhU scaleRoundL scaleRoundU scaleOrd scaleLoc)
  (by dsimp only [realDMk, compLift]; rfl)

def realDScaleNatT {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D :=
  realDScaleNat ∘ Mor.pair k x

theorem realDScaleNat_isPure : realDScaleNat.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨_, _, _, _, _, _⟩ := @scaleNatHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := scaleNatValid_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDScaleNatT_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realDScaleNatT k x).isPure = Bool.true := by
  have _ := realDScaleNat_isPure; prove_pure

def realDScaleNatL_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    cutL (realDScaleNatT k x) q ≅
      (((k =ₜ natZeroT) ∧ₜ (q <ᵣ ratZeroT)) ∨ₜ
       ((natZeroT <ₙ k) ∧ₜ cutL x (q *ᵣ ratInvTotalT (ratOfNat k)))) :=
  realDMkCompL_cong scaleNatCutL scaleNatCutU (Mor.pair k x) q ⟫ scaleNatCutLPair k x q

def realDScaleNatU_cong {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    cutU (realDScaleNatT k x) r ≅
      (((k =ₜ natZeroT) ∧ₜ (ratZeroT <ᵣ r)) ∨ₜ
       ((natZeroT <ₙ k) ∧ₜ cutU x (r *ᵣ ratInvTotalT (ratOfNat k)))) :=
  realDMkCompU_cong scaleNatCutL scaleNatCutU (Mor.pair k x) r ⟫ scaleNatCutUPair k x r

def realDScaleNatZero_cong {Γ : Ob} (x : Γ ⟶ ℝ_D) :
    realDScaleNatT (natZeroT (Γ := Γ)) x ≅ realDZeroT :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let z1 : (Γ ×ₜ ℚₜ) ⟶ Ob.nat := natZeroT
     let x1 := x ∘ Mor.fst (Y := ℚₜ)
     let C := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ cutL (realDScaleNatT natZeroT x ∘ Mor.fst) q
     let hZero : ∀ θ' : Pred (Γ ×ₜ ℚₜ), θ' ⊢ₜ (z1 =ₜ natZeroT) := fun θ' => eqReflEntails θ' z1
     let eqZ : cutL (realDZeroT ∘ Mor.fst) q ≅ (q <ᵣ ratZeroT) :=
       cutLCong (Protop.Proof.ass realDZeroUniv (Mor.bang _) Mor.fst ⟫
         Proof.compCongR realDZeroUniv (Proof.bangComp _) ⟫
         Protop.Proof.ass realDOfRatMor ratZeroUniv (Mor.bang (Γ ×ₜ ℚₜ))) (Protop.Proof.refl q) ⟫
       realDOfRatL_cong ratZeroT q
     let eqS : cutL (realDScaleNatT natZeroT x ∘ Mor.fst) q ≅ scaleNatCutLBody z1 x1 q :=
       cutLCong (Protop.Proof.ass realDScaleNat (Mor.pair natZeroT x) Mor.fst ⟫
         Proof.compCongR realDScaleNat (Protop.Proof.pairComp natZeroT x Mor.fst ⟫
           Protop.Proof.pairCong (natZeroSubst Mor.fst) (Protop.Proof.refl x1))) (Protop.Proof.refl q) ⟫
       realDScaleNatL_cong z1 x1 q
     let hFwd : C ⊢ₜ cutL (realDZeroT ∘ Mor.fst) q :=
       orElimCtx (entailsCong (Protop.Proof.refl C) eqS (andElim2 _ _))
         (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqZ) (andElim2Ctx (andElim2 _ _)))
         (ffElimCtx (natLtIrrefl (andElim1Ctx (andElim2 _ _))) (cutL (realDZeroT ∘ Mor.fst) q))
     let C2 := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ cutL (realDZeroT ∘ Mor.fst) q
     let hBwd : C2 ⊢ₜ cutL (realDScaleNatT natZeroT x ∘ Mor.fst) q :=
       entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqS)
         (orIntro1Ctx (andIntro (hZero C2) (entailsCong (Protop.Proof.refl C2) eqZ (andElim2 _ _))))
     iffIntro hFwd hBwd))))

def realDScaleNatPosL_cong {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) :
    (θ ∧ₜ cutL (realDScaleNatT k x) q) ⊢ₜ cutL x (q *ᵣ ratInvTotalT (ratOfNat k)) :=
  orElimCtx (entailsCong (Protop.Proof.refl _) (realDScaleNatL_cong k x q) (andElim2 _ _))
    (ffElimCtx (natLtContraZero (andElim1Ctx (andElim2 _ _)) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hk))) _)
    (andElim2Ctx (andElim2 _ _))

def realDScaleNatPosU_cong {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) :
    (θ ∧ₜ cutU (realDScaleNatT k x) r) ⊢ₜ cutU x (r *ᵣ ratInvTotalT (ratOfNat k)) :=
  orElimCtx (entailsCong (Protop.Proof.refl _) (realDScaleNatU_cong k x r) (andElim2 _ _))
    (ffElimCtx (natLtContraZero (andElim1Ctx (andElim2 _ _)) (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hk))) _)
    (andElim2Ctx (andElim2 _ _))

theorem realDScaleNatL_cong_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDScaleNatL_cong k x q).isPure = Bool.true := by
  have ⟨_, _, _, _, _, hPair⟩ := @scaleNatHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := scaleNatValid_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratOfNatMor_isPure
  prove_pure

theorem realDScaleNatU_cong_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDScaleNatU_cong k x r).isPure = Bool.true := by
  have ⟨_, _, _, _, _, hPair⟩ := @scaleNatHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := scaleNatValid_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratOfNatMor_isPure
  prove_pure

theorem realDScaleNatZero_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_D} (hx : x.isPure = Bool.true) :
    (realDScaleNatZero_cong x).isPure = Bool.true := by
  have _ := @realDExtL_isPure; have _ := @realDScaleNatL_cong_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @natZeroSubst_isPure; have _ := @natLtIrrefl_isPure
  have _ := realDScaleNat_isPure; have _ := realDOfRatMor_isPure; have _ := ratZeroUniv_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDScaleNatPosL_cong_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    {hk : θ ⊢ₜ (natZeroT <ₙ k)} (hhk : hk.isPure = Bool.true) (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDScaleNatPosL_cong hk (x := x) (q := q)).isPure = Bool.true := by
  have ⟨_, _, _, hC, _, _⟩ := @scaleNatHelpers_isPure
  have _ := @realDScaleNatL_cong_isPure
  have _ := realDScaleNat_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratOfNatMor_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDScaleNatPosU_cong_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    {hk : θ ⊢ₜ (natZeroT <ₙ k)} (hhk : hk.isPure = Bool.true) (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDScaleNatPosU_cong hk (x := x) (r := r)).isPure = Bool.true := by
  have ⟨_, _, _, hC, _, _⟩ := @scaleNatHelpers_isPure
  have _ := @realDScaleNatU_cong_isPure
  have _ := realDScaleNat_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratOfNatMor_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

-- Multiplication `realDMul : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D`
def ratCornerMin {Γ : Ob} (a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratMin (ratMin (a₁ *ᵣ b₁) (a₁ *ᵣ b₂)) (ratMin (a₂ *ᵣ b₁) (a₂ *ᵣ b₂))

def ratCornerMax {Γ : Ob} (a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ) : Γ ⟶ ℚₜ :=
  ratMax (ratMax (a₁ *ᵣ b₁) (a₁ *ᵣ b₂)) (ratMax (a₂ *ᵣ b₁) (a₂ *ᵣ b₂))

def ratCornerMinSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ) :
    (ratCornerMin a₁ a₂ b₁ b₂ ∘ σ) ≅ ratCornerMin (a₁ ∘ σ) (a₂ ∘ σ) (b₁ ∘ σ) (b₂ ∘ σ) :=
  ratMinSubst σ _ _ ⟫ ratMinCong
    (ratMinSubst σ _ _ ⟫ ratMinCong (binComp ratMul σ a₁ b₁) (binComp ratMul σ a₁ b₂))
    (ratMinSubst σ _ _ ⟫ ratMinCong (binComp ratMul σ a₂ b₁) (binComp ratMul σ a₂ b₂))

def ratCornerMaxSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ) :
    (ratCornerMax a₁ a₂ b₁ b₂ ∘ σ) ≅ ratCornerMax (a₁ ∘ σ) (a₂ ∘ σ) (b₁ ∘ σ) (b₂ ∘ σ) :=
  ratMaxSubst σ _ _ ⟫ ratMaxCong
    (ratMaxSubst σ _ _ ⟫ ratMaxCong (binComp ratMul σ a₁ b₁) (binComp ratMul σ a₁ b₂))
    (ratMaxSubst σ _ _ ⟫ ratMaxCong (binComp ratMul σ a₂ b₁) (binComp ratMul σ a₂ b₂))

def ratCornerMinCong {Γ : Ob} {a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' : Γ ⟶ ℚₜ}
    (ha₁ : a₁ ≅ a₁') (ha₂ : a₂ ≅ a₂') (hb₁ : b₁ ≅ b₁') (hb₂ : b₂ ≅ b₂') :
    ratCornerMin a₁ a₂ b₁ b₂ ≅ ratCornerMin a₁' a₂' b₁' b₂' :=
  ratMinCong
    (ratMinCong (binCong ratMul ha₁ hb₁) (binCong ratMul ha₁ hb₂))
    (ratMinCong (binCong ratMul ha₂ hb₁) (binCong ratMul ha₂ hb₂))

def ratCornerMaxCong {Γ : Ob} {a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' : Γ ⟶ ℚₜ}
    (ha₁ : a₁ ≅ a₁') (ha₂ : a₂ ≅ a₂') (hb₁ : b₁ ≅ b₁') (hb₂ : b₂ ≅ b₂') :
    ratCornerMax a₁ a₂ b₁ b₂ ≅ ratCornerMax a₁' a₂' b₁' b₂' :=
  ratMaxCong
    (ratMaxCong (binCong ratMul ha₁ hb₁) (binCong ratMul ha₁ hb₂))
    (ratMaxCong (binCong ratMul ha₂ hb₁) (binCong ratMul ha₂ hb₂))

private theorem ratCornerOps_isPure :
    (∀ {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ},
      a₁.isPure = Bool.true → a₂.isPure = Bool.true → b₁.isPure = Bool.true → b₂.isPure = Bool.true →
      (ratCornerMin a₁ a₂ b₁ b₂).isPure = Bool.true ∧ (ratCornerMax a₁ a₂ b₁ b₂).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ},
      σ.isPure = Bool.true → a₁.isPure = Bool.true → a₂.isPure = Bool.true → b₁.isPure = Bool.true → b₂.isPure = Bool.true →
      (ratCornerMinSubst σ a₁ a₂ b₁ b₂).isPure = Bool.true ∧ (ratCornerMaxSubst σ a₁ a₂ b₁ b₂).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' : Γ ⟶ ℚₜ}
      {ha₁ : a₁ ≅ a₁'} {ha₂ : a₂ ≅ a₂'} {hb₁ : b₁ ≅ b₁'} {hb₂ : b₂ ≅ b₂'},
      ha₁.isPure = Bool.true → ha₂.isPure = Bool.true → hb₁.isPure = Bool.true → hb₂.isPure = Bool.true →
      (ratCornerMinCong ha₁ ha₂ hb₁ hb₂).isPure = Bool.true ∧ (ratCornerMaxCong ha₁ ha₂ hb₁ hb₂).isPure = Bool.true) := by
  have _ := @ratMin_isPure; have _ := @ratMax_isPure
  have _ := @ratMinSubst_isPure; have _ := @ratMaxSubst_isPure
  have _ := @ratMinCong_isPure; have _ := @ratMaxCong_isPure
  have _ := ratMul_isPure
  refine ⟨?_, ?_, ?_⟩
  · intro Γ a₁ a₂ b₁ b₂ h1 h2 h3 h4; exact ⟨by prove_pure, by prove_pure⟩
  · intro Δ Γ σ a₁ a₂ b₁ b₂ hσ h1 h2 h3 h4; exact ⟨by prove_pure, by prove_pure⟩
  · intro Γ a₁ a₁' a₂ a₂' b₁ b₁' b₂ b₂' ha₁ ha₂ hb₁ hb₂ h1 h2 h3 h4; exact ⟨by prove_pure, by prove_pure⟩

private def ratEndProdBounds {Γ : Ob} {θ : Pred Γ} {p₁ p p₂ : Γ ⟶ ℚₜ} (c : Γ ⟶ ℚₜ)
    (h1 : θ ⊢ₜ (p₁ ≤ᵣ p)) (h2 : θ ⊢ₜ (p ≤ᵣ p₂)) :
    θ ⊢ₜ ((ratMin (p₁ *ᵣ c) (p₂ *ᵣ c) ≤ᵣ (p *ᵣ c)) ∧ₜ ((p *ᵣ c) ≤ᵣ ratMax (p₁ *ᵣ c) (p₂ *ᵣ c))) :=
  orElimCtx (entailsOfValid θ (ratLeTotality ratZeroT c))
    (let C1 := θ ∧ₜ (ratZeroT ≤ᵣ c)
     let hLo := ratMulLeMonoR (entailsTrans (andElim1 _ _) h1) (andElim2 _ _)
     let hHi := ratMulLeMonoR (entailsTrans (andElim1 _ _) h2) (andElim2 _ _)
     andIntro (ratLeTrans (ratMinLeL C1 _ _) hLo) (ratLeTrans hHi (ratMaxLeR C1 _ _)))
    (let C2 := θ ∧ₜ (c ≤ᵣ ratZeroT)
     let hNegC : C2 ⊢ₜ (ratZeroT ≤ᵣ ratNegT c) :=
       predCong (ratLeCong ratNegZero_cong (Protop.Proof.refl _)) (iffValidFwd (ratNegLeIff c ratZeroT) (andElim2 _ _))
     let hLoNeg := ratMulLeMonoR (entailsTrans (andElim1 _ _) h1) hNegC
     let hHiNeg := ratMulLeMonoR (entailsTrans (andElim1 _ _) h2) hNegC
     let hFlip1 : C2 ⊢ₜ ((p *ᵣ c) ≤ᵣ (p₁ *ᵣ c)) :=
       iffValidBwd (ratNegLeIff (p *ᵣ c) (p₁ *ᵣ c))
         (predCong (ratLeCong (ratMulNegR_cong p₁ c) (ratMulNegR_cong p c)) hLoNeg)
     let hFlip2 : C2 ⊢ₜ ((p₂ *ᵣ c) ≤ᵣ (p *ᵣ c)) :=
       iffValidBwd (ratNegLeIff (p₂ *ᵣ c) (p *ᵣ c))
         (predCong (ratLeCong (ratMulNegR_cong p c) (ratMulNegR_cong p₂ c)) hHiNeg)
     andIntro (ratLeTrans (ratMinLeR C2 _ _) hFlip2) (ratLeTrans hFlip1 (ratMaxLeL C2 _ _)))

private theorem ratEndProdBounds_isPure {Γ : Ob} {θ : Pred Γ} {p₁ p p₂ c : Γ ⟶ ℚₜ}
    {h1 : θ ⊢ₜ (p₁ ≤ᵣ p)} {h2 : θ ⊢ₜ (p ≤ᵣ p₂)}
    (hc : c.isPure = Bool.true) (hh1 : h1.isPure = Bool.true) (hh2 : h2.isPure = Bool.true) :
    (ratEndProdBounds c h1 h2).isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratMulLeMonoR_isPure
  have _ := @ratMinSpec_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratNegLeIff_isPure; have _ := @rNegZero_cong_isPure
  have _ := @rMulNegR_cong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := ratMul_isPure; have _ := @ratMin_isPure; have _ := @ratMax_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratCornerBounds {Γ : Ob} {θ : Pred Γ} {a₁ a a₂ b₁ b b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ (a₁ ≤ᵣ a)) (ha2 : θ ⊢ₜ (a ≤ᵣ a₂))
    (hb1 : θ ⊢ₜ (b₁ ≤ᵣ b)) (hb2 : θ ⊢ₜ (b ≤ᵣ b₂)) :
    θ ⊢ₜ ((ratCornerMin a₁ a₂ b₁ b₂ ≤ᵣ (a *ᵣ b)) ∧ₜ ((a *ᵣ b) ≤ᵣ ratCornerMax a₁ a₂ b₁ b₂)) :=
  let hMid := ratEndProdBounds b ha1 ha2
  let h1 := ratEndProdBounds a₁ hb1 hb2
  let h2 := ratEndProdBounds a₂ hb1 hb2
  let m1L := ratMin (a₁ *ᵣ b₁) (a₁ *ᵣ b₂)
  let m2L := ratMin (a₂ *ᵣ b₁) (a₂ *ᵣ b₂)
  let m1U := ratMax (a₁ *ᵣ b₁) (a₁ *ᵣ b₂)
  let m2U := ratMax (a₂ *ᵣ b₁) (a₂ *ᵣ b₂)
  let hLo1 : θ ⊢ₜ (ratCornerMin a₁ a₂ b₁ b₂ ≤ᵣ (a₁ *ᵣ b)) :=
    ratLeTrans (ratMinLeL θ m1L m2L) (ratLeTrans (predCong (ratLeCong
      (ratMinCong (ratMulComm_cong b₁ a₁) (ratMulComm_cong b₂ a₁)) (ratMulComm_cong b a₁)) (andElim1Ctx h1)) (ratLeRefl θ _))
  let hLo2 : θ ⊢ₜ (ratCornerMin a₁ a₂ b₁ b₂ ≤ᵣ (a₂ *ᵣ b)) :=
    ratLeTrans (ratMinLeR θ m1L m2L) (predCong (ratLeCong
      (ratMinCong (ratMulComm_cong b₁ a₂) (ratMulComm_cong b₂ a₂)) (ratMulComm_cong b a₂)) (andElim1Ctx h2))
  let hHi1 : θ ⊢ₜ ((a₁ *ᵣ b) ≤ᵣ ratCornerMax a₁ a₂ b₁ b₂) :=
    ratLeTrans (predCong (ratLeCong (ratMulComm_cong b a₁)
      (ratMaxCong (ratMulComm_cong b₁ a₁) (ratMulComm_cong b₂ a₁))) (andElim2Ctx h1)) (ratMaxLeL θ m1U m2U)
  let hHi2 : θ ⊢ₜ ((a₂ *ᵣ b) ≤ᵣ ratCornerMax a₁ a₂ b₁ b₂) :=
    ratLeTrans (predCong (ratLeCong (ratMulComm_cong b a₂)
      (ratMaxCong (ratMulComm_cong b₁ a₂) (ratMulComm_cong b₂ a₂))) (andElim2Ctx h2)) (ratMaxLeR θ m1U m2U)
  andIntro (ratLeTrans (ratMinGlb hLo1 hLo2) (andElim1Ctx hMid))
    (ratLeTrans (andElim2Ctx hMid) (ratMaxLub hHi1 hHi2))

private theorem ratCornerBounds_isPure {Γ : Ob} {θ : Pred Γ} {a₁ a a₂ b₁ b b₂ : Γ ⟶ ℚₜ}
    {ha1 : θ ⊢ₜ (a₁ ≤ᵣ a)} {ha2 : θ ⊢ₜ (a ≤ᵣ a₂)}
    {hb1 : θ ⊢ₜ (b₁ ≤ᵣ b)} {hb2 : θ ⊢ₜ (b ≤ᵣ b₂)}
    (h1 : ha1.isPure = Bool.true) (h2 : ha2.isPure = Bool.true)
    (h3 : hb1.isPure = Bool.true) (h4 : hb2.isPure = Bool.true) :
    (ratCornerBounds ha1 ha2 hb1 hb2).isPure = Bool.true := by
  have ⟨_, _, hCC⟩ := @ratCornerOps_isPure
  have _ := @ratEndProdBounds_isPure; have _ := @ratMinSpec_isPure; have _ := @ratMaxSpec_isPure
  have _ := @ratMinGlb_isPure; have _ := @ratMaxLub_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMinCong_isPure; have _ := @ratMaxCong_isPure
  have _ := @rMulComm_cong_isPure; have _ := ratRingOps_isPure
  have _ := ratMul_isPure; have _ := @ratMin_isPure; have _ := @ratMax_isPure; have _ := ratLeOp_isPure
  prove_pure

private def ratAbsBetween {Γ : Ob} {θ : Pred Γ} {a x b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (a ≤ᵣ x)) (hb : θ ⊢ₜ (x ≤ᵣ b)) :
    θ ⊢ₜ (ratAbsT x ≤ᵣ (ratAbsT a +ᵣ ratAbsT b)) :=
  let hBndA := ratAbsBound θ a; let hBndB := ratAbsBound θ b
  let hHi : θ ⊢ₜ (x ≤ᵣ (ratAbsT a +ᵣ ratAbsT b)) :=
    ratLeTrans (ratLeTrans hb (andElim1Ctx hBndB))
      (predCong (ratLeCong (ratAddComm_cong ratZeroT (ratAbsT b) ⟫ ratAddZeroR_cong (ratAbsT b)) (Protop.Proof.refl _))
        (ratAddLeMono (ratAbsNonneg θ a) (ratLeRefl θ (ratAbsT b))))
  let hLo : θ ⊢ₜ (ratNegT x ≤ᵣ (ratAbsT a +ᵣ ratAbsT b)) :=
    ratLeTrans (ratLeTrans (iffValidFwd (ratNegLeIff a x) ha) (andElim2Ctx hBndA))
      (predCong (ratLeCong (ratAddZeroR_cong (ratAbsT a)) (Protop.Proof.refl _))
        (ratAddLeMono (ratLeRefl θ (ratAbsT a)) (ratAbsNonneg θ b)))
  iffValidBwd (ratAbsLeIff x (ratAbsT a +ᵣ ratAbsT b)) (andIntro hHi hLo)

private theorem ratAbsBetween_isPure {Γ : Ob} {θ : Pred Γ} {a x b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (a ≤ᵣ x)} {hb : θ ⊢ₜ (x ≤ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratAbsBetween ha hb).isPure = Bool.true := by
  have _ := @ratAbsBound_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratAbsLeIff_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratNegLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddComm_cong_isPure; have _ := @ratPoly2_isPure
  have _ := ratRingOps_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratCornerBoxBound {Γ : Ob} {θ : Pred Γ} {a₁ u a₂ b₁ v b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ (a₁ ≤ᵣ u)) (ha2 : θ ⊢ₜ (u ≤ᵣ a₂))
    (hb1 : θ ⊢ₜ (b₁ ≤ᵣ v)) (hb2 : θ ⊢ₜ (v ≤ᵣ b₂)) :
    θ ⊢ₜ (ratAbsT ((u *ᵣ v) -ᵣ (a₁ *ᵣ b₁)) ≤ᵣ
      (((a₂ -ᵣ a₁) *ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) +ᵣ ((ratAbsT a₁ +ᵣ ratAbsT a₂) *ᵣ (b₂ -ᵣ b₁)))) :=
  let hA12 := ratLeTrans ha1 ha2; let hB12 := ratLeTrans hb1 hb2
  let hAbsU : θ ⊢ₜ (ratAbsT (u -ᵣ a₁) ≤ᵣ (a₂ -ᵣ a₁)) :=
    let h0 := iffValidFwd (ratSubNonnegIff a₁ u) ha1
    let hNeg : θ ⊢ₜ (ratNegT (u -ᵣ a₁) ≤ᵣ (a₂ -ᵣ a₁)) :=
      ratLeTrans (predCong (ratLeCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLeIff ratZeroT (u -ᵣ a₁)) h0))
        (iffValidFwd (ratSubNonnegIff a₁ a₂) hA12)
    let hPos := ratAddLeMonoL ha2 (ratNegT a₁)
    iffValidBwd (ratAbsLeIff (u -ᵣ a₁) (a₂ -ᵣ a₁)) (andIntro hPos hNeg)
  let hAbsV : θ ⊢ₜ (ratAbsT (v -ᵣ b₁) ≤ᵣ (b₂ -ᵣ b₁)) :=
    let h0 := iffValidFwd (ratSubNonnegIff b₁ v) hb1
    let hNeg : θ ⊢ₜ (ratNegT (v -ᵣ b₁) ≤ᵣ (b₂ -ᵣ b₁)) :=
      ratLeTrans (predCong (ratLeCong (Protop.Proof.refl _) ratNegZero_cong) (iffValidFwd (ratNegLeIff ratZeroT (v -ᵣ b₁)) h0))
        (iffValidFwd (ratSubNonnegIff b₁ b₂) hB12)
    let hPos := ratAddLeMonoL hb2 (ratNegT b₁)
    iffValidBwd (ratAbsLeIff (v -ᵣ b₁) (b₂ -ᵣ b₁)) (andIntro hPos hNeg)
  let hAbsVBound := ratAbsBetween hb1 hb2
  let hAbsA1Bound := ratAbsBetween (ratLeRefl θ a₁) hA12
  let pProd : ((u *ᵣ v) -ᵣ (a₁ *ᵣ b₁)) ≅ (((u -ᵣ a₁) *ᵣ v) +ᵣ (a₁ *ᵣ (v -ᵣ b₁))) :=
    ratPoly4 a₁ u b₁ v
      (.sub (.mul (.atom 1) (.atom 3)) (.mul (.atom 0) (.atom 2)))
      (.add (.mul (.sub (.atom 1) (.atom 0)) (.atom 3)) (.mul (.atom 0) (.sub (.atom 3) (.atom 2)))) rfl
  let hTri := predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pProd)) (Protop.Proof.refl _))
    (ratAbsAddLe θ ((u -ᵣ a₁) *ᵣ v) (a₁ *ᵣ (v -ᵣ b₁)))
  let eqAbsSum : (ratAbsT ((u -ᵣ a₁) *ᵣ v) +ᵣ ratAbsT (a₁ *ᵣ (v -ᵣ b₁))) ≅
      ((ratAbsT (u -ᵣ a₁) *ᵣ ratAbsT v) +ᵣ (ratAbsT a₁ *ᵣ ratAbsT (v -ᵣ b₁))) :=
    binCong ratAdd (ratAbsMul_cong (u -ᵣ a₁) v) (ratAbsMul_cong a₁ (v -ᵣ b₁))
  let hM1 := ratMulLeMono hAbsU hAbsVBound (ratAbsNonneg θ v) (iffValidFwd (ratSubNonnegIff a₁ a₂) hA12)
  let hAdd0 : θ ⊢ₜ (ratZeroT ≤ᵣ (ratAbsT a₁ +ᵣ ratAbsT a₂)) :=
    predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ a₁) (ratAbsNonneg θ a₂))
  let hM2 := ratMulLeMono hAbsA1Bound hAbsV (ratAbsNonneg θ (v -ᵣ b₁)) hAdd0
  ratLeTrans hTri (ratLeTrans (predCong (ratLeCong (Protop.Proof.sym eqAbsSum) (Protop.Proof.refl _)) (ratLeRefl θ _))
    (ratAddLeMono hM1 hM2))

private theorem ratCornerBoxBound_isPure {Γ : Ob} {θ : Pred Γ} {a₁ u a₂ b₁ v b₂ : Γ ⟶ ℚₜ}
    {ha1 : θ ⊢ₜ (a₁ ≤ᵣ u)} {ha2 : θ ⊢ₜ (u ≤ᵣ a₂)}
    {hb1 : θ ⊢ₜ (b₁ ≤ᵣ v)} {hb2 : θ ⊢ₜ (v ≤ᵣ b₂)}
    (h1 : ha1.isPure = Bool.true) (h2 : ha2.isPure = Bool.true)
    (h3 : hb1.isPure = Bool.true) (h4 : hb2.isPure = Bool.true) :
    (ratCornerBoxBound ha1 ha2 hb1 hb2).isPure = Bool.true := by
  have _ := @ratAbsBetween_isPure; have _ := @ratSubNonnegIff_isPure; have _ := @ratNegLeIff_isPure
  have _ := @rNegZero_cong_isPure; have _ := @ratAbsLeIff_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratPoly4_isPure; have _ := @ratAbsAddLe_isPure
  have _ := @ratAbsMul_cong_isPure; have _ := @ratMulLeMono_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeRefl_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := ratRingOps_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def ratCornerSpread {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (a₁ ≤ᵣ a₂)) (hb : θ ⊢ₜ (b₁ ≤ᵣ b₂)) :
    θ ⊢ₜ ((ratCornerMax a₁ a₂ b₁ b₂ -ᵣ ratCornerMin a₁ a₂ b₁ b₂) ≤ᵣ
      ((((a₂ -ᵣ a₁) *ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) +ᵣ ((ratAbsT a₁ +ᵣ ratAbsT a₂) *ᵣ (b₂ -ᵣ b₁))) +ᵣ
       (((a₂ -ᵣ a₁) *ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) +ᵣ ((ratAbsT a₁ +ᵣ ratAbsT a₂) *ᵣ (b₂ -ᵣ b₁))))) :=
  let B := ((a₂ -ᵣ a₁) *ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) +ᵣ ((ratAbsT a₁ +ᵣ ratAbsT a₂) *ᵣ (b₂ -ᵣ b₁))
  let c0 := a₁ *ᵣ b₁
  let h11 := iffValidFwd (ratAbsSubLeIff (a₁ *ᵣ b₁) c0 B) (ratCornerBoxBound (ratLeRefl θ a₁) ha (ratLeRefl θ b₁) hb)
  let h12 := iffValidFwd (ratAbsSubLeIff (a₁ *ᵣ b₂) c0 B) (ratCornerBoxBound (ratLeRefl θ a₁) ha hb (ratLeRefl θ b₂))
  let h21 := iffValidFwd (ratAbsSubLeIff (a₂ *ᵣ b₁) c0 B) (ratCornerBoxBound ha (ratLeRefl θ a₂) (ratLeRefl θ b₁) hb)
  let h22 := iffValidFwd (ratAbsSubLeIff (a₂ *ᵣ b₂) c0 B) (ratCornerBoxBound ha (ratLeRefl θ a₂) hb (ratLeRefl θ b₂))
  let toLo {x : Γ ⟶ ℚₜ} (h : θ ⊢ₜ (c0 ≤ᵣ (x +ᵣ B))) : θ ⊢ₜ ((c0 -ᵣ B) ≤ᵣ x) :=
    predCong (ratLeCong (Protop.Proof.refl _) (ratPoly2 x B (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLeMonoL h (ratNegT B))
  let hMaxLe : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ ≤ᵣ (c0 +ᵣ B)) :=
    ratMaxLub (ratMaxLub (andElim1Ctx h11) (andElim1Ctx h12)) (ratMaxLub (andElim1Ctx h21) (andElim1Ctx h22))
  let hLeMin : θ ⊢ₜ ((c0 -ᵣ B) ≤ᵣ ratCornerMin a₁ a₂ b₁ b₂) :=
    ratMinGlb (ratMinGlb (toLo (andElim2Ctx h11)) (toLo (andElim2Ctx h12)))
      (ratMinGlb (toLo (andElim2Ctx h21)) (toLo (andElim2Ctx h22)))
  let hNegMin := iffValidFwd (ratNegLeIff (c0 -ᵣ B) (ratCornerMin a₁ a₂ b₁ b₂)) hLeMin
  let pDiff : ((c0 +ᵣ B) +ᵣ ratNegT (c0 -ᵣ B)) ≅ (B +ᵣ B) :=
    ratPoly2 c0 B (.add (.add (.atom 0) (.atom 1)) (.neg (.sub (.atom 0) (.atom 1)))) (.add (.atom 1) (.atom 1)) rfl
  predCong (ratLeCong (Protop.Proof.refl _) pDiff) (ratAddLeMono hMaxLe hNegMin)

private theorem ratCornerSpread_isPure {Γ : Ob} {θ : Pred Γ} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (a₁ ≤ᵣ a₂)} {hb : θ ⊢ₜ (b₁ ≤ᵣ b₂)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratCornerSpread ha hb).isPure = Bool.true := by
  have _ := @ratCornerBoxBound_isPure; have _ := @ratAbsSubLeIff_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratMaxLub_isPure; have _ := @ratMinGlb_isPure
  have _ := @ratNegLeIff_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratPoly2_isPure; have _ := @iffValidFwd_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @ratMax_isPure; have _ := @ratMin_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := ratLeOp_isPure
  prove_pure

private abbrev Q4 := (ℚₜ ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)
private def q4A1 {Γ : Ob} : (Γ ×ₜ Q4) ⟶ ℚₜ := Mor.fst ∘ (Mor.fst ∘ Mor.snd)
private def q4A2 {Γ : Ob} : (Γ ×ₜ Q4) ⟶ ℚₜ := Mor.snd ∘ (Mor.fst ∘ Mor.snd)
private def q4B1 {Γ : Ob} : (Γ ×ₜ Q4) ⟶ ℚₜ := Mor.fst ∘ (Mor.snd ∘ Mor.snd)
private def q4B2 {Γ : Ob} : (Γ ×ₜ Q4) ⟶ ℚₜ := Mor.snd ∘ (Mor.snd ∘ Mor.snd)

private def mulCutLBody {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ Q4) :=
  cutL (x ∘ Mor.fst) q4A1 ∧ₜ cutU (x ∘ Mor.fst) q4A2 ∧ₜ
  cutL (y ∘ Mor.fst) q4B1 ∧ₜ cutU (y ∘ Mor.fst) q4B2 ∧ₜ
  ((q ∘ Mor.fst) <ᵣ ratCornerMin q4A1 q4A2 q4B1 q4B2)

private def mulCutUBody {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ Q4) :=
  cutL (x ∘ Mor.fst) q4A1 ∧ₜ cutU (x ∘ Mor.fst) q4A2 ∧ₜ
  cutL (y ∘ Mor.fst) q4B1 ∧ₜ cutU (y ∘ Mor.fst) q4B2 ∧ₜ
  (ratCornerMax q4A1 q4A2 q4B1 q4B2 <ᵣ (r ∘ Mor.fst))

private def mulCutL : Pred ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := Q4) (mulCutLBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

private def mulCutU : Pred ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := Q4) (mulCutUBody (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) Mor.snd))
  (existsₜ_shape _)

private def mulCutLSubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    (mulCutL ∘ Mor.pair (Mor.pair x y) q) ≅ existsₜ (mulCutLBody x y q) :=
  let σ := Mor.pair (Mor.pair x y) q
  let m := σ ×ₘ (Mor.id (X := Q4))
  let eqFst : (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqX : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (x ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair1 x y) Mor.fst
  let eqY : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (y ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ q) ⟫ Protop.Proof.pair2 x y) Mor.fst
  let eqQ : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (q ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ q) Mor.fst
  let eqSnd : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqP1 := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqP2 := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  let eqA1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst eqP1
  let eqA2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd eqP1
  let eqB1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst eqP2
  let eqB2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd eqP2
  existsSubst σ _ ⟫ existsCong
    (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqX eqA1)
      (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqX eqA2)
        (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqY eqB1)
          (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqY eqB2)
            (ratLtSubst m _ _ ⟫ ratLtCong eqQ (ratCornerMinSubst m _ _ _ _ ⟫ ratCornerMinCong eqA1 eqA2 eqB1 eqB2))))))

private def mulCutUSubst {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    (mulCutU ∘ Mor.pair (Mor.pair x y) r) ≅ existsₜ (mulCutUBody x y r) :=
  let σ := Mor.pair (Mor.pair x y) r
  let m := σ ×ₘ (Mor.id (X := Q4))
  let eqFst : (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqX : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (x ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair1 x y) Mor.fst
  let eqY : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ m) ≅ (y ∘ Mor.fst) :=
    Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst m ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ r) ⟫ Protop.Proof.pair2 x y) Mor.fst
  let eqR : ((Mor.snd ∘ Mor.fst) ∘ m) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 _ r) Mor.fst
  let eqSnd : (Mor.snd ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqP1 := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
  let eqP2 := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
  let eqA1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst eqP1
  let eqA2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd eqP1
  let eqB1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst eqP2
  let eqB2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd eqP2
  existsSubst σ _ ⟫ existsCong
    (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqX eqA1)
      (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqX eqA2)
        (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqY eqB1)
          (andSubst m _ _ ⟫ andCong (cutUSubst m _ _ ⟫ cutUCong eqY eqB2)
            (ratLtSubst m _ _ ⟫ ratLtCong (ratCornerMaxSubst m _ _ _ _ ⟫ ratCornerMaxCong eqA1 eqA2 eqB1 eqB2) eqR)))))

private def mulCutLBodyIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ cutL x a₁) (ha2 : θ ⊢ₜ cutU x a₂)
    (hb1 : θ ⊢ₜ cutL y b₁) (hb2 : θ ⊢ₜ cutU y b₂)
    (hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)) :
    θ ⊢ₜ existsₜ (mulCutLBody x y q) :=
  let wit := Mor.pair (Mor.pair a₁ a₂) (Mor.pair b₁ b₂)
  let σ := Mor.pair (Mor.id (X := Γ)) wit
  let eqFstX := Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x
  let eqFstY := Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y
  let eqFstQ := Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q
  let eqP1 := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _
  let eqP2 := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _
  let eqA1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst eqP1 ⟫ Protop.Proof.pair1 a₁ a₂
  let eqA2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd eqP1 ⟫ Protop.Proof.pair2 a₁ a₂
  let eqB1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst eqP2 ⟫ Protop.Proof.pair1 b₁ b₂
  let eqB2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd eqP2 ⟫ Protop.Proof.pair2 b₁ b₂
  let eqSub : (mulCutLBody x y q ∘ σ) ≅
      (cutL x a₁ ∧ₜ cutU x a₂ ∧ₜ cutL y b₁ ∧ₜ cutU y b₂ ∧ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)) :=
    andSubst σ _ _ ⟫ andCong (cutLSubst σ _ _ ⟫ cutLCong eqFstX eqA1)
      (andSubst σ _ _ ⟫ andCong (cutUSubst σ _ _ ⟫ cutUCong eqFstX eqA2)
        (andSubst σ _ _ ⟫ andCong (cutLSubst σ _ _ ⟫ cutLCong eqFstY eqB1)
          (andSubst σ _ _ ⟫ andCong (cutUSubst σ _ _ ⟫ cutUCong eqFstY eqB2)
            (ratLtSubst σ _ _ ⟫ ratLtCong eqFstQ (ratCornerMinSubst σ _ _ _ _ ⟫ ratCornerMinCong eqA1 eqA2 eqB1 eqB2)))))
  existsIntroCtx wit (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub)
    (andIntro ha1 (andIntro ha2 (andIntro hb1 (andIntro hb2 hlt)))))

private def mulCutUBodyIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ cutL x a₁) (ha2 : θ ⊢ₜ cutU x a₂)
    (hb1 : θ ⊢ₜ cutL y b₁) (hb2 : θ ⊢ₜ cutU y b₂)
    (hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)) :
    θ ⊢ₜ existsₜ (mulCutUBody x y r) :=
  let wit := Mor.pair (Mor.pair a₁ a₂) (Mor.pair b₁ b₂)
  let σ := Mor.pair (Mor.id (X := Γ)) wit
  let eqFstX := Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x
  let eqFstY := Protop.Proof.ass y Mor.fst σ ⟫ Proof.compCongR y (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId y
  let eqFstR := Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r
  let eqP1 := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _
  let eqP2 := Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 _ _
  let eqA1 := Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst eqP1 ⟫ Protop.Proof.pair1 a₁ a₂
  let eqA2 := Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd eqP1 ⟫ Protop.Proof.pair2 a₁ a₂
  let eqB1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst eqP2 ⟫ Protop.Proof.pair1 b₁ b₂
  let eqB2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd eqP2 ⟫ Protop.Proof.pair2 b₁ b₂
  let eqSub : (mulCutUBody x y r ∘ σ) ≅
      (cutL x a₁ ∧ₜ cutU x a₂ ∧ₜ cutL y b₁ ∧ₜ cutU y b₂ ∧ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)) :=
    andSubst σ _ _ ⟫ andCong (cutLSubst σ _ _ ⟫ cutLCong eqFstX eqA1)
      (andSubst σ _ _ ⟫ andCong (cutUSubst σ _ _ ⟫ cutUCong eqFstX eqA2)
        (andSubst σ _ _ ⟫ andCong (cutLSubst σ _ _ ⟫ cutLCong eqFstY eqB1)
          (andSubst σ _ _ ⟫ andCong (cutUSubst σ _ _ ⟫ cutUCong eqFstY eqB2)
            (ratLtSubst σ _ _ ⟫ ratLtCong (ratCornerMaxSubst σ _ _ _ _ ⟫ ratCornerMaxCong eqA1 eqA2 eqB1 eqB2) eqFstR))))
  existsIntroCtx wit (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqSub)
    (andIntro ha1 (andIntro ha2 (andIntro hb1 (andIntro hb2 hlt)))))

private theorem mulCutHelpers_isPure :
    (mulCutL.isPure = Bool.true) ∧ (mulCutU.isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ},
      x.isPure = Bool.true → y.isPure = Bool.true → q.isPure = Bool.true →
      Mor.isPure (mulCutLBody x y q) = Bool.true ∧ Mor.isPure (mulCutUBody x y q) = Bool.true ∧
      (mulCutLSubst x y q).isPure = Bool.true ∧ (mulCutUSubst x y q).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
      {ha1 : θ ⊢ₜ cutL x a₁} {ha2 : θ ⊢ₜ cutU x a₂} {hb1 : θ ⊢ₜ cutL y b₁} {hb2 : θ ⊢ₜ cutU y b₂}
      {hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)},
      Proof.isPure ha1 = Bool.true → Proof.isPure ha2 = Bool.true →
      Proof.isPure hb1 = Bool.true → Proof.isPure hb2 = Bool.true → Proof.isPure hlt = Bool.true →
      Proof.isPure (mulCutLBodyIntro ha1 ha2 hb1 hb2 hlt) = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
      {ha1 : θ ⊢ₜ cutL x a₁} {ha2 : θ ⊢ₜ cutU x a₂} {hb1 : θ ⊢ₜ cutL y b₁} {hb2 : θ ⊢ₜ cutU y b₂}
      {hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)},
      Proof.isPure ha1 = Bool.true → Proof.isPure ha2 = Bool.true →
      Proof.isPure hb1 = Bool.true → Proof.isPure hb2 = Bool.true → Proof.isPure hlt = Bool.true →
      Proof.isPure (mulCutUBodyIntro ha1 ha2 hb1 hb2 hlt) = Bool.true) := by
  have ⟨hCO, hCS, hCC⟩ := @ratCornerOps_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratMin_isPure; have _ := @ratMax_isPure; have _ := ratMul_isPure
  have _ := ratLtOp_isPure; have _ := realDInc_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  refine ⟨by prove_pure, by prove_pure, ?_, ?_, ?_⟩
  · intro Γ x y q hx hy hq; exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩
  · intro Γ θ x y q a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hlt h1 h2 h3 h4 h5; prove_pure
  · intro Γ θ x y r a₁ a₂ b₁ b₂ ha1 ha2 hb1 hb2 hlt h1 h2 h3 h4 h5; prove_pure

private def mulInhL : Valid (existsₜ mulCutL) := Protop.Proof.delayFalse (fun () =>
  let hEx1 := realDInhabitedL (tt (Γ := ℝ_D ×ₜ ℝ_D)) Mor.fst
  let C1 := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ cutL (Mor.fst ∘ Mor.fst) Mor.snd
  let a₁ := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.fst ∘ Mor.fst; let y₁ := Mor.snd ∘ (Mor.fst (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ))
  let hA1_1 : C1 ⊢ₜ cutL x₁ a₁ := andElim2 _ _
  let hEx2 := realDInhabitedU C1 x₁
  let C2 := (C1 ∘ Mor.fst) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd
  let a₂ := Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₂ := x₁ ∘ Mor.fst; let y₂ := y₁ ∘ Mor.fst; let a₁₂ := a₁ ∘ Mor.fst
  let hA1_2 : C2 ⊢ₜ cutL x₂ a₁₂ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x₁ a₁) (entailsSubst Mor.fst hA1_1))
  let hA2_2 : C2 ⊢ₜ cutU x₂ a₂ := andElim2 _ _
  let hEx3 := realDInhabitedL C2 y₂
  let C3 := (C2 ∘ Mor.fst) ∧ₜ cutL (y₂ ∘ Mor.fst) Mor.snd
  let b₁ := Mor.snd (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₃ := x₂ ∘ Mor.fst; let y₃ := y₂ ∘ Mor.fst; let a₁₃ := a₁₂ ∘ Mor.fst; let a₂₃ := a₂ ∘ Mor.fst
  let hA1_3 : C3 ⊢ₜ cutL x₃ a₁₃ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutLSubst Mor.fst x₂ a₁₂) (entailsSubst Mor.fst hA1_2))
  let hA2_3 : C3 ⊢ₜ cutU x₃ a₂₃ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutUSubst Mor.fst x₂ a₂) (entailsSubst Mor.fst hA2_2))
  let hB1_3 : C3 ⊢ₜ cutL y₃ b₁ := andElim2 _ _
  let hEx4 := realDInhabitedU C3 y₃
  let C4 := (C3 ∘ Mor.fst) ∧ₜ cutU (y₃ ∘ Mor.fst) Mor.snd
  let b₂ := Mor.snd (X := (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₄ := x₃ ∘ Mor.fst; let y₄ := y₃ ∘ Mor.fst
  let a₁₄ := a₁₃ ∘ Mor.fst; let a₂₄ := a₂₃ ∘ Mor.fst; let b₁₄ := b₁ ∘ Mor.fst
  let qMin := ratCornerMin a₁₄ a₂₄ b₁₄ b₂
  let qEps := ratPow2InvT (Γ := ((((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) (natNumT 6)
  let w := qMin -ᵣ qEps
  let hA1 : C4 ⊢ₜ cutL x₄ a₁₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst x₃ a₁₃) (entailsSubst Mor.fst hA1_3))
  let hA2 : C4 ⊢ₜ cutU x₄ a₂₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutUSubst Mor.fst x₃ a₂₃) (entailsSubst Mor.fst hA2_3))
  let hB1 : C4 ⊢ₜ cutL y₄ b₁₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst y₃ b₁) (entailsSubst Mor.fst hB1_3))
  let hB2 : C4 ⊢ₜ cutU y₄ b₂ := andElim2 _ _
  let hWLt : C4 ⊢ₜ (w <ᵣ qMin) :=
    predCong (ratLtCong (ratAddZeroR_cong w) (ratPoly2 qMin qEps (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoR w (ratPow2InvPos C4 (natNumT 6)))
  let fst4 := ((Mor.fst (Y := ℚₜ) ∘ Mor.fst (Y := ℚₜ)) ∘ Mor.fst (Y := ℚₜ)) ∘ Mor.fst (Y := ℚₜ)
  let σ := Mor.pair (Mor.id (X := ((((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
  let M := (fst4 ×ₘ Mor.id (X := ℚₜ)) ∘ σ
  let eqM : M ≅ Mor.pair fst4 w := Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
  let eqFstX4 : (Mor.fst ∘ fst4) ≅ x₄ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)) Mor.fst) Mor.fst
  let eqFstY4 : (Mor.snd ∘ fst4) ≅ y₄ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)) Mor.fst) Mor.fst
  let eqSub : ((mulCutL ∘ (fst4 ×ₘ Mor.id)) ∘ σ) ≅ existsₜ (mulCutLBody x₄ y₄ w) :=
    Protop.Proof.ass mulCutL _ σ ⟫ Proof.compCongR mulCutL (eqM ⟫
      Protop.Proof.pairCong (pairEtaComp fst4 ⟫ Protop.Proof.pairCong eqFstX4 eqFstY4) (Protop.Proof.refl w)) ⟫
    mulCutLSubst x₄ y₄ w
  let hBody : C4 ⊢ₜ ((existsₜ mulCutL) ∘ fst4) :=
    entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym (existsSubst fst4 mulCutL))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym eqSub) (mulCutLBodyIntro hA1 hA2 hB1 hB2 hWLt)))
  let h3 := existsElimCtx hEx4 (entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutL) _ Mor.fst)) hBody)
  let h2 := existsElimCtx hEx3 (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutL) _ Mor.fst)) h3)
  let h1 := existsElimCtx hEx2 (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutL) _ Mor.fst)) h2)
  validOfTtEntails (existsElimCtx hEx1 h1))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def mulInhU : Valid (existsₜ mulCutU) := Protop.Proof.delayFalse (fun () =>
  let hEx1 := realDInhabitedL (tt (Γ := ℝ_D ×ₜ ℝ_D)) Mor.fst
  let C1 := (tt (Γ := ℝ_D ×ₜ ℝ_D) ∘ Mor.fst) ∧ₜ cutL (Mor.fst ∘ Mor.fst) Mor.snd
  let a₁ := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x₁ : (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ ⟶ ℝ_D := Mor.fst ∘ Mor.fst; let y₁ := Mor.snd ∘ (Mor.fst (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ))
  let hA1_1 : C1 ⊢ₜ cutL x₁ a₁ := andElim2 _ _
  let hEx2 := realDInhabitedU C1 x₁
  let C2 := (C1 ∘ Mor.fst) ∧ₜ cutU (x₁ ∘ Mor.fst) Mor.snd
  let a₂ := Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₂ := x₁ ∘ Mor.fst; let y₂ := y₁ ∘ Mor.fst; let a₁₂ := a₁ ∘ Mor.fst
  let hA1_2 : C2 ⊢ₜ cutL x₂ a₁₂ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x₁ a₁) (entailsSubst Mor.fst hA1_1))
  let hA2_2 : C2 ⊢ₜ cutU x₂ a₂ := andElim2 _ _
  let hEx3 := realDInhabitedL C2 y₂
  let C3 := (C2 ∘ Mor.fst) ∧ₜ cutL (y₂ ∘ Mor.fst) Mor.snd
  let b₁ := Mor.snd (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₃ := x₂ ∘ Mor.fst; let y₃ := y₂ ∘ Mor.fst; let a₁₃ := a₁₂ ∘ Mor.fst; let a₂₃ := a₂ ∘ Mor.fst
  let hA1_3 : C3 ⊢ₜ cutL x₃ a₁₃ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutLSubst Mor.fst x₂ a₁₂) (entailsSubst Mor.fst hA1_2))
  let hA2_3 : C3 ⊢ₜ cutU x₃ a₂₃ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutUSubst Mor.fst x₂ a₂) (entailsSubst Mor.fst hA2_2))
  let hB1_3 : C3 ⊢ₜ cutL y₃ b₁ := andElim2 _ _
  let hEx4 := realDInhabitedU C3 y₃
  let C4 := (C3 ∘ Mor.fst) ∧ₜ cutU (y₃ ∘ Mor.fst) Mor.snd
  let b₂ := Mor.snd (X := (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) (Y := ℚₜ)
  let x₄ := x₃ ∘ Mor.fst; let y₄ := y₃ ∘ Mor.fst
  let a₁₄ := a₁₃ ∘ Mor.fst; let a₂₄ := a₂₃ ∘ Mor.fst; let b₁₄ := b₁ ∘ Mor.fst
  let qMax := ratCornerMax a₁₄ a₂₄ b₁₄ b₂
  let qEps := ratPow2InvT (Γ := ((((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) (natNumT 6)
  let w := qMax +ᵣ qEps
  let hA1 : C4 ⊢ₜ cutL x₄ a₁₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst x₃ a₁₃) (entailsSubst Mor.fst hA1_3))
  let hA2 : C4 ⊢ₜ cutU x₄ a₂₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutUSubst Mor.fst x₃ a₂₃) (entailsSubst Mor.fst hA2_3))
  let hB1 : C4 ⊢ₜ cutL y₄ b₁₄ :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst y₃ b₁) (entailsSubst Mor.fst hB1_3))
  let hB2 : C4 ⊢ₜ cutU y₄ b₂ := andElim2 _ _
  let hLtW : C4 ⊢ₜ (qMax <ᵣ w) :=
    predCong (ratLtCong (ratAddZeroR_cong qMax) (Protop.Proof.refl w)) (ratAddLtMonoR qMax (ratPow2InvPos C4 (natNumT 6)))
  let fst4 := ((Mor.fst (Y := ℚₜ) ∘ Mor.fst (Y := ℚₜ)) ∘ Mor.fst (Y := ℚₜ)) ∘ Mor.fst (Y := ℚₜ)
  let σ := Mor.pair (Mor.id (X := ((((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ) ×ₜ ℚₜ)) w
  let M := (fst4 ×ₘ Mor.id (X := ℚₜ)) ∘ σ
  let eqM : M ≅ Mor.pair fst4 w := Proof.prodMapPair _ Mor.id Mor.id w ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId w)
  let eqFstX4 : (Mor.fst ∘ fst4) ≅ x₄ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.fst Mor.fst Mor.fst)) Mor.fst) Mor.fst
  let eqFstY4 : (Mor.snd ∘ fst4) ≅ y₄ :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd ((Mor.fst ∘ Mor.fst) ∘ Mor.fst) Mor.fst) ⟫
    Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst) Mor.fst) ⟫
      Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)) Mor.fst) Mor.fst
  let eqSub : ((mulCutU ∘ (fst4 ×ₘ Mor.id)) ∘ σ) ≅ existsₜ (mulCutUBody x₄ y₄ w) :=
    Protop.Proof.ass mulCutU _ σ ⟫ Proof.compCongR mulCutU (eqM ⟫
      Protop.Proof.pairCong (pairEtaComp fst4 ⟫ Protop.Proof.pairCong eqFstX4 eqFstY4) (Protop.Proof.refl w)) ⟫
    mulCutUSubst x₄ y₄ w
  let hBody : C4 ⊢ₜ ((existsₜ mulCutU) ∘ fst4) :=
    entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym (existsSubst fst4 mulCutU))
      (existsIntroCtx w (entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym eqSub) (mulCutUBodyIntro hA1 hA2 hB1 hB2 hLtW)))
  let h3 := existsElimCtx hEx4 (entailsCong (Protop.Proof.refl C4) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutU) _ Mor.fst)) hBody)
  let h2 := existsElimCtx hEx3 (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutU) _ Mor.fst)) h3)
  let h1 := existsElimCtx hEx2 (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (existsₜ mulCutU) _ Mor.fst)) h2)
  validOfTtEntails (existsElimCtx hEx1 h1))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def mulRoundL : Valid (forallₜ (mulCutL ⇔ₜ
    existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let p : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst; let q := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x := Mor.fst ∘ p; let y := Mor.snd ∘ p
  let m := Mor.pair (p ∘ Mor.fst) (Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let hFwd : mulCutL ⊢ₜ existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m)) :=
    existsElimCtx (entailsRefl mulCutL)
      (let C := (mulCutL ∘ Mor.fst) ∧ₜ mulCutLBody x y q
       let a₁ := q4A1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ); let a₂ := q4A2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ)
       let b₁ := q4B1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ); let b₂ := q4B2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ)
       let q1 := q ∘ Mor.fst
       let hLt := andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
       let s := ratMid q1 (ratCornerMin a₁ a₂ b₁ b₂)
       let hs := ratMidSpec hLt
       let hL := mulCutLBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
         (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
         (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))) (andElim2Ctx hs)
       let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ Q4)) s
       let M := (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst s :=
         Proof.prodMapPair _ Mor.id Mor.id s ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId s)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair (x ∘ Mor.fst) (y ∘ Mor.fst)) s :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst s) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass p Mor.fst _ ⟫ Proof.compCongR p (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : ((((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m)) ∘ ((Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ×ₘ Mor.id (X := ℚₜ)) ∘ σ)) ≅
           ((q1 <ᵣ s) ∧ₜ existsₜ (mulCutLBody (x ∘ Mor.fst) (y ∘ Mor.fst) s)) :=
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Protop.Proof.ass q Mor.fst M ⟫ Proof.compCongR q (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _))
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _))
           (Protop.Proof.ass mulCutL m M ⟫ Proof.compCongR mulCutL eqMM ⟫ mulCutLSubst (x ∘ Mor.fst) (y ∘ Mor.fst) s)
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx s (entailsCong (Protop.Proof.refl C)
           (Protop.Proof.sym (Protop.Proof.ass (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m)) _ σ ⟫ eqSub))
           (andIntro (andElim1Ctx hs) hL))))
  let hBwd : existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m)) ⊢ₜ mulCutL :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m)) ∘ Mor.fst) ∧ₜ
          (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (mulCutL ∘ m))
       let s : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let x1 := x ∘ Mor.fst; let y1 := y ∘ Mor.fst; let q1 := q ∘ Mor.fst
       let eqMIn : m ≅ Mor.pair (Mor.pair x1 y1) s :=
         Protop.Proof.pairCong (pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst))) (Protop.Proof.refl s)
       let hEx2 := entailsCong (Protop.Proof.refl C) (Proof.compCongR mulCutL eqMIn ⟫ mulCutLSubst x1 y1 s) (andElim2Ctx (andElim2 _ _))
       existsElimCtx hEx2
         (let C2 := (C ∘ Mor.fst) ∧ₜ mulCutLBody x1 y1 s
          let hQltS : C2 ⊢ₜ ((q1 ∘ Mor.fst) <ᵣ (s ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (ratLtSubst Mor.fst q1 s) (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
          let hQltM := ratLtTrans hQltS (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))
          let hRes := mulCutLBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
            (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
            (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))) hQltM
          let eqOut : (mulCutL ∘ (Mor.fst ∘ Mor.fst)) ≅ existsₜ (mulCutLBody (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (q1 ∘ Mor.fst)) :=
            Proof.compCongR mulCutL (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
              Protop.Proof.pairCong (pairEtaComp (p ∘ (Mor.fst ∘ Mor.fst)) ⟫ Protop.Proof.pairCong
                (Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.fst p (Mor.fst ∘ Mor.fst)))
                (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.snd p (Mor.fst ∘ Mor.fst))))
                (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))) ⟫
            mulCutLSubst (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (q1 ∘ Mor.fst)
          entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass mulCutL Mor.fst Mor.fst ⟫ eqOut)) hRes))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def mulRoundU : Valid (forallₜ (mulCutU ⇔ₜ
    existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (mulCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let p : ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst; let r := Mor.snd (X := ℝ_D ×ₜ ℝ_D) (Y := ℚₜ)
  let x := Mor.fst ∘ p; let y := Mor.snd ∘ p
  let m := Mor.pair (p ∘ Mor.fst) (Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := ℚₜ))
  let hFwd : mulCutU ⊢ₜ existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m)) :=
    existsElimCtx (entailsRefl mulCutU)
      (let C := (mulCutU ∘ Mor.fst) ∧ₜ mulCutUBody x y r
       let a₁ := q4A1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ); let a₂ := q4A2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ)
       let b₁ := q4B1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ); let b₂ := q4B2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ)
       let r1 := r ∘ Mor.fst
       let hLt := andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
       let s := ratMid (ratCornerMax a₁ a₂ b₁ b₂) r1
       let hs := ratMidSpec hLt
       let hU := mulCutUBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
         (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
         (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))) (andElim1Ctx hs)
       let σ := Mor.pair (Mor.id (X := ((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ Q4)) s
       let M := (Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ×ₘ Mor.id (X := ℚₜ)) ∘ σ
       let eqM : M ≅ Mor.pair Mor.fst s :=
         Proof.prodMapPair _ Mor.id Mor.id s ⟫ Protop.Proof.pairCong (Protop.Proof.rightId _) (Protop.Proof.leftId s)
       let eqMM : (m ∘ M) ≅ Mor.pair (Mor.pair (x ∘ Mor.fst) (y ∘ Mor.fst)) s :=
         Proof.compCongR m eqM ⟫ Protop.Proof.pairComp (p ∘ Mor.fst) Mor.snd (Mor.pair Mor.fst s) ⟫
         Protop.Proof.pairCong (Protop.Proof.ass p Mor.fst _ ⟫ Proof.compCongR p (Protop.Proof.pair1 _ _) ⟫
           pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst)))
           (Protop.Proof.pair2 _ _)
       let eqSub : (((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m)) ∘ ((Mor.fst (X := (ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) (Y := Q4) ×ₘ Mor.id (X := ℚₜ)) ∘ σ)) ≅
           ((s <ᵣ r1) ∧ₜ existsₜ (mulCutUBody (x ∘ Mor.fst) (y ∘ Mor.fst) s)) :=
         andSubst M _ _ ⟫ andCong
           (ratLtSubst M _ _ ⟫ ratLtCong
             (Proof.compCongR Mor.snd eqM ⟫ Protop.Proof.pair2 _ _)
             (Protop.Proof.ass r Mor.fst M ⟫ Proof.compCongR r (Proof.compCongR Mor.fst eqM ⟫ Protop.Proof.pair1 _ _)))
           (Protop.Proof.ass mulCutU m M ⟫ Proof.compCongR mulCutU eqMM ⟫ mulCutUSubst (x ∘ Mor.fst) (y ∘ Mor.fst) s)
       entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (existsSubst Mor.fst _))
         (existsIntroCtx s (entailsCong (Protop.Proof.refl C)
           (Protop.Proof.sym (Protop.Proof.ass ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m)) _ σ ⟫ eqSub))
           (andIntro (andElim2Ctx hs) hU))))
  let hBwd : existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m)) ⊢ₜ mulCutU :=
    existsElimCtx (entailsRefl _)
      (let C := (existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m)) ∘ Mor.fst) ∧ₜ
          ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (mulCutU ∘ m))
       let s : (((ℝ_D ×ₜ ℝ_D) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let x1 := x ∘ Mor.fst; let y1 := y ∘ Mor.fst; let r1 := r ∘ Mor.fst
       let eqMIn : m ≅ Mor.pair (Mor.pair x1 y1) s :=
         Protop.Proof.pairCong (pairEtaComp (p ∘ Mor.fst) ⟫ Protop.Proof.pairCong
           (Protop.Proof.sym (Protop.Proof.ass Mor.fst p Mor.fst))
           (Protop.Proof.sym (Protop.Proof.ass Mor.snd p Mor.fst))) (Protop.Proof.refl s)
       let hEx2 := entailsCong (Protop.Proof.refl C) (Proof.compCongR mulCutU eqMIn ⟫ mulCutUSubst x1 y1 s) (andElim2Ctx (andElim2 _ _))
       existsElimCtx hEx2
         (let C2 := (C ∘ Mor.fst) ∧ₜ mulCutUBody x1 y1 s
          let hSltR : C2 ⊢ₜ ((s ∘ Mor.fst) <ᵣ (r1 ∘ Mor.fst)) :=
            entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (ratLtSubst Mor.fst s r1) (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
          let hMLtR := ratLtTrans (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))) hSltR
          let hRes := mulCutUBodyIntro (andElim1Ctx (andElim2 _ _)) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
            (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
            (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))) hMLtR
          let eqOut : (mulCutU ∘ (Mor.fst ∘ Mor.fst)) ≅ existsₜ (mulCutUBody (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (r1 ∘ Mor.fst)) :=
            Proof.compCongR mulCutU (pairEtaComp (Mor.fst ∘ Mor.fst) ⟫
              Protop.Proof.pairCong (pairEtaComp (p ∘ (Mor.fst ∘ Mor.fst)) ⟫ Protop.Proof.pairCong
                (Protop.Proof.sym (Protop.Proof.ass x Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.fst p (Mor.fst ∘ Mor.fst)))
                (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst ⟫ Protop.Proof.ass Mor.snd p (Mor.fst ∘ Mor.fst))))
                (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst))) ⟫
            mulCutUSubst (x1 ∘ Mor.fst) (y1 ∘ Mor.fst) (r1 ∘ Mor.fst)
          entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass mulCutU Mor.fst Mor.fst ⟫ eqOut)) hRes))
  forallIntroValid (iffIntroValid hFwd hBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private def mulOrd : Valid (forallₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((mulCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (mulCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let xy : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst
  let x := Mor.fst ∘ xy; let y := Mor.snd ∘ xy
  let q := Mor.fst ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let ant := (mulCutL ∘ Mor.pair xy q) ∧ₜ (mulCutU ∘ Mor.pair xy r)
  let eqAnt1 : (mulCutL ∘ Mor.pair xy q) ≅ existsₜ (mulCutLBody x y q) :=
    Proof.compCongR mulCutL (Protop.Proof.pairCong (pairEtaComp xy) (Protop.Proof.refl q)) ⟫ mulCutLSubst x y q
  let hEx1 : ant ⊢ₜ existsₜ (mulCutLBody x y q) :=
    entailsCong (Protop.Proof.refl ant) eqAnt1 (andElim1 _ _)
  let hStep : ((ant ∘ Mor.fst) ∧ₜ mulCutLBody x y q) ⊢ₜ ((q <ᵣ r) ∘ Mor.fst) :=
    let C1 := (ant ∘ Mor.fst) ∧ₜ mulCutLBody x y q
    let a₁₁ := q4A1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)); let a₂₁ := q4A2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ))
    let b₁₁ := q4B1 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)); let b₂₁ := q4B2 (Γ := (ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ))
    let x1 := x ∘ Mor.fst (Y := Q4); let y1 := y ∘ Mor.fst (Y := Q4)
    let q1 := q ∘ Mor.fst (Y := Q4); let r1 := r ∘ Mor.fst (Y := Q4)
    let xy1 := xy ∘ Mor.fst (Y := Q4)
    let hEx2 : C1 ⊢ₜ existsₜ (mulCutUBody x1 y1 r1) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (ant ∘ Mor.fst))
        (Protop.Proof.ass mulCutU (Mor.pair xy r) Mor.fst ⟫
         Proof.compCongR mulCutU (Protop.Proof.pairComp xy r Mor.fst ⟫
           Protop.Proof.pairCong (pairEtaComp xy1 ⟫ Protop.Proof.pairCong
             (Protop.Proof.sym (Protop.Proof.ass Mor.fst xy Mor.fst))
             (Protop.Proof.sym (Protop.Proof.ass Mor.snd xy Mor.fst))) (Protop.Proof.refl r1)) ⟫
         mulCutUSubst x1 y1 r1)
        (entailsSubst Mor.fst (andElim2 _ _)))
    existsElimCtx hEx2
      (let C2 := (C1 ∘ Mor.fst) ∧ₜ mulCutUBody x1 y1 r1
       let a₁' := q4A1 (Γ := (((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ×ₜ Q4)); let a₂' := q4A2 (Γ := (((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ×ₜ Q4))
       let b₁' := q4B1 (Γ := (((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ×ₜ Q4)); let b₂' := q4B2 (Γ := (((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ×ₜ Q4))
       let x2 := x1 ∘ Mor.fst; let y2 := y1 ∘ Mor.fst
       let a₁ := a₁₁ ∘ Mor.fst; let a₂ := a₂₁ ∘ Mor.fst
       let b₁ := b₁₁ ∘ Mor.fst; let b₂ := b₂₁ ∘ Mor.fst
       let hAL : C2 ⊢ₜ cutL x2 a₁ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x1 a₁₁) (entailsSubst Mor.fst (andElim1Ctx (andElim2 _ _))))
       let hAU : C2 ⊢ₜ cutU x2 a₂ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutUSubst Mor.fst x1 a₂₁) (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2 _ _)))))
       let hBL : C2 ⊢ₜ cutL y2 b₁ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst y1 b₁₁) (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))))
       let hBU : C2 ⊢ₜ cutU y2 b₂ :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutUSubst Mor.fst y1 b₂₁) (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))))
       let hQLtMin : C2 ⊢ₜ ((q1 ∘ Mor.fst) <ᵣ ratCornerMin a₁ a₂ b₁ b₂) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
           (ratLtSubst Mor.fst q1 (ratCornerMin a₁₁ a₂₁ b₁₁ b₂₁) ⟫ ratLtCong (Protop.Proof.refl _) (ratCornerMinSubst Mor.fst a₁₁ a₂₁ b₁₁ b₂₁))
           (entailsSubst Mor.fst (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))))
       let hAL' := andElim1Ctx (andElim2 _ _)
       let hAU' := andElim1Ctx (andElim2Ctx (andElim2 _ _))
       let hBL' := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _)))
       let hBU' := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
       let hMaxLtR := andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
       let hALoLtHi := realDOrdered (realDMaxL hAL hAL') (realDMinU hAU hAU')
       let hBLoLtHi := realDOrdered (realDMaxL hBL hBL') (realDMinU hBU hBU')
       let hu := ratMidSpec hALoLtHi; let hv := ratMidSpec hBLoLtHi
       let hA1U := ratLeTrans (ratMaxLeL C2 a₁ a₁') (ratLeOfLt (andElim1Ctx hu))
       let hUA2 := ratLeTrans (ratLeOfLt (andElim2Ctx hu)) (ratMinLeL C2 a₂ a₂')
       let hB1V := ratLeTrans (ratMaxLeL C2 b₁ b₁') (ratLeOfLt (andElim1Ctx hv))
       let hVB2 := ratLeTrans (ratLeOfLt (andElim2Ctx hv)) (ratMinLeL C2 b₂ b₂')
       let hA1U' := ratLeTrans (ratMaxLeR C2 a₁ a₁') (ratLeOfLt (andElim1Ctx hu))
       let hUA2' := ratLeTrans (ratLeOfLt (andElim2Ctx hu)) (ratMinLeR C2 a₂ a₂')
       let hB1V' := ratLeTrans (ratMaxLeR C2 b₁ b₁') (ratLeOfLt (andElim1Ctx hv))
       let hVB2' := ratLeTrans (ratLeOfLt (andElim2Ctx hv)) (ratMinLeR C2 b₂ b₂')
       let hbnds1 := ratCornerBounds hA1U hUA2 hB1V hVB2
       let hbnds2 := ratCornerBounds hA1U' hUA2' hB1V' hVB2'
       let hFin := ratLtTrans (ratLtOfLtOfLe hQLtMin (andElim1Ctx hbnds1)) (ratLtOfLeOfLt (andElim2Ctx hbnds2) hMaxLtR)
       entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (Protop.Proof.ass (q <ᵣ r) Mor.fst Mor.fst ⟫
         ratLtSubst (Mor.fst ∘ Mor.fst) q r ⟫
         ratLtCong (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst)))) hFin)
  forallIntroValid (impIntroValid (existsElimCtx hEx1 hStep)))
  (by dsimp only; exact forallIntroValid_extEq _)

private def mulLoc : Valid (forallₜ (Γ := ℝ_D ×ₜ ℝ_D) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
      ((mulCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (mulCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let xy : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℝ_D ×ₜ ℝ_D) := Mor.fst
  let x := Mor.fst ∘ xy; let y := Mor.snd ∘ xy
  let q := Mor.fst ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let r := Mor.snd ∘ (Mor.snd : ((ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ (ℚₜ ×ₜ ℚₜ))
  let hyp := q <ᵣ r
  let hEx1 := realDInhabitedL hyp x
  -- Level 1
  let C1 := (hyp ∘ Mor.fst) ∧ₜ cutL (x ∘ Mor.fst) Mor.snd
  let x1 := x ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ)
  let q1 := q ∘ Mor.fst (Y := ℚₜ); let r1 := r ∘ Mor.fst (Y := ℚₜ)
  let a1_1 := Mor.snd (X := (ℝ_D ×ₜ ℝ_D) ×ₜ (ℚₜ ×ₜ ℚₜ)) (Y := ℚₜ)
  let hHyp1 : C1 ⊢ₜ (q1 <ᵣ r1) :=
    entailsCong (Protop.Proof.refl C1) (ratLtSubst Mor.fst q r) (andElim1 _ _)
  let hA1_1 : C1 ⊢ₜ cutL x1 a1_1 := andElim2 _ _
  -- Level 2
  let hEx2 := realDInhabitedU C1 x1
  let C2 := (C1 ∘ Mor.fst) ∧ₜ cutU (x1 ∘ Mor.fst) Mor.snd
  let x2 := x1 ∘ Mor.fst (Y := ℚₜ); let y2 := y1 ∘ Mor.fst (Y := ℚₜ)
  let q2 := q1 ∘ Mor.fst (Y := ℚₜ); let r2 := r1 ∘ Mor.fst (Y := ℚₜ)
  let a1_2 := a1_1 ∘ Mor.fst (Y := ℚₜ); let a2_2 := Mor.snd (X := _ ×ₜ ℚₜ) (Y := ℚₜ)
  let hHyp2 : C2 ⊢ₜ (q2 <ᵣ r2) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (ratLtSubst Mor.fst q1 r1) (entailsSubst Mor.fst hHyp1))
  let hA1_2 : C2 ⊢ₜ cutL x2 a1_2 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (cutLSubst Mor.fst x1 a1_1) (entailsSubst Mor.fst hA1_1))
  let hA2_2 : C2 ⊢ₜ cutU x2 a2_2 := andElim2 _ _
  -- Level 3
  let hEx3 := realDInhabitedL C2 y2
  let C3 := (C2 ∘ Mor.fst) ∧ₜ cutL (y2 ∘ Mor.fst) Mor.snd
  let x3 := x2 ∘ Mor.fst (Y := ℚₜ); let y3 := y2 ∘ Mor.fst (Y := ℚₜ)
  let q3 := q2 ∘ Mor.fst (Y := ℚₜ); let r3 := r2 ∘ Mor.fst (Y := ℚₜ)
  let a1_3 := a1_2 ∘ Mor.fst (Y := ℚₜ); let a2_3 := a2_2 ∘ Mor.fst (Y := ℚₜ)
  let b1_3 := Mor.snd (X := _ ×ₜ ℚₜ) (Y := ℚₜ)
  let hHyp3 : C3 ⊢ₜ (q3 <ᵣ r3) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (ratLtSubst Mor.fst q2 r2) (entailsSubst Mor.fst hHyp2))
  let hA1_3 : C3 ⊢ₜ cutL x3 a1_3 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutLSubst Mor.fst x2 a1_2) (entailsSubst Mor.fst hA1_2))
  let hA2_3 : C3 ⊢ₜ cutU x3 a2_3 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutUSubst Mor.fst x2 a2_2) (entailsSubst Mor.fst hA2_2))
  let hB1_3 : C3 ⊢ₜ cutL y3 b1_3 := andElim2 _ _
  -- Level 4
  let hEx4 := realDInhabitedU C3 y3
  let C4 := (C3 ∘ Mor.fst) ∧ₜ cutU (y3 ∘ Mor.fst) Mor.snd
  let x4 := x3 ∘ Mor.fst (Y := ℚₜ); let y4 := y3 ∘ Mor.fst (Y := ℚₜ)
  let q4 := q3 ∘ Mor.fst (Y := ℚₜ); let r4 := r3 ∘ Mor.fst (Y := ℚₜ)
  let a1_4 := a1_3 ∘ Mor.fst (Y := ℚₜ); let a2_4 := a2_3 ∘ Mor.fst (Y := ℚₜ)
  let b1_4 := b1_3 ∘ Mor.fst (Y := ℚₜ); let b2_4 := Mor.snd (X := _ ×ₜ ℚₜ) (Y := ℚₜ)
  let hHyp4 : C4 ⊢ₜ (q4 <ᵣ r4) :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (ratLtSubst Mor.fst q3 r3) (entailsSubst Mor.fst hHyp3))
  let hA1_4 : C4 ⊢ₜ cutL x4 a1_4 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst x3 a1_3) (entailsSubst Mor.fst hA1_3))
  let hA2_4 : C4 ⊢ₜ cutU x4 a2_4 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutUSubst Mor.fst x3 a2_3) (entailsSubst Mor.fst hA2_3))
  let hB1_4 : C4 ⊢ₜ cutL y4 b1_4 :=
    entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C3 ∘ Mor.fst)) (cutLSubst Mor.fst y3 b1_3) (entailsSubst Mor.fst hB1_3))
  let hB2_4 : C4 ⊢ₜ cutU y4 b2_4 := andElim2 _ _
  let P0 := (mulCutL ∘ Mor.pair xy q) ∨ₜ (mulCutU ∘ Mor.pair xy r)
  let eq0 : P0 ≅ ((mulCutL ∘ Mor.pair (Mor.pair x y) q) ∨ₜ (mulCutU ∘ Mor.pair (Mor.pair x y) r)) :=
    orCong (Proof.compCongR mulCutL (Protop.Proof.pairCong (pairEtaComp xy) (Protop.Proof.refl q)))
           (Proof.compCongR mulCutU (Protop.Proof.pairCong (pairEtaComp xy) (Protop.Proof.refl r)))
  let stepOut {Δ Γ : Ob} (π : Δ ⟶ Γ) (x' y' : Γ ⟶ ℝ_D) (q' r' : Γ ⟶ ℚₜ) :
      (((mulCutL ∘ Mor.pair (Mor.pair x' y') q') ∨ₜ (mulCutU ∘ Mor.pair (Mor.pair x' y') r')) ∘ π) ≅
      ((mulCutL ∘ Mor.pair (Mor.pair (x' ∘ π) (y' ∘ π)) (q' ∘ π)) ∨ₜ
       (mulCutU ∘ Mor.pair (Mor.pair (x' ∘ π) (y' ∘ π)) (r' ∘ π))) :=
    orSubst π _ _ ⟫ orCong
      (Protop.Proof.ass mulCutL _ π ⟫ Proof.compCongR mulCutL
        (Protop.Proof.pairComp (Mor.pair x' y') q' π ⟫
         Protop.Proof.pairCong (Protop.Proof.pairComp x' y' π) (Protop.Proof.refl _)))
      (Protop.Proof.ass mulCutU _ π ⟫ Proof.compCongR mulCutU
        (Protop.Proof.pairComp (Mor.pair x' y') r' π ⟫
         Protop.Proof.pairCong (Protop.Proof.pairComp x' y' π) (Protop.Proof.refl _)))
  let P1 := P0 ∘ Mor.fst (Y := ℚₜ); let eq1 := Proof.compCongL eq0 (Mor.fst (Y := ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ)) x y q r
  let P2 := P1 ∘ Mor.fst (Y := ℚₜ); let eq2 := Proof.compCongL eq1 (Mor.fst (Y := ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ)) x1 y1 q1 r1
  let P3 := P2 ∘ Mor.fst (Y := ℚₜ); let eq3 := Proof.compCongL eq2 (Mor.fst (Y := ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ)) x2 y2 q2 r2
  let P4 := P3 ∘ Mor.fst (Y := ℚₜ); let eq4 := Proof.compCongL eq3 (Mor.fst (Y := ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ)) x3 y3 q3 r3
  let hFallback : C4 ⊢ₜ P4 := Protop.Proof.delayFalse (fun () =>
    let Mx4 := ratAbsT a1_4 +ᵣ ratAbsT a2_4
    let My4 := ratAbsT b1_4 +ᵣ ratAbsT b2_4
    let S4 := (Mx4 +ᵣ My4) +ᵣ ratOneT
    let fourS4 := (S4 +ᵣ S4) +ᵣ (S4 +ᵣ S4)
    let k4 := ratPow2InvWitnessFast ((r4 -ᵣ q4) *ᵣ ratInvTotalT fourS4)
    let hOneLeS4 : C4 ⊢ₜ (ratOneT ≤ᵣ S4) :=
      let hMxNN : C4 ⊢ₜ (ratZeroT ≤ᵣ Mx4) :=
        predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
          (ratAddLeMono (ratAbsNonneg C4 a1_4) (ratAbsNonneg C4 a2_4))
      let hMyNN : C4 ⊢ₜ (ratZeroT ≤ᵣ My4) :=
        predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
          (ratAddLeMono (ratAbsNonneg C4 b1_4) (ratAbsNonneg C4 b2_4))
      let hSumNN : C4 ⊢ₜ (ratZeroT ≤ᵣ (Mx4 +ᵣ My4)) :=
        predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono hMxNN hMyNN)
      predCong (ratLeCong (ratAddComm_cong ratZeroT ratOneT ⟫ ratAddZeroR_cong ratOneT) (Protop.Proof.refl _))
        (ratAddLeMono hSumNN (ratLeRefl C4 ratOneT))
    let hSPos4 : C4 ⊢ₜ (ratZeroT <ᵣ S4) := ratLtOfLtOfLe (ratZeroLtOne C4) hOneLeS4
    let h2SPos4 : C4 ⊢ₜ (ratZeroT <ᵣ (S4 +ᵣ S4)) :=
      predCong (ratLtCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
        (ratLtTrans (ratAddLtMonoR ratZeroT hSPos4) (ratAddLtMonoL hSPos4 S4))
    let h4SPos4 : C4 ⊢ₜ (ratZeroT <ᵣ fourS4) :=
      predCong (ratLtCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
        (ratLtTrans (ratAddLtMonoR ratZeroT h2SPos4) (ratAddLtMonoL h2SPos4 (S4 +ᵣ S4)))
    let hEps4Pos : C4 ⊢ₜ (ratZeroT <ᵣ ((r4 -ᵣ q4) *ᵣ ratInvTotalT fourS4)) :=
      ratMulPos (iffValidFwd (ratSubPosIff q4 r4) hHyp4) (ratInvPos h4SPos4)
    let hPow4Lt : C4 ⊢ₜ ((ratPow2InvT k4 *ᵣ fourS4) <ᵣ (r4 -ᵣ q4)) :=
      predEqCongR ratLtOp _ (ratDivMulSelf (r4 -ᵣ q4) h4SPos4) (ratMulLtMonoR (ratPow2InvLtFast hEps4Pos) h4SPos4)
    -- Level 5: bracket x4 at k4
    let hBrX := dedekindBracketEx C4 x4 k4
    let C5 := (C4 ∘ Mor.fst) ∧ₜ bracketTarget x4 k4
    let x5 := x4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let y5 := y4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let q5 := q4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let r5 := r4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let a1_5 := a1_4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let a2_5 := a2_4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let b1_5 := b1_4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let b2_5 := b2_4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let S5 := S4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let fourS5 := fourS4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let k5 := k4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let a1'_5 : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let a2'_5 : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let hA1_5 : C5 ⊢ₜ cutL x5 a1_5 :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C4 ∘ Mor.fst)) (cutLSubst Mor.fst x4 a1_4) (entailsSubst Mor.fst hA1_4))
    let hA2_5 : C5 ⊢ₜ cutU x5 a2_5 :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C4 ∘ Mor.fst)) (cutUSubst Mor.fst x4 a2_4) (entailsSubst Mor.fst hA2_4))
    let hB1_5 : C5 ⊢ₜ cutL y5 b1_5 :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C4 ∘ Mor.fst)) (cutLSubst Mor.fst y4 b1_4) (entailsSubst Mor.fst hB1_4))
    let hB2_5 : C5 ⊢ₜ cutU y5 b2_5 :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C4 ∘ Mor.fst)) (cutUSubst Mor.fst y4 b2_4) (entailsSubst Mor.fst hB2_4))
    let hPow5Lt : C5 ⊢ₜ ((ratPow2InvT k5 *ᵣ fourS5) <ᵣ (r5 -ᵣ q5)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C4 ∘ Mor.fst))
        (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst (ratPow2InvT k4) fourS4 ⟫ binCong ratMul (ratPow2InvSubst Mor.fst k4) (Protop.Proof.refl _))
          (binComp ratAdd Mor.fst r4 (ratNegT q4) ⟫ binCong ratAdd (Protop.Proof.refl r5) (Protop.Proof.ass ratNeg q4 Mor.fst)))
        (entailsSubst Mor.fst hPow4Lt))
    let hA1'_5 := andElim1Ctx (andElim2 _ _); let hA2'_5 := andElim1Ctx (andElim2Ctx (andElim2 _ _))
    let hWA_5 := andElim2Ctx (andElim2Ctx (andElim2 _ _))
    -- Level 6: bracket y5 at k5
    let hBrY := dedekindBracketEx C5 y5 k5
    let C6 := (C5 ∘ Mor.fst) ∧ₜ bracketTarget y5 k5
    let x6 := x5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let y6 := y5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let q6 := q5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let r6 := r5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let a1_0 := a1_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let a2_0 := a2_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let b1_0 := b1_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let b2_0 := b2_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let S6 := S5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let fourS6 := fourS5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let k6 := k5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let a1' := a1'_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let a2' := a2'_5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let b1' : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let b2' : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let hA1_0 : C6 ⊢ₜ cutL x6 a1_0 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutLSubst Mor.fst x5 a1_5) (entailsSubst Mor.fst hA1_5))
    let hA2_0 : C6 ⊢ₜ cutU x6 a2_0 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutUSubst Mor.fst x5 a2_5) (entailsSubst Mor.fst hA2_5))
    let hB1_0 : C6 ⊢ₜ cutL y6 b1_0 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutLSubst Mor.fst y5 b1_5) (entailsSubst Mor.fst hB1_5))
    let hB2_0 : C6 ⊢ₜ cutU y6 b2_0 := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutUSubst Mor.fst y5 b2_5) (entailsSubst Mor.fst hB2_5))
    let hA1' : C6 ⊢ₜ cutL x6 a1' := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutLSubst Mor.fst x5 a1'_5) (entailsSubst Mor.fst hA1'_5))
    let hA2' : C6 ⊢ₜ cutU x6 a2' := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst)) (cutUSubst Mor.fst x5 a2'_5) (entailsSubst Mor.fst hA2'_5))
    let hWA : C6 ⊢ₜ ((a2' -ᵣ a1') ≤ᵣ ratPow2InvT k6) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst))
        (ratLeSubst Mor.fst _ _ ⟫ ratLeCong (binComp ratAdd Mor.fst a2'_5 (ratNegT a1'_5) ⟫ binCong ratAdd (Protop.Proof.refl a2') (Protop.Proof.ass ratNeg a1'_5 Mor.fst)) (ratPow2InvSubst Mor.fst k5))
        (entailsSubst Mor.fst hWA_5))
    let hB1' := andElim1Ctx (andElim2 _ _); let hB2' := andElim1Ctx (andElim2Ctx (andElim2 _ _))
    let hWB := andElim2Ctx (andElim2Ctx (andElim2 _ _))
    let hPow6Lt : C6 ⊢ₜ ((ratPow2InvT k6 *ᵣ fourS6) <ᵣ (r6 -ᵣ q6)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C5 ∘ Mor.fst))
        (ratLtSubst Mor.fst _ _ ⟫ ratLtCong (binComp ratMul Mor.fst (ratPow2InvT k5) fourS5 ⟫ binCong ratMul (ratPow2InvSubst Mor.fst k5) (Protop.Proof.refl _))
          (binComp ratAdd Mor.fst r5 (ratNegT q5) ⟫ binCong ratAdd (Protop.Proof.refl r6) (Protop.Proof.ass ratNeg q5 Mor.fst)))
        (entailsSubst Mor.fst hPow5Lt))
    -- Intersect brackets in C6
    let a1 := ratMax a1_0 a1'; let a2 := ratMin a2_0 a2'
    let b1 := ratMax b1_0 b1'; let b2 := ratMin b2_0 b2'
    let hCutA1 := realDMaxL hA1_0 hA1'; let hCutA2 := realDMinU hA2_0 hA2'
    let hCutB1 := realDMaxL hB1_0 hB1'; let hCutB2 := realDMinU hB2_0 hB2'
    let hALe := ratLeOfLt (realDOrdered hCutA1 hCutA2)
    let hBLe := ratLeOfLt (realDOrdered hCutB1 hCutB2)
    let hSpread := ratCornerSpread hALe hBLe
    let hAWidLe : C6 ⊢ₜ ((a2 -ᵣ a1) ≤ᵣ ratPow2InvT k6) :=
      ratLeTrans (ratAddLeMono (ratMinLeR C6 a2_0 a2') (iffValidFwd (ratNegLeIff a1' a1) (ratMaxLeR C6 a1_0 a1'))) hWA
    let hBWidLe : C6 ⊢ₜ ((b2 -ᵣ b1) ≤ᵣ ratPow2InvT k6) :=
      ratLeTrans (ratAddLeMono (ratMinLeR C6 b2_0 b2') (iffValidFwd (ratNegLeIff b1' b1) (ratMaxLeR C6 b1_0 b1'))) hWB
    let Mx6 := ratAbsT a1_0 +ᵣ ratAbsT a2_0
    let My6 := ratAbsT b1_0 +ᵣ ratAbsT b2_0
    let hAbsA1 : C6 ⊢ₜ (ratAbsT a1 ≤ᵣ Mx6) :=
      ratAbsBetween (ratMaxLeL C6 a1_0 a1') (ratLeTrans hALe (ratMinLeL C6 a2_0 a2'))
    let hAbsA2 : C6 ⊢ₜ (ratAbsT a2 ≤ᵣ Mx6) :=
      ratAbsBetween (ratLeTrans (ratMaxLeL C6 a1_0 a1') hALe) (ratMinLeL C6 a2_0 a2')
    let hAbsB1 : C6 ⊢ₜ (ratAbsT b1 ≤ᵣ My6) :=
      ratAbsBetween (ratMaxLeL C6 b1_0 b1') (ratLeTrans hBLe (ratMinLeL C6 b2_0 b2'))
    let hAbsB2 : C6 ⊢ₜ (ratAbsT b2 ≤ᵣ My6) :=
      ratAbsBetween (ratLeTrans (ratMaxLeL C6 b1_0 b1') hBLe) (ratMinLeL C6 b2_0 b2')
    let hAbsASum : C6 ⊢ₜ ((ratAbsT a1 +ᵣ ratAbsT a2) ≤ᵣ (Mx6 +ᵣ Mx6)) := ratAddLeMono hAbsA1 hAbsA2
    let hAbsBSum : C6 ⊢ₜ ((ratAbsT b1 +ᵣ ratAbsT b2) ≤ᵣ (My6 +ᵣ My6)) := ratAddLeMono hAbsB1 hAbsB2
    let hPowPos := ratLeOfLt (ratPow2InvPos C6 k6)
    let hMxNN6 : C6 ⊢ₜ (ratZeroT ≤ᵣ (Mx6 +ᵣ Mx6)) :=
      ratLeTrans (predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg C6 a1) (ratAbsNonneg C6 a2))) hAbsASum
    let hTerm1 : C6 ⊢ₜ (((a2 -ᵣ a1) *ᵣ (ratAbsT b1 +ᵣ ratAbsT b2)) ≤ᵣ (ratPow2InvT k6 *ᵣ (My6 +ᵣ My6))) :=
      ratMulLeMono hAWidLe hAbsBSum (predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg C6 b1) (ratAbsNonneg C6 b2))) hPowPos
    let hTerm2 : C6 ⊢ₜ (((ratAbsT a1 +ᵣ ratAbsT a2) *ᵣ (b2 -ᵣ b1)) ≤ᵣ ((Mx6 +ᵣ Mx6) *ᵣ ratPow2InvT k6)) :=
      ratMulLeMono hAbsASum hBWidLe (iffValidFwd (ratSubNonnegIff b1 b2) hBLe) hMxNN6
    let pS5 : S5 ≅ (((ratAbsT a1_5 +ᵣ ratAbsT a2_5) +ᵣ (ratAbsT b1_5 +ᵣ ratAbsT b2_5)) +ᵣ ratOneT) :=
      binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
        (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
          (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs a1_4 Mor.fst) (Protop.Proof.ass ratAbs a2_4 Mor.fst))
          (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs b1_4 Mor.fst) (Protop.Proof.ass ratAbs b2_4 Mor.fst)))
        (ratOneSubst Mor.fst)
    let eqS6 : S6 ≅ ((Mx6 +ᵣ My6) +ᵣ ratOneT) :=
      Proof.compCongL pS5 (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ⟫
      binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
        (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd
          (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs a1_5 Mor.fst) (Protop.Proof.ass ratAbs a2_5 Mor.fst))
          (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.ass ratAbs b1_5 Mor.fst) (Protop.Proof.ass ratAbs b2_5 Mor.fst)))
        (ratOneSubst Mor.fst)
    let pFourS5 : fourS5 ≅ ((S5 +ᵣ S5) +ᵣ (S5 +ᵣ S5)) :=
      binComp ratAdd Mor.fst (S4 +ᵣ S4) (S4 +ᵣ S4) ⟫ binCong ratAdd (binComp ratAdd Mor.fst S4 S4) (binComp ratAdd Mor.fst S4 S4)
    let pFourS6 : fourS6 ≅ ((S6 +ᵣ S6) +ᵣ (S6 +ᵣ S6)) :=
      Proof.compCongL pFourS5 (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ⟫
      binComp ratAdd Mor.fst (S5 +ᵣ S5) (S5 +ᵣ S5) ⟫ binCong ratAdd (binComp ratAdd Mor.fst S5 S5) (binComp ratAdd Mor.fst S5 S5)
    let hMxyLeS : C6 ⊢ₜ ((Mx6 +ᵣ My6) ≤ᵣ S6) :=
      predCong (ratLeCong (ratAddZeroR_cong (Mx6 +ᵣ My6)) (Protop.Proof.sym eqS6))
        (ratAddLeMono (ratLeRefl C6 (Mx6 +ᵣ My6)) (ratLeOfLt (ratZeroLtOne C6)))
    let pMerge : ((ratPow2InvT k6 *ᵣ (My6 +ᵣ My6)) +ᵣ ((Mx6 +ᵣ Mx6) *ᵣ ratPow2InvT k6)) ≅
        (ratPow2InvT k6 *ᵣ ((Mx6 +ᵣ My6) +ᵣ (Mx6 +ᵣ My6))) :=
      ratPoly3 (ratPow2InvT k6) Mx6 My6
        (.add (.mul (.atom 0) (.add (.atom 2) (.atom 2))) (.mul (.add (.atom 1) (.atom 1)) (.atom 0)))
        (.mul (.atom 0) (.add (.add (.atom 1) (.atom 2)) (.add (.atom 1) (.atom 2)))) rfl
    let hBLe2S : C6 ⊢ₜ ((((a2 -ᵣ a1) *ᵣ (ratAbsT b1 +ᵣ ratAbsT b2)) +ᵣ ((ratAbsT a1 +ᵣ ratAbsT a2) *ᵣ (b2 -ᵣ b1))) ≤ᵣ
        (ratPow2InvT k6 *ᵣ (S6 +ᵣ S6))) :=
      let hMxy2 := ratAddLeMono hMxyLeS hMxyLeS
      let hMxy2NN := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _))
        (ratAddLeMono
          (predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg C6 a1_0) (ratAbsNonneg C6 a2_0)))
          (predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg C6 b1_0) (ratAbsNonneg C6 b2_0))))
      let hMxy2SumNN := predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono hMxy2NN hMxy2NN)
      ratLeTrans (predCong (ratLeCong (Protop.Proof.refl _) pMerge) (ratAddLeMono hTerm1 hTerm2))
        (ratMulLeMono (ratLeRefl C6 (ratPow2InvT k6)) hMxy2 hMxy2SumNN hPowPos)
    let pMerge4 : ((ratPow2InvT k6 *ᵣ (S6 +ᵣ S6)) +ᵣ (ratPow2InvT k6 *ᵣ (S6 +ᵣ S6))) ≅ (ratPow2InvT k6 *ᵣ fourS6) :=
      Protop.Proof.sym (ratMulDistribL_cong (ratPow2InvT k6) (S6 +ᵣ S6) (S6 +ᵣ S6)) ⟫
      binCong ratMul (Protop.Proof.refl _) (Protop.Proof.sym pFourS6)
    let hSpreadLt : C6 ⊢ₜ ((ratCornerMax a1 a2 b1 b2 -ᵣ ratCornerMin a1 a2 b1 b2) <ᵣ (r6 -ᵣ q6)) :=
      ratLtOfLeOfLt (ratLeTrans hSpread (predCong (ratLeCong (Protop.Proof.refl _) pMerge4) (ratAddLeMono hBLe2S hBLe2S))) hPow6Lt
    -- Split q6 < cornerMin
    let P5 := P4 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let eq5 := Proof.compCongL eq4 (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) x4 y4 q4 r4
    let P6 := P5 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let eq6 := Proof.compCongL eq5 (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ⟫ stepOut (Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) x5 y5 q5 r5
    let hRes : C6 ⊢ₜ ((mulCutL ∘ Mor.pair (Mor.pair x6 y6) q6) ∨ₜ (mulCutU ∘ Mor.pair (Mor.pair x6 y6) r6)) :=
      orElimCtx (entailsOfValid C6 (ratLtDecidable q6 (ratCornerMin a1 a2 b1 b2)))
        (orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (mulCutLSubst x6 y6 q6))
          (mulCutLBodyIntro (entailsTrans (andElim1 _ _) hCutA1) (entailsTrans (andElim1 _ _) hCutA2)
            (entailsTrans (andElim1 _ _) hCutB1) (entailsTrans (andElim1 _ _) hCutB2) (andElim2 _ _))))
        (let C7 := C6 ∧ₜ (¬ₜ (q6 <ᵣ ratCornerMin a1 a2 b1 b2))
         let hLe : C7 ⊢ₜ (ratCornerMin a1 a2 b1 b2 ≤ᵣ q6) :=
           orElimCtx (entailsOfValid C7 (ratLeDecidable (ratCornerMin a1 a2 b1 b2) q6)) (andElim2 _ _)
             (ffElimCtx (notElim (entailsTrans (andElim1 _ _) (andElim2 _ _)) (ratNotLeToLt (andElim2 _ _)) ff) (ratCornerMin a1 a2 b1 b2 ≤ᵣ q6))
         let hSum := ratLtOfLeOfLt (ratAddLeMonoL hLe (ratCornerMax a1 a2 b1 b2 -ᵣ ratCornerMin a1 a2 b1 b2))
           (ratAddLtMonoR q6 (entailsTrans (andElim1 _ _) hSpreadLt))
         let pL : (ratCornerMin a1 a2 b1 b2 +ᵣ (ratCornerMax a1 a2 b1 b2 -ᵣ ratCornerMin a1 a2 b1 b2)) ≅ ratCornerMax a1 a2 b1 b2 :=
           ratPoly2 (ratCornerMin a1 a2 b1 b2) (ratCornerMax a1 a2 b1 b2) (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl
         let pR : (q6 +ᵣ (r6 -ᵣ q6)) ≅ r6 :=
           ratPoly2 q6 r6 (.add (.atom 0) (.sub (.atom 1) (.atom 0))) (.atom 1) rfl
         let hLtR := predCong (ratLtCong pL pR) hSum
         orIntro2Ctx (entailsCong (Protop.Proof.refl C7) (Protop.Proof.sym (mulCutUSubst x6 y6 r6))
           (mulCutUBodyIntro (entailsTrans (andElim1 _ _) hCutA1) (entailsTrans (andElim1 _ _) hCutA2)
             (entailsTrans (andElim1 _ _) hCutB1) (entailsTrans (andElim1 _ _) hCutB2) hLtR)))
    let hDisj : C6 ⊢ₜ P6 := entailsCong (Protop.Proof.refl C6) (Protop.Proof.sym eq6) hRes
    existsElimCtx hBrX (existsElimCtx hBrY hDisj))
    (by dsimp only; exact existsElimCtx_extEq _ _)
  let cMin4 := ratCornerMin a1_4 a2_4 b1_4 b2_4
  let cMax4 := ratCornerMax a1_4 a2_4 b1_4 b2_4
  let hFast : C4 ⊢ₜ P4 :=
    orElimCtx (entailsOfValid C4 (ratLtDecidable q4 cMin4))
      (let C4L := C4 ∧ₜ (q4 <ᵣ cMin4)
       let hExL4 : C4L ⊢ₜ existsₜ (mulCutLBody x4 y4 q4) :=
         mulCutLBodyIntro (entailsTrans (andElim1 _ _) hA1_4) (entailsTrans (andElim1 _ _) hA2_4)
           (entailsTrans (andElim1 _ _) hB1_4) (entailsTrans (andElim1 _ _) hB2_4) (andElim2 _ _)
       entailsCong (Protop.Proof.refl C4L) (Protop.Proof.sym eq4)
         (orIntro1Ctx (entailsCong (Protop.Proof.refl C4L) (Protop.Proof.sym (mulCutLSubst x4 y4 q4)) hExL4)))
      (let C4Mid := C4 ∧ₜ (¬ₜ (q4 <ᵣ cMin4))
       orElimCtx (entailsOfValid C4Mid (ratLtDecidable cMax4 r4))
         (let C4R := C4Mid ∧ₜ (cMax4 <ᵣ r4)
          let hToC4 : C4R ⊢ₜ C4 := entailsTrans (andElim1 _ _) (andElim1 _ _)
          let hExU4 : C4R ⊢ₜ existsₜ (mulCutUBody x4 y4 r4) :=
            mulCutUBodyIntro (entailsTrans hToC4 hA1_4) (entailsTrans hToC4 hA2_4)
              (entailsTrans hToC4 hB1_4) (entailsTrans hToC4 hB2_4) (andElim2 _ _)
          entailsCong (Protop.Proof.refl C4R) (Protop.Proof.sym eq4)
            (orIntro2Ctx (entailsCong (Protop.Proof.refl C4R) (Protop.Proof.sym (mulCutUSubst x4 y4 r4)) hExU4)))
         (entailsTrans (entailsTrans (andElim1 _ _) (andElim1 _ _)) hFallback))
  -- Unwind C4 -> C3 -> C2 -> C1 -> hyp
  forallIntroValid (impIntroValid
    (existsElimCtx hEx1 (existsElimCtx hEx2 (existsElimCtx hEx3
      (existsElimCtx hEx4 hFast))))))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem mulValid_isPure :
    (mulInhL.isPure = Bool.true) ∧ (mulInhU.isPure = Bool.true) ∧
    (mulRoundL.isPure = Bool.true) ∧ (mulRoundU.isPure = Bool.true) ∧
    (mulOrd.isPure = Bool.true) ∧ (mulLoc.isPure = Bool.true) := by
  have ⟨_, _, hCS, hCI, hCU⟩ := @mulCutHelpers_isPure
  have ⟨hCO, hCM, hCC⟩ := @ratCornerOps_isPure
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDOrdered_isPure; have _ := @realDMaxL_isPure; have _ := @realDMinU_isPure
  have _ := @dedekindBracketEx_isPure; have _ := @bracketTarget_isPure
  have _ := @ratCornerBounds_isPure; have _ := @ratCornerSpread_isPure
  have _ := @ratAbsBetween_isPure; have _ := @ratAbsNonneg_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratMulLeMono_isPure; have _ := @ratMulLtMonoR_isPure; have _ := @ratMulPos_isPure; have _ := @ratInvPos_isPure
  have _ := @ratZeroLtOne_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvLtFast_isPure
  have _ := @ratMidSpec_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLeRefl_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratMaxSpec_isPure; have _ := @ratMinSpec_isPure
  have _ := @ratLtDecidable_isPure; have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratSubNonnegIff_isPure; have _ := @ratNegLeIff_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rAddComm_cong_isPure; have _ := @rMulDistribL_cong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratOneSubst_isPure
  have _ := @iffValidFwd_isPure; have _ := @predEqCongR_isPure; have _ := @predCong_isPure; have _ := @pairEtaComp_isPure
  have _ := ratRingOps_isPure; have _ := @ratMid_isPure
  have _ := @ratMax_isPure; have _ := @ratMin_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratMul_isPure; have _ := ratAbs_isPure; have _ := ratInvTotal_isPure
  have _ := ratPow2Inv_isPure; have _ := @ratPow2InvWitnessFast_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDMul : (ℝ_D ×ₜ ℝ_D) ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk mulCutL mulCutU mulInhL mulInhU mulRoundL mulRoundU mulOrd mulLoc)
  (by dsimp only [realDMk, compLift]; rfl)

def realDMulT {Γ : Ob} (x y : Γ ⟶ ℝ_D) : Γ ⟶ ℝ_D :=
  realDMul ∘ Mor.pair x y

scoped infixl:70 " *d " => realDMulT

theorem realDMul_isPure : realDMul.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨_, _, _, _, _⟩ := @mulCutHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := mulValid_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDMulT_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (x *d y).isPure = Bool.true := by
  have _ := realDMul_isPure; prove_pure

def realDMulL_cong {Γ : Ob} (x y : Γ ⟶ ℝ_D) (q : Γ ⟶ ℚₜ) :
    cutL (x *d y) q ≅ existsₜ (X := Q4) (mulCutLBody x y q) :=
  realDMkCompL_cong mulCutL mulCutU (Mor.pair x y) q ⟫ mulCutLSubst x y q

def realDMulU_cong {Γ : Ob} (x y : Γ ⟶ ℝ_D) (r : Γ ⟶ ℚₜ) :
    cutU (x *d y) r ≅ existsₜ (X := Q4) (mulCutUBody x y r) :=
  realDMkCompU_cong mulCutL mulCutU (Mor.pair x y) r ⟫ mulCutUSubst x y r

theorem realDMulL_cong_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDMulL_cong x y q).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := mulValid_isPure
  have ⟨_, _, hS, _, _⟩ := @mulCutHelpers_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDMulU_cong_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_D} {r : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDMulU_cong x y r).isPure = Bool.true := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := mulValid_isPure
  have ⟨_, _, hS, _, _⟩ := @mulCutHelpers_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

def realDMulLIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ cutL x a₁) (ha2 : θ ⊢ₜ cutU x a₂)
    (hb1 : θ ⊢ₜ cutL y b₁) (hb2 : θ ⊢ₜ cutU y b₂)
    (hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)) :
    θ ⊢ₜ cutL (x *d y) q :=
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDMulL_cong x y q))
    (mulCutLBodyIntro ha1 ha2 hb1 hb2 hlt)

def realDMulUIntro {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    (ha1 : θ ⊢ₜ cutL x a₁) (ha2 : θ ⊢ₜ cutU x a₂)
    (hb1 : θ ⊢ₜ cutL y b₁) (hb2 : θ ⊢ₜ cutU y b₂)
    (hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)) :
    θ ⊢ₜ cutU (x *d y) r :=
  entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDMulU_cong x y r))
    (mulCutUBodyIntro ha1 ha2 hb1 hb2 hlt)

theorem realDMulLIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {q a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha1 : θ ⊢ₜ cutL x a₁} {ha2 : θ ⊢ₜ cutU x a₂}
    {hb1 : θ ⊢ₜ cutL y b₁} {hb2 : θ ⊢ₜ cutU y b₂}
    {hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)}
    (h1 : ha1.isPure = Bool.true) (h2 : ha2.isPure = Bool.true)
    (h3 : hb1.isPure = Bool.true) (h4 : hb2.isPure = Bool.true)
    (h5 : hlt.isPure = Bool.true) :
    (realDMulLIntro ha1 ha2 hb1 hb2 hlt).isPure = Bool.true := by
  have ⟨_, _, _, hL, _⟩ := @mulCutHelpers_isPure
  have _ := @realDMulL_cong_isPure
  prove_pure

theorem realDMulUIntro_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {r a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ}
    {ha1 : θ ⊢ₜ cutL x a₁} {ha2 : θ ⊢ₜ cutU x a₂}
    {hb1 : θ ⊢ₜ cutL y b₁} {hb2 : θ ⊢ₜ cutU y b₂}
    {hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)}
    (h1 : ha1.isPure = Bool.true) (h2 : ha2.isPure = Bool.true)
    (h3 : hb1.isPure = Bool.true) (h4 : hb2.isPure = Bool.true)
    (h5 : hlt.isPure = Bool.true) :
    (realDMulUIntro ha1 ha2 hb1 hb2 hlt).isPure = Bool.true := by
  have ⟨_, _, _, _, hU⟩ := @mulCutHelpers_isPure
  have _ := @realDMulU_cong_isPure
  prove_pure

-- ============================================================
-- 4. Cauchy-to-Dedekind Embedding, √2 in ℝ_D, and Cauchy Completeness
-- ============================================================

private def natLeAddR {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (a ≤ₙ (a +ₙ b)) :=
  natLeOfAdd a (a +ₙ b) b (eqReflEntails θ (a +ₙ b))

private theorem natLeAddR_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeAddR θ a b).isPure = Bool.true := by prove_pure

private def natLeAddL {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (b ≤ₙ (a +ₙ b)) :=
  natLeOfAdd b (a +ₙ b) a (entailsOfValid θ (eqOfProof (addComm_cong b a)))

private theorem natLeAddL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLeAddL θ a b).isPure = Bool.true := by
  have _ := @addComm_cong_isPure; prove_pure

private def natOneLeOfPos {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) : θ ⊢ₜ (natNumT 1 ≤ₙ k) :=
  entailsCong (Protop.Proof.refl θ) (natLeCong (Protop.Proof.sym (natNumSuc_cong 0)) (Protop.Proof.refl k)) hk

private theorem natOneLeOfPos_isPure {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat}
    {hk : θ ⊢ₜ (natZeroT <ₙ k)} (hhk : hk.isPure = Bool.true) :
    (natOneLeOfPos hk).isPure = Bool.true := by
  have _ := @natNumSuc_cong_isPure; prove_pure

private def ratMulPow2InvLeOneD {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    (haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)) (hB : θ ⊢ₜ (B ≤ₙ natPow2T k)) :
    θ ⊢ₜ ((a *ᵣ ratPow2InvT k) ≤ᵣ ratOneT) :=
  let hLePow := ratLeTrans haB (iffValidBwd (ratOfNatLeIff B (natPow2T k)) hB)
  let hScaled := ratMulLeMonoR hLePow (ratLeOfLt (ratPow2InvPos θ k))
  predCong (ratLeCong (Protop.Proof.refl _) (ratMulComm_cong (ratOfNat (natPow2T k)) (ratPow2InvT k) ⟫ ratPow2InvMulPow2_cong k)) hScaled

private theorem ratMulPow2InvLeOneD_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℚₜ} {B k : Γ ⟶ Ob.nat}
    {haB : θ ⊢ₜ (a ≤ᵣ ratOfNat B)} {hB : θ ⊢ₜ (B ≤ₙ natPow2T k)}
    (h1 : haB.isPure = Bool.true) (h2 : hB.isPure = Bool.true) :
    (ratMulPow2InvLeOneD haB hB).isPure = Bool.true := by
  have _ := @ratLeTrans_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratMulLeMonoR_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @predCong_isPure; have _ := ratRingOps_isPure; have _ := @rMulComm_cong_isPure
  have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := ratOfNatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def ratPow2InvFour_cong {Γ : Ob} (w : Γ ⟶ Ob.nat) :
    ((ratPow2InvT (natSucT (natSucT (natSucT w))) +ᵣ ratPow2InvT (natSucT (natSucT (natSucT w)))) +ᵣ
     (ratPow2InvT (natSucT (natSucT (natSucT w))) +ᵣ ratPow2InvT (natSucT (natSucT (natSucT w))))) ≅
    ratPow2InvT (natSucT w) :=
  binCong ratAdd (ratPow2InvHalf_cong (natSucT (natSucT w))) (ratPow2InvHalf_cong (natSucT (natSucT w))) ⟫
  ratPow2InvHalf_cong (natSucT w)

private theorem ratPow2InvFour_cong_isPure {Γ : Ob} {w : Γ ⟶ Ob.nat} (hw : w.isPure = Bool.true) :
    (ratPow2InvFour_cong w).isPure = Bool.true := by
  have _ := @ratPow2InvHalf_cong_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  prove_pure

private def cCutL : Pred (ℝ_C ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  realCOfRat Mor.snd <c Mor.fst)
  (by dsimp only [realCLt]; exact Mor.comp_shape_other _ _ (by dsimp only [realCLtOp]; exact Mor.delayOther_shape _ _))

private def cCutU : Pred (ℝ_C ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  Mor.fst <c realCOfRat Mor.snd)
  (by dsimp only [realCLt]; exact Mor.comp_shape_other _ _ (by dsimp only [realCLtOp]; exact Mor.delayOther_shape _ _))

private def cCutLSubst {Γ : Ob} (x : Γ ⟶ ℝ_C) (q : Γ ⟶ ℚₜ) :
    (cCutL ∘ Mor.pair x q) ≅ (realCOfRat q <c x) :=
  realCLtSubst (Mor.pair x q) (realCOfRat Mor.snd) Mor.fst ⟫
  realCLtCong
    (Protop.Proof.ass realCOfRatMor Mor.snd (Mor.pair x q) ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 x q))
    (Protop.Proof.pair1 x q)

private def cCutUSubst {Γ : Ob} (x : Γ ⟶ ℝ_C) (r : Γ ⟶ ℚₜ) :
    (cCutU ∘ Mor.pair x r) ≅ (x <c realCOfRat r) :=
  realCLtSubst (Mor.pair x r) Mor.fst (realCOfRat Mor.snd) ⟫
  realCLtCong
    (Protop.Proof.pair1 x r)
    (Protop.Proof.ass realCOfRatMor Mor.snd (Mor.pair x r) ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 x r))

private theorem cCutHelpers_isPure :
    (cCutL.isPure = Bool.true) ∧ (cCutU.isPure = Bool.true) ∧
    (∀ {Γ : Ob} {x : Γ ⟶ ℝ_C} {q : Γ ⟶ ℚₜ}, x.isPure = Bool.true → q.isPure = Bool.true →
      (cCutLSubst x q).isPure = Bool.true ∧ (cCutUSubst x q).isPure = Bool.true) := by
  have _ := realCOb_isPure; have _ := ratOb_isPure; have _ := realCLtOp_isPure; have _ := realCOfRatMor_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  refine ⟨by prove_pure, by prove_pure, ?_⟩
  intro Γ x q hx hq; exact ⟨by prove_pure, by prove_pure⟩

private def ratPow2InvSucLt {Γ : Ob} (θ : Pred Γ) (n : Nat) :
    θ ⊢ₜ (ratPow2InvT (natNumT (n + 1)) <ᵣ ratPow2InvT (natNumT n)) :=
  predCong (ratLtCong (ratAddZeroR_cong _) (ratPow2InvHalfR_cong n))
    (ratAddLtMonoR (ratPow2InvT (natNumT (n + 1))) (ratPow2InvPos θ (natNumT (n + 1))))

private theorem ratPow2InvSucLt_isPure {Γ : Ob} {θ : Pred Γ} (n : Nat)
    (hθ : θ.isPure = Bool.true) : (ratPow2InvSucLt θ n).isPure = Bool.true := by
  have _ := @ratPow2InvPos_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @ratPow2InvHalfR_cong_isPure; have _ := @predCong_isPure
  have _ := ratRingOps_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def realCInhabL : Valid (existsₜ cCutL) := Protop.Proof.delayFalse (fun () =>
  let ρ : Pred ℝ_C := existsₜ cCutL
  let θ := tt (Γ := CauchySeq)
  let s : CauchySeq ⟶ CauchySeq := Mor.id
  let k1 : CauchySeq ⟶ Ob.nat := natNumT 10
  let k2 : CauchySeq ⟶ Ob.nat := natNumT 11
  let k4 : CauchySeq ⟶ Ob.nat := natNumT 14
  let s2 := cauchyAt s k2
  let s4 := cauchyAt s k4
  let p1 := ratPow2InvT k1
  let p2 := ratPow2InvT k2
  let p4 := ratPow2InvT k4
  let q := s2 -ᵣ p1
  let threeP4 := p4 +ᵣ (p4 +ᵣ p4)
  let eq4p4 : (threeP4 +ᵣ p4) ≅ ratPow2InvT (natNumT 12) :=
    ratPoly1 p4 (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
      (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
    binCong ratAdd (ratPow2InvHalfR_cong 13) (ratPow2InvHalfR_cong 13) ⟫
    ratPow2InvHalfR_cong 12
  let h12Lt11 := ratPow2InvSucLt θ 11
  let hSumLt : θ ⊢ₜ (((threeP4 +ᵣ p4) +ᵣ p2) <ᵣ p1) :=
    predCong (ratLtCong (binCong ratAdd (Protop.Proof.sym eq4p4) (Protop.Proof.refl p2)) (ratPow2InvHalfR_cong 10))
      (ratAddLtMonoL h12Lt11 p2)
  let hStep1 : θ ⊢ₜ (((q +ᵣ threeP4) +ᵣ (p4 +ᵣ p2)) <ᵣ s2) :=
    let eL : (q +ᵣ ((threeP4 +ᵣ p4) +ᵣ p2)) ≅ ((q +ᵣ threeP4) +ᵣ (p4 +ᵣ p2)) :=
      ratPoly4 s2 p1 p4 p2
        (.add (.sub (.atom 0) (.atom 1)) (.add (.add (.add (.atom 2) (.add (.atom 2) (.atom 2))) (.atom 2)) (.atom 3)))
        (.add (.add (.sub (.atom 0) (.atom 1)) (.add (.atom 2) (.add (.atom 2) (.atom 2)))) (.add (.atom 2) (.atom 3))) rfl
    let eR : (q +ᵣ p1) ≅ s2 :=
      ratPoly2 s2 p1 (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
    predCong (ratLtCong eL eR) (ratAddLtMonoR q hSumLt)
  let hMod := iffValidFwd (ratAbsSubLeIff s4 s2 (p4 +ᵣ p2)) (cauchyModulus θ s k4 k2)
  let hStep2 : θ ⊢ₜ (((q +ᵣ threeP4) +ᵣ (p4 +ᵣ p2)) <ᵣ (s4 +ᵣ (p4 +ᵣ p2))) :=
    ratLtOfLtOfLe hStep1 (andElim2Ctx hMod)
  let hFin : θ ⊢ₜ ((q +ᵣ threeP4) <ᵣ s4) :=
    let eL : (((q +ᵣ threeP4) +ᵣ (p4 +ᵣ p2)) -ᵣ (p4 +ᵣ p2)) ≅ (q +ᵣ threeP4) :=
      ratPoly2 (q +ᵣ threeP4) (p4 +ᵣ p2) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
    let eR : ((s4 +ᵣ (p4 +ᵣ p2)) -ᵣ (p4 +ᵣ p2)) ≅ s4 :=
      ratPoly2 s4 (p4 +ᵣ p2) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
    predCong (ratLtCong eL eR) (ratAddLtMonoL hStep2 (ratNegT (p4 +ᵣ p2)))
  let hCauchyLt : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ q) s) :=
    cauchyLtRelIntro k4 (predCong (ratLtCong
      (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong q k4)) (Protop.Proof.refl threeP4))
      (Protop.Proof.refl s4)) hFin)
  let hCQLt : θ ⊢ₜ (realCOfRat q <c (realCProj ∘ s)) :=
    entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realCLtCong (realCOfRatAsProj q) (Protop.Proof.refl (realCProj ∘ s)) ⟫
        realCLtProj_cong (realCOfRatSeqMor ∘ q) s))
      hCauchyLt
  let eqSub : (existsₜ cCutL ∘ realCProj) ≅ existsₜ (realCOfRat Mor.snd <c (realCProj ∘ Mor.fst)) :=
    existsSubst realCProj cCutL ⟫ existsCong
      (realCLtSubst (realCProj ×ₘ Mor.id) (realCOfRat Mor.snd) Mor.fst ⟫
       realCLtCong
         (Protop.Proof.ass realCOfRatMor Mor.snd (realCProj ×ₘ Mor.id) ⟫
          Proof.compCongR realCOfRatMor (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd))
         (Proof.fstProdMap realCProj Mor.id))
  let eqInst : ((realCOfRat Mor.snd <c (realCProj ∘ Mor.fst)) ∘ Mor.pair Mor.id q) ≅ (realCOfRat q <c (realCProj ∘ s)) :=
    realCLtSubst (Mor.pair Mor.id q) _ _ ⟫ realCLtCong
      (Protop.Proof.ass realCOfRatMor Mor.snd _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 Mor.id q))
      (Protop.Proof.ass realCProj Mor.fst _ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 Mor.id q))
  quotInd cauchyEquiv ρ (validCong (Protop.Proof.sym eqSub)
    (existsIntroValid q (validCong (Protop.Proof.sym eqInst) (validOfTtEntails hCQLt)))))
  (by dsimp only; exact quotInd_extEq _ _ _)

private def realCInhabU : Valid (existsₜ cCutU) := Protop.Proof.delayFalse (fun () =>
  let ρ : Pred ℝ_C := existsₜ cCutU
  let θ := tt (Γ := CauchySeq)
  let s : CauchySeq ⟶ CauchySeq := Mor.id
  let k1 : CauchySeq ⟶ Ob.nat := natNumT 10
  let k2 : CauchySeq ⟶ Ob.nat := natNumT 11
  let k4 : CauchySeq ⟶ Ob.nat := natNumT 14
  let s2 := cauchyAt s k2
  let s4 := cauchyAt s k4
  let p1 := ratPow2InvT k1
  let p2 := ratPow2InvT k2
  let p4 := ratPow2InvT k4
  let r := s2 +ᵣ p1
  let threeP4 := p4 +ᵣ (p4 +ᵣ p4)
  let eq4p4 : (threeP4 +ᵣ p4) ≅ ratPow2InvT (natNumT 12) :=
    ratPoly1 p4 (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
      (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl ⟫
    binCong ratAdd (ratPow2InvHalfR_cong 13) (ratPow2InvHalfR_cong 13) ⟫
    ratPow2InvHalfR_cong 12
  let h12Lt11 := ratPow2InvSucLt θ 11
  let hSumLt : θ ⊢ₜ (((threeP4 +ᵣ p4) +ᵣ p2) <ᵣ p1) :=
    predCong (ratLtCong (binCong ratAdd (Protop.Proof.sym eq4p4) (Protop.Proof.refl p2)) (ratPow2InvHalfR_cong 10))
      (ratAddLtMonoL h12Lt11 p2)
  let hStep1 : θ ⊢ₜ (((s2 +ᵣ (p4 +ᵣ p2)) +ᵣ threeP4) <ᵣ r) :=
    let eL : (s2 +ᵣ ((threeP4 +ᵣ p4) +ᵣ p2)) ≅ ((s2 +ᵣ (p4 +ᵣ p2)) +ᵣ threeP4) :=
      ratPoly3 s2 p4 p2
        (.add (.atom 0) (.add (.add (.add (.atom 1) (.add (.atom 1) (.atom 1))) (.atom 1)) (.atom 2)))
        (.add (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl
    predCong (ratLtCong eL (Protop.Proof.refl r)) (ratAddLtMonoR s2 hSumLt)
  let hMod := iffValidFwd (ratAbsSubLeIff s4 s2 (p4 +ᵣ p2)) (cauchyModulus θ s k4 k2)
  let hFin : θ ⊢ₜ ((s4 +ᵣ threeP4) <ᵣ r) :=
    ratLtOfLeOfLt (ratAddLeMonoL (andElim1Ctx hMod) threeP4) hStep1
  let hCauchyLt : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s (realCOfRatSeqMor ∘ r)) :=
    cauchyLtRelIntro k4 (predCong (ratLtCong (Protop.Proof.refl (s4 +ᵣ threeP4))
      (Protop.Proof.sym (realCOfRatSeqAt_cong r k4))) hFin)
  let hCSLtR : θ ⊢ₜ ((realCProj ∘ s) <c realCOfRat r) :=
    entailsCong (Protop.Proof.refl θ)
      (Protop.Proof.sym (realCLtCong (Protop.Proof.refl (realCProj ∘ s)) (realCOfRatAsProj r) ⟫
        realCLtProj_cong s (realCOfRatSeqMor ∘ r)))
      hCauchyLt
  let eqSub : (existsₜ cCutU ∘ realCProj) ≅ existsₜ ((realCProj ∘ Mor.fst) <c realCOfRat Mor.snd) :=
    existsSubst realCProj cCutU ⟫ existsCong
      (realCLtSubst (realCProj ×ₘ Mor.id) Mor.fst (realCOfRat Mor.snd) ⟫
       realCLtCong
         (Proof.fstProdMap realCProj Mor.id)
         (Protop.Proof.ass realCOfRatMor Mor.snd (realCProj ×ₘ Mor.id) ⟫
          Proof.compCongR realCOfRatMor (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
  let eqInst : (((realCProj ∘ Mor.fst) <c realCOfRat Mor.snd) ∘ Mor.pair Mor.id r) ≅ ((realCProj ∘ s) <c realCOfRat r) :=
    realCLtSubst (Mor.pair Mor.id r) _ _ ⟫ realCLtCong
      (Protop.Proof.ass realCProj Mor.fst _ ⟫ Proof.compCongR realCProj (Protop.Proof.pair1 Mor.id r))
      (Protop.Proof.ass realCOfRatMor Mor.snd _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 Mor.id r))
  quotInd cauchyEquiv ρ (validCong (Protop.Proof.sym eqSub)
    (existsIntroValid r (validCong (Protop.Proof.sym eqInst) (validOfTtEntails hCSLtR)))))
  (by dsimp only; exact quotInd_extEq _ _ _)

private def realCRoundL : Valid (forallₜ (Γ := ℝ_C) (X := ℚₜ)
    (cCutL ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (cCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let body := (cCutL ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (cCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))
  let s : (CauchySeq ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst
  let q : (CauchySeq ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let θ : Pred (CauchySeq ×ₜ ℚₜ) := realCOfRat q <c (realCProj ∘ s)
  let tgt : Pred (CauchySeq ×ₜ ℚₜ) :=
    existsₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (realCOfRat Mor.snd <c (realCProj ∘ (s ∘ Mor.fst))))
  let hFwd : θ ⊢ₜ tgt :=
    let n : ((CauchySeq ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let rs := realCOfRatSeqMor ∘ q
    let hRaw : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair rs s) :=
      entailsCong (Protop.Proof.refl θ) (realCLtCong (realCOfRatAsProj q) (Protop.Proof.refl _) ⟫ realCLtProj_cong rs s)
        (entailsRefl θ)
    let C := (θ ∘ Mor.fst) ∧ₜ
      ((cauchyAt (rs ∘ Mor.fst) n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt s1 n)
    let pn := ratPow2InvT n
    let eqRS : cauchyAt (rs ∘ Mor.fst) n ≅ q1 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl n) ⟫
      realCOfRatSeqAt_cong q1 n
    let hLtSn : C ⊢ₜ ((q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ cauchyAt s1 n) :=
      predCong (ratLtCong (binCong ratAdd eqRS (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
    let q' := q1 +ᵣ pn
    let hQ1LtQ' : C ⊢ₜ (q1 <ᵣ q') :=
      predCong (ratLtCong (ratAddZeroR_cong q1) (Protop.Proof.refl q')) (ratAddLtMonoR q1 (ratPow2InvPos C n))
    let hQ'LtLow : C ⊢ₜ (q' <ᵣ (cauchyAt s1 n -ᵣ pn)) :=
      let h2Lt3 : C ⊢ₜ (((q1 +ᵣ pn) +ᵣ pn) <ᵣ (q1 +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
        predCong (ratLtCong (ratAddZeroR_cong _)
          (ratPoly2 q1 pn (.add (.add (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 1))
            (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl))
          (ratAddLtMonoR ((q1 +ᵣ pn) +ᵣ pn) (ratPow2InvPos C n))
      let hSub := ratAddLtMonoL (ratLtTrans h2Lt3 hLtSn) (ratNegT pn)
      predCong (ratLtCong (ratPoly2 (q1 +ᵣ pn) pn (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _)) hSub
    let hCQ'Lt : C ⊢ₜ (realCOfRat q' <c (realCProj ∘ s1)) :=
      realCLtOfLtOfLe (iffValidBwd (realCOfRatLtIff q' (cauchyAt s1 n -ᵣ pn)) hQ'LtLow) (cauchyAtRadiusLower C s1 n)
    let witPred : Pred ((CauchySeq ×ₜ ℚₜ) ×ₜ ℚₜ) :=
      ((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (realCOfRat Mor.snd <c (realCProj ∘ (s ∘ Mor.fst)))
    let eqWit : (witPred ∘ Mor.pair (Mor.fst (X := CauchySeq ×ₜ ℚₜ) (Y := Ob.nat)) q') ≅
        ((q1 <ᵣ q') ∧ₜ (realCOfRat q' <c (realCProj ∘ s1))) :=
      andSubst (Mor.pair Mor.fst q') _ _ ⟫ andCong
        (ratLtSubst (Mor.pair Mor.fst q') _ _ ⟫ ratLtCong
          (Protop.Proof.ass q Mor.fst (Mor.pair Mor.fst q') ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _)) (Protop.Proof.pair2 _ _))
        (realCLtSubst (Mor.pair Mor.fst q') _ _ ⟫ realCLtCong
          (Protop.Proof.ass realCOfRatMor Mor.snd (Mor.pair Mor.fst q') ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 _ _))
          (Protop.Proof.ass realCProj (s ∘ Mor.fst) (Mor.pair Mor.fst q') ⟫ Proof.compCongR realCProj
            (Protop.Proof.ass s Mor.fst (Mor.pair Mor.fst q') ⟫ Proof.compCongR s (Protop.Proof.pair1 _ _))))
    let hEx1 : C ⊢ₜ (tgt ∘ Mor.fst) :=
      existsIntroSubst Mor.fst witPred q' (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqWit) (andIntro hQ1LtQ' hCQ'Lt))
    cauchyLtRelElim hRaw hEx1
  let hBwd : tgt ⊢ₜ θ :=
    let C := (tgt ∘ Mor.fst) ∧ₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (realCOfRat Mor.snd <c (realCProj ∘ (s ∘ Mor.fst))))
    let hLt := iffValidBwd (realCOfRatLtIff (q ∘ Mor.fst) Mor.snd) (andElim1Ctx (andElim2 _ _))
    let hTr := realCLtTrans hLt (andElim2Ctx (andElim2 _ _))
    let eqOut : (θ ∘ Mor.fst) ≅ (realCOfRat (q ∘ Mor.fst) <c (realCProj ∘ (s ∘ Mor.fst))) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor q Mor.fst) (Protop.Proof.ass realCProj s Mor.fst)
    existsElimCtx (entailsRefl tgt) (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) hTr)
  let eqBody : (body ∘ (realCProj ×ₘ Mor.id (X := ℚₜ))) ≅ (θ ⇔ₜ tgt) :=
    let σ := realCProj ×ₘ Mor.id (X := ℚₜ)
    let eqLhs : (cCutL ∘ σ) ≅ θ :=
      realCLtSubst σ (realCOfRat Mor.snd) Mor.fst ⟫ realCLtCong
        (Protop.Proof.ass realCOfRatMor Mor.snd σ ⟫ Proof.compCongR realCOfRatMor (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd))
        (Proof.fstProdMap realCProj Mor.id)
    let τ := ((realCProj ×ₘ Mor.id (X := ℚₜ)) ×ₘ Mor.id (X := ℚₜ))
    let eqInner : ((((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (cCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ τ) ≅
        (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (realCOfRat Mor.snd <c (realCProj ∘ (s ∘ Mor.fst)))) :=
      let pFst : ((Mor.fst ∘ Mor.fst) ∘ τ) ≅ (realCProj ∘ (s ∘ Mor.fst)) :=
        Protop.Proof.ass Mor.fst Mor.fst τ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap realCProj Mor.id) Mor.fst ⟫
        Protop.Proof.ass realCProj s Mor.fst
      let pSnd1 : ((Mor.snd ∘ Mor.fst) ∘ τ) ≅ (q ∘ Mor.fst) :=
        Protop.Proof.ass Mor.snd Mor.fst τ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫
        Proof.compCongL (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
      let pSnd2 : (Mor.snd ∘ τ) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
      andSubst τ _ _ ⟫ andCong
        (ratLtSubst τ _ _ ⟫ ratLtCong pSnd1 pSnd2)
        (Protop.Proof.ass cCutL _ τ ⟫ Proof.compCongR cCutL (Protop.Proof.pairComp _ _ τ ⟫ Protop.Proof.pairCong pFst pSnd2) ⟫
         cCutLSubst (realCProj ∘ (s ∘ Mor.fst)) Mor.snd)
    iffSubst σ _ _ ⟫ iffCong eqLhs (existsSubst σ _ ⟫ existsCong eqInner)
  quotInd cauchyEquiv (forallₜ body)
    (validCong (Protop.Proof.sym (forallSubst realCProj body ⟫ forallCong eqBody))
      (forallIntroValid (iffIntroValid hFwd hBwd))))
  (by dsimp only; exact quotInd_extEq _ _ _)

private def realCRoundU : Valid (forallₜ (Γ := ℝ_C) (X := ℚₜ)
    (cCutU ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (cCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let body := (cCutU ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (cCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))
  let s : (CauchySeq ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst
  let r : (CauchySeq ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let θ : Pred (CauchySeq ×ₜ ℚₜ) := (realCProj ∘ s) <c realCOfRat r
  let tgt : Pred (CauchySeq ×ₜ ℚₜ) :=
    existsₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ ((realCProj ∘ (s ∘ Mor.fst)) <c realCOfRat Mor.snd))
  let hFwd : θ ⊢ₜ tgt :=
    let n : ((CauchySeq ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let r1 := r ∘ Mor.fst (Y := Ob.nat)
    let rr := realCOfRatSeqMor ∘ r
    let hRaw : θ ⊢ₜ (cauchyLtRel ∘ Mor.pair s rr) :=
      entailsCong (Protop.Proof.refl θ) (realCLtCong (Protop.Proof.refl _) (realCOfRatAsProj r) ⟫ realCLtProj_cong s rr)
        (entailsRefl θ)
    let C := (θ ∘ Mor.fst) ∧ₜ
      ((cauchyAt s1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt (rr ∘ Mor.fst) n)
    let pn := ratPow2InvT n
    let eqRR : cauchyAt (rr ∘ Mor.fst) n ≅ r1 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor r Mor.fst) (Protop.Proof.refl n) ⟫
      realCOfRatSeqAt_cong r1 n
    let hSnLt : C ⊢ₜ ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ r1) :=
      predCong (ratLtCong (Protop.Proof.refl _) eqRR) (andElim2 _ _)
    let r' := r1 -ᵣ pn
    let hR'LtR1 : C ⊢ₜ (r' <ᵣ r1) :=
      predCong (ratLtCong (ratAddZeroR_cong r') (ratPoly2 r1 pn (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLtMonoR r' (ratPow2InvPos C n))
    let hUpLtR' : C ⊢ₜ ((cauchyAt s1 n +ᵣ pn) <ᵣ r') :=
      let h2Lt3 : C ⊢ₜ (((cauchyAt s1 n +ᵣ pn) +ᵣ pn) <ᵣ (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
        predCong (ratLtCong (ratAddZeroR_cong _)
          (ratPoly2 (cauchyAt s1 n) pn (.add (.add (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 1))
            (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl))
          (ratAddLtMonoR ((cauchyAt s1 n +ᵣ pn) +ᵣ pn) (ratPow2InvPos C n))
      let hSub := ratAddLtMonoL (ratLtTrans h2Lt3 hSnLt) (ratNegT pn)
      predCong (ratLtCong (ratPoly2 (cauchyAt s1 n +ᵣ pn) pn (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _)) hSub
    let hCSLtR' : C ⊢ₜ ((realCProj ∘ s1) <c realCOfRat r') :=
      realCLtOfLeOfLt (cauchyAtRadiusUpper C s1 n) (iffValidBwd (realCOfRatLtIff (cauchyAt s1 n +ᵣ pn) r') hUpLtR')
    let witPred : Pred ((CauchySeq ×ₜ ℚₜ) ×ₜ ℚₜ) :=
      (Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ ((realCProj ∘ (s ∘ Mor.fst)) <c realCOfRat Mor.snd)
    let eqWit : (witPred ∘ Mor.pair (Mor.fst (X := CauchySeq ×ₜ ℚₜ) (Y := Ob.nat)) r') ≅
        ((r' <ᵣ r1) ∧ₜ ((realCProj ∘ s1) <c realCOfRat r')) :=
      andSubst (Mor.pair Mor.fst r') _ _ ⟫ andCong
        (ratLtSubst (Mor.pair Mor.fst r') _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _)
          (Protop.Proof.ass r Mor.fst (Mor.pair Mor.fst r') ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _)))
        (realCLtSubst (Mor.pair Mor.fst r') _ _ ⟫ realCLtCong
          (Protop.Proof.ass realCProj (s ∘ Mor.fst) (Mor.pair Mor.fst r') ⟫ Proof.compCongR realCProj
            (Protop.Proof.ass s Mor.fst (Mor.pair Mor.fst r') ⟫ Proof.compCongR s (Protop.Proof.pair1 _ _)))
          (Protop.Proof.ass realCOfRatMor Mor.snd (Mor.pair Mor.fst r') ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 _ _)))
    let hEx1 : C ⊢ₜ (tgt ∘ Mor.fst) :=
      existsIntroSubst Mor.fst witPred r' (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqWit) (andIntro hR'LtR1 hCSLtR'))
    cauchyLtRelElim hRaw hEx1
  let hBwd : tgt ⊢ₜ θ :=
    let C := (tgt ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ ((realCProj ∘ (s ∘ Mor.fst)) <c realCOfRat Mor.snd))
    let hLt := iffValidBwd (realCOfRatLtIff Mor.snd (r ∘ Mor.fst)) (andElim1Ctx (andElim2 _ _))
    let hTr := realCLtTrans (andElim2Ctx (andElim2 _ _)) hLt
    let eqOut : (θ ∘ Mor.fst) ≅ ((realCProj ∘ (s ∘ Mor.fst)) <c realCOfRat (r ∘ Mor.fst)) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCProj s Mor.fst) (Protop.Proof.ass realCOfRatMor r Mor.fst)
    existsElimCtx (entailsRefl tgt) (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) hTr)
  let eqBody : (body ∘ (realCProj ×ₘ Mor.id (X := ℚₜ))) ≅ (θ ⇔ₜ tgt) :=
    let σ := realCProj ×ₘ Mor.id (X := ℚₜ)
    let eqLhs : (cCutU ∘ σ) ≅ θ :=
      realCLtSubst σ Mor.fst (realCOfRat Mor.snd) ⟫ realCLtCong
        (Proof.fstProdMap realCProj Mor.id)
        (Protop.Proof.ass realCOfRatMor Mor.snd σ ⟫ Proof.compCongR realCOfRatMor (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd))
    let τ := ((realCProj ×ₘ Mor.id (X := ℚₜ)) ×ₘ Mor.id (X := ℚₜ))
    let eqInner : (((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (cCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ τ) ≅
        ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ ((realCProj ∘ (s ∘ Mor.fst)) <c realCOfRat Mor.snd)) :=
      let pFst : ((Mor.fst ∘ Mor.fst) ∘ τ) ≅ (realCProj ∘ (s ∘ Mor.fst)) :=
        Protop.Proof.ass Mor.fst Mor.fst τ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap σ Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap realCProj Mor.id) Mor.fst ⟫
        Protop.Proof.ass realCProj s Mor.fst
      let pSnd1 : ((Mor.snd ∘ Mor.fst) ∘ τ) ≅ (r ∘ Mor.fst) :=
        Protop.Proof.ass Mor.snd Mor.fst τ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
        Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫
        Proof.compCongL (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd) Mor.fst
      let pSnd2 : (Mor.snd ∘ τ) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
      andSubst τ _ _ ⟫ andCong
        (ratLtSubst τ _ _ ⟫ ratLtCong pSnd2 pSnd1)
        (Protop.Proof.ass cCutU _ τ ⟫ Proof.compCongR cCutU (Protop.Proof.pairComp _ _ τ ⟫ Protop.Proof.pairCong pFst pSnd2) ⟫
         cCutUSubst (realCProj ∘ (s ∘ Mor.fst)) Mor.snd)
    iffSubst σ _ _ ⟫ iffCong eqLhs (existsSubst σ _ ⟫ existsCong eqInner)
  quotInd cauchyEquiv (forallₜ body)
    (validCong (Protop.Proof.sym (forallSubst realCProj body ⟫ forallCong eqBody))
      (forallIntroValid (iffIntroValid hFwd hBwd))))
  (by dsimp only; exact quotInd_extEq _ _ _)

private def realCOrd : Valid (forallₜ (Γ := ℝ_C) (X := ℚₜ ×ₜ ℚₜ)
    (((cCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (cCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
     ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let x : (ℝ_C ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℝ_C := Mor.fst
  let q : (ℝ_C ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : (ℝ_C ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let hyp := (cCutL ∘ Mor.pair x q) ∧ₜ (cCutU ∘ Mor.pair x r)
  let hQLtX : hyp ⊢ₜ (realCOfRat q <c x) := entailsCong (Protop.Proof.refl hyp) (cCutLSubst x q) (andElim1 _ _)
  let hXLtR : hyp ⊢ₜ (x <c realCOfRat r) := entailsCong (Protop.Proof.refl hyp) (cCutUSubst x r) (andElim2 _ _)
  forallIntroValid (impIntroValid (iffValidFwd (realCOfRatLtIff q r) (realCLtTrans hQLtX hXLtR))))
  (by dsimp only; exact forallIntroValid_extEq _)

private def realCLtLocated : Valid (forallₜ (Γ := ℝ_C) (X := ℚₜ ×ₜ ℚₜ)
    (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
     ((cCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (cCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let body := (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
    ((cCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (cCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))
  let s : (CauchySeq ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ CauchySeq := Mor.fst
  let q : (CauchySeq ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : (CauchySeq ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let C := q <ᵣ r
  let hDiffPos : C ⊢ₜ (ratZeroT <ᵣ (r -ᵣ q)) := iffValidFwd (ratSubPosIff q r) (entailsRefl C)
  let w := ratPow2InvWitnessFast (r -ᵣ q)
  let k1 := natSucT w
  let k := natSucT (natSucT k1)
  let p1 := ratPow2InvT k1
  let pk := ratPow2InvT k
  let hPowLt : C ⊢ₜ (ratPow2InvT w <ᵣ (r -ᵣ q)) := ratPow2InvLtFast hDiffPos
  let hHalfLt : C ⊢ₜ (p1 <ᵣ ratHalf (r -ᵣ q)) :=
    let hMul := ratMulLtMonoR hPowLt (ratPow2InvPos C (natSucT natZeroT))
    let eqL : (ratPow2InvT w *ᵣ ratPow2InvT (natSucT natZeroT)) ≅ p1 :=
      binCong ratMul (Protop.Proof.sym (ratPow2InvHalf_cong w)) (Protop.Proof.refl _) ⟫
      ratPoly2 p1 (ratPow2InvT (natSucT natZeroT))
        (.mul (.add (.atom 0) (.atom 0)) (.atom 1))
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
      ratHalfAddSelf_cong p1
    predCong (ratLtCong eqL (Protop.Proof.refl _)) hMul
  let h3PkLtHalf : C ⊢ₜ ((pk +ᵣ (pk +ᵣ pk)) <ᵣ ratHalf (r -ᵣ q)) :=
    let h3Lt4 : C ⊢ₜ ((pk +ᵣ (pk +ᵣ pk)) <ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk))) :=
      predCong (ratLtCong (ratAddZeroR_cong _)
        (ratPoly1 pk (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.atom 0))
          (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) rfl))
        (ratAddLtMonoR (pk +ᵣ (pk +ᵣ pk)) (ratPow2InvPos C k))
    ratLtTrans (predCong (ratLtCong (Protop.Proof.refl _) (ratPow2InvFour_cong w)) h3Lt4) hHalfLt
  let m := ratHalf (q +ᵣ r)
  let sk := cauchyAt s k
  let hDec := entailsOfValid C (ratLeDecidable m sk)
  let hDisj : C ⊢ₜ ((realCOfRat q <c (realCProj ∘ s)) ∨ₜ ((realCProj ∘ s) <c realCOfRat r)) :=
    orElimCtx hDec
      (let C1 := C ∧ₜ (m ≤ᵣ sk)
       let eqMid : (q +ᵣ ratHalf (r -ᵣ q)) ≅ m :=
         binCong ratAdd (Protop.Proof.sym (ratHalfAddSelf_cong q)) (Protop.Proof.refl _) ⟫
         ratPoly3 q r (ratPow2InvT (natSucT natZeroT))
           (.add (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 0) (.atom 2))) (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)))
           (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl
       let hQLtM : C1 ⊢ₜ ((q +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ m) :=
         predCong (ratLtCong (ratAddComm_cong (pk +ᵣ (pk +ᵣ pk)) q) (ratAddComm_cong (ratHalf (r -ᵣ q)) q ⟫ eqMid))
           (ratAddLtMonoL (entailsTrans (andElim1 _ _) h3PkLtHalf) q)
       let hLtSk := ratLtOfLtOfLe hQLtM (andElim2 _ _)
       let hRaw := cauchyLtRelIntro k (predCong (ratLtCong (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong q k)) (Protop.Proof.refl _)) (Protop.Proof.refl sk)) hLtSk)
       orIntro1Ctx (entailsCong (Protop.Proof.refl C1) (Protop.Proof.sym (realCLtCong (realCOfRatAsProj q) (Protop.Proof.refl _) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ q) s)) hRaw))
      (let C2 := C ∧ₜ (¬ₜ (m ≤ᵣ sk))
       let hSkLtM : C2 ⊢ₜ (sk <ᵣ m) := ratNotLeToLt (andElim2 _ _)
       let hSum := ratLtTrans (ratAddLtMonoR sk (entailsTrans (andElim1 _ _) h3PkLtHalf)) (ratAddLtMonoL hSkLtM (ratHalf (r -ᵣ q)))
       let eqMR : (m +ᵣ ratHalf (r -ᵣ q)) ≅ r :=
         ratPoly3 q r (ratPow2InvT (natSucT natZeroT))
           (.add (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) (.mul (.sub (.atom 1) (.atom 0)) (.atom 2)))
           (.add (.mul (.atom 1) (.atom 2)) (.mul (.atom 1) (.atom 2))) rfl ⟫
         ratHalfAddSelf_cong r
       let hRaw := cauchyLtRelIntro k (predCong (ratLtCong (Protop.Proof.refl _) (eqMR ⟫ Protop.Proof.sym (realCOfRatSeqAt_cong r k))) hSum)
       orIntro2Ctx (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (realCLtCong (Protop.Proof.refl _) (realCOfRatAsProj r) ⟫ realCLtProj_cong s (realCOfRatSeqMor ∘ r))) hRaw))
  let σ := realCProj ×ₘ Mor.id (X := ℚₜ ×ₜ ℚₜ)
  let eqBody : (body ∘ σ) ≅ (C ⇒ₜ ((realCOfRat q <c (realCProj ∘ s)) ∨ₜ ((realCProj ∘ s) <c realCOfRat r))) :=
    let pQ : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ q :=
      Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd)
    let pR : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ r :=
      Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId Mor.snd)
    let pX : (Mor.fst ∘ σ) ≅ (realCProj ∘ s) := Proof.fstProdMap realCProj Mor.id
    impSubst σ _ _ ⟫ impCong
      (ratLtSubst σ _ _ ⟫ ratLtCong pQ pR)
      (orSubst σ _ _ ⟫ orCong
        (Protop.Proof.ass cCutL _ σ ⟫ Proof.compCongR cCutL (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong pX pQ) ⟫
         cCutLSubst (realCProj ∘ s) q)
        (Protop.Proof.ass cCutU _ σ ⟫ Proof.compCongR cCutU (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong pX pR) ⟫
         cCutUSubst (realCProj ∘ s) r))
  quotInd cauchyEquiv (forallₜ body)
    (validCong (Protop.Proof.sym (forallSubst realCProj body ⟫ forallCong eqBody))
      (forallIntroValid (impIntroValid hDisj))))
  (by dsimp only; exact quotInd_extEq _ _ _)

private theorem cauchyToDedekindValid_isPure :
    (realCInhabL.isPure = Bool.true) ∧ (realCInhabU.isPure = Bool.true) ∧
    (realCRoundL.isPure = Bool.true) ∧ (realCRoundU.isPure = Bool.true) ∧
    (realCOrd.isPure = Bool.true) ∧ (realCLtLocated.isPure = Bool.true) := by
  have ⟨hCL, hCU, hCS⟩ := @cCutHelpers_isPure
  have _ := @quotInd_isPure; have _ := cauchyEquiv_isPure; have _ := realCProj_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @ratPow2InvSucLt_isPure; have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvFour_cong_isPure
  have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalf_isPure
  have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvWitnessFast_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtTrans_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @realCLtProj_cong_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtSubst_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure
  have _ := @cauchyModulus_isPure; have _ := @ratAbsSubLeIff_isPure
  have _ := @ratPow2InvHalfR_cong_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratPoly4_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddComm_cong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @predCong_isPure; have _ := @cauchyAt_isPure; have _ := cauchySeq_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := realCLtOp_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfRatSeqMor_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure
  have _ := @existsIntroSubst_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def cauchyToDedekind : ℝ_C ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk cCutL cCutU realCInhabL realCInhabU realCRoundL realCRoundU realCOrd realCLtLocated)
  (by dsimp only [realDMk, compLift]; rfl)

private theorem cauchyToDedekind_shape : cauchyToDedekind.shape = .other :=
  Mor.delayOther_shape _ _

theorem cauchyToDedekind_isPure : cauchyToDedekind.isPure = Bool.true := by
  have _ := @realDMk_isPure
  have ⟨hCL, hCU, _⟩ := @cCutHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := cauchyToDedekindValid_isPure
  have _ := realCOb_isPure; have _ := ratOb_isPure
  prove_pure

def cauchyToDedekindL_cong {Γ : Ob} (x : Γ ⟶ ℝ_C) (q : Γ ⟶ ℚₜ) :
    cutL (cauchyToDedekind ∘ x) q ≅ (realCOfRat q <c x) :=
  realDMkCompL_cong cCutL cCutU x q ⟫ cCutLSubst x q

def cauchyToDedekindU_cong {Γ : Ob} (x : Γ ⟶ ℝ_C) (r : Γ ⟶ ℚₜ) :
    cutU (cauchyToDedekind ∘ x) r ≅ (x <c realCOfRat r) :=
  realDMkCompU_cong cCutL cCutU x r ⟫ cCutUSubst x r

theorem cauchyToDedekindL_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {q : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (cauchyToDedekindL_cong x q).isPure = Bool.true := by
  have ⟨_, _, hCS⟩ := @cCutHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := cauchyToDedekindValid_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem cauchyToDedekindU_cong_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {r : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (cauchyToDedekindU_cong x r).isPure = Bool.true := by
  have ⟨_, _, hCS⟩ := @cCutHelpers_isPure
  have ⟨h1, h2, h3, h4, h5, h6⟩ := cauchyToDedekindValid_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  prove_pure

private def cauchyToDedekindLeIffUniv :
    Valid (((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) ⇔ₜ
           (Mor.fst ≤c Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let hFwd : ((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) ⊢ₜ (Mor.fst ≤c Mor.snd) :=
    let qm := realCProj ×ₘ realCProj
    let s : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.fst
    let t : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.snd
    let ant := (cauchyToDedekind ∘ (realCProj ∘ s)) ≤d (cauchyToDedekind ∘ (realCProj ∘ t))
    let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let ant1 := ant ∘ Mor.fst (Y := Ob.nat)
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat)
    let sn := cauchyAt s1 n; let tn := cauchyAt t1 n; let pn := ratPow2InvT n
    let hLeStep : ant1 ⊢ₜ (sn ≤ᵣ (tn +ᵣ (pn +ᵣ pn))) :=
      orElimCtx (entailsOfValid ant1 (ratLeDecidable sn (tn +ᵣ (pn +ᵣ pn)))) (andElim2 _ _)
        (let C := ant1 ∧ₜ (¬ₜ (sn ≤ᵣ (tn +ᵣ (pn +ᵣ pn))))
         let hGt := ratNotLeToLt (andElim2 _ _)
         let p := tn +ᵣ pn
         let hPLtLow : C ⊢ₜ (p <ᵣ (sn -ᵣ pn)) :=
           let hSub := ratAddLtMonoL hGt (ratNegT pn)
           predCong (ratLtCong (ratPoly2 tn pn (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl) (Protop.Proof.refl _)) hSub
         let hCP1 := realCLtOfLtOfLe (iffValidBwd (realCOfRatLtIff p (sn -ᵣ pn)) hPLtLow) (cauchyAtRadiusLower C s1 n)
         let hAnt1 : C ⊢ₜ ((cauchyToDedekind ∘ (realCProj ∘ s1)) ≤d (cauchyToDedekind ∘ (realCProj ∘ t1))) :=
           entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl ant1)
             (realDLeSubst Mor.fst _ _ ⟫ realDLeCong
               (Protop.Proof.ass cauchyToDedekind (realCProj ∘ s) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s Mor.fst))
               (Protop.Proof.ass cauchyToDedekind (realCProj ∘ t) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj t Mor.fst)))
             (entailsRefl ant1))
         let hCutS : C ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s1)) p :=
           entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cauchyToDedekindL_cong (realCProj ∘ s1) p)) hCP1
         let hCutT : C ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ t1)) p := realDLeElim hAnt1 hCutS
         let hCP2 : C ⊢ₜ (realCOfRat p <c (realCProj ∘ t1)) :=
           entailsCong (Protop.Proof.refl C) (cauchyToDedekindL_cong (realCProj ∘ t1) p) hCutT
         let hContra : C ⊢ₜ (realCOfRat p <c realCOfRat p) :=
           realCLtOfLtOfLe hCP2 (cauchyAtRadiusUpper C t1 n)
         ffElimCtx (realCLtIrrefl hContra) (sn ≤ᵣ (tn +ᵣ (pn +ᵣ pn))))
    let hProj := entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym (realCLeProj_cong s t)) (cauchyLeRelIntro hLeStep)
    let eqImp : ((((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) ⇒ₜ (Mor.fst ≤c Mor.snd)) ∘ qm) ≅
        (ant ⇒ₜ ((realCProj ∘ s) ≤c (realCProj ∘ t))) :=
      impSubst qm _ _ ⟫ impCong
        (realDLeSubst qm _ _ ⟫ realDLeCong
          (Protop.Proof.ass cauchyToDedekind Mor.fst qm ⟫ Proof.compCongR cauchyToDedekind (Proof.fstProdMap realCProj realCProj))
          (Protop.Proof.ass cauchyToDedekind Mor.snd qm ⟫ Proof.compCongR cauchyToDedekind (Proof.sndProdMap realCProj realCProj)))
        (realCLeSubst qm _ _ ⟫ realCLeCong (Proof.fstProdMap realCProj realCProj) (Proof.sndProdMap realCProj realCProj))
    let predUniv : Pred (ℝ_C ×ₜ ℝ_C) := ((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) ⇒ₜ (Mor.fst ≤c Mor.snd)
    let hImp := entailsOfValid ((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd))
      (quotInd2 cauchyEquiv cauchyEquiv predUniv (validCong (Protop.Proof.sym eqImp) (impIntroValid hProj)))
    impElim hImp (entailsRefl _)
  let hBwd : (Mor.fst ≤c Mor.snd) ⊢ₜ ((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) :=
    let C := ((Mor.fst (X := ℝ_C) (Y := ℝ_C) ≤c Mor.snd) ∘ Mor.fst (Y := ℚₜ)) ∧ₜ
      cutL ((cauchyToDedekind ∘ Mor.fst) ∘ Mor.fst) Mor.snd
    let x1 := (Mor.fst (X := ℝ_C) (Y := ℝ_C)) ∘ Mor.fst (Y := ℚₜ)
    let y1 := (Mor.snd (X := ℝ_C) (Y := ℝ_C)) ∘ Mor.fst (Y := ℚₜ)
    let q : ((ℝ_C ×ₜ ℝ_C) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let hLe : C ⊢ₜ (x1 ≤c y1) := entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realCLeSubst Mor.fst Mor.fst Mor.snd) (entailsRefl _))
    let hQLtX : C ⊢ₜ (realCOfRat q <c x1) :=
      entailsCong (Protop.Proof.refl C) (cutLCong (Protop.Proof.ass cauchyToDedekind Mor.fst Mor.fst) (Protop.Proof.refl q) ⟫ cauchyToDedekindL_cong x1 q) (andElim2 _ _)
    realDLeIntro (entailsCong (Protop.Proof.refl C)
      (Protop.Proof.sym (cutLCong (Protop.Proof.ass cauchyToDedekind Mor.snd Mor.fst) (Protop.Proof.refl q) ⟫ cauchyToDedekindL_cong y1 q))
      (realCLtOfLtOfLe hQLtX hLe))
  iffIntroValid hFwd hBwd)
  (by dsimp only [iffIntroValid]; exact andIntroValid_extEq _ _)

def cauchyToDedekindLeIff {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    Valid (((cauchyToDedekind ∘ x) ≤d (cauchyToDedekind ∘ y)) ⇔ₜ (x ≤c y)) :=
  let σ := Mor.pair x y
  let eqP : ((((cauchyToDedekind ∘ Mor.fst) ≤d (cauchyToDedekind ∘ Mor.snd)) ⇔ₜ (Mor.fst ≤c Mor.snd)) ∘ σ) ≅
      (((cauchyToDedekind ∘ x) ≤d (cauchyToDedekind ∘ y)) ⇔ₜ (x ≤c y)) :=
    iffSubst σ _ _ ⟫ iffCong
      (realDLeSubst σ _ _ ⟫ realDLeCong
        (Protop.Proof.ass cauchyToDedekind Mor.fst σ ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.pair1 x y))
        (Protop.Proof.ass cauchyToDedekind Mor.snd σ ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.pair2 x y)))
      (realCLeSubst σ _ _ ⟫ realCLeCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y))
  validCong eqP (validSubst σ cauchyToDedekindLeIffUniv)

def cauchyToDedekind_mono {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    (h : θ ⊢ₜ ((cauchyToDedekind ∘ x) =ₜ (cauchyToDedekind ∘ y))) : θ ⊢ₜ (x =ₜ y) :=
  let hLe1 : θ ⊢ₜ ((cauchyToDedekind ∘ x) ≤d (cauchyToDedekind ∘ y)) :=
    predEqCongR realDLeOp _ h (realDLeRefl θ (cauchyToDedekind ∘ x))
  let hLe2 : θ ⊢ₜ ((cauchyToDedekind ∘ y) ≤d (cauchyToDedekind ∘ x)) :=
    predEqCongL realDLeOp h _ (realDLeRefl θ (cauchyToDedekind ∘ x))
  realCLeAntisym (iffValidFwd (cauchyToDedekindLeIff x y) hLe1) (iffValidFwd (cauchyToDedekindLeIff y x) hLe2)

def cauchyToDedekindLtIff {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    Valid (((cauchyToDedekind ∘ x) <d (cauchyToDedekind ∘ y)) ⇔ₜ (x <c y)) :=
  let hFwd : ((cauchyToDedekind ∘ x) <d (cauchyToDedekind ∘ y)) ⊢ₜ (x <c y) :=
    realDLtElim (entailsRefl _)
      (let hXU := entailsCong (Protop.Proof.refl _) (cutUCong (Protop.Proof.ass cauchyToDedekind x Mor.fst) (Protop.Proof.refl _) ⟫ cauchyToDedekindU_cong (x ∘ Mor.fst) Mor.snd) (andElim1Ctx (andElim2 _ _))
       let hYL := entailsCong (Protop.Proof.refl _) (cutLCong (Protop.Proof.ass cauchyToDedekind y Mor.fst) (Protop.Proof.refl _) ⟫ cauchyToDedekindL_cong (y ∘ Mor.fst) Mor.snd) (andElim2Ctx (andElim2 _ _))
       entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (realCLtSubst Mor.fst x y)) (realCLtTrans hXU hYL))
  let hBwdUniv : (Mor.fst (X := ℝ_C) (Y := ℝ_C) <c Mor.snd) ⊢ₜ ((cauchyToDedekind ∘ Mor.fst) <d (cauchyToDedekind ∘ Mor.snd)) :=
    let qm := realCProj ×ₘ realCProj
    let s : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.fst
    let t : (CauchySeq ×ₜ CauchySeq) ⟶ CauchySeq := Mor.snd
    let ant := (realCProj ∘ s) <c (realCProj ∘ t)
    let hRaw := entailsCong (Protop.Proof.refl ant) (realCLtProj_cong s t) (entailsRefl ant)
    let n : ((CauchySeq ×ₜ CauchySeq) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat)
    let C := (ant ∘ Mor.fst) ∧ₜ
      ((cauchyAt s1 n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ cauchyAt t1 n)
    let pn := ratPow2InvT n
    let hpn := ratHalf pn
    let q := cauchyAt s1 n +ᵣ (pn +ᵣ hpn)
    let hHPos : C ⊢ₜ (ratZeroT <ᵣ hpn) := ratMulPos (ratPow2InvPos C n) (ratPow2InvPos C (natSucT natZeroT))
    let hHLtPn : C ⊢ₜ (hpn <ᵣ pn) :=
      predCong (ratLtCong (ratAddZeroR_cong hpn) (ratHalfAddSelf_cong pn)) (ratAddLtMonoR hpn hHPos)
    let hUpLtQ : C ⊢ₜ ((cauchyAt s1 n +ᵣ pn) <ᵣ q) :=
      predCong (ratLtCong (ratAddZeroR_cong _) (ratPoly3 (cauchyAt s1 n) pn hpn (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.add (.atom 0) (.add (.atom 1) (.atom 2))) rfl))
        (ratAddLtMonoR (cauchyAt s1 n +ᵣ pn) hHPos)
    let hQLtLow : C ⊢ₜ (q <ᵣ (cauchyAt t1 n -ᵣ pn)) :=
      let hQ2 : C ⊢ₜ ((q +ᵣ pn) <ᵣ (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn)))) :=
        predCong (ratLtCong (ratPoly3 (cauchyAt s1 n) pn hpn (.add (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 2)) (.add (.add (.atom 0) (.add (.atom 1) (.atom 2))) (.atom 1)) rfl)
          (ratPoly2 (cauchyAt s1 n) pn (.add (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) rfl))
          (ratAddLtMonoR (cauchyAt s1 n +ᵣ (pn +ᵣ pn)) hHLtPn)
      let hSub := ratAddLtMonoL (ratLtTrans hQ2 (andElim2 _ _)) (ratNegT pn)
      predCong (ratLtCong (ratPoly2 q pn (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _)) hSub
    let hXU := entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cauchyToDedekindU_cong (realCProj ∘ s1) q))
      (realCLtOfLeOfLt (cauchyAtRadiusUpper C s1 n) (iffValidBwd (realCOfRatLtIff (cauchyAt s1 n +ᵣ pn) q) hUpLtQ))
    let hYL := entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (cauchyToDedekindL_cong (realCProj ∘ t1) q))
      (realCLtOfLtOfLe (iffValidBwd (realCOfRatLtIff q (cauchyAt t1 n -ᵣ pn)) hQLtLow) (cauchyAtRadiusLower C t1 n))
    let hRes : C ⊢ₜ (((cauchyToDedekind ∘ (realCProj ∘ s)) <d (cauchyToDedekind ∘ (realCProj ∘ t))) ∘ Mor.fst) :=
      entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDLtSubst Mor.fst _ _ ⟫ realDLtCong
        (Protop.Proof.ass cauchyToDedekind (realCProj ∘ s) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s Mor.fst))
        (Protop.Proof.ass cauchyToDedekind (realCProj ∘ t) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj t Mor.fst))))
        (realDLtIntro q hXU hYL)
    let eqImp : (((Mor.fst <c Mor.snd) ⇒ₜ ((cauchyToDedekind ∘ Mor.fst) <d (cauchyToDedekind ∘ Mor.snd))) ∘ qm) ≅
        (ant ⇒ₜ ((cauchyToDedekind ∘ (realCProj ∘ s)) <d (cauchyToDedekind ∘ (realCProj ∘ t)))) :=
      impSubst qm _ _ ⟫ impCong
        (realCLtSubst qm _ _ ⟫ realCLtCong (Proof.fstProdMap realCProj realCProj) (Proof.sndProdMap realCProj realCProj))
        (realDLtSubst qm _ _ ⟫ realDLtCong
          (Protop.Proof.ass cauchyToDedekind Mor.fst qm ⟫ Proof.compCongR cauchyToDedekind (Proof.fstProdMap realCProj realCProj))
          (Protop.Proof.ass cauchyToDedekind Mor.snd qm ⟫ Proof.compCongR cauchyToDedekind (Proof.sndProdMap realCProj realCProj)))
    let predUniv : Pred (ℝ_C ×ₜ ℝ_C) := (Mor.fst <c Mor.snd) ⇒ₜ ((cauchyToDedekind ∘ Mor.fst) <d (cauchyToDedekind ∘ Mor.snd))
    let hImpUniv := entailsOfValid (Mor.fst (X := ℝ_C) (Y := ℝ_C) <c Mor.snd)
      (quotInd2 cauchyEquiv cauchyEquiv predUniv (validCong (Protop.Proof.sym eqImp) (impIntroValid (cauchyLtRelElim hRaw hRes))))
    impElim hImpUniv (entailsRefl _)
  let σ := Mor.pair x y
  let hImp := entailsCong
    (realCLtSubst σ _ _ ⟫ realCLtCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y))
    (realDLtSubst σ _ _ ⟫ realDLtCong
      (Protop.Proof.ass cauchyToDedekind Mor.fst σ ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.pair1 x y))
      (Protop.Proof.ass cauchyToDedekind Mor.snd σ ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.pair2 x y)))
    (entailsSubst σ hBwdUniv)
  iffIntroValid hFwd hImp

theorem cauchyToDedekindLeIff_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindLeIff x y).isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure; have _ := @cauchyToDedekindL_cong_isPure
  have _ := @quotInd2_isPure; have _ := cauchyEquiv_isPure; have _ := realCProj_isPure
  have _ := @realDLeIntro_isPure; have _ := @realDLeElim_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLtIrrefl_isPure; have _ := @realCLeSubst_isPure; have _ := @realCLeCong_isPure
  have _ := @realCLeProj_cong_isPure; have _ := @cauchyLeRelIntro_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @ratLeDecidable_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @iffValidBwd_isPure
  have _ := @cauchyAt_isPure; have _ := cauchySeq_isPure; have _ := realCOb_isPure; have _ := realDOb_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure; have _ := realDLeOp_isPure; have _ := realCLeOp_isPure; have _ := realCLtOp_isPure
  have _ := realCOfRatMor_isPure; have _ := ratLeOp_isPure; have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  prove_pure

theorem cauchyToDedekind_mono_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C}
    {h : θ ⊢ₜ ((cauchyToDedekind ∘ x) =ₜ (cauchyToDedekind ∘ y))} (hh : h.isPure = Bool.true) :
    (cauchyToDedekind_mono h).isPure = Bool.true := by
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @realDLeRefl_isPure; have _ := @realCLeAntisym_isPure
  have _ := @predEqCongR_isPure; have _ := @predEqCongL_isPure; have _ := @iffValidFwd_isPure
  have _ := realDLeOp_isPure; have _ := realDOb_isPure; have _ := realCOb_isPure; have _ := cauchyToDedekind_isPure
  prove_pure

theorem cauchyToDedekindLtIff_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindLtIff x y).isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure; have _ := @cauchyToDedekindL_cong_isPure; have _ := @cauchyToDedekindU_cong_isPure
  have _ := @realDLtElim_isPure; have _ := @realDLtIntro_isPure
  have _ := @realCLtTrans_isPure; have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCLtOfLeOfLt_isPure; have _ := @realCLtOfLtOfLe_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure
  have _ := @quotInd2_isPure; have _ := cauchyEquiv_isPure; have _ := realCProj_isPure
  have _ := @ratHalf_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratMulPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @iffValidBwd_isPure; have _ := @cauchyAt_isPure
  have _ := cauchySeq_isPure; have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := realDLtOp_isPure; have _ := realCLtOp_isPure; have _ := realCOfRatMor_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratPow2Inv_isPure; have _ := ratLtOp_isPure
  prove_pure

def realDSubLeIff {Γ : Ob} (a b c : Γ ⟶ ℝ_D) :
    Valid (((a -d b) ≤d c) ⇔ₜ (a ≤d (b +d c))) :=
  let hFwd : ((a -d b) ≤d c) ⊢ₜ (a ≤d (b +d c)) :=
    let θ := (a -d b) ≤d c
    realDLeIntro
      (let C := (θ ∘ Mor.fst) ∧ₜ cutL (a ∘ Mor.fst) Mor.snd
       let a1 := a ∘ Mor.fst (Y := ℚₜ); let b1 := b ∘ Mor.fst (Y := ℚₜ); let c1 := c ∘ Mor.fst (Y := ℚₜ)
       let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let hΘ1 : C ⊢ₜ ((a1 -d b1) ≤d c1) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realDLeSubst Mor.fst _ _ ⟫ realDLeCong
           (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a (realDNegT b) Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.refl a1) (Protop.Proof.ass realDNeg b Mor.fst))) (Protop.Proof.refl c1)) (entailsRefl _))
       let hExA := realDRoundedLFwd (andElim2 _ _)
       let C2 := (C ∘ Mor.fst) ∧ₜ ((q ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (a1 ∘ Mor.fst) Mor.snd)
       let u : ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let a2 := a1 ∘ Mor.fst; let b2 := b1 ∘ Mor.fst; let c2 := c1 ∘ Mor.fst; let q2 := q ∘ Mor.fst
       let hΘ2 : C2 ⊢ₜ ((a2 -d b2) ≤d c2) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (realDLeSubst Mor.fst _ _ ⟫ realDLeCong
           (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a1 (realDNegT b1) Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.refl a2) (Protop.Proof.ass realDNeg b1 Mor.fst))) (Protop.Proof.refl c2)) (entailsSubst Mor.fst hΘ1))
       let hEpsPos : C2 ⊢ₜ (ratZeroT <ᵣ (u -ᵣ q2)) := iffValidFwd (ratSubPosIff q2 u) (andElim1Ctx (andElim2 _ _))
       let k2 := ratPow2InvWitnessFast (u -ᵣ q2)
       let hBrB := dedekindBracketEx C2 b2 k2
       let C3 := (C2 ∘ Mor.fst) ∧ₜ bracketTarget b2 k2
       let a3 := a2 ∘ Mor.fst; let b3 := b2 ∘ Mor.fst; let c3 := c2 ∘ Mor.fst; let q3 := q2 ∘ Mor.fst; let u3 := u ∘ Mor.fst
       let k3 := k2 ∘ Mor.fst
       let p : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let r : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
       let hPowLt : C3 ⊢ₜ ((r -ᵣ p) <ᵣ (u3 -ᵣ q3)) :=
         let eqW : ratPow2InvT k3 ≅ ratPow2InvT (ratPow2InvWitnessFast (u3 -ᵣ q3)) :=
           ratPow2InvCong (ratPow2InvWitnessFastSubst Mor.fst (u -ᵣ q2) ⟫ ratPow2InvWitnessFastCong (binComp ratAdd Mor.fst u (ratNegT q2) ⟫
             binCong ratAdd (Protop.Proof.refl u3) (Protop.Proof.ass ratNeg q2 Mor.fst)))
         ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) eqW) (andElim2Ctx (andElim2Ctx (andElim2 _ _))))
           (ratPow2InvLtFast (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst))
             (ratLtSubst Mor.fst ratZeroT (u -ᵣ q2) ⟫ ratLtCong (ratZeroSubst Mor.fst) (binComp ratAdd Mor.fst u (ratNegT q2) ⟫
               binCong ratAdd (Protop.Proof.refl u3) (Protop.Proof.ass ratNeg q2 Mor.fst))) (entailsSubst Mor.fst hEpsPos))))
       let hCutA3 : C3 ⊢ₜ cutL a3 u3 :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (cutLSubst Mor.fst a2 u) (entailsSubst Mor.fst (andElim2Ctx (andElim2 _ _))))
       let hCutB3 : C3 ⊢ₜ cutL b3 p := andElim1Ctx (andElim2 _ _)
       let hNegR : C3 ⊢ₜ cutL (realDNegT b3) (ratNegT r) :=
         entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (realDNegL_cong b3 (ratNegT r) ⟫ cutUCong (Protop.Proof.refl b3) (ratNegNeg_cong r)))
           (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
       let δ := (u3 -ᵣ q3) -ᵣ (r -ᵣ p)
       let hδPos : C3 ⊢ₜ (ratZeroT <ᵣ δ) := iffValidFwd (ratSubPosIff (r -ᵣ p) (u3 -ᵣ q3)) hPowLt
       let ε := ratHalf δ
       let hεPos : C3 ⊢ₜ (ratZeroT <ᵣ ε) := ratMulPos hδPos (ratPow2InvPos C3 (natSucT natZeroT))
       let w := (u3 -ᵣ r) -ᵣ ε
       let hWLt : C3 ⊢ₜ (w <ᵣ (u3 +ᵣ ratNegT r)) :=
         predCong (ratLtCong (ratAddZeroR_cong w) (ratPoly2 (u3 -ᵣ r) ε (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
           (ratAddLtMonoR w hεPos)
       let σ1 := Mor.pair (Mor.id (X := _)) (Mor.pair u3 (ratNegT r))
       let eqAdd1 : (cutL (a3 ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (realDNegT b3 ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
           (w ∘ Mor.fst <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) ∘ σ1 ≅
           (cutL a3 u3 ∧ₜ cutL (realDNegT b3) (ratNegT r) ∧ₜ (w <ᵣ (u3 +ᵣ ratNegT r))) :=
         let eqId1 := Protop.Proof.pair1 (Mor.id (X := _)) (Mor.pair u3 (ratNegT r))
         let eqPair1 := Protop.Proof.pair2 (Mor.id (X := _)) (Mor.pair u3 (ratNegT r))
         andSubst σ1 _ _ ⟫ andCong
           (cutLSubst σ1 _ _ ⟫ cutLCong (Protop.Proof.ass a3 Mor.fst σ1 ⟫ Proof.compCongR a3 eqId1 ⟫ Protop.Proof.rightId a3)
             (Protop.Proof.ass Mor.fst Mor.snd σ1 ⟫ Proof.compCongR Mor.fst eqPair1 ⟫ Protop.Proof.pair1 u3 (ratNegT r)))
           (andSubst σ1 _ _ ⟫ andCong
             (cutLSubst σ1 _ _ ⟫ cutLCong (Protop.Proof.ass (realDNegT b3) Mor.fst σ1 ⟫ Proof.compCongR (realDNegT b3) eqId1 ⟫ Protop.Proof.rightId (realDNegT b3))
               (Protop.Proof.ass Mor.snd Mor.snd σ1 ⟫ Proof.compCongR Mor.snd eqPair1 ⟫ Protop.Proof.pair2 u3 (ratNegT r)))
             (ratLtSubst σ1 _ _ ⟫ ratLtCong (Protop.Proof.ass w Mor.fst σ1 ⟫ Proof.compCongR w eqId1 ⟫ Protop.Proof.rightId w)
               (binComp ratAdd σ1 _ _ ⟫ binCong ratAdd
                 (Protop.Proof.ass Mor.fst Mor.snd σ1 ⟫ Proof.compCongR Mor.fst eqPair1 ⟫ Protop.Proof.pair1 u3 (ratNegT r))
                 (Protop.Proof.ass Mor.snd Mor.snd σ1 ⟫ Proof.compCongR Mor.snd eqPair1 ⟫ Protop.Proof.pair2 u3 (ratNegT r)))))
       let hCutSub3 : C3 ⊢ₜ cutL (a3 -d b3) w :=
         entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (realDAddL_cong a3 (realDNegT b3) w))
           (existsIntroCtx (Mor.pair u3 (ratNegT r)) (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym eqAdd1) (andIntro hCutA3 (andIntro hNegR hWLt))))
       let hΘ3 : C3 ⊢ₜ ((a3 -d b3) ≤d c3) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst)) (realDLeSubst Mor.fst _ _ ⟫ realDLeCong
           (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a2 (realDNegT b2) Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.refl a3) (Protop.Proof.ass realDNeg b2 Mor.fst))) (Protop.Proof.refl c3)) (entailsSubst Mor.fst hΘ2))
       let hCutC3 : C3 ⊢ₜ cutL c3 w := realDLeElim hΘ3 hCutSub3
       let eqPW : (p +ᵣ w) ≅ ((p +ᵣ (u3 -ᵣ r)) -ᵣ ε) :=
         ratPoly4 p u3 r ε
           (.add (.atom 0) (.sub (.sub (.atom 1) (.atom 2)) (.atom 3)))
           (.sub (.add (.atom 0) (.sub (.atom 1) (.atom 2))) (.atom 3)) rfl
       let eqCore : (p +ᵣ (u3 -ᵣ r)) ≅ (q3 +ᵣ δ) :=
         ratPoly4 q3 u3 r p (.add (.atom 3) (.sub (.atom 1) (.atom 2)))
           (.add (.atom 0) (.sub (.sub (.atom 1) (.atom 0)) (.sub (.atom 2) (.atom 3)))) rfl
       let eqQ3 : (q3 +ᵣ (δ -ᵣ ε)) ≅ (p +ᵣ w) :=
         Protop.Proof.sym
           (eqPW ⟫ binCong ratAdd eqCore (Protop.Proof.refl (ratNegT ε)) ⟫
            ratPoly3 q3 δ ε (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 2))) (.add (.atom 0) (.sub (.atom 1) (.atom 2))) rfl)
       let hQLtPW : C3 ⊢ₜ (q3 <ᵣ (p +ᵣ w)) :=
         let hDiff : C3 ⊢ₜ (ratZeroT <ᵣ (δ -ᵣ ε)) :=
           predCong (ratLtCong (Protop.Proof.refl ratZeroT) (Protop.Proof.sym (binCong ratAdd (Protop.Proof.sym (ratHalfAddSelf_cong δ)) (Protop.Proof.refl (ratNegT ε)) ⟫
             ratPoly1 ε (.sub (.add (.atom 0) (.atom 0)) (.atom 0)) (.atom 0) rfl))) hεPos
         predCong (ratLtCong (ratAddZeroR_cong q3) eqQ3) (ratAddLtMonoR q3 hDiff)
       let σ2 := Mor.pair (Mor.id (X := _)) (Mor.pair p w)
       let eqAdd2 : (cutL (b3 ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (c3 ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
           (q3 ∘ Mor.fst <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) ∘ σ2 ≅
           (cutL b3 p ∧ₜ cutL c3 w ∧ₜ (q3 <ᵣ (p +ᵣ w))) :=
         let eqId2 := Protop.Proof.pair1 (Mor.id (X := _)) (Mor.pair p w)
         let eqPair2 := Protop.Proof.pair2 (Mor.id (X := _)) (Mor.pair p w)
         andSubst σ2 _ _ ⟫ andCong
           (cutLSubst σ2 _ _ ⟫ cutLCong (Protop.Proof.ass b3 Mor.fst σ2 ⟫ Proof.compCongR b3 eqId2 ⟫ Protop.Proof.rightId b3)
             (Protop.Proof.ass Mor.fst Mor.snd σ2 ⟫ Proof.compCongR Mor.fst eqPair2 ⟫ Protop.Proof.pair1 p w))
           (andSubst σ2 _ _ ⟫ andCong
             (cutLSubst σ2 _ _ ⟫ cutLCong (Protop.Proof.ass c3 Mor.fst σ2 ⟫ Proof.compCongR c3 eqId2 ⟫ Protop.Proof.rightId c3)
               (Protop.Proof.ass Mor.snd Mor.snd σ2 ⟫ Proof.compCongR Mor.snd eqPair2 ⟫ Protop.Proof.pair2 p w))
             (ratLtSubst σ2 _ _ ⟫ ratLtCong (Protop.Proof.ass q3 Mor.fst σ2 ⟫ Proof.compCongR q3 eqId2 ⟫ Protop.Proof.rightId q3)
               (binComp ratAdd σ2 _ _ ⟫ binCong ratAdd
                 (Protop.Proof.ass Mor.fst Mor.snd σ2 ⟫ Proof.compCongR Mor.fst eqPair2 ⟫ Protop.Proof.pair1 p w)
                 (Protop.Proof.ass Mor.snd Mor.snd σ2 ⟫ Proof.compCongR Mor.snd eqPair2 ⟫ Protop.Proof.pair2 p w))))
       let hCutBC3 : C3 ⊢ₜ cutL (b3 +d c3) q3 :=
         entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (realDAddL_cong b3 c3 q3))
           (existsIntroCtx (Mor.pair p w) (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym eqAdd2) (andIntro hCutB3 (andIntro hCutC3 hQLtPW))))
       let tg2 : Pred ((Γ ×ₜ ℚₜ) ×ₜ ℚₜ) := cutL (b2 +d c2) q2
       let eqTg12 : (cutL ((b +d c) ∘ Mor.fst) q ∘ Mor.fst) ≅ tg2 :=
         cutLSubst Mor.fst _ _ ⟫ cutLCong
           (Proof.compCongL (Protop.Proof.ass realDAdd (Mor.pair b c) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp b c Mor.fst)) Mor.fst ⟫
            Protop.Proof.ass realDAdd (Mor.pair b1 c1) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp b1 c1 Mor.fst)) (Protop.Proof.refl q2)
       let eqTg23 : (tg2 ∘ Mor.fst) ≅ cutL (b3 +d c3) q3 :=
         cutLSubst Mor.fst _ _ ⟫ cutLCong (Protop.Proof.ass realDAdd _ Mor.fst ⟫
           Proof.compCongR realDAdd (Protop.Proof.pairComp b2 c2 Mor.fst)) (Protop.Proof.refl q3)
       let h2 : C2 ⊢ₜ tg2 := existsElimCtx hBrB (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym eqTg23) hCutBC3)
       existsElimCtx hExA (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym eqTg12) h2))
  let hBwd : (a ≤d (b +d c)) ⊢ₜ ((a -d b) ≤d c) :=
    let θ := a ≤d (b +d c)
    realDLeIntro
      (let C1 := (θ ∘ Mor.fst) ∧ₜ cutL ((a -d b) ∘ Mor.fst) Mor.snd
       let a1 := a ∘ Mor.fst (Y := ℚₜ); let b1 := b ∘ Mor.fst (Y := ℚₜ); let c1 := c ∘ Mor.fst (Y := ℚₜ)
       let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
       let hΘ1 : C1 ⊢ₜ (a1 ≤d (b1 +d c1)) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _) (realDLeSubst Mor.fst _ _ ⟫ realDLeCong (Protop.Proof.refl a1)
           (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp b c Mor.fst))) (entailsRefl _))
       let eqSub1 : cutL ((a -d b) ∘ Mor.fst) q ≅ existsₜ (X := ℚₜ ×ₜ ℚₜ)
           (cutL (a1 ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (realDNegT b1 ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
            ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))) :=
         cutLCong (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a (realDNegT b) Mor.fst ⟫
           Protop.Proof.pairCong (Protop.Proof.refl a1) (Protop.Proof.ass realDNeg b Mor.fst))) (Protop.Proof.refl q) ⟫
         realDAddL_cong a1 (realDNegT b1) q
       let hEx1 : C1 ⊢ₜ existsₜ _ := entailsCong (Protop.Proof.refl C1) eqSub1 (andElim2 _ _)
       let C2 := (C1 ∘ Mor.fst) ∧ₜ
         (cutL (a1 ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (realDNegT b1 ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
          ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
       let a2 := a1 ∘ Mor.fst; let b2 := b1 ∘ Mor.fst; let c2 := c1 ∘ Mor.fst; let q2 := q ∘ Mor.fst
       let u : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let nt : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
       let hNeg : C2 ⊢ₜ cutU b2 (ratNegT nt) :=
         entailsCong (Protop.Proof.refl C2) (cutLCong (Protop.Proof.ass realDNeg b1 Mor.fst) (Protop.Proof.refl nt) ⟫ realDNegL_cong b2 nt)
           (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
       let hΘ2 : C2 ⊢ₜ (a2 ≤d (b2 +d c2)) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst)) (realDLeSubst Mor.fst _ _ ⟫ realDLeCong (Protop.Proof.refl a2)
           (Protop.Proof.ass realDAdd _ Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp b1 c1 Mor.fst))) (entailsSubst Mor.fst hΘ1))
       let hCutBC2 : C2 ⊢ₜ cutL (b2 +d c2) u := realDLeElim hΘ2 (andElim1Ctx (andElim2 _ _))
       let hEx2 : C2 ⊢ₜ existsₜ _ := entailsCong (Protop.Proof.refl C2) (realDAddL_cong b2 c2 u) hCutBC2
       let C3 := (C2 ∘ Mor.fst) ∧ₜ
         (cutL (b2 ∘ Mor.fst) (Mor.fst ∘ Mor.snd) ∧ₜ cutL (c2 ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ∧ₜ
          ((u ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
       let b3 := b2 ∘ Mor.fst; let c3 := c2 ∘ Mor.fst; let q3 := q2 ∘ Mor.fst; let u3 := u ∘ Mor.fst; let nt3 := nt ∘ Mor.fst
       let v : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let w : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
       let hCutB3 : C3 ⊢ₜ cutL b3 v := andElim1Ctx (andElim2 _ _)
       let hCutBU3 : C3 ⊢ₜ cutU b3 (ratNegT nt3) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst))
           (cutUSubst Mor.fst b2 (ratNegT nt) ⟫ cutUCong (Protop.Proof.refl b3) (Protop.Proof.ass ratNeg nt Mor.fst)) (entailsSubst Mor.fst hNeg))
       let hVLtNT : C3 ⊢ₜ (v <ᵣ ratNegT nt3) := realDOrdered hCutB3 hCutBU3
       let hQLt : C3 ⊢ₜ (q3 <ᵣ (u3 +ᵣ nt3)) :=
         entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst))
           (ratLtSubst Mor.fst q2 (u +ᵣ nt) ⟫ ratLtCong (Protop.Proof.refl q3) (binComp ratAdd Mor.fst u nt))
           (entailsSubst Mor.fst (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))
       let hULtVW : C3 ⊢ₜ (u3 <ᵣ (v +ᵣ w)) := andElim2Ctx (andElim2Ctx (andElim2 _ _))
       let hSum := ratLtTrans hQLt (ratLtTrans (ratAddLtMonoL hULtVW nt3) (ratAddLtMonoL (ratAddLtMonoL hVLtNT w) nt3))
       let pR : (((ratNegT nt3 +ᵣ w) +ᵣ nt3) ≅ w) :=
         ratPoly2 nt3 w (.add (.add (.neg (.atom 0)) (.atom 1)) (.atom 0)) (.atom 1) rfl
       let hQLtW : C3 ⊢ₜ (q3 <ᵣ w) := predCong (ratLtCong (Protop.Proof.refl q3) pR) hSum
       let hCutC3 : C3 ⊢ₜ cutL c3 q3 := realDDownL (ratLeOfLt hQLtW) (andElim1Ctx (andElim2Ctx (andElim2 _ _)))
       let hCutC2 : C2 ⊢ₜ cutL c2 q2 := existsElimCtx hEx2 (entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (cutLSubst Mor.fst c2 q2)) hCutC3)
       existsElimCtx hEx1 (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (cutLSubst Mor.fst c1 q)) hCutC2))
  iffIntroValid hFwd hBwd

theorem realDSubLeIff_isPure {Γ : Ob} {a b c : Γ ⟶ ℝ_D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (realDSubLeIff a b c).isPure = Bool.true := by
  have _ := @realDLeIntro_isPure; have _ := @realDLeElim_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @dedekindBracketEx_isPure; have _ := @bracketTarget_isPure
  have _ := @realDAddL_cong_isPure; have _ := @realDNegL_cong_isPure; have _ := @realDNegNeg_cong_isPure
  have _ := @realDOrdered_isPure; have _ := @realDDownL_isPure
  have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvWitnessFastSubst_isPure; have _ := @ratPow2InvWitnessFastCong_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalf_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMulPos_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratZeroSubst_isPure
  have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := realDLeOp_isPure; have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def cauchyToDedekindOfRat {Γ : Ob} (q : Γ ⟶ ℚₜ) :
    (cauchyToDedekind ∘ realCOfRat q) ≅ realDOfRat q :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let p : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let q1 := q ∘ Mor.fst (Y := ℚₜ)
     let eq1 : cutL ((cauchyToDedekind ∘ realCOfRat q) ∘ Mor.fst) p ≅ (realCOfRat p <c realCOfRat q1) :=
       cutLCong (Protop.Proof.ass cauchyToDedekind (realCOfRat q) Mor.fst ⟫
         Proof.compCongR cauchyToDedekind (realCOfRatSubst Mor.fst q)) (Protop.Proof.refl p) ⟫
       cauchyToDedekindL_cong (realCOfRat q1) p
     let eq2 : cutL (realDOfRat q ∘ Mor.fst) p ≅ (p <ᵣ q1) :=
       cutLCong (Protop.Proof.ass realDOfRatMor q Mor.fst) (Protop.Proof.refl p) ⟫
       realDOfRatL_cong q1 p
     iffIntro
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq2)
         (iffValidFwd (realCOfRatLtIff p q1) (entailsCong (Protop.Proof.refl _) eq1 (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq1)
         (iffValidBwd (realCOfRatLtIff p q1) (entailsCong (Protop.Proof.refl _) eq2 (andElim2 _ _))))))))

def cauchyToDedekindOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    (cauchyToDedekind ∘ realCOfNat n) ≅ realDOfNat n :=
  Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCOfRatMor ratOfNatMor n) ⟫
  cauchyToDedekindOfRat (ratOfNat n) ⟫
  Protop.Proof.sym (Protop.Proof.ass realDOfRatMor ratOfNatMor n)

theorem cauchyToDedekindOfRat_isPure {Γ : Ob} {q : Γ ⟶ ℚₜ} (hq : q.isPure = Bool.true) :
    (cauchyToDedekindOfRat q).isPure = Bool.true := by
  have _ := @realDExtL_isPure; have _ := cauchyToDedekind_isPure; have _ := @cauchyToDedekindL_cong_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatSubst_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @cutLCong_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := realCOfRatMor_isPure; have _ := realDOfRatMor_isPure; have _ := realDInc_isPure
  have _ := realDOb_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  prove_pure

theorem cauchyToDedekindOfNat_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (cauchyToDedekindOfNat n).isPure = Bool.true := by
  have _ := @cauchyToDedekindOfRat_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCOfRatMor_isPure; have _ := realDOfRatMor_isPure; have _ := ratOfNatMor_isPure
  prove_pure

private def forallElimPair {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)}
    (h : Valid (forallₜ φ)) (σ : Δ ⟶ Γ) (t : Δ ⟶ X) :
    Valid (φ ∘ Mor.pair σ t) :=
  let hSub : Valid (forallₜ (φ ∘ (σ ×ₘ Mor.id))) := validCong (forallSubst σ φ) (validSubst σ h)
  let hInst := forallElimValid hSub t
  validCong
    (Protop.Proof.ass φ (σ ×ₘ Mor.id) (Mor.pair Mor.id t) ⟫
     Proof.compCongR φ (Proof.prodMapPair σ Mor.id Mor.id t ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId σ) (Protop.Proof.leftId t)))
    hInst

private theorem forallElimPair_isPure {Δ Γ X : Ob} {φ : Pred (Γ ×ₜ X)}
    {h : Valid (forallₜ φ)} {σ : Δ ⟶ Γ} {t : Δ ⟶ X}
    (hh : h.isPure = Bool.true) (hσ : σ.isPure = Bool.true) (ht : t.isPure = Bool.true) :
    (forallElimPair h σ t).isPure = Bool.true := by prove_pure

def cauchyToDedekindNeg {Γ : Ob} (x : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ realCNegT x) ≅ realDNegT (cauchyToDedekind ∘ x) :=
  let s : (CauchySeq ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst
  let q : (CauchySeq ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let body : Pred (ℝ_C ×ₜ ℚₜ) := (realCOfRat Mor.snd <c realCNegT Mor.fst) ⇔ₜ (Mor.fst <c realCOfRat (ratNegT Mor.snd))
  let θL : Pred (CauchySeq ×ₜ ℚₜ) := realCOfRat q <c realCNegT (realCProj ∘ s)
  let θR : Pred (CauchySeq ×ₜ ℚₜ) := (realCProj ∘ s) <c realCOfRat (ratNegT q)
  let n : ((CauchySeq ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
  let pn := ratPow2InvT n
  let eqProjN := realCLtCong (realCOfRatAsProj q) (realCNegProj_cong s) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ q) (realCNegSeq ∘ s)
  let eqProjR := realCLtCong (Protop.Proof.refl _) (realCOfRatAsProj (ratNegT q)) ⟫ realCLtProj_cong s (realCOfRatSeqMor ∘ ratNegT q)
  let hFwd : θL ⊢ₜ θR :=
    let hRaw := entailsCong (Protop.Proof.refl θL) eqProjN (entailsRefl θL)
    let C := (θL ∘ Mor.fst) ∧ₜ
      ((cauchyAt ((realCOfRatSeqMor ∘ q) ∘ Mor.fst) n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ cauchyAt ((realCNegSeq ∘ s) ∘ Mor.fst) n)
    let eL : cauchyAt ((realCOfRatSeqMor ∘ q) ∘ Mor.fst) n ≅ q1 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl n) ⟫ realCOfRatSeqAt_cong q1 n
    let eNegS : cauchyAt ((realCNegSeq ∘ s) ∘ Mor.fst) n ≅ ratNegT (cauchyAt s1 n) :=
      cauchyAtCong (Protop.Proof.ass realCNegSeq s Mor.fst) (Protop.Proof.refl n) ⟫ realCNegSeqAt_cong s1 n
    let hIneq : C ⊢ₜ ((q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ ratNegT (cauchyAt s1 n)) :=
      predCong (ratLtCong (binCong ratAdd eL (Protop.Proof.refl _)) eNegS) (andElim2 _ _)
    let hFlip : C ⊢ₜ ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ ratNegT q1) :=
      let hAdd := ratAddLtMonoL hIneq (cauchyAt s1 n -ᵣ q1)
      let p1 : ((q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) +ᵣ (cauchyAt s1 n -ᵣ q1)) ≅ (cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
        ratPoly3 q1 (cauchyAt s1 n) (pn +ᵣ (pn +ᵣ pn)) (.add (.add (.atom 0) (.atom 2)) (.sub (.atom 1) (.atom 0))) (.add (.atom 1) (.atom 2)) rfl
      let p2 : (ratNegT (cauchyAt s1 n) +ᵣ (cauchyAt s1 n -ᵣ q1)) ≅ ratNegT q1 :=
        ratPoly2 (cauchyAt s1 n) q1 (.add (.neg (.atom 0)) (.sub (.atom 0) (.atom 1))) (.neg (.atom 1)) rfl
      predCong (ratLtCong p1 p2) hAdd
    let hWit := cauchyLtRelIntro n (predCong (ratLtCong (Protop.Proof.refl _)
      (Protop.Proof.sym (realCOfRatSeqAt_cong (ratNegT q ∘ Mor.fst) n ⟫ Protop.Proof.ass ratNeg q Mor.fst))) hFlip)
    let eqR1 : (θR ∘ Mor.fst) ≅ (cauchyLtRel ∘ Mor.pair s1 (realCOfRatSeqMor ∘ (ratNegT q ∘ Mor.fst))) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCProj s Mor.fst)
        (Protop.Proof.ass realCOfRatMor (ratNegT q) Mor.fst ⟫ realCOfRatAsProj _) ⟫
      realCLtProj_cong s1 _
    cauchyLtRelElim hRaw (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqR1) hWit)
  let hBwd : θR ⊢ₜ θL :=
    let hRaw := entailsCong (Protop.Proof.refl θR) eqProjR (entailsRefl θR)
    let C := (θR ∘ Mor.fst) ∧ₜ
      ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ cauchyAt ((realCOfRatSeqMor ∘ ratNegT q) ∘ Mor.fst) n)
    let eR : cauchyAt ((realCOfRatSeqMor ∘ ratNegT q) ∘ Mor.fst) n ≅ ratNegT q1 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor (ratNegT q) Mor.fst) (Protop.Proof.refl n) ⟫
      realCOfRatSeqAt_cong (ratNegT q ∘ Mor.fst) n ⟫ Protop.Proof.ass ratNeg q Mor.fst
    let hIneq : C ⊢ₜ ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ ratNegT q1) :=
      predCong (ratLtCong (Protop.Proof.refl _) eR) (andElim2 _ _)
    let hFlip : C ⊢ₜ ((q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ ratNegT (cauchyAt s1 n)) :=
      let hAdd := ratAddLtMonoL hIneq (q1 -ᵣ cauchyAt s1 n)
      let p1 : ((cauchyAt s1 n +ᵣ (pn +ᵣ (pn +ᵣ pn))) +ᵣ (q1 -ᵣ cauchyAt s1 n)) ≅ (q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) :=
        ratPoly3 q1 (cauchyAt s1 n) (pn +ᵣ (pn +ᵣ pn)) (.add (.add (.atom 1) (.atom 2)) (.sub (.atom 0) (.atom 1))) (.add (.atom 0) (.atom 2)) rfl
      let p2 : (ratNegT q1 +ᵣ (q1 -ᵣ cauchyAt s1 n)) ≅ ratNegT (cauchyAt s1 n) :=
        ratPoly2 q1 (cauchyAt s1 n) (.add (.neg (.atom 0)) (.sub (.atom 0) (.atom 1))) (.neg (.atom 1)) rfl
      predCong (ratLtCong p1 p2) hAdd
    let eqN := Protop.Proof.sym (realCNegSeqAt_cong s1 n)
    let eqL := Protop.Proof.sym (realCOfRatSeqAt_cong q1 n)
    let hWit := cauchyLtRelIntro n (predCong (ratLtCong (binCong ratAdd eqL (Protop.Proof.refl _)) eqN) hFlip)
    let eqL1 : (θL ∘ Mor.fst) ≅ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ q1) (realCNegSeq ∘ s1)) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor q Mor.fst ⟫ realCOfRatAsProj q1)
        (Protop.Proof.ass realCNeg (realCProj ∘ s) Mor.fst ⟫ Proof.compCongR realCNeg (Protop.Proof.ass realCProj s Mor.fst) ⟫
          realCNegProj_cong s1) ⟫
      realCLtProj_cong (realCOfRatSeqMor ∘ q1) (realCNegSeq ∘ s1)
    cauchyLtRelElim hRaw (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqL1) hWit)
  let σ := realCProj ×ₘ Mor.id (X := ℚₜ)
  let eqBody : (body ∘ σ) ≅ (θL ⇔ₜ θR) :=
    let pQ : (Mor.snd ∘ σ) ≅ q := Proof.sndProdMap realCProj Mor.id ⟫ Protop.Proof.leftId q
    let pS : (Mor.fst ∘ σ) ≅ (realCProj ∘ s) := Proof.fstProdMap realCProj Mor.id
    iffSubst σ _ _ ⟫ iffCong
      (realCLtSubst σ _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor Mor.snd σ ⟫ Proof.compCongR realCOfRatMor pQ)
        (Protop.Proof.ass realCNeg Mor.fst σ ⟫ Proof.compCongR realCNeg pS))
      (realCLtSubst σ _ _ ⟫ realCLtCong pS (Protop.Proof.ass realCOfRatMor (ratNegT Mor.snd) σ ⟫
        Proof.compCongR realCOfRatMor (Protop.Proof.ass ratNeg Mor.snd σ ⟫ Proof.compCongR ratNeg pQ)))
  let hUniv : Valid (forallₜ body) :=
    quotInd cauchyEquiv (forallₜ body)
      (validCong (Protop.Proof.sym (forallSubst realCProj body ⟫ forallCong eqBody))
        (forallIntroValid (iffIntroValid hFwd hBwd)))
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q' : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let x1 := x ∘ Mor.fst (Y := ℚₜ)
     let eq1 : cutL ((cauchyToDedekind ∘ realCNegT x) ∘ Mor.fst) q' ≅ (realCOfRat q' <c realCNegT x1) :=
       cutLCong (Protop.Proof.ass cauchyToDedekind (realCNegT x) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCNeg x Mor.fst)) (Protop.Proof.refl q') ⟫
       cauchyToDedekindL_cong (realCNegT x1) q'
     let eq2 : cutL (realDNegT (cauchyToDedekind ∘ x) ∘ Mor.fst) q' ≅ (x1 <c realCOfRat (ratNegT q')) :=
       cutLCong (Protop.Proof.ass realDNeg (cauchyToDedekind ∘ x) Mor.fst ⟫ Proof.compCongR realDNeg (Protop.Proof.ass cauchyToDedekind x Mor.fst)) (Protop.Proof.refl q') ⟫
       realDNegL_cong (cauchyToDedekind ∘ x1) q' ⟫
       cauchyToDedekindU_cong x1 (ratNegT q')
     let eqPairSub : (body ∘ Mor.pair x1 q') ≅ ((realCOfRat q' <c realCNegT x1) ⇔ₜ (x1 <c realCOfRat (ratNegT q'))) :=
       iffSubst (Mor.pair x1 q') _ _ ⟫ iffCong
         (realCLtSubst (Mor.pair x1 q') _ _ ⟫ realCLtCong
           (Protop.Proof.ass realCOfRatMor Mor.snd _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 x1 q'))
           (Protop.Proof.ass realCNeg Mor.fst _ ⟫ Proof.compCongR realCNeg (Protop.Proof.pair1 x1 q')))
         (realCLtSubst (Mor.pair x1 q') _ _ ⟫ realCLtCong (Protop.Proof.pair1 x1 q')
           (Protop.Proof.ass realCOfRatMor (ratNegT Mor.snd) _ ⟫ Proof.compCongR realCOfRatMor
             (Protop.Proof.ass ratNeg Mor.snd _ ⟫ Proof.compCongR ratNeg (Protop.Proof.pair2 x1 q'))))
     let hInst := validCong eqPairSub (forallElimPair hUniv x1 q')
     iffIntro
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq2)
         (iffValidFwd hInst (entailsCong (Protop.Proof.refl _) eq1 (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq1)
         (iffValidBwd hInst (entailsCong (Protop.Proof.refl _) eq2 (andElim2 _ _))))))))

theorem cauchyToDedekindNeg_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} (hx : x.isPure = Bool.true) :
    (cauchyToDedekindNeg x).isPure = Bool.true := by
  have _ := @realDExtL_isPure; have _ := cauchyToDedekind_isPure
  have _ := @cauchyToDedekindL_cong_isPure; have _ := @cauchyToDedekindU_cong_isPure
  have _ := @realDNegL_cong_isPure; have _ := @cutLCong_isPure; have _ := @forallElimPair_isPure
  have _ := @quotInd_isPure; have _ := cauchyEquiv_isPure; have _ := realCProj_isPure
  have _ := @realCNegProj_cong_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @ratAddLtMonoL_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := @predCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @proofOfEq_isPure
  have _ := @cauchyAt_isPure; have _ := cauchySeq_isPure; have _ := realCOb_isPure; have _ := realDOb_isPure
  have _ := realDInc_isPure; have _ := ratOb_isPure
  have _ := realCLtOp_isPure; have _ := realCNeg_isPure; have _ := realCNegSeq_isPure; have _ := realDNeg_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfRatSeqMor_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  prove_pure

private def cauchyToDedekindAddUniv :
    Valid (forallₜ (Γ := ℝ_C ×ₜ ℝ_C) (X := ℚₜ)
      ((realCOfRat Mor.snd <c ((Mor.fst ∘ Mor.fst) +c (Mor.snd ∘ Mor.fst))) ⇔ₜ
       existsₜ (X := ℚₜ ×ₜ ℚₜ)
         ((realCOfRat (Mor.fst ∘ Mor.snd) <c ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
          (realCOfRat (Mor.snd ∘ Mor.snd) <c ((Mor.snd ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
          ((Mor.snd ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd)))))) :=
  let body : Pred ((ℝ_C ×ₜ ℝ_C) ×ₜ ℚₜ) :=
    (realCOfRat Mor.snd <c ((Mor.fst ∘ Mor.fst) +c (Mor.snd ∘ Mor.fst))) ⇔ₜ
    existsₜ (X := ℚₜ ×ₜ ℚₜ)
      ((realCOfRat (Mor.fst ∘ Mor.snd) <c ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
       (realCOfRat (Mor.snd ∘ Mor.snd) <c ((Mor.snd ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
       ((Mor.snd ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
  let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let θL : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) := realCOfRat q <c ((realCProj ∘ s) +c (realCProj ∘ t))
  let θR : Pred ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) :=
    existsₜ (X := ℚₜ ×ₜ ℚₜ)
      ((realCOfRat (Mor.fst ∘ Mor.snd) <c (realCProj ∘ (s ∘ Mor.fst))) ∧ₜ
       (realCOfRat (Mor.snd ∘ Mor.snd) <c (realCProj ∘ (t ∘ Mor.fst))) ∧ₜ
       ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
  let hFwd : θL ⊢ₜ θR :=
    let addS := realCAddSeq ∘ Mor.pair s t
    let eqProj := realCLtCong (realCOfRatAsProj q) (realCAddProj_cong s t) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ q) addS
    let hRaw := entailsCong (Protop.Proof.refl θL) eqProj (entailsRefl θL)
    let n : (((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let t1 := t ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let C := (θL ∘ Mor.fst) ∧ₜ
      ((cauchyAt ((realCOfRatSeqMor ∘ q) ∘ Mor.fst) n +ᵣ (ratPow2InvT n +ᵣ (ratPow2InvT n +ᵣ ratPow2InvT n))) <ᵣ
       cauchyAt (addS ∘ Mor.fst) n)
    let pn := ratPow2InvT n; let k := natSucT n; let pk := ratPow2InvT k
    let eL : cauchyAt ((realCOfRatSeqMor ∘ q) ∘ Mor.fst) n ≅ q1 :=
      cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor q Mor.fst) (Protop.Proof.refl n) ⟫ realCOfRatSeqAt_cong q1 n
    let eR : cauchyAt (addS ∘ Mor.fst) n ≅ (cauchyAt s1 k +ᵣ cauchyAt t1 k) :=
      cauchyAtCong (Protop.Proof.ass realCAddSeq (Mor.pair s t) Mor.fst ⟫ Proof.compCongR realCAddSeq (Protop.Proof.pairComp s t Mor.fst)) (Protop.Proof.refl n) ⟫
      realCAddEval s1 t1 n
    let hLt : C ⊢ₜ ((q1 +ᵣ (pn +ᵣ (pn +ᵣ pn))) <ᵣ (cauchyAt s1 k +ᵣ cauchyAt t1 k)) :=
      predCong (ratLtCong (binCong ratAdd eL (Protop.Proof.refl _)) eR) (andElim2 _ _)
    let a := (cauchyAt s1 k -ᵣ pk) -ᵣ pn
    let b := (cauchyAt t1 k -ᵣ pk) -ᵣ pn
    let hALt : C ⊢ₜ (a <ᵣ (cauchyAt s1 k -ᵣ pk)) :=
      predCong (ratLtCong (ratAddZeroR_cong a) (ratPoly2 (cauchyAt s1 k -ᵣ pk) pn (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLtMonoR a (ratPow2InvPos C n))
    let hBLt : C ⊢ₜ (b <ᵣ (cauchyAt t1 k -ᵣ pk)) :=
      predCong (ratLtCong (ratAddZeroR_cong b) (ratPoly2 (cauchyAt t1 k -ᵣ pk) pn (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLtMonoR b (ratPow2InvPos C n))
    let hCA : C ⊢ₜ (realCOfRat a <c (realCProj ∘ s1)) :=
      realCLtOfLtOfLe (iffValidBwd (realCOfRatLtIff a (cauchyAt s1 k -ᵣ pk)) hALt) (cauchyAtRadiusLower C s1 k)
    let hCB : C ⊢ₜ (realCOfRat b <c (realCProj ∘ t1)) :=
      realCLtOfLtOfLe (iffValidBwd (realCOfRatLtIff b (cauchyAt t1 k -ᵣ pk)) hBLt) (cauchyAtRadiusLower C t1 k)
    let hQLtAB : C ⊢ₜ (q1 <ᵣ (a +ᵣ b)) :=
      let eqSum : ((cauchyAt s1 k +ᵣ cauchyAt t1 k) -ᵣ (pn +ᵣ (pn +ᵣ pn))) ≅ (a +ᵣ b) :=
        binCong ratAdd (Protop.Proof.refl _) (Proof.compCongR ratNeg (binCong ratAdd (Protop.Proof.sym (ratPow2InvHalf_cong n)) (Protop.Proof.refl (pn +ᵣ pn)))) ⟫
        ratPoly4 (cauchyAt s1 k) (cauchyAt t1 k) pk pn
          (.sub (.add (.atom 0) (.atom 1)) (.add (.add (.atom 2) (.atom 2)) (.add (.atom 3) (.atom 3))))
          (.add (.sub (.sub (.atom 0) (.atom 2)) (.atom 3)) (.sub (.sub (.atom 1) (.atom 2)) (.atom 3))) rfl
      let hSub := ratAddLtMonoL hLt (ratNegT (pn +ᵣ (pn +ᵣ pn)))
      predCong (ratLtCong (ratPoly2 q1 (pn +ᵣ (pn +ᵣ pn)) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) eqSum) hSub
    let witPred : Pred (((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) :=
      ((realCOfRat (Mor.fst ∘ Mor.snd) <c (realCProj ∘ (s ∘ Mor.fst))) ∧ₜ
       (realCOfRat (Mor.snd ∘ Mor.snd) <c (realCProj ∘ (t ∘ Mor.fst))) ∧ₜ
       ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
    let eqWit : (witPred ∘ Mor.pair (Mor.fst (X := (CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) (Y := Ob.nat)) (Mor.pair a b)) ≅
        ((realCOfRat a <c (realCProj ∘ s1)) ∧ₜ (realCOfRat b <c (realCProj ∘ t1)) ∧ₜ (q1 <ᵣ (a +ᵣ b))) :=
      let τ0 := Mor.pair (Mor.fst (X := (CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) (Y := Ob.nat)) (Mor.pair a b)
      andSubst τ0 _ _ ⟫ andCong
        (realCLtSubst τ0 _ _ ⟫ realCLtCong
          (Protop.Proof.ass realCOfRatMor (Mor.fst ∘ Mor.snd) τ0 ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.ass Mor.fst Mor.snd τ0 ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _)) ⟫
            Proof.compCongR realCOfRatMor (Protop.Proof.pair1 a b))
          (Protop.Proof.ass realCProj (s ∘ Mor.fst) τ0 ⟫ Proof.compCongR realCProj (Protop.Proof.ass s Mor.fst τ0 ⟫ Proof.compCongR s (Protop.Proof.pair1 _ _))))
        (andSubst τ0 _ _ ⟫ andCong
          (realCLtSubst τ0 _ _ ⟫ realCLtCong
            (Protop.Proof.ass realCOfRatMor (Mor.snd ∘ Mor.snd) τ0 ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.ass Mor.snd Mor.snd τ0 ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _)) ⟫
              Proof.compCongR realCOfRatMor (Protop.Proof.pair2 a b))
            (Protop.Proof.ass realCProj (t ∘ Mor.fst) τ0 ⟫ Proof.compCongR realCProj (Protop.Proof.ass t Mor.fst τ0 ⟫ Proof.compCongR t (Protop.Proof.pair1 _ _))))
          (ratLtSubst τ0 _ _ ⟫ ratLtCong
            (Protop.Proof.ass q Mor.fst τ0 ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _))
            (binComp ratAdd τ0 _ _ ⟫ binCong ratAdd
              (Protop.Proof.ass Mor.fst Mor.snd τ0 ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a b)
              (Protop.Proof.ass Mor.snd Mor.snd τ0 ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a b))))
    cauchyLtRelElim hRaw (existsIntroSubst Mor.fst witPred (Mor.pair a b)
      (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqWit) (andIntro hCA (andIntro hCB hQLtAB))))
  let hBwd : θR ⊢ₜ θL :=
    let θL0 := θL
    let C1 := (θR ∘ Mor.fst) ∧ₜ
      ((realCOfRat (Mor.fst ∘ Mor.snd) <c (realCProj ∘ (s ∘ Mor.fst))) ∧ₜ
       (realCOfRat (Mor.snd ∘ Mor.snd) <c (realCProj ∘ (t ∘ Mor.fst))) ∧ₜ
       ((q ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
    let s1 := s ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let t1 := t ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ); let q1 := q ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let a1 : _ ⟶ ℚₜ := Mor.fst ∘ Mor.snd; let b1 : _ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let θL1 := θL0 ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
    let eqL01 : θL1 ≅ (realCOfRat q1 <c ((realCProj ∘ s1) +c (realCProj ∘ t1))) :=
      realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor q Mor.fst)
        (Protop.Proof.ass realCAdd _ Mor.fst ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp (realCProj ∘ s) (realCProj ∘ t) Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCProj s Mor.fst) (Protop.Proof.ass realCProj t Mor.fst)))
    let hExA : C1 ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ a1) s1) :=
      entailsCong (Protop.Proof.refl C1) (realCLtCong (realCOfRatAsProj a1) (Protop.Proof.refl _) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ a1) s1)
        (andElim1Ctx (andElim2 _ _))
    let C2 := (C1 ∘ Mor.fst) ∧ₜ
      ((cauchyAt ((realCOfRatSeqMor ∘ a1) ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (s1 ∘ Mor.fst) Mor.snd)
    let s2 := s1 ∘ Mor.fst (Y := Ob.nat); let t2 := t1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat)
    let a2 := a1 ∘ Mor.fst (Y := Ob.nat); let b2 := b1 ∘ Mor.fst (Y := Ob.nat); let n2 : _ ⟶ Ob.nat := Mor.snd
    let eqL12 : (θL1 ∘ Mor.fst) ≅ (realCOfRat q2 <c ((realCProj ∘ s2) +c (realCProj ∘ t2))) :=
      Proof.compCongL eqL01 Mor.fst ⟫ realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor q1 Mor.fst)
        (Protop.Proof.ass realCAdd _ Mor.fst ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp (realCProj ∘ s1) (realCProj ∘ t1) Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCProj s1 Mor.fst) (Protop.Proof.ass realCProj t1 Mor.fst)))
    let hALtSn2 : C2 ⊢ₜ ((a2 +ᵣ (ratPow2InvT n2 +ᵣ (ratPow2InvT n2 +ᵣ ratPow2InvT n2))) <ᵣ cauchyAt s2 n2) :=
      let eqL := cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor a1 Mor.fst) (Protop.Proof.refl n2) ⟫ realCOfRatSeqAt_cong a2 n2
      predCong (ratLtCong (binCong ratAdd eqL (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
    let hQLtAB2 : C2 ⊢ₜ (q2 <ᵣ (a2 +ᵣ b2)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
        (ratLtSubst Mor.fst q1 (a1 +ᵣ b1) ⟫ ratLtCong (Protop.Proof.refl q2) (binComp ratAdd Mor.fst a1 b1))
        (entailsSubst Mor.fst (andElim2Ctx (andElim2Ctx (andElim2 _ _)))))
    let hExB : C2 ⊢ₜ (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ b2) t2) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C1 ∘ Mor.fst))
        (realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor b1 Mor.fst) (Protop.Proof.ass realCProj t1 Mor.fst) ⟫
         realCLtCong (realCOfRatAsProj b2) (Protop.Proof.refl _) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ b2) t2)
        (entailsSubst Mor.fst (andElim1Ctx (andElim2Ctx (andElim2 _ _)))))
    let C3 := (C2 ∘ Mor.fst) ∧ₜ
      ((cauchyAt ((realCOfRatSeqMor ∘ b2) ∘ Mor.fst) Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ (ratPow2InvT Mor.snd +ᵣ ratPow2InvT Mor.snd))) <ᵣ
       cauchyAt (t2 ∘ Mor.fst) Mor.snd)
    let s3 := s2 ∘ Mor.fst (Y := Ob.nat); let t3 := t2 ∘ Mor.fst (Y := Ob.nat); let q3 := q2 ∘ Mor.fst (Y := Ob.nat)
    let a3 := a2 ∘ Mor.fst (Y := Ob.nat); let b3 := b2 ∘ Mor.fst (Y := Ob.nat); let n3 := n2 ∘ Mor.fst (Y := Ob.nat); let m3 : _ ⟶ Ob.nat := Mor.snd
    let hALtSn : C3 ⊢ₜ ((a3 +ᵣ (ratPow2InvT n3 +ᵣ (ratPow2InvT n3 +ᵣ ratPow2InvT n3))) <ᵣ cauchyAt s3 n3) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst))
        (ratLtSubst Mor.fst _ _ ⟫ ratLtCong
          (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (Protop.Proof.refl a3) (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n2)
            (binComp ratAdd Mor.fst _ _ ⟫ binCong ratAdd (ratPow2InvSubst Mor.fst n2) (ratPow2InvSubst Mor.fst n2))))
          (cauchyAtSubst Mor.fst s2 n2))
        (entailsSubst Mor.fst hALtSn2))
    let hBLtTm : C3 ⊢ₜ ((b3 +ᵣ (ratPow2InvT m3 +ᵣ (ratPow2InvT m3 +ᵣ ratPow2InvT m3))) <ᵣ cauchyAt t3 m3) :=
      let eqL := cauchyAtCong (Protop.Proof.ass realCOfRatSeqMor b2 Mor.fst) (Protop.Proof.refl m3) ⟫ realCOfRatSeqAt_cong b3 m3
      predCong (ratLtCong (binCong ratAdd eqL (Protop.Proof.refl _)) (Protop.Proof.refl _)) (andElim2 _ _)
    let hQLtAB : C3 ⊢ₜ (q3 <ᵣ (a3 +ᵣ b3)) :=
      entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl (C2 ∘ Mor.fst))
        (ratLtSubst Mor.fst q2 (a2 +ᵣ b2) ⟫ ratLtCong (Protop.Proof.refl q3) (binComp ratAdd Mor.fst a2 b2)) (entailsSubst Mor.fst hQLtAB2))
    let k := natSucT (n3 +ₙ m3); let k1 := natSucT k
    let pk := ratPow2InvT k; let pk1 := ratPow2InvT k1; let pn := ratPow2InvT n3; let pm := ratPow2InvT m3
    let hSN : C3 ⊢ₜ ((cauchyAt s3 n3 -ᵣ (pn +ᵣ pk1)) ≤ᵣ cauchyAt s3 k1) :=
      let hMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus C3 s3 n3 k1))
      predCong (ratLeCong (Protop.Proof.refl _) (ratPoly2 (cauchyAt s3 k1) (pn +ᵣ pk1) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLeMonoL hMod (ratNegT (pn +ᵣ pk1)))
    let hTM : C3 ⊢ₜ ((cauchyAt t3 m3 -ᵣ (pm +ᵣ pk1)) ≤ᵣ cauchyAt t3 k1) :=
      let hMod := andElim1Ctx (iffValidFwd (ratAbsSubLeIff _ _ _) (cauchyModulus C3 t3 m3 k1))
      predCong (ratLeCong (Protop.Proof.refl _) (ratPoly2 (cauchyAt t3 k1) (pm +ᵣ pk1) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLeMonoL hMod (ratNegT (pm +ᵣ pk1)))
    let hALo : C3 ⊢ₜ ((a3 +ᵣ ((pn +ᵣ pn) -ᵣ pk1)) <ᵣ cauchyAt s3 k1) :=
      let hSub := ratAddLtMonoL hALtSn (ratNegT (pn +ᵣ pk1))
      ratLtOfLtOfLe (predCong (ratLtCong (ratPoly3 a3 pn pk1
        (.sub (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) (.add (.atom 1) (.atom 2)))
        (.add (.atom 0) (.sub (.add (.atom 1) (.atom 1)) (.atom 2))) rfl) (Protop.Proof.refl _)) hSub) hSN
    let hBLo : C3 ⊢ₜ ((b3 +ᵣ ((pm +ᵣ pm) -ᵣ pk1)) <ᵣ cauchyAt t3 k1) :=
      let hSub := ratAddLtMonoL hBLtTm (ratNegT (pm +ᵣ pk1))
      ratLtOfLtOfLe (predCong (ratLtCong (ratPoly3 b3 pm pk1
        (.sub (.add (.atom 0) (.add (.atom 1) (.add (.atom 1) (.atom 1)))) (.add (.atom 1) (.atom 2)))
        (.add (.atom 0) (.sub (.add (.atom 1) (.atom 1)) (.atom 2))) rfl) (Protop.Proof.refl _)) hSub) hTM
    let hKLeN : C3 ⊢ₜ ((natSucT n3) ≤ₙ k) :=
      eqTrans (entailsOfValid C3 (eqOfProof (binCong monus (Protop.Proof.refl (natSucT n3)) (Protop.Proof.sym (addSucL_cong n3 m3)))))
        (natLeAddR C3 (natSucT n3) m3)
    let hKLeM : C3 ⊢ₜ ((natSucT m3) ≤ₙ k) :=
      eqTrans (entailsOfValid C3 (eqOfProof (binCong monus (Protop.Proof.refl (natSucT m3)) (Protop.Proof.sym (addSucR_cong n3 m3)))))
        (natLeAddL C3 n3 (natSucT m3))
    let h2PkN : C3 ⊢ₜ ((pk +ᵣ pk) ≤ᵣ pn) :=
      predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong n3)) (ratAddLeMono (ratPow2InvAnti hKLeN) (ratPow2InvAnti hKLeN))
    let h2PkM : C3 ⊢ₜ ((pk +ᵣ pk) ≤ᵣ pm) :=
      predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong m3)) (ratAddLeMono (ratPow2InvAnti hKLeM) (ratPow2InvAnti hKLeM))
    let ratPosAdd {a b : _ ⟶ ℚₜ} (ha : C3 ⊢ₜ (ratZeroT <ᵣ a)) (hb : C3 ⊢ₜ (ratZeroT <ᵣ b)) : C3 ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
      ratLtTrans ha (predCong (ratLtCong (ratAddZeroR_cong a) (Protop.Proof.refl _)) (ratAddLtMonoR a hb))
    let h3LeGap : C3 ⊢ₜ ((pk +ᵣ (pk +ᵣ pk)) ≤ᵣ (((pn +ᵣ pn) -ᵣ pk1) +ᵣ ((pm +ᵣ pm) -ᵣ pk1))) :=
      let eqR : (((pn +ᵣ pn) -ᵣ pk1) +ᵣ ((pm +ᵣ pm) -ᵣ pk1)) ≅ (((pn +ᵣ pn) +ᵣ (pm +ᵣ pm)) -ᵣ pk) :=
        ratPoly3 (pn +ᵣ pn) (pm +ᵣ pm) pk1 (.add (.sub (.atom 0) (.atom 2)) (.sub (.atom 1) (.atom 2))) (.sub (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 2))) rfl ⟫
        binCong ratAdd (Protop.Proof.refl _) (Proof.compCongR ratNeg (ratPow2InvHalf_cong k))
      let h8 : C3 ⊢ₜ (((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) ≤ᵣ ((pn +ᵣ pn) +ᵣ (pm +ᵣ pm))) :=
        ratAddLeMono (ratAddLeMono h2PkN h2PkN) (ratAddLeMono h2PkM h2PkM)
      let h7 : C3 ⊢ₜ ((pk +ᵣ (pk +ᵣ pk)) ≤ᵣ (((pn +ᵣ pn) +ᵣ (pm +ᵣ pm)) -ᵣ pk)) :=
        let hSub := ratAddLeMonoL h8 (ratNegT pk)
        let eq7 : ((((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk))) -ᵣ pk) ≅
            (((pk +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)))) :=
          ratPoly1 pk (.sub (.add (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))) (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0)))) (.atom 0))
            (.add (.add (.atom 0) (.add (.atom 0) (.atom 0))) (.add (.add (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0)))) rfl
        let h2PkPos := ratPosAdd (ratPow2InvPos C3 k) (ratPow2InvPos C3 k)
        let hLe7 : C3 ⊢ₜ ((pk +ᵣ (pk +ᵣ pk)) ≤ᵣ ((pk +ᵣ (pk +ᵣ pk)) +ᵣ ((pk +ᵣ pk) +ᵣ (pk +ᵣ pk)))) :=
          predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _))
            (ratAddLeMonoR (pk +ᵣ (pk +ᵣ pk)) (ratLeOfLt (ratPosAdd h2PkPos h2PkPos)))
        ratLeTrans hLe7 (predCong (ratLeCong eq7 (Protop.Proof.refl _)) hSub)
      predCong (ratLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqR)) h7
    let hSumAB := ratLtTrans (ratAddLtMonoR (a3 +ᵣ ((pn +ᵣ pn) -ᵣ pk1)) hBLo) (ratAddLtMonoL hALo (cauchyAt t3 k1))
    let eqM : ((a3 +ᵣ b3) +ᵣ (((pn +ᵣ pn) -ᵣ pk1) +ᵣ ((pm +ᵣ pm) -ᵣ pk1))) ≅
        ((a3 +ᵣ ((pn +ᵣ pn) -ᵣ pk1)) +ᵣ (b3 +ᵣ ((pm +ᵣ pm) -ᵣ pk1))) :=
      ratPoly4 a3 b3 ((pn +ᵣ pn) -ᵣ pk1) ((pm +ᵣ pm) -ᵣ pk1)
        (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
        (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3))) rfl
    let hFinal := ratLtOfLeOfLt (predCong (ratLeCong (Protop.Proof.refl _) eqM) (ratAddLeMono (ratLeOfLt hQLtAB) h3LeGap)) hSumAB
    let hLtEval := predCong (ratLtCong
      (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong q3 k)) (Protop.Proof.refl _))
      (Protop.Proof.sym (realCAddEval s3 t3 k))) hFinal
    let hWit := cauchyLtRelIntro k hLtEval
    let eqOut3 : ((θL1 ∘ Mor.fst) ∘ Mor.fst) ≅ (realCOfRat q3 <c ((realCProj ∘ s3) +c (realCProj ∘ t3))) :=
      Proof.compCongL eqL12 Mor.fst ⟫ realCLtSubst Mor.fst _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor q2 Mor.fst)
        (Protop.Proof.ass realCAdd _ Mor.fst ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp (realCProj ∘ s2) (realCProj ∘ t2) Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCProj s2 Mor.fst) (Protop.Proof.ass realCProj t2 Mor.fst)))
    let eqProj3 : (realCOfRat q3 <c ((realCProj ∘ s3) +c (realCProj ∘ t3))) ≅
        (cauchyLtRel ∘ Mor.pair (realCOfRatSeqMor ∘ q3) (realCAddSeq ∘ Mor.pair s3 t3)) :=
      realCLtCong (realCOfRatAsProj q3) (realCAddProj_cong s3 t3) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ q3) (realCAddSeq ∘ Mor.pair s3 t3)
    let hC3 : C3 ⊢ₜ ((θL1 ∘ Mor.fst) ∘ Mor.fst) :=
      entailsCong (Protop.Proof.refl C3) (Protop.Proof.sym (eqOut3 ⟫ eqProj3)) hWit
    let hC2 := cauchyLtRelElim hExB hC3
    let hC1 := cauchyLtRelElim hExA hC2
    existsElimCtx (entailsRefl θR) hC1
  let σ := (realCProj ×ₘ realCProj) ×ₘ Mor.id (X := ℚₜ)
  let eqBody : (body ∘ σ) ≅ (θL ⇔ₜ θR) :=
    let pS : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ (realCProj ∘ s) :=
      Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap (realCProj ×ₘ realCProj) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.fst (realCProj ×ₘ realCProj) Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫
      Protop.Proof.ass realCProj Mor.fst Mor.fst
    let pT : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ (realCProj ∘ t) :=
      Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (realCProj ×ₘ realCProj) Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd (realCProj ×ₘ realCProj) Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫
      Protop.Proof.ass realCProj Mor.snd Mor.fst
    let pQ : (Mor.snd ∘ σ) ≅ q := Proof.sndProdMap (realCProj ×ₘ realCProj) Mor.id ⟫ Protop.Proof.leftId q
    let τ := σ ×ₘ Mor.id (X := ℚₜ ×ₜ ℚₜ)
    let pQτ : ((Mor.snd (X := ℝ_C ×ₜ ℝ_C) (Y := ℚₜ) ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)) ∘ τ) ≅ (q ∘ Mor.fst) :=
      Protop.Proof.ass Mor.snd Mor.fst τ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap σ Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL pQ Mor.fst
    let pAτ : ((Mor.fst ∘ Mor.snd) ∘ τ) ≅ (Mor.fst ∘ Mor.snd) :=
      Protop.Proof.ass Mor.fst Mor.snd τ ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
    let pBτ : ((Mor.snd ∘ Mor.snd) ∘ τ) ≅ (Mor.snd ∘ Mor.snd) :=
      Protop.Proof.ass Mor.snd Mor.snd τ ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd)
    let eqFst1 : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ τ) ≅ (realCProj ∘ (s ∘ Mor.fst)) :=
      Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst τ ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) (Proof.fstProdMap σ Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) σ Mor.fst) ⟫ Proof.compCongL pS Mor.fst ⟫
      Protop.Proof.ass realCProj s Mor.fst
    let eqSnd1 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ τ) ≅ (realCProj ∘ (t ∘ Mor.fst)) :=
      Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst τ ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Proof.fstProdMap σ Mor.id) ⟫
      Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) σ Mor.fst) ⟫ Proof.compCongL pT Mor.fst ⟫
      Protop.Proof.ass realCProj t Mor.fst
    iffSubst σ _ _ ⟫ iffCong
      (realCLtSubst σ _ _ ⟫ realCLtCong
        (Protop.Proof.ass realCOfRatMor Mor.snd σ ⟫ Proof.compCongR realCOfRatMor pQ)
        (Protop.Proof.ass realCAdd _ σ ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) σ ⟫
          Protop.Proof.pairCong pS pT)))
      (existsSubst σ _ ⟫ existsCong (andSubst τ _ _ ⟫ andCong
        (realCLtSubst τ _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor (Mor.fst ∘ Mor.snd) τ ⟫ Proof.compCongR realCOfRatMor pAτ) eqFst1)
        (andSubst τ _ _ ⟫ andCong
          (realCLtSubst τ _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor (Mor.snd ∘ Mor.snd) τ ⟫ Proof.compCongR realCOfRatMor pBτ) eqSnd1)
          (ratLtSubst τ _ _ ⟫ ratLtCong pQτ (binComp ratAdd τ _ _ ⟫ binCong ratAdd pAτ pBτ)))))
  quotInd2 cauchyEquiv cauchyEquiv (forallₜ body)
    (validCong (Protop.Proof.sym (forallSubst (realCProj ×ₘ realCProj) body ⟫ forallCong eqBody))
      (forallIntroValid (iffIntroValid hFwd hBwd)))

private theorem cauchyToDedekindAddUniv_isPure : cauchyToDedekindAddUniv.isPure = Bool.true := by
  have _ := @existsIntroSubst_isPure; have _ := @quotInd2_isPure; have _ := cauchyEquiv_isPure; have _ := realCProj_isPure
  have _ := @realCAddProj_cong_isPure; have _ := @realCAddEval_isPure; have _ := @realCLtProj_cong_isPure
  have _ := @realCOfRatAsProj_isPure; have _ := @realCOfRatSeqAt_cong_isPure
  have _ := @cauchyLtRelElim_isPure; have _ := @cauchyLtRelIntro_isPure; have _ := @cauchyModulus_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @realCLtOfLtOfLe_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @ratAbsSubLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @natLeAddR_isPure; have _ := @natLeAddL_isPure; have _ := @addSucL_cong_isPure; have _ := @addSucR_cong_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratLtTrans_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLtOfLeOfLt_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure; have _ := @cauchyAtSubst_isPure; have _ := @cauchyAtCong_isPure
  have _ := @ratPow2InvSubst_isPure
  have _ := @natLeSubst_isPure; have _ := @natLeCong_isPure; have _ := @cauchyAt_isPure
  have _ := cauchySeq_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := realCLtOp_isPure; have _ := realCAdd_isPure; have _ := realCAddSeq_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfRatSeqMor_isPure
  have _ := ratLtOp_isPure; have _ := ratLeOp_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  prove_pure

def cauchyToDedekindAdd {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ (x +c y)) ≅ ((cauchyToDedekind ∘ x) +d (cauchyToDedekind ∘ y)) :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let x1 := x ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ)
     let lhsCut : Pred (Γ ×ₜ ℚₜ) := cutL ((cauchyToDedekind ∘ (x +c y)) ∘ Mor.fst) q
     let rhsCut : Pred (Γ ×ₜ ℚₜ) := cutL (((cauchyToDedekind ∘ x) +d (cauchyToDedekind ∘ y)) ∘ Mor.fst) q
     let eq1 : lhsCut ≅ (realCOfRat q <c (x1 +c y1)) :=
       cutLCong (Protop.Proof.ass cauchyToDedekind (x +c y) Mor.fst ⟫ Proof.compCongR cauchyToDedekind
         (Protop.Proof.ass realCAdd (Mor.pair x y) Mor.fst ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp x y Mor.fst))) (Protop.Proof.refl q) ⟫
       cauchyToDedekindL_cong (x1 +c y1) q
     let dx1 := cauchyToDedekind ∘ x1; let dy1 := cauchyToDedekind ∘ y1
     let midRhs : Pred (Γ ×ₜ ℚₜ) := existsₜ (X := ℚₜ ×ₜ ℚₜ)
       ((realCOfRat (Mor.fst ∘ Mor.snd) <c (x1 ∘ Mor.fst)) ∧ₜ
        (realCOfRat (Mor.snd ∘ Mor.snd) <c (y1 ∘ Mor.fst)) ∧ₜ
        (q ∘ Mor.fst <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))
     let eq2 : rhsCut ≅ midRhs :=
       cutLCong (Protop.Proof.ass realDAdd (Mor.pair (cauchyToDedekind ∘ x) (cauchyToDedekind ∘ y)) Mor.fst ⟫
         Proof.compCongR realDAdd (Protop.Proof.pairComp (cauchyToDedekind ∘ x) (cauchyToDedekind ∘ y) Mor.fst ⟫
           Protop.Proof.pairCong (Protop.Proof.ass cauchyToDedekind x Mor.fst) (Protop.Proof.ass cauchyToDedekind y Mor.fst)))
         (Protop.Proof.refl q) ⟫
       realDAddL_cong dx1 dy1 q ⟫
       existsCong (andCong
         (cutLCong (Protop.Proof.ass cauchyToDedekind x1 Mor.fst) (Protop.Proof.refl _) ⟫ cauchyToDedekindL_cong (x1 ∘ Mor.fst) (Mor.fst ∘ Mor.snd))
         (andCong
           (cutLCong (Protop.Proof.ass cauchyToDedekind y1 Mor.fst) (Protop.Proof.refl _) ⟫ cauchyToDedekindL_cong (y1 ∘ Mor.fst) (Mor.snd ∘ Mor.snd))
           (Protop.Proof.refl _)))
     let σ := Mor.pair x1 y1
     let eqBody : (((realCOfRat Mor.snd <c ((Mor.fst ∘ Mor.fst) +c (Mor.snd ∘ Mor.fst))) ⇔ₜ
         existsₜ (X := ℚₜ ×ₜ ℚₜ) ((realCOfRat (Mor.fst ∘ Mor.snd) <c ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
           (realCOfRat (Mor.snd ∘ Mor.snd) <c ((Mor.snd ∘ Mor.fst) ∘ Mor.fst)) ∧ₜ
           ((Mor.snd ∘ Mor.fst) <ᵣ ((Mor.fst ∘ Mor.snd) +ᵣ (Mor.snd ∘ Mor.snd))))) ∘ Mor.pair σ q) ≅
         ((realCOfRat q <c (x1 +c y1)) ⇔ₜ midRhs) :=
       let pX : ((Mor.fst ∘ Mor.fst) ∘ Mor.pair σ q) ≅ x1 :=
         Protop.Proof.ass Mor.fst Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair1 x1 y1
       let pY : ((Mor.snd ∘ Mor.fst) ∘ Mor.pair σ q) ≅ y1 :=
         Protop.Proof.ass Mor.snd Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair2 x1 y1
       let pQ : (Mor.snd ∘ Mor.pair σ q) ≅ q := Protop.Proof.pair2 σ q
       let eqE := existsSubst (Mor.pair σ q) _
       let τ2 := Mor.pair σ q ×ₘ Mor.id (X := ℚₜ ×ₜ ℚₜ)
       let pA : ((Mor.fst ∘ Mor.snd) ∘ τ2) ≅ (Mor.fst ∘ Mor.snd) :=
         Protop.Proof.ass Mor.fst Mor.snd τ2 ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap (Mor.pair σ q) Mor.id ⟫ Protop.Proof.leftId Mor.snd)
       let pB : ((Mor.snd ∘ Mor.snd) ∘ τ2) ≅ (Mor.snd ∘ Mor.snd) :=
         Protop.Proof.ass Mor.snd Mor.snd τ2 ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap (Mor.pair σ q) Mor.id ⟫ Protop.Proof.leftId Mor.snd)
       let pX1 : (((Mor.fst ∘ Mor.fst) ∘ Mor.fst) ∘ τ2) ≅ (x1 ∘ Mor.fst) :=
         Protop.Proof.ass (Mor.fst ∘ Mor.fst) Mor.fst τ2 ⟫ Proof.compCongR (Mor.fst ∘ Mor.fst) (Proof.fstProdMap (Mor.pair σ q) Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass (Mor.fst ∘ Mor.fst) (Mor.pair σ q) Mor.fst) ⟫ Proof.compCongL pX Mor.fst
       let pY1 : (((Mor.snd ∘ Mor.fst) ∘ Mor.fst) ∘ τ2) ≅ (y1 ∘ Mor.fst) :=
         Protop.Proof.ass (Mor.snd ∘ Mor.fst) Mor.fst τ2 ⟫ Proof.compCongR (Mor.snd ∘ Mor.fst) (Proof.fstProdMap (Mor.pair σ q) Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass (Mor.snd ∘ Mor.fst) (Mor.pair σ q) Mor.fst) ⟫ Proof.compCongL pY Mor.fst
       let pQ1 : ((Mor.snd ∘ Mor.fst) ∘ τ2) ≅ (q ∘ Mor.fst) :=
         Protop.Proof.ass Mor.snd Mor.fst τ2 ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap (Mor.pair σ q) Mor.id) ⟫
         Protop.Proof.sym (Protop.Proof.ass Mor.snd (Mor.pair σ q) Mor.fst) ⟫ Proof.compCongL pQ Mor.fst
       iffSubst (Mor.pair σ q) _ _ ⟫ iffCong
         (realCLtSubst (Mor.pair σ q) _ _ ⟫ realCLtCong
           (Protop.Proof.ass realCOfRatMor Mor.snd _ ⟫ Proof.compCongR realCOfRatMor pQ)
           (Protop.Proof.ass realCAdd _ _ ⟫ Proof.compCongR realCAdd (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) _ ⟫ Protop.Proof.pairCong pX pY)))
         (eqE ⟫ existsCong (andSubst τ2 _ _ ⟫ andCong
           (realCLtSubst τ2 _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor (Mor.fst ∘ Mor.snd) τ2 ⟫ Proof.compCongR realCOfRatMor pA) pX1)
           (andSubst τ2 _ _ ⟫ andCong
             (realCLtSubst τ2 _ _ ⟫ realCLtCong (Protop.Proof.ass realCOfRatMor (Mor.snd ∘ Mor.snd) τ2 ⟫ Proof.compCongR realCOfRatMor pB) pY1)
             (ratLtSubst τ2 _ _ ⟫ ratLtCong pQ1 (binComp ratAdd τ2 _ _ ⟫ binCong ratAdd pA pB)))))
     let hInst := validCong eqBody (forallElimPair cauchyToDedekindAddUniv σ q)
     iffIntro
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq2) (iffValidFwd hInst (entailsCong (Protop.Proof.refl _) eq1 (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq1) (iffValidBwd hInst (entailsCong (Protop.Proof.refl _) eq2 (andElim2 _ _))))))))

def cauchyToDedekindSub {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ (x -c y)) ≅ ((cauchyToDedekind ∘ x) -d (cauchyToDedekind ∘ y)) :=
  cauchyToDedekindAdd x (realCNegT y) ⟫
  Proof.compCongR realDAdd (Protop.Proof.pairCong (Protop.Proof.refl (cauchyToDedekind ∘ x)) (cauchyToDedekindNeg y))

theorem cauchyToDedekindAdd_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindAdd x y).isPure = Bool.true := by
  have _ := cauchyToDedekindAddUniv_isPure; have _ := @realDExtL_isPure; have _ := cauchyToDedekind_isPure
  have _ := @cauchyToDedekindL_cong_isPure; have _ := @realDAddL_cong_isPure; have _ := @forallElimPair_isPure
  have _ := @cutLCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @proofOfEq_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := realCOfRatMor_isPure; have _ := realCAdd_isPure; have _ := realDAdd_isPure; have _ := realCLtOp_isPure; have _ := ratLtOp_isPure
  have _ := ratAdd_isPure; have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := realDInc_isPure; have _ := ratOb_isPure
  prove_pure

theorem cauchyToDedekindSub_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindSub x y).isPure = Bool.true := by
  have _ := @cauchyToDedekindAdd_isPure; have _ := @cauchyToDedekindNeg_isPure
  have _ := realDAdd_isPure; have _ := realCNeg_isPure; have _ := cauchyToDedekind_isPure
  prove_pure

private def ratOfNatZero_cong {Γ : Ob} : ratOfNat (natZeroT (Γ := Γ)) ≅ ratZeroT :=
  let z := ratOfNat (natZeroT (Γ := Γ))
  ratPoly1 z (.atom 0) (.sub (.add (.atom 0) (.atom 0)) (.atom 0)) rfl ⟫
  binCong ratAdd (ratOfNatAdd_cong natZeroT natZeroT ⟫ Proof.compCongR ratOfNatMor (addZeroL_cong natZeroT))
    (Protop.Proof.refl (ratNegT z)) ⟫
  ratPoly1 z (.sub (.atom 0) (.atom 0)) .zero rfl

private theorem ratOfNatZero_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (ratOfNatZero_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := @ratPoly1_isPure; have _ := ratRingOps_isPure
  have _ := @ratOfNatAdd_cong_isPure; have _ := @addZeroL_cong_isPure
  have _ := ratOfNatMor_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure
  prove_pure

private def mulCornerClampBound {Γ : Ob} {θ : Pred Γ}
    (s t : Γ ⟶ CauchySeq) (a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ) (k : Γ ⟶ Ob.nat)
    (ha1 : θ ⊢ₜ (realCOfRat a₁ <c (realCProj ∘ s)))
    (ha2 : θ ⊢ₜ ((realCProj ∘ s) <c realCOfRat a₂))
    (hb1 : θ ⊢ₜ (realCOfRat b₁ <c (realCProj ∘ t)))
    (hb2 : θ ⊢ₜ ((realCProj ∘ t) <c realCOfRat b₂)) :
    let m := k +ₙ mulShift s t
    let sm := cauchyAt s m
    let tm := cauchyAt t m
    let pk := ratPow2InvT k
    let u := ratMax a₁ (ratMin a₂ sm)
    let v := ratMax b₁ (ratMin b₂ tm)
    let B := (ratAbsT (b₁ -ᵣ ratOneT) +ᵣ ratAbsT (b₂ +ᵣ ratOneT)) +ᵣ (ratAbsT a₁ +ᵣ ratAbsT a₂)
    θ ⊢ₜ ((a₁ ≤ᵣ u) ∧ₜ (u ≤ᵣ a₂) ∧ₜ (b₁ ≤ᵣ v) ∧ₜ (v ≤ᵣ b₂) ∧ₜ (ratZeroT ≤ᵣ B) ∧ₜ
          (((u *ᵣ v) -ᵣ (pk *ᵣ B)) ≤ᵣ (sm *ᵣ tm)) ∧ₜ ((sm *ᵣ tm) ≤ᵣ ((u *ᵣ v) +ᵣ (pk *ᵣ B)))) :=
  let m := k +ₙ mulShift s t
  let sm := cauchyAt s m; let tm := cauchyAt t m
  let pm := ratPow2InvT m; let pk := ratPow2InvT k
  let clamp (seq : Γ ⟶ CauchySeq) (c₁ c₂ : Γ ⟶ ℚₜ)
      (hc1 : θ ⊢ₜ (realCOfRat c₁ <c (realCProj ∘ seq)))
      (hc2 : θ ⊢ₜ ((realCProj ∘ seq) <c realCOfRat c₂)) :
      let cm := cauchyAt seq m
      let w := ratMax c₁ (ratMin c₂ cm)
      θ ⊢ₜ ((c₁ ≤ᵣ w) ∧ₜ (w ≤ᵣ c₂) ∧ₜ (ratAbsT (cm -ᵣ w) ≤ᵣ pm) ∧ₜ
            ((c₁ -ᵣ ratOneT) ≤ᵣ cm) ∧ₜ (cm ≤ᵣ (c₂ +ᵣ ratOneT))) :=
    let cm := cauchyAt seq m
    let w := ratMax c₁ (ratMin c₂ cm)
    let hc12 := ratLeOfLt (iffValidFwd (realCOfRatLtIff c₁ c₂) (realCLtTrans hc1 hc2))
    let hc1Cm := ratLeOfLt (iffValidFwd (realCOfRatLtIff c₁ (cm +ᵣ pm)) (realCLtOfLtOfLe hc1 (cauchyAtRadiusUpper θ seq m)))
    let hCmC2 := ratLeOfLt (iffValidFwd (realCOfRatLtIff (cm -ᵣ pm) c₂) (realCLtOfLeOfLt (cauchyAtRadiusLower θ seq m) hc2))
    let hSpMax := ratMaxSpec θ c₁ (ratMin c₂ cm)
    let hSpMin := ratMinSpec θ c₂ cm
    let hC1W : θ ⊢ₜ (c₁ ≤ᵣ w) := andElim1Ctx (andElim1Ctx hSpMax)
    let hMinW : θ ⊢ₜ (ratMin c₂ cm ≤ᵣ w) := andElim2Ctx (andElim1Ctx hSpMax)
    let hMinC2 : θ ⊢ₜ (ratMin c₂ cm ≤ᵣ c₂) := andElim1Ctx (andElim1Ctx hSpMin)
    let hMinCm : θ ⊢ₜ (ratMin c₂ cm ≤ᵣ cm) := andElim2Ctx (andElim1Ctx hSpMin)
    let hWC2 : θ ⊢ₜ (w ≤ᵣ c₂) := ratMaxLub hc12 hMinC2
    let hPmPos := ratPow2InvPos θ m
    let hCmLeAdd : θ ⊢ₜ (cm ≤ᵣ (cm +ᵣ pm)) :=
      ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong cm) (Protop.Proof.refl _)) (ratAddLtMonoR cm hPmPos))
    let hSubLeCm : θ ⊢ₜ ((cm -ᵣ pm) ≤ᵣ cm) :=
      predCong (ratLeCong (ratAddZeroR_cong (cm -ᵣ pm)) (ratPoly2 cm pm (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLeMonoR (cm -ᵣ pm) (ratLeOfLt hPmPos))
    let hWUp : θ ⊢ₜ (w ≤ᵣ (cm +ᵣ pm)) := ratMaxLub hc1Cm (ratLeTrans hMinCm hCmLeAdd)
    let hLoMin : θ ⊢ₜ ((cm -ᵣ pm) ≤ᵣ ratMin c₂ cm) := ratMinGlb hCmC2 hSubLeCm
    let hLoW : θ ⊢ₜ ((cm -ᵣ pm) ≤ᵣ w) := ratLeTrans hLoMin hMinW
    let hCmUp : θ ⊢ₜ (cm ≤ᵣ (w +ᵣ pm)) :=
      predCong (ratLeCong (ratPoly2 cm pm (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _))
        (ratAddLeMonoL hLoW pm)
    let hAbsW : θ ⊢ₜ (ratAbsT (cm -ᵣ w) ≤ᵣ pm) :=
      predCong (ratLeCong (Protop.Proof.sym (ratAbsNeg_cong (w -ᵣ cm)) ⟫ Proof.compCongR ratAbs (ratPoly2 cm w (.neg (.sub (.atom 1) (.atom 0))) (.sub (.atom 0) (.atom 1)) rfl)) (Protop.Proof.refl pm))
        (iffValidBwd (ratAbsSubLeIff w cm pm) (andIntro hWUp hCmUp))
    let hPmLe1 : θ ⊢ₜ (pm ≤ᵣ ratOneT) :=
      predCong (ratLeCong (Protop.Proof.refl pm) ratPow2InvZero_cong) (ratPow2InvAnti (natZeroLe θ m))
    let hCmLo1 : θ ⊢ₜ ((c₁ -ᵣ ratOneT) ≤ᵣ cm) :=
      let hSub := ratAddLeMonoL (ratLeTrans hc1Cm (ratAddLeMonoR cm hPmLe1)) (ratNegT ratOneT)
      predCong (ratLeCong (Protop.Proof.refl _) (ratPoly2 cm ratOneT (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)) hSub
    let hCmHi1 : θ ⊢ₜ (cm ≤ᵣ (c₂ +ᵣ ratOneT)) :=
      let hAdd := ratAddLeMonoL hCmC2 pm
      let hCmC2Pm : θ ⊢ₜ (cm ≤ᵣ (c₂ +ᵣ pm)) :=
        predCong (ratLeCong (ratPoly2 cm pm (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _)) hAdd
      ratLeTrans hCmC2Pm (ratAddLeMonoR c₂ hPmLe1)
    andIntro hC1W (andIntro hWC2 (andIntro hAbsW (andIntro hCmLo1 hCmHi1)))
  let cS := clamp s a₁ a₂ ha1 ha2
  let cT := clamp t b₁ b₂ hb1 hb2
  let u := ratMax a₁ (ratMin a₂ sm); let v := ratMax b₁ (ratMin b₂ tm)
  let ha1U := andElim1Ctx cS; let ha2U := andElim1Ctx (andElim2Ctx cS)
  let hAbsU := andElim1Ctx (andElim2Ctx (andElim2Ctx cS))
  let hb1V := andElim1Ctx cT; let hb2V := andElim1Ctx (andElim2Ctx cT)
  let hAbsV := andElim1Ctx (andElim2Ctx (andElim2Ctx cT))
  let hTmLo := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx cT)))
  let hTmHi := andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx cT)))
  let hUBd := ratAbsBetween ha1U ha2U
  let hTmBd := ratAbsBetween hTmLo hTmHi
  let B₁ := ratAbsT (b₁ -ᵣ ratOneT) +ᵣ ratAbsT (b₂ +ᵣ ratOneT)
  let B₂ := ratAbsT a₁ +ᵣ ratAbsT a₂
  let B := B₁ +ᵣ B₂
  let hB1NN : θ ⊢ₜ (ratZeroT ≤ᵣ B₁) :=
    predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ _) (ratAbsNonneg θ _))
  let hB2NN : θ ⊢ₜ (ratZeroT ≤ᵣ B₂) :=
    predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg θ _) (ratAbsNonneg θ _))
  let hBNN : θ ⊢ₜ (ratZeroT ≤ᵣ B) :=
    predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono hB1NN hB2NN)
  let hPmLePk : θ ⊢ₜ (pm ≤ᵣ pk) := ratPow2InvAnti (natLeAddR θ k (mulShift s t))
  let hUSmPk : θ ⊢ₜ (ratAbsT (sm -ᵣ u) ≤ᵣ pk) := ratLeTrans hAbsU hPmLePk
  let hVTmPk : θ ⊢ₜ (ratAbsT (tm -ᵣ v) ≤ᵣ pk) := ratLeTrans hAbsV hPmLePk
  let hPkNN : θ ⊢ₜ (ratZeroT ≤ᵣ pk) := ratLeOfLt (ratPow2InvPos θ k)
  let hT1 := predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong (sm -ᵣ u) tm)) (ratMulComm_cong pk B₁))
    (ratMulLeMono hUSmPk hTmBd (ratAbsNonneg θ tm) hPkNN)
  let hT2 := predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong u (tm -ᵣ v))) (Protop.Proof.refl _))
    (ratMulLeMono hUBd hVTmPk (ratAbsNonneg θ (tm -ᵣ v)) hB2NN)
  let pDiff : ((sm *ᵣ tm) -ᵣ (u *ᵣ v)) ≅ (((sm -ᵣ u) *ᵣ tm) +ᵣ (u *ᵣ (tm -ᵣ v))) :=
    ratPoly4 sm tm u v (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
      (.add (.mul (.sub (.atom 0) (.atom 2)) (.atom 1)) (.mul (.atom 2) (.sub (.atom 1) (.atom 3)))) rfl
  let pSumB : ((B₁ *ᵣ pk) +ᵣ (B₂ *ᵣ pk)) ≅ (pk *ᵣ B) :=
    ratPoly3 B₁ B₂ pk (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
      (.mul (.atom 2) (.add (.atom 0) (.atom 1))) rfl
  let hAbsDiff : θ ⊢ₜ (ratAbsT ((sm *ᵣ tm) -ᵣ (u *ᵣ v)) ≤ᵣ (pk *ᵣ B)) :=
    ratLeTrans (predCong (ratLeCong (Proof.compCongR ratAbs (Protop.Proof.sym pDiff)) (Protop.Proof.refl _))
      (ratAbsAddLe θ ((sm -ᵣ u) *ᵣ tm) (u *ᵣ (tm -ᵣ v))))
      (predCong (ratLeCong (Protop.Proof.refl _) pSumB) (ratAddLeMono hT1 hT2))
  let hBounds := iffValidFwd (ratAbsSubLeIff (sm *ᵣ tm) (u *ᵣ v) (pk *ᵣ B)) hAbsDiff
  let hHi := andElim1Ctx hBounds
  let hLo : θ ⊢ₜ (((u *ᵣ v) -ᵣ (pk *ᵣ B)) ≤ᵣ (sm *ᵣ tm)) :=
    predCong (ratLeCong (Protop.Proof.refl _) (ratPoly2 (sm *ᵣ tm) (pk *ᵣ B) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLeMonoL (andElim2Ctx hBounds) (ratNegT (pk *ᵣ B)))
  andIntro ha1U (andIntro ha2U (andIntro hb1V (andIntro hb2V (andIntro hBNN (andIntro hLo hHi)))))

private theorem mulCornerClampBound_isPure {Γ : Ob} {θ : Pred Γ}
    {s t : Γ ⟶ CauchySeq} {a₁ a₂ b₁ b₂ : Γ ⟶ ℚₜ} {k : Γ ⟶ Ob.nat}
    {ha1 : θ ⊢ₜ (realCOfRat a₁ <c (realCProj ∘ s))}
    {ha2 : θ ⊢ₜ ((realCProj ∘ s) <c realCOfRat a₂)}
    {hb1 : θ ⊢ₜ (realCOfRat b₁ <c (realCProj ∘ t))}
    {hb2 : θ ⊢ₜ ((realCProj ∘ t) <c realCOfRat b₂)}
    (h1 : ha1.isPure = Bool.true) (h2 : ha2.isPure = Bool.true)
    (h3 : hb1.isPure = Bool.true) (h4 : hb2.isPure = Bool.true)
    (hk : k.isPure = Bool.true) :
    (mulCornerClampBound s t a₁ a₂ b₁ b₂ k ha1 ha2 hb1 hb2).isPure = Bool.true := by
  have _ := @realCOfRatLtIff_isPure; have _ := @realCLtTrans_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLtOfLeOfLt_isPure
  have _ := @cauchyAtRadiusUpper_isPure; have _ := @cauchyAtRadiusLower_isPure
  have _ := @ratMaxSpec_isPure; have _ := @ratMinSpec_isPure; have _ := @ratMaxLub_isPure; have _ := @ratMinGlb_isPure
  have _ := @ratAbsNeg_cong_isPure; have _ := @ratAbsSubLeIff_isPure; have _ := @ratAbsBetween_isPure
  have _ := @ratAbsNonneg_isPure; have _ := @ratAbsAddLe_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratPow2InvZero_cong_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @natZeroLe_isPure; have _ := @natLeAddR_isPure; have _ := @mulShift_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeTrans_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMono_isPure
  have _ := @ratMulLeMono_isPure; have _ := @rMulComm_cong_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := @cauchyAt_isPure; have _ := @ratMax_isPure; have _ := @ratMin_isPure
  have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def mulCutLToC {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} {a₁ a₂ b₁ b₂ q : Γ ⟶ ℚₜ}
    (h1 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) a₁)
    (h2 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) a₂)
    (h3 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ t)) b₁)
    (h4 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ t)) b₂)
    (hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)) :
    θ ⊢ₜ (realCOfRat q <c ((realCProj ∘ s) *c (realCProj ∘ t))) :=
  let cmin := ratCornerMin a₁ a₂ b₁ b₂
  let B := (ratAbsT (b₁ -ᵣ ratOneT) +ᵣ ratAbsT (b₂ +ᵣ ratOneT)) +ᵣ (ratAbsT a₁ +ᵣ ratAbsT a₂)
  let ratThree := ratOneT (Γ := Γ) +ᵣ (ratOneT +ᵣ ratOneT)
  let hThreePos : θ ⊢ₜ (ratZeroT <ᵣ ratThree) :=
    let h12 : θ ⊢ₜ (ratZeroT <ᵣ (ratOneT +ᵣ ratOneT)) :=
      ratLtTrans (ratZeroLtOne θ) (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT (ratZeroLtOne θ)))
    ratLtTrans (ratZeroLtOne θ) (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT h12))
  let hDiffPos : θ ⊢ₜ (ratZeroT <ᵣ (cmin -ᵣ q)) := iffValidFwd (ratSubPosIff q cmin) hlt
  let ha1 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindL_cong (realCProj ∘ s) a₁) h1
  let ha2 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindU_cong (realCProj ∘ s) a₂) h2
  let hb1 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindL_cong (realCProj ∘ t) b₁) h3
  let hb2 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindU_cong (realCProj ∘ t) b₂) h4
  let b0 := mulCornerClampBound s t a₁ a₂ b₁ b₂ natZeroT ha1 ha2 hb1 hb2
  let hBNN := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx b0))))
  let hB3Pos : θ ⊢ₜ (ratZeroT <ᵣ (B +ᵣ ratThree)) :=
    ratLtOfLeOfLt hBNN (predCong (ratLtCong (ratAddZeroR_cong B) (Protop.Proof.refl _)) (ratAddLtMonoR B hThreePos))
  let eps := (cmin -ᵣ q) *ᵣ ratInvTotalT (B +ᵣ ratThree)
  let hEpsPos : θ ⊢ₜ (ratZeroT <ᵣ eps) := ratMulPos hDiffPos (ratInvPos hB3Pos)
  let k := ratPow2InvWitnessFast eps
  let pk := ratPow2InvT k
  let b := mulCornerClampBound s t a₁ a₂ b₁ b₂ k ha1 ha2 hb1 hb2
  let b1 := andElim2Ctx b; let b2 := andElim2Ctx b1; let b3 := andElim2Ctx b2
  let b4 := andElim2Ctx b3; let b5 := andElim2Ctx b4
  let ha1U := andElim1Ctx b; let ha2U := andElim1Ctx b1
  let hb1V := andElim1Ctx b2; let hb2V := andElim1Ctx b3
  let hLo := andElim1Ctx b5
  let m := k +ₙ mulShift s t
  let u := ratMax a₁ (ratMin a₂ (cauchyAt s m)); let v := ratMax b₁ (ratMin b₂ (cauchyAt t m))
  let hCMin : θ ⊢ₜ (cmin ≤ᵣ (u *ᵣ v)) := andElim1Ctx (ratCornerBounds ha1U ha2U hb1V hb2V)
  let hPkLt := ratMulLtMonoR (ratPow2InvLtFast hEpsPos) hB3Pos
  let hDivEq : θ ⊢ₜ ((eps *ᵣ (B +ᵣ ratThree)) =ₜ (cmin -ᵣ q)) := ratDivMulSelf (cmin -ᵣ q) hB3Pos
  let hPkLt2 : θ ⊢ₜ ((pk *ᵣ (B +ᵣ ratThree)) <ᵣ (cmin -ᵣ q)) :=
    predEqCongR ratLtOp (pk *ᵣ (B +ᵣ ratThree)) hDivEq hPkLt
  let pExp : (pk *ᵣ (B +ᵣ ratThree)) ≅ ((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk))) :=
    ratPoly3 pk B ratOneT (.mul (.atom 0) (.add (.atom 1) (.add (.atom 2) (.add (.atom 2) (.atom 2)))))
      (.add (.mul (.atom 0) (.atom 1)) (.add (.mul (.atom 0) (.atom 2)) (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 0) (.atom 2))))) rfl ⟫
    binCong ratAdd (Protop.Proof.refl (pk *ᵣ B))
      (binCong ratAdd (ratMulOneR_cong pk) (binCong ratAdd (ratMulOneR_cong pk) (ratMulOneR_cong pk)))
  let hSumLtDiff : θ ⊢ₜ (((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ (cmin -ᵣ q)) :=
    predCong (ratLtCong pExp (Protop.Proof.refl (cmin -ᵣ q))) hPkLt2
  let hQLtSub : θ ⊢ₜ ((q +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ (cmin -ᵣ (pk *ᵣ B))) :=
    let h1Sub := ratAddLtMonoR (q -ᵣ (pk *ᵣ B)) hSumLtDiff
    let pL : ((q -ᵣ (pk *ᵣ B)) +ᵣ ((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk)))) ≅ (q +ᵣ (pk +ᵣ (pk +ᵣ pk))) :=
      ratPoly3 q (pk *ᵣ B) (pk +ᵣ (pk +ᵣ pk)) (.add (.sub (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 2))) (.add (.atom 0) (.atom 2)) rfl
    let pR : ((q -ᵣ (pk *ᵣ B)) +ᵣ (cmin -ᵣ q)) ≅ (cmin -ᵣ (pk *ᵣ B)) :=
      ratPoly3 q (pk *ᵣ B) cmin (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 2) (.atom 0))) (.sub (.atom 2) (.atom 1)) rfl
    predCong (ratLtCong pL pR) h1Sub
  let hSubLe : θ ⊢ₜ ((cmin -ᵣ (pk *ᵣ B)) ≤ᵣ (cauchyAt s m *ᵣ cauchyAt t m)) :=
    ratLeTrans (ratAddLeMonoL hCMin (ratNegT (pk *ᵣ B))) hLo
  let hQLtMul : θ ⊢ₜ ((cauchyAt (realCOfRatSeqMor ∘ q) k +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ cauchyAt (realCMulSeq ∘ Mor.pair s t) k) :=
    predCong (ratLtCong (binCong ratAdd (Protop.Proof.sym (realCOfRatSeqAt_cong q k)) (Protop.Proof.refl _))
      (Protop.Proof.sym (realCMulEval s t k))) (ratLtOfLtOfLe hQLtSub hSubLe)
  entailsCong (Protop.Proof.refl θ)
    (Protop.Proof.sym (realCLtCong (realCOfRatAsProj q) (realCMulProj_cong s t) ⟫ realCLtProj_cong (realCOfRatSeqMor ∘ q) (realCMulSeq ∘ Mor.pair s t)))
    (cauchyLtRelIntro k hQLtMul)

private theorem mulCutLToC_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} {a₁ a₂ b₁ b₂ q : Γ ⟶ ℚₜ}
    {h1 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) a₁}
    {h2 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) a₂}
    {h3 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ t)) b₁}
    {h4 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ t)) b₂}
    {hlt : θ ⊢ₜ (q <ᵣ ratCornerMin a₁ a₂ b₁ b₂)}
    (hh1 : h1.isPure = Bool.true) (hh2 : h2.isPure = Bool.true)
    (hh3 : h3.isPure = Bool.true) (hh4 : h4.isPure = Bool.true) (hhlt : hlt.isPure = Bool.true) :
    (mulCutLToC h1 h2 h3 h4 hlt).isPure = Bool.true := by
  have _ := @mulCornerClampBound_isPure; have _ := @cauchyToDedekindL_cong_isPure; have _ := @cauchyToDedekindU_cong_isPure
  have _ := @ratCornerBounds_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratSubPosIff_isPure
  have _ := @ratInvPos_isPure; have _ := @ratMulPos_isPure; have _ := @ratPow2InvLtFast_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratDivMulSelf_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCMulEval_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCLtProj_cong_isPure; have _ := @cauchyLtRelIntro_isPure
  have ⟨_, _, _⟩ := @ratCornerOps_isPure; have _ := @ratPow2InvWitnessFast_isPure
  have _ := realCProj_isPure; have _ := realCMulSeq_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfRatSeqMor_isPure; have _ := cauchyToDedekind_isPure
  have _ := ratLtOp_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratMax_isPure; have _ := @ratMin_isPure; have _ := @cauchyAt_isPure
  have _ := @mulShift_isPure; have _ := @natAddT_isPure; have _ := @natZeroT_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def mulCutUToC {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} {a₁ a₂ b₁ b₂ r : Γ ⟶ ℚₜ}
    (h1 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) a₁)
    (h2 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) a₂)
    (h3 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ t)) b₁)
    (h4 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ t)) b₂)
    (hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)) :
    θ ⊢ₜ (((realCProj ∘ s) *c (realCProj ∘ t)) <c realCOfRat r) :=
  let cmax := ratCornerMax a₁ a₂ b₁ b₂
  let B := (ratAbsT (b₁ -ᵣ ratOneT) +ᵣ ratAbsT (b₂ +ᵣ ratOneT)) +ᵣ (ratAbsT a₁ +ᵣ ratAbsT a₂)
  let ratThree := ratOneT (Γ := Γ) +ᵣ (ratOneT +ᵣ ratOneT)
  let hThreePos : θ ⊢ₜ (ratZeroT <ᵣ ratThree) :=
    let h12 : θ ⊢ₜ (ratZeroT <ᵣ (ratOneT +ᵣ ratOneT)) :=
      ratLtTrans (ratZeroLtOne θ) (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT (ratZeroLtOne θ)))
    ratLtTrans (ratZeroLtOne θ) (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR ratOneT h12))
  let hDiffPos : θ ⊢ₜ (ratZeroT <ᵣ (r -ᵣ cmax)) := iffValidFwd (ratSubPosIff cmax r) hlt
  let ha1 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindL_cong (realCProj ∘ s) a₁) h1
  let ha2 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindU_cong (realCProj ∘ s) a₂) h2
  let hb1 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindL_cong (realCProj ∘ t) b₁) h3
  let hb2 := entailsCong (Protop.Proof.refl θ) (cauchyToDedekindU_cong (realCProj ∘ t) b₂) h4
  let b0 := mulCornerClampBound s t a₁ a₂ b₁ b₂ natZeroT ha1 ha2 hb1 hb2
  let hBNN := andElim1Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx (andElim2Ctx b0))))
  let hB3Pos : θ ⊢ₜ (ratZeroT <ᵣ (B +ᵣ ratThree)) :=
    ratLtOfLeOfLt hBNN (predCong (ratLtCong (ratAddZeroR_cong B) (Protop.Proof.refl _)) (ratAddLtMonoR B hThreePos))
  let eps := (r -ᵣ cmax) *ᵣ ratInvTotalT (B +ᵣ ratThree)
  let hEpsPos : θ ⊢ₜ (ratZeroT <ᵣ eps) := ratMulPos hDiffPos (ratInvPos hB3Pos)
  let k := ratPow2InvWitnessFast eps
  let pk := ratPow2InvT k
  let b := mulCornerClampBound s t a₁ a₂ b₁ b₂ k ha1 ha2 hb1 hb2
  let b1 := andElim2Ctx b; let b2 := andElim2Ctx b1; let b3 := andElim2Ctx b2
  let b4 := andElim2Ctx b3; let b5 := andElim2Ctx b4
  let ha1U := andElim1Ctx b; let ha2U := andElim1Ctx b1
  let hb1V := andElim1Ctx b2; let hb2V := andElim1Ctx b3
  let hHi := andElim2Ctx b5
  let m := k +ₙ mulShift s t
  let u := ratMax a₁ (ratMin a₂ (cauchyAt s m)); let v := ratMax b₁ (ratMin b₂ (cauchyAt t m))
  let hCMax : θ ⊢ₜ ((u *ᵣ v) ≤ᵣ cmax) := andElim2Ctx (ratCornerBounds ha1U ha2U hb1V hb2V)
  let hPkLt := ratMulLtMonoR (ratPow2InvLtFast hEpsPos) hB3Pos
  let hDivEq : θ ⊢ₜ ((eps *ᵣ (B +ᵣ ratThree)) =ₜ (r -ᵣ cmax)) := ratDivMulSelf (r -ᵣ cmax) hB3Pos
  let hPkLt2 : θ ⊢ₜ ((pk *ᵣ (B +ᵣ ratThree)) <ᵣ (r -ᵣ cmax)) :=
    predEqCongR ratLtOp (pk *ᵣ (B +ᵣ ratThree)) hDivEq hPkLt
  let pExp : (pk *ᵣ (B +ᵣ ratThree)) ≅ ((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk))) :=
    ratPoly3 pk B ratOneT (.mul (.atom 0) (.add (.atom 1) (.add (.atom 2) (.add (.atom 2) (.atom 2)))))
      (.add (.mul (.atom 0) (.atom 1)) (.add (.mul (.atom 0) (.atom 2)) (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 0) (.atom 2))))) rfl ⟫
    binCong ratAdd (Protop.Proof.refl (pk *ᵣ B))
      (binCong ratAdd (ratMulOneR_cong pk) (binCong ratAdd (ratMulOneR_cong pk) (ratMulOneR_cong pk)))
  let hSumLtDiff : θ ⊢ₜ (((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ (r -ᵣ cmax)) :=
    predCong (ratLtCong pExp (Protop.Proof.refl (r -ᵣ cmax))) hPkLt2
  let hAddLtR : θ ⊢ₜ (((cmax +ᵣ (pk *ᵣ B)) +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ r) :=
    let h1Sub := ratAddLtMonoR (cmax +ᵣ (pk *ᵣ B)) hSumLtDiff
    let pL : ((cmax +ᵣ (pk *ᵣ B)) +ᵣ ((pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk)))) ≅
        (((cmax +ᵣ (pk *ᵣ B)) +ᵣ (pk +ᵣ (pk +ᵣ pk))) +ᵣ (pk *ᵣ B)) :=
      ratPoly3 cmax (pk *ᵣ B) (pk +ᵣ (pk +ᵣ pk))
        (.add (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 2)))
        (.add (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.atom 1)) rfl
    let pR : ((cmax +ᵣ (pk *ᵣ B)) +ᵣ (r -ᵣ cmax)) ≅ (r +ᵣ (pk *ᵣ B)) :=
      ratPoly3 cmax (pk *ᵣ B) r (.add (.add (.atom 0) (.atom 1)) (.sub (.atom 2) (.atom 0))) (.add (.atom 2) (.atom 1)) rfl
    let hCancel := ratAddLtMonoL (predCong (ratLtCong pL pR) h1Sub) (ratNegT (pk *ᵣ B))
    predCong (ratLtCong (ratPoly2 (cmax +ᵣ (pk *ᵣ B) +ᵣ (pk +ᵣ (pk +ᵣ pk))) (pk *ᵣ B) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
      (ratPoly2 r (pk *ᵣ B) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)) hCancel
  let hLeSum : θ ⊢ₜ ((cauchyAt s m *ᵣ cauchyAt t m) ≤ᵣ (cmax +ᵣ (pk *ᵣ B))) :=
    ratLeTrans hHi (ratAddLeMonoL hCMax (pk *ᵣ B))
  let hMulLtR : θ ⊢ₜ ((cauchyAt (realCMulSeq ∘ Mor.pair s t) k +ᵣ (pk +ᵣ (pk +ᵣ pk))) <ᵣ cauchyAt (realCOfRatSeqMor ∘ r) k) :=
    predCong (ratLtCong (binCong ratAdd (Protop.Proof.sym (realCMulEval s t k)) (Protop.Proof.refl _))
      (Protop.Proof.sym (realCOfRatSeqAt_cong r k))) (ratLtOfLeOfLt (ratAddLeMonoL hLeSum (pk +ᵣ (pk +ᵣ pk))) hAddLtR)
  entailsCong (Protop.Proof.refl θ)
    (Protop.Proof.sym (realCLtCong (realCMulProj_cong s t) (realCOfRatAsProj r) ⟫ realCLtProj_cong (realCMulSeq ∘ Mor.pair s t) (realCOfRatSeqMor ∘ r)))
    (cauchyLtRelIntro k hMulLtR)

private theorem mulCutUToC_isPure {Γ : Ob} {θ : Pred Γ} {s t : Γ ⟶ CauchySeq} {a₁ a₂ b₁ b₂ r : Γ ⟶ ℚₜ}
    {h1 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ s)) a₁}
    {h2 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ s)) a₂}
    {h3 : θ ⊢ₜ cutL (cauchyToDedekind ∘ (realCProj ∘ t)) b₁}
    {h4 : θ ⊢ₜ cutU (cauchyToDedekind ∘ (realCProj ∘ t)) b₂}
    {hlt : θ ⊢ₜ (ratCornerMax a₁ a₂ b₁ b₂ <ᵣ r)}
    (hh1 : h1.isPure = Bool.true) (hh2 : h2.isPure = Bool.true)
    (hh3 : h3.isPure = Bool.true) (hh4 : h4.isPure = Bool.true) (hhlt : hlt.isPure = Bool.true) :
    (mulCutUToC h1 h2 h3 h4 hlt).isPure = Bool.true := by
  have _ := @mulCornerClampBound_isPure; have _ := @cauchyToDedekindL_cong_isPure; have _ := @cauchyToDedekindU_cong_isPure
  have _ := @ratCornerBounds_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratSubPosIff_isPure
  have _ := @ratInvPos_isPure; have _ := @ratMulPos_isPure; have _ := @ratPow2InvLtFast_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratDivMulSelf_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLeOfLt_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure
  have _ := @predCong_isPure; have _ := @predEqCongR_isPure
  have _ := @realCOfRatSeqAt_cong_isPure; have _ := @realCOfRatAsProj_isPure; have _ := @realCMulEval_isPure
  have _ := @realCMulProj_cong_isPure; have _ := @realCLtProj_cong_isPure; have _ := @cauchyLtRelIntro_isPure
  have ⟨_, _, _⟩ := @ratCornerOps_isPure; have _ := @ratPow2InvWitnessFast_isPure
  have _ := realCProj_isPure; have _ := realCMulSeq_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfRatSeqMor_isPure; have _ := cauchyToDedekind_isPure
  have _ := ratLtOp_isPure; have _ := ratAbs_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratMul_isPure; have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure
  have _ := @ratMax_isPure; have _ := @ratMin_isPure; have _ := @cauchyAt_isPure
  have _ := @mulShift_isPure; have _ := @natAddT_isPure; have _ := @natZeroT_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def cauchyToDedekindMulBwd :
    let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
    let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
    let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let xs := realCProj ∘ s; let yt := realCProj ∘ t
    let dx := cauchyToDedekind ∘ xs; let dy := cauchyToDedekind ∘ yt
    cutL (dx *d dy) q ⊢ₜ cutL (cauchyToDedekind ∘ (xs *c yt)) q := Protop.Proof.delayFalse (fun () =>
  let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let xs := realCProj ∘ s; let yt := realCProj ∘ t
  let dx := cauchyToDedekind ∘ xs; let dy := cauchyToDedekind ∘ yt
  let lhsP := cutL (cauchyToDedekind ∘ (xs *c yt)) q
  let rhsP := cutL (dx *d dy) q
  let hEx := entailsCong (Protop.Proof.refl rhsP) (realDMulL_cong dx dy q) (entailsRefl rhsP)
  let C := (rhsP ∘ Mor.fst) ∧ₜ mulCutLBody dx dy q
  let hBodyConj := andElim2 (rhsP ∘ Mor.fst) (mulCutLBody dx dy q)
  let b1 := andElim2Ctx hBodyConj; let b2 := andElim2Ctx b1
  let b3 := andElim2Ctx b2; let b4 := andElim2Ctx b3
  let eqOut : (lhsP ∘ Mor.fst) ≅ (realCOfRat (q ∘ Mor.fst) <c ((realCProj ∘ (s ∘ Mor.fst)) *c (realCProj ∘ (t ∘ Mor.fst)))) :=
    cutLSubst Mor.fst (cauchyToDedekind ∘ (xs *c yt)) q ⟫
    cutLCong (Protop.Proof.ass cauchyToDedekind (xs *c yt) Mor.fst ⟫ Proof.compCongR cauchyToDedekind
      (Protop.Proof.ass realCMul (Mor.pair xs yt) Mor.fst ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp xs yt Mor.fst ⟫
        Protop.Proof.pairCong (Protop.Proof.ass realCProj s Mor.fst) (Protop.Proof.ass realCProj t Mor.fst)))) (Protop.Proof.refl _) ⟫
    cauchyToDedekindL_cong _ _
  let pDx := Protop.Proof.ass cauchyToDedekind (realCProj ∘ s) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s Mor.fst)
  let pDy := Protop.Proof.ass cauchyToDedekind (realCProj ∘ t) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj t Mor.fst)
  let hBody := entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut)
    (mulCutLToC
      (entailsCong (Protop.Proof.refl C) (cutLCong pDx (Protop.Proof.refl _)) (andElim1Ctx hBodyConj))
      (entailsCong (Protop.Proof.refl C) (cutUCong pDx (Protop.Proof.refl _)) (andElim1Ctx b1))
      (entailsCong (Protop.Proof.refl C) (cutLCong pDy (Protop.Proof.refl _)) (andElim1Ctx b2))
      (entailsCong (Protop.Proof.refl C) (cutUCong pDy (Protop.Proof.refl _)) (andElim1Ctx b3))
      b4)
  existsElimCtx hEx hBody)
  (by dsimp only; exact existsElimCtx_extEq _ _)

private def cauchyToDedekindMulFwd :
    let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
    let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
    let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let xs := realCProj ∘ s; let yt := realCProj ∘ t
    let dx := cauchyToDedekind ∘ xs; let dy := cauchyToDedekind ∘ yt
    cutL (cauchyToDedekind ∘ (xs *c yt)) q ⊢ₜ cutL (dx *d dy) q := Protop.Proof.delayFalse (fun () =>
  let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let xs := realCProj ∘ s; let yt := realCProj ∘ t
  let dx := cauchyToDedekind ∘ xs; let dy := cauchyToDedekind ∘ yt
  let lhsP := cutL (cauchyToDedekind ∘ (xs *c yt)) q
  let rhsP := cutL (dx *d dy) q
  let hRd := realDRoundedLFwd (entailsRefl lhsP)
  let C := (lhsP ∘ Mor.fst) ∧ₜ ((q ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL ((cauchyToDedekind ∘ (xs *c yt)) ∘ Mor.fst) Mor.snd)
  let hRdConj := andElim2 (lhsP ∘ Mor.fst) ((q ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL ((cauchyToDedekind ∘ (xs *c yt)) ∘ Mor.fst) Mor.snd)
  let hQ0LtQ' := andElim1Ctx hRdConj
  let hCutQ' := andElim2Ctx hRdConj
  let q' : (((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let q0 := q ∘ Mor.fst
  let s1 := s ∘ Mor.fst; let t1 := t ∘ Mor.fst
  let hQ'Lt : C ⊢ₜ (realCOfRat q' <c ((realCProj ∘ s1) *c (realCProj ∘ t1))) :=
    entailsCong (Protop.Proof.refl C)
      (cutLCong (Protop.Proof.ass cauchyToDedekind (xs *c yt) Mor.fst ⟫ Proof.compCongR cauchyToDedekind
        (Protop.Proof.ass realCMul (Mor.pair xs yt) Mor.fst ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp xs yt Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCProj s Mor.fst) (Protop.Proof.ass realCProj t Mor.fst)))) (Protop.Proof.refl q') ⟫
       cauchyToDedekindL_cong _ q')
      hCutQ'
  let dx1 := cauchyToDedekind ∘ (realCProj ∘ s1); let dy1 := cauchyToDedekind ∘ (realCProj ∘ t1)
  let hLoc := entailsCong (Protop.Proof.refl C)
    (orCong
      (Protop.Proof.sym (cutLCong (Protop.Proof.ass realDMul (Mor.pair dx dy) Mor.fst ⟫ Proof.compCongR realDMul
        (Protop.Proof.pairComp dx dy Mor.fst ⟫ Protop.Proof.pairCong
          (Protop.Proof.ass cauchyToDedekind (realCProj ∘ s) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s Mor.fst))
          (Protop.Proof.ass cauchyToDedekind (realCProj ∘ t) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj t Mor.fst)))) (Protop.Proof.refl q0)))
      (Protop.Proof.refl (cutU (dx1 *d dy1) q')))
    (realDLocated (dx1 *d dy1) hQ0LtQ')
  let CU := C ∧ₜ cutU (dx1 *d dy1) q'
  let hExU := entailsCong (Protop.Proof.refl CU) (realDMulU_cong dx1 dy1 q') (andElim2 C (cutU (dx1 *d dy1) q'))
  let C2 := (CU ∘ Mor.fst) ∧ₜ mulCutUBody dx1 dy1 q'
  let hUBody := andElim2 (CU ∘ Mor.fst) (mulCutUBody dx1 dy1 q')
  let u1 := andElim2Ctx hUBody; let u2 := andElim2Ctx u1
  let u3 := andElim2Ctx u2; let u4 := andElim2Ctx u3
  let pDx1 := Protop.Proof.ass cauchyToDedekind (realCProj ∘ s1) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj s1 Mor.fst)
  let pDy1 := Protop.Proof.ass cauchyToDedekind (realCProj ∘ t1) Mor.fst ⟫ Proof.compCongR cauchyToDedekind (Protop.Proof.ass realCProj t1 Mor.fst)
  let hMulLt := mulCutUToC
    (entailsCong (Protop.Proof.refl C2) (cutLCong pDx1 (Protop.Proof.refl _)) (andElim1Ctx hUBody))
    (entailsCong (Protop.Proof.refl C2) (cutUCong pDx1 (Protop.Proof.refl _)) (andElim1Ctx u1))
    (entailsCong (Protop.Proof.refl C2) (cutLCong pDy1 (Protop.Proof.refl _)) (andElim1Ctx u2))
    (entailsCong (Protop.Proof.refl C2) (cutUCong pDy1 (Protop.Proof.refl _)) (andElim1Ctx u3))
    u4
  let hQ'2Lt := entailsTrans (andElim1 (CU ∘ Mor.fst) (mulCutUBody dx1 dy1 q'))
    (entailsCong (Protop.Proof.refl (CU ∘ Mor.fst))
      (realCLtSubst Mor.fst (realCOfRat q') ((realCProj ∘ s1) *c (realCProj ∘ t1)) ⟫
       realCLtCong (Protop.Proof.ass realCOfRatMor q' Mor.fst)
        (Protop.Proof.ass realCMul _ Mor.fst ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp (realCProj ∘ s1) (realCProj ∘ t1) Mor.fst ⟫
          Protop.Proof.pairCong (Protop.Proof.ass realCProj s1 Mor.fst) (Protop.Proof.ass realCProj t1 Mor.fst))))
      (entailsSubst Mor.fst (entailsTrans (andElim1 C (cutU (dx1 *d dy1) q')) hQ'Lt)))
  let hFF2 : C2 ⊢ₜ ff := realCLtIrrefl (realCLtTrans hQ'2Lt hMulLt)
  let hCUFF : CU ⊢ₜ (rhsP ∘ Mor.fst) :=
    ffElimCtx (existsElimCtx hExU (entailsCong (Protop.Proof.refl C2) (Protop.Proof.sym (ffSubst Mor.fst)) hFF2)) _
  let hLeft : (C ∧ₜ cutL ((dx *d dy) ∘ Mor.fst) q0) ⊢ₜ (rhsP ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (cutLSubst Mor.fst (dx *d dy) q)) (andElim2 C (cutL ((dx *d dy) ∘ Mor.fst) q0))
  existsElimCtx hRd (orElimCtx hLoc hLeft hCUFF))
  (by dsimp only; exact existsElimCtx_extEq _ _)

private theorem cauchyToDedekindMulHelpers_isPure :
    cauchyToDedekindMulBwd.isPure = Bool.true ∧ cauchyToDedekindMulFwd.isPure = Bool.true := by
  have _ := @mulCutLToC_isPure; have _ := @mulCutUToC_isPure
  have _ := @realDMulL_cong_isPure; have _ := @realDMulU_cong_isPure
  have _ := @cauchyToDedekindL_cong_isPure; have _ := @realDRoundedLFwd_isPure; have _ := @realDLocated_isPure
  have _ := @realCLtTrans_isPure; have _ := @realCLtIrrefl_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUCong_isPure; have _ := @ffSubst_isPure
  have _ := @realCLtSubst_isPure; have _ := @realCLtCong_isPure
  have _ := realCProj_isPure; have _ := cauchySeq_isPure; have _ := realCOb_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCMul_isPure; have _ := realDMul_isPure; have _ := realCLtOp_isPure; have _ := realCOfRatMor_isPure
  exact ⟨by prove_pure, by prove_pure⟩

private def cauchyToDedekindMulUniv :
    Valid (forallₜ (Γ := ℝ_C ×ₜ ℝ_C) (X := ℚₜ)
      (cutL (cauchyToDedekind ∘ ((Mor.fst ∘ Mor.fst) *c (Mor.snd ∘ Mor.fst))) Mor.snd ⇔ₜ
       cutL ((cauchyToDedekind ∘ (Mor.fst ∘ Mor.fst)) *d (cauchyToDedekind ∘ (Mor.snd ∘ Mor.fst))) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let s : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.fst ∘ Mor.fst
  let t : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ CauchySeq := Mor.snd ∘ Mor.fst
  let q : ((CauchySeq ×ₜ CauchySeq) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let xs := realCProj ∘ s; let yt := realCProj ∘ t
  let dx := cauchyToDedekind ∘ xs; let dy := cauchyToDedekind ∘ yt
  let lhsP := cutL (cauchyToDedekind ∘ (xs *c yt)) q
  let rhsP := cutL (dx *d dy) q
  let body : Pred ((ℝ_C ×ₜ ℝ_C) ×ₜ ℚₜ) :=
    cutL (cauchyToDedekind ∘ ((Mor.fst ∘ Mor.fst) *c (Mor.snd ∘ Mor.fst))) Mor.snd ⇔ₜ
    cutL ((cauchyToDedekind ∘ (Mor.fst ∘ Mor.fst)) *d (cauchyToDedekind ∘ (Mor.snd ∘ Mor.fst))) Mor.snd
  let qm := realCProj ×ₘ realCProj
  let τ := qm ×ₘ (Mor.id (X := ℚₜ))
  let pQ : (Mor.snd ∘ τ) ≅ q := Proof.sndProdMap qm Mor.id ⟫ Protop.Proof.leftId q
  let pFst := Protop.Proof.ass Mor.fst Mor.fst τ ⟫ Proof.compCongR Mor.fst (Proof.fstProdMap qm Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst qm Mor.fst) ⟫ Proof.compCongL (Proof.fstProdMap realCProj realCProj) Mor.fst ⟫
    Protop.Proof.ass realCProj Mor.fst Mor.fst
  let pSnd := Protop.Proof.ass Mor.snd Mor.fst τ ⟫ Proof.compCongR Mor.snd (Proof.fstProdMap qm Mor.id) ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd qm Mor.fst) ⟫ Proof.compCongL (Proof.sndProdMap realCProj realCProj) Mor.fst ⟫
    Protop.Proof.ass realCProj Mor.snd Mor.fst
  let eqBody : (body ∘ τ) ≅ (lhsP ⇔ₜ rhsP) :=
    iffSubst τ _ _ ⟫ iffCong
      (cutLSubst τ _ _ ⟫ cutLCong (Protop.Proof.ass cauchyToDedekind _ τ ⟫ Proof.compCongR cauchyToDedekind
        (Protop.Proof.ass realCMul _ τ ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) τ ⟫
          Protop.Proof.pairCong pFst pSnd))) pQ)
      (cutLSubst τ _ _ ⟫ cutLCong (Protop.Proof.ass realDMul _ τ ⟫ Proof.compCongR realDMul
        (Protop.Proof.pairComp (cauchyToDedekind ∘ (Mor.fst ∘ Mor.fst)) (cauchyToDedekind ∘ (Mor.snd ∘ Mor.fst)) τ ⟫
          Protop.Proof.pairCong (Protop.Proof.ass cauchyToDedekind (Mor.fst ∘ Mor.fst) τ ⟫ Proof.compCongR cauchyToDedekind pFst)
            (Protop.Proof.ass cauchyToDedekind (Mor.snd ∘ Mor.fst) τ ⟫ Proof.compCongR cauchyToDedekind pSnd))) pQ)
  quotInd2 cauchyEquiv cauchyEquiv (forallₜ body)
    (validCong (Protop.Proof.sym (forallSubst qm body ⟫ forallCong eqBody))
      (forallIntroValid (iffIntroValid cauchyToDedekindMulFwd cauchyToDedekindMulBwd))))
  (by dsimp only; exact quotInd2_extEq _ _ _ _)

private theorem cauchyToDedekindMulUniv_isPure : cauchyToDedekindMulUniv.isPure = Bool.true := by
  have ⟨_, _⟩ := cauchyToDedekindMulHelpers_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @quotInd2_isPure
  have _ := cauchyEquiv_isPure; have _ := realCProj_isPure; have _ := cauchySeq_isPure; have _ := realCOb_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := cauchyToDedekind_isPure
  have _ := realCMul_isPure; have _ := realDMul_isPure
  prove_pure

def cauchyToDedekindMul {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ (x *c y)) ≅ ((cauchyToDedekind ∘ x) *d (cauchyToDedekind ∘ y)) :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let x1 := x ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ)
     let lhsCut := cutL ((cauchyToDedekind ∘ (x *c y)) ∘ Mor.fst) q
     let rhsCut := cutL (((cauchyToDedekind ∘ x) *d (cauchyToDedekind ∘ y)) ∘ Mor.fst) q
     let eqL : lhsCut ≅ cutL (cauchyToDedekind ∘ (x1 *c y1)) q :=
       cutLCong (Protop.Proof.ass cauchyToDedekind (x *c y) Mor.fst ⟫ Proof.compCongR cauchyToDedekind
         (Protop.Proof.ass realCMul (Mor.pair x y) Mor.fst ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp x y Mor.fst))) (Protop.Proof.refl q)
     let eqR : rhsCut ≅ cutL ((cauchyToDedekind ∘ x1) *d (cauchyToDedekind ∘ y1)) q :=
       cutLCong (Protop.Proof.ass realDMul (Mor.pair (cauchyToDedekind ∘ x) (cauchyToDedekind ∘ y)) Mor.fst ⟫
         Proof.compCongR realDMul (Protop.Proof.pairComp (cauchyToDedekind ∘ x) (cauchyToDedekind ∘ y) Mor.fst ⟫
           Protop.Proof.pairCong (Protop.Proof.ass cauchyToDedekind x Mor.fst) (Protop.Proof.ass cauchyToDedekind y Mor.fst))) (Protop.Proof.refl q)
     let σ := Mor.pair x1 y1
     let eqBody : ((cutL (cauchyToDedekind ∘ ((Mor.fst ∘ Mor.fst) *c (Mor.snd ∘ Mor.fst))) Mor.snd ⇔ₜ
         cutL ((cauchyToDedekind ∘ (Mor.fst ∘ Mor.fst)) *d (cauchyToDedekind ∘ (Mor.snd ∘ Mor.fst))) Mor.snd) ∘ Mor.pair σ q) ≅
         (cutL (cauchyToDedekind ∘ (x1 *c y1)) q ⇔ₜ cutL ((cauchyToDedekind ∘ x1) *d (cauchyToDedekind ∘ y1)) q) :=
       let pX := Protop.Proof.ass Mor.fst Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair1 x1 y1
       let pY := Protop.Proof.ass Mor.snd Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair2 x1 y1
       let pQ := Protop.Proof.pair2 σ q
       iffSubst (Mor.pair σ q) _ _ ⟫ iffCong
         (cutLSubst (Mor.pair σ q) _ _ ⟫ cutLCong (Protop.Proof.ass cauchyToDedekind _ _ ⟫ Proof.compCongR cauchyToDedekind
           (Protop.Proof.ass realCMul _ _ ⟫ Proof.compCongR realCMul (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) _ ⟫
             Protop.Proof.pairCong pX pY))) pQ)
         (cutLSubst (Mor.pair σ q) _ _ ⟫ cutLCong (Protop.Proof.ass realDMul _ _ ⟫ Proof.compCongR realDMul
           (Protop.Proof.pairComp _ _ _ ⟫ Protop.Proof.pairCong (Protop.Proof.ass cauchyToDedekind _ _ ⟫ Proof.compCongR cauchyToDedekind pX)
             (Protop.Proof.ass cauchyToDedekind _ _ ⟫ Proof.compCongR cauchyToDedekind pY))) pQ)
     let hInst := validCong eqBody (forallElimPair cauchyToDedekindMulUniv σ q)
     iffIntro
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqR) (iffValidFwd hInst (entailsCong (Protop.Proof.refl _) eqL (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqL) (iffValidBwd hInst (entailsCong (Protop.Proof.refl _) eqR (andElim2 _ _))))))))

theorem cauchyToDedekindMul_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (cauchyToDedekindMul x y).isPure = Bool.true := by
  have _ := cauchyToDedekindMulUniv_isPure; have _ := @realDExtL_isPure; have _ := @forallElimPair_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @proofOfEq_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCMul_isPure; have _ := realDMul_isPure
  have _ := realCOb_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

private def ratMinPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) : θ ⊢ₜ (ratZeroT <ᵣ ratMin a b) :=
  orElimCtx (entailsOfValid θ (ratLeTotality a b))
    (ratLtOfLtOfLe (entailsTrans (andElim1 θ (a ≤ᵣ b)) ha)
      (ratMinGlb (ratLeRefl (θ ∧ₜ (a ≤ᵣ b)) a) (andElim2 θ (a ≤ᵣ b))))
    (ratLtOfLtOfLe (entailsTrans (andElim1 θ (b ≤ᵣ a)) hb)
      (ratMinGlb (andElim2 θ (b ≤ᵣ a)) (ratLeRefl (θ ∧ₜ (b ≤ᵣ a)) b)))

private theorem ratMinPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratMinPos ha hb).isPure = Bool.true := by
  have _ := @ratLeTotality_isPure; have _ := @ratLtOfLtOfLe_isPure; have _ := @ratMinGlb_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratMin_isPure
  prove_pure

private def realDScaleNatEqMulZeroFwd :
    let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
    let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
    let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let q : Γ₀ ⟶ ℚₜ := Mor.snd
    (cutL (realDScaleNatT k y) q ∧ₜ ((k =ₜ natZeroT) ∧ₜ (q <ᵣ ratZeroT))) ⊢ₜ cutL (realDOfNat k *d y) q := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
  let Γ₁ := Γ₀ ×ₜ ℚₜ
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.snd
  let lhsP := cutL (realDScaleNatT k y) q
  let rhsP := cutL (realDOfNat k *d y) q
  let D : Pred Γ₀ := lhsP ∧ₜ ((k =ₜ natZeroT) ∧ₜ (q <ᵣ ratZeroT))
  let D1 : Pred Γ₁ := (D ∘ Mor.fst) ∧ₜ cutL (y ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ))
  let y1 := y ∘ Mor.fst (Y := ℚₜ)
  let hU1 : D1 ⊢ₜ existsₜ (cutU (y1 ∘ Mor.fst) Mor.snd) :=
    entailsTrans (andElim1 (D ∘ Mor.fst) _) (entailsCong (Protop.Proof.refl (D ∘ Mor.fst))
      (existsSubst Mor.fst _ ⟫ existsCong
        (cutUSubst (Mor.fst ×ₘ Mor.id) (y ∘ Mor.fst) Mor.snd ⟫ cutUCong (Protop.Proof.ass y Mor.fst _ ⟫ Proof.compCongR y (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))
          (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
      (entailsSubst Mor.fst (realDInhabitedU D y)))
  existsElimCtx (realDInhabitedL D y) (existsElimCtx hU1
    (let D2 : Pred Γ₂ := (D1 ∘ Mor.fst) ∧ₜ cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ))
     let b₁ : Γ₂ ⟶ ℚₜ := Mor.snd (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst
     let b₂ : Γ₂ ⟶ ℚₜ := Mor.snd (X := Γ₁) (Y := ℚₜ)
     let q2 := (q ∘ Mor.fst) ∘ Mor.fst; let k2 := (k ∘ Mor.fst) ∘ Mor.fst; let y2 := y1 ∘ Mor.fst
     let hD1 : D2 ⊢ₜ (D1 ∘ Mor.fst) := andElim1 (D1 ∘ Mor.fst) (cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ)))
     let hB1L : D2 ⊢ₜ cutL y2 b₁ :=
       entailsTrans hD1 (entailsCong (Protop.Proof.refl (D1 ∘ Mor.fst)) (cutLSubst Mor.fst (y ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ)))
         (entailsSubst Mor.fst (andElim2 (D ∘ Mor.fst) _)))
     let hB2U : D2 ⊢ₜ cutU y2 b₂ := andElim2 (D1 ∘ Mor.fst) (cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ)))
     let hD : D2 ⊢ₜ (D ∘ (Mor.fst ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl D2) (Protop.Proof.ass D Mor.fst Mor.fst)
         (entailsTrans hD1 (entailsSubst Mor.fst (andElim1 (D ∘ Mor.fst) _)))
     let hCond := entailsTrans hD (entailsCong (Protop.Proof.refl _) (andSubst (Mor.fst ∘ Mor.fst) (k =ₜ natZeroT) (q <ᵣ ratZeroT))
       (entailsSubst (Mor.fst ∘ Mor.fst) (andElim2 lhsP ((k =ₜ natZeroT) ∧ₜ (q <ᵣ ratZeroT)))))
     let hKEq0 : D2 ⊢ₜ (k2 =ₜ natZeroT) :=
       entailsCong (Protop.Proof.refl D2)
         (eqSubstMap (Mor.fst ∘ Mor.fst) k natZeroT ⟫
          eqCongTerm (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst)) (natZeroSubst (Mor.fst ∘ Mor.fst)))
         (andElim1Ctx hCond)
     let hQLt0 : D2 ⊢ₜ (q2 <ᵣ ratZeroT) :=
       entailsCong (Protop.Proof.refl D2)
         (ratLtSubst (Mor.fst ∘ Mor.fst) q ratZeroT ⟫
          ratLtCong (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) (ratZeroSubst (Mor.fst ∘ Mor.fst)))
         (andElim2Ctx hCond)
     let hNegQ : D2 ⊢ₜ (ratZeroT <ᵣ ratNegT q2) :=
       predCong (ratLtCong (ratPoly1 q2 (.add (.atom 0) (.neg (.atom 0))) .zero rfl) (ratAddZeroL_cong (ratNegT q2)))
         (ratAddLtMonoL hQLt0 (ratNegT q2))
     let M := (ratAbsT b₁ +ᵣ ratAbsT b₂) +ᵣ ratOneT
     let hB12NN : D2 ⊢ₜ (ratZeroT ≤ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) :=
       predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg D2 b₁) (ratAbsNonneg D2 b₂))
     let hB1M : D2 ⊢ₜ (ratAbsT b₁ ≤ᵣ M) :=
       let h12 := predCong (ratLeCong (ratAddZeroR_cong (ratAbsT b₁)) (Protop.Proof.refl _)) (ratAddLeMonoR (ratAbsT b₁) (ratAbsNonneg D2 b₂))
       ratLeTrans h12 (ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR _ (ratZeroLtOne D2))))
     let hB2M : D2 ⊢ₜ (ratAbsT b₂ ≤ᵣ M) :=
       let h12 := predCong (ratLeCong (ratAddZeroL_cong (ratAbsT b₂)) (Protop.Proof.refl _)) (ratAddLeMonoL (ratAbsNonneg D2 b₁) (ratAbsT b₂))
       ratLeTrans h12 (ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR _ (ratZeroLtOne D2))))
     let hMPos : D2 ⊢ₜ (ratZeroT <ᵣ M) :=
       ratLtOfLeOfLt hB12NN (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR _ (ratZeroLtOne D2)))
     let eps := ratHalf (ratNegT q2 *ᵣ ratInvTotalT M)
     let hEpsPos : D2 ⊢ₜ (ratZeroT <ᵣ eps) :=
       ratMulPos (ratMulPos hNegQ (ratInvPos hMPos)) (ratPow2InvPos D2 (natSucT natZeroT))
     let hKF0 : D2 ⊢ₜ (ratOfNat k2 =ₜ ratZeroT) :=
       eqTrans (eqCong ratOfNatMor hKEq0) (entailsOfValid D2 (eqOfProof ratOfNatZero_cong))
     let hNegEpsLt0 : D2 ⊢ₜ (ratNegT eps <ᵣ ratZeroT) :=
       predCong (ratLtCong (ratAddZeroL_cong (ratNegT eps)) (ratPoly1 eps (.add (.atom 0) (.neg (.atom 0))) .zero rfl))
         (ratAddLtMonoL hEpsPos (ratNegT eps))
     let hAL : D2 ⊢ₜ cutL (realDOfNat k2) (ratNegT eps) :=
       entailsCong (Protop.Proof.refl D2)
         (Protop.Proof.sym (cutLCong (Protop.Proof.ass realDOfRatMor ratOfNatMor k2) (Protop.Proof.refl (ratNegT eps)) ⟫
           realDOfRatL_cong (ratOfNat k2) (ratNegT eps)))
         (predEqCongR ratLtOp (ratNegT eps) (eqSymm hKF0) hNegEpsLt0)
     let hAU : D2 ⊢ₜ cutU (realDOfNat k2) eps :=
       entailsCong (Protop.Proof.refl D2)
         (Protop.Proof.sym (cutUCong (Protop.Proof.ass realDOfRatMor ratOfNatMor k2) (Protop.Proof.refl eps) ⟫
           realDOfRatU_cong (ratOfNat k2) eps))
         (predEqCongL ratLtOp (eqSymm hKF0) eps hEpsPos)
     let halfNQ := ratHalf (ratNegT q2)
     let hHalfNQPos : D2 ⊢ₜ (ratZeroT <ᵣ halfNQ) := ratMulPos hNegQ (ratPow2InvPos D2 (natSucT natZeroT))
     let mid := ratNegT halfNQ
     let hQ2LtMid : D2 ⊢ₜ (q2 <ᵣ mid) :=
       let hNegHalfLt0 : D2 ⊢ₜ (mid <ᵣ ratZeroT) :=
         predCong (ratLtCong (ratAddZeroL_cong mid) (ratPoly1 halfNQ (.add (.atom 0) (.neg (.atom 0))) .zero rfl))
           (ratAddLtMonoL hHalfNQPos mid)
       let eqL : (mid +ᵣ mid) ≅ q2 :=
         ratPoly1 halfNQ (.add (.neg (.atom 0)) (.neg (.atom 0))) (.neg (.add (.atom 0) (.atom 0))) rfl ⟫
         Proof.compCongR ratNeg (ratHalfAddSelf_cong (ratNegT q2)) ⟫ ratNegNeg_cong q2
       predCong (ratLtCong eqL (ratAddZeroL_cong mid)) (ratAddLtMonoL hNegHalfLt0 mid)
     let hDivM : D2 ⊢ₜ ((ratNegT q2 *ᵣ ratInvTotalT M) *ᵣ M =ₜ ratNegT q2) := ratDivMulSelf (ratNegT q2) hMPos
     let hEpsM : D2 ⊢ₜ ((eps *ᵣ M) =ₜ halfNQ) :=
       eqTrans (entailsOfValid D2 (eqOfProof (ratPoly4 (ratNegT q2) (ratInvTotalT M) (ratPow2InvT (natSucT natZeroT)) M
         (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
         (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 3)) (.atom 2)) rfl)))
         (eqBinCong ratMul hDivM (eqReflEntails D2 (ratPow2InvT (natSucT natZeroT))))
     let cornerMid (a b : Γ₂ ⟶ ℚₜ) (ha : D2 ⊢ₜ (ratAbsT a ≤ᵣ eps)) (hb : D2 ⊢ₜ (ratAbsT b ≤ᵣ M)) : D2 ⊢ₜ (mid ≤ᵣ (a *ᵣ b)) :=
       let hProdLe0 : D2 ⊢ₜ (ratAbsT (a *ᵣ b) ≤ᵣ (eps *ᵣ M)) :=
         predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong a b)) (Protop.Proof.refl _))
           (ratMulLeMono ha hb (ratAbsNonneg D2 b) (ratLeOfLt hEpsPos))
       let hProdLe : D2 ⊢ₜ (ratAbsT (a *ᵣ b) ≤ᵣ halfNQ) := predEqCongR ratLeOp (ratAbsT (a *ᵣ b)) hEpsM hProdLe0
       let hNegProd := iffValidFwd (ratNegLeIff (ratAbsT (a *ᵣ b)) halfNQ) hProdLe
       let hAbsNeg := predCong (ratLeCong (Protop.Proof.refl _) (ratNegNeg_cong (a *ᵣ b)))
         (iffValidFwd (ratNegLeIff (ratNegT (a *ᵣ b)) (ratAbsT (a *ᵣ b))) (andElim2Ctx (ratAbsBound D2 (a *ᵣ b))))
       ratLeTrans hNegProd hAbsNeg
     let hEpsBound := andIntro (ratLeRefl D2 eps) (ratLeOfLt (ratLtTrans hNegEpsLt0 hEpsPos))
     let hAbsEps : D2 ⊢ₜ (ratAbsT eps ≤ᵣ eps) := iffValidBwd (ratAbsLeIff eps eps) hEpsBound
     let hAbsNegEps : D2 ⊢ₜ (ratAbsT (ratNegT eps) ≤ᵣ eps) :=
       predCong (ratLeCong (Protop.Proof.sym (ratAbsNeg_cong eps)) (Protop.Proof.refl _)) hAbsEps
     let hMinGeMid := ratMinGlb
       (ratMinGlb (cornerMid (ratNegT eps) b₁ hAbsNegEps hB1M) (cornerMid (ratNegT eps) b₂ hAbsNegEps hB2M))
       (ratMinGlb (cornerMid eps b₁ hAbsEps hB1M) (cornerMid eps b₂ hAbsEps hB2M))
     let hCut := mulCutLBodyIntro hAL hAU hB1L hB2U (ratLtOfLtOfLe hQ2LtMid hMinGeMid)
     let eqOut : (rhsP ∘ Mor.fst) ∘ Mor.fst ≅ cutL (realDOfNat k2 *d y2) q2 :=
       Protop.Proof.ass rhsP Mor.fst Mor.fst ⟫ cutLSubst (Mor.fst ∘ Mor.fst) (realDOfNat k *d y) q ⟫ cutLCong
         (Protop.Proof.ass realDMul (Mor.pair (realDOfNat k) y) (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDMul
           (Protop.Proof.pairComp (realDOfNat k) y (Mor.fst ∘ Mor.fst) ⟫
             Protop.Proof.pairCong
               (Protop.Proof.ass realDOfNatMor k (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDOfNatMor (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst)))
               (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))))
         (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))
     entailsCong (Protop.Proof.refl D2) (Protop.Proof.sym (eqOut ⟫ realDMulL_cong (realDOfNat k2) y2 q2)) hCut)))
  (by dsimp only; exact existsElimCtx_extEq _ _)

private def realDScaleNatEqMulPosFwd :
    let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
    let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
    let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let q : Γ₀ ⟶ ℚₜ := Mor.snd
    (cutL (realDScaleNatT k y) q ∧ₜ ((natZeroT <ₙ k) ∧ₜ cutL y (q *ᵣ ratInvTotalT (ratOfNat k)))) ⊢ₜ cutL (realDOfNat k *d y) q := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
  let Γ₁ := Γ₀ ×ₜ ℚₜ
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.snd
  let lhsP := cutL (realDScaleNatT k y) q
  let rhsP := cutL (realDOfNat k *d y) q
  let D : Pred Γ₀ := lhsP ∧ₜ ((natZeroT <ₙ k) ∧ₜ cutL y (q *ᵣ ratInvTotalT (ratOfNat k)))
  let hRd := realDRoundedLFwd (andElim2Ctx (andElim2 lhsP ((natZeroT <ₙ k) ∧ₜ cutL y (q *ᵣ ratInvTotalT (ratOfNat k)))))
  let D1 : Pred Γ₁ := (D ∘ Mor.fst) ∧ₜ (((q *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst <ᵣ Mor.snd) ∧ₜ cutL (y ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ)))
  let y1 := y ∘ Mor.fst (Y := ℚₜ)
  let hU1 : D1 ⊢ₜ existsₜ (cutU (y1 ∘ Mor.fst) Mor.snd) :=
    entailsTrans (andElim1 (D ∘ Mor.fst) _) (entailsCong (Protop.Proof.refl (D ∘ Mor.fst))
      (existsSubst Mor.fst _ ⟫ existsCong
        (cutUSubst (Mor.fst ×ₘ Mor.id) (y ∘ Mor.fst) Mor.snd ⟫ cutUCong (Protop.Proof.ass y Mor.fst _ ⟫ Proof.compCongR y (Proof.fstProdMap Mor.fst Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))
          (Proof.sndProdMap Mor.fst Mor.id ⟫ Protop.Proof.leftId Mor.snd)))
      (entailsSubst Mor.fst (realDInhabitedU D y)))
  existsElimCtx hRd (existsElimCtx hU1
    (let D2 : Pred Γ₂ := (D1 ∘ Mor.fst) ∧ₜ cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ))
     let b₁ : Γ₂ ⟶ ℚₜ := Mor.snd (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst
     let b₂ : Γ₂ ⟶ ℚₜ := Mor.snd (X := Γ₁) (Y := ℚₜ)
     let q2 := (q ∘ Mor.fst) ∘ Mor.fst; let k2 := (k ∘ Mor.fst) ∘ Mor.fst; let y2 := y1 ∘ Mor.fst
     let hD1 : D2 ⊢ₜ (D1 ∘ Mor.fst) := andElim1 (D1 ∘ Mor.fst) (cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ)))
     let hPair := entailsTrans hD1 (entailsCong (Protop.Proof.refl _)
       (andSubst Mor.fst ((q *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst <ᵣ Mor.snd) (cutL (y ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ))))
       (entailsSubst Mor.fst (andElim2 (D ∘ Mor.fst) _)))
     let hB1L : D2 ⊢ₜ cutL y2 b₁ :=
       entailsCong (Protop.Proof.refl D2) (cutLSubst Mor.fst (y ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ))) (andElim2Ctx hPair)
     let hB2U : D2 ⊢ₜ cutU y2 b₂ := andElim2 (D1 ∘ Mor.fst) (cutU (y1 ∘ Mor.fst) (Mor.snd (X := Γ₁) (Y := ℚₜ)))
     let hD : D2 ⊢ₜ (D ∘ (Mor.fst ∘ Mor.fst)) :=
       entailsCong (Protop.Proof.refl D2) (Protop.Proof.ass D Mor.fst Mor.fst)
         (entailsTrans hD1 (entailsSubst Mor.fst (andElim1 (D ∘ Mor.fst) _)))
     let hKPos : D2 ⊢ₜ (natZeroT <ₙ k2) :=
       entailsTrans hD (entailsCong (Protop.Proof.refl _)
         (natLtSubst (Mor.fst ∘ Mor.fst) natZeroT k ⟫ natLtCong (natZeroSubst (Mor.fst ∘ Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst)))
         (entailsSubst (Mor.fst ∘ Mor.fst) (andElim1Ctx (andElim2 lhsP _))))
     let kf := ratOfNat k2
     let hKfPos : D2 ⊢ₜ (ratZeroT <ᵣ kf) := ratOfNatPosOfPos hKPos
     let pDivExpr : (((q *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst) ∘ Mor.fst) ≅ (q2 *ᵣ ratInvTotalT kf) :=
       Protop.Proof.ass (q *ᵣ ratInvTotalT (ratOfNat k)) Mor.fst Mor.fst ⟫
       binComp ratMul (Mor.fst ∘ Mor.fst) q (ratInvTotalT (ratOfNat k)) ⟫
       binCong ratMul (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))
         (Protop.Proof.ass ratInvTotal (ratOfNat k) (Mor.fst ∘ Mor.fst) ⟫
          Proof.compCongR ratInvTotal (Protop.Proof.ass ratOfNatMor k (Mor.fst ∘ Mor.fst) ⟫
            Proof.compCongR ratOfNatMor (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst))))
     let hDivLtB1 : D2 ⊢ₜ ((q2 *ᵣ ratInvTotalT kf) <ᵣ b₁) :=
       entailsCong (Protop.Proof.refl D2)
         (ratLtSubst Mor.fst ((q *ᵣ ratInvTotalT (ratOfNat k)) ∘ Mor.fst) (Mor.snd (X := Γ₀) (Y := ℚₜ)) ⟫
          ratLtCong pDivExpr (Protop.Proof.refl b₁))
         (andElim1Ctx hPair)
     let hQLtKfB1 : D2 ⊢ₜ (q2 <ᵣ (kf *ᵣ b₁)) :=
       predEqCongL ratLtOp (ratDivMulSelf q2 hKfPos) (kf *ᵣ b₁)
         (predCong (ratLtCong (Protop.Proof.refl _) (ratMulComm_cong b₁ kf)) (ratMulLtMonoR hDivLtB1 hKfPos))
     let gap := (kf *ᵣ b₁) -ᵣ q2
     let hGapPos : D2 ⊢ₜ (ratZeroT <ᵣ gap) := iffValidFwd (ratSubPosIff q2 (kf *ᵣ b₁)) hQLtKfB1
     let hGap := ratHalf gap
     let hHGapPos : D2 ⊢ₜ (ratZeroT <ᵣ hGap) := ratMulPos hGapPos (ratPow2InvPos D2 (natSucT natZeroT))
     let mid := q2 +ᵣ hGap
     let hQLtMid : D2 ⊢ₜ (q2 <ᵣ mid) :=
       predCong (ratLtCong (ratAddZeroR_cong q2) (Protop.Proof.refl _)) (ratAddLtMonoR q2 hHGapPos)
     let B := (ratAbsT b₁ +ᵣ ratAbsT b₂) +ᵣ ratOneT
     let hB12NN : D2 ⊢ₜ (ratZeroT ≤ᵣ (ratAbsT b₁ +ᵣ ratAbsT b₂)) :=
       predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl _)) (ratAddLeMono (ratAbsNonneg D2 b₁) (ratAbsNonneg D2 b₂))
     let hB1B : D2 ⊢ₜ (ratAbsT b₁ ≤ᵣ B) :=
       ratLeTrans (predCong (ratLeCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLeMonoR (ratAbsT b₁) (ratAbsNonneg D2 b₂)))
         (ratLeOfLt (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR _ (ratZeroLtOne D2))))
     let hBPos : D2 ⊢ₜ (ratZeroT <ᵣ B) :=
       ratLtOfLeOfLt hB12NN (predCong (ratLtCong (ratAddZeroR_cong _) (Protop.Proof.refl _)) (ratAddLtMonoR _ (ratZeroLtOne D2)))
     let hHKfPos : D2 ⊢ₜ (ratZeroT <ᵣ ratHalf kf) := ratMulPos hKfPos (ratPow2InvPos D2 (natSucT natZeroT))
     let hBoundPos : D2 ⊢ₜ (ratZeroT <ᵣ ratHalf (gap *ᵣ ratInvTotalT B)) :=
       ratMulPos (ratMulPos hGapPos (ratInvPos hBPos)) (ratPow2InvPos D2 (natSucT natZeroT))
     let eps := ratMin (ratHalf kf) (ratHalf (gap *ᵣ ratInvTotalT B))
     let hEpsPos := ratMinPos hHKfPos hBoundPos
     let hEpsMin := andElim1Ctx (ratMinSpec D2 (ratHalf kf) (ratHalf (gap *ᵣ ratInvTotalT B)))
     let hEpsLe1 := andElim1Ctx hEpsMin; let hEpsLe2 := andElim2Ctx hEpsMin
     let hNegEpsLt0 : D2 ⊢ₜ (ratNegT eps <ᵣ ratZeroT) :=
       predCong (ratLtCong (ratAddZeroL_cong (ratNegT eps)) (ratPoly1 eps (.add (.atom 0) (.neg (.atom 0))) .zero rfl))
         (ratAddLtMonoL hEpsPos (ratNegT eps))
     let hKfMLtKf : D2 ⊢ₜ ((kf -ᵣ eps) <ᵣ kf) :=
       predCong (ratLtCong (Protop.Proof.refl _) (ratAddZeroR_cong kf)) (ratAddLtMonoR kf hNegEpsLt0)
     let hKfLtKfP : D2 ⊢ₜ (kf <ᵣ (kf +ᵣ eps)) :=
       predCong (ratLtCong (ratAddZeroR_cong kf) (Protop.Proof.refl _)) (ratAddLtMonoR kf hEpsPos)
     let hAL : D2 ⊢ₜ cutL (realDOfNat k2) (kf -ᵣ eps) :=
       entailsCong (Protop.Proof.refl D2)
         (Protop.Proof.sym (cutLCong (Protop.Proof.ass realDOfRatMor ratOfNatMor k2) (Protop.Proof.refl (kf -ᵣ eps)) ⟫
           realDOfRatL_cong kf (kf -ᵣ eps))) hKfMLtKf
     let hAU : D2 ⊢ₜ cutU (realDOfNat k2) (kf +ᵣ eps) :=
       entailsCong (Protop.Proof.refl D2)
         (Protop.Proof.sym (cutUCong (Protop.Proof.ass realDOfRatMor ratOfNatMor k2) (Protop.Proof.refl (kf +ᵣ eps)) ⟫
           realDOfRatU_cong kf (kf +ᵣ eps))) hKfLtKfP
     let hHalfLeKfM : D2 ⊢ₜ (ratHalf kf ≤ᵣ (kf -ᵣ eps)) :=
       predCong (ratLeCong (binCong ratAdd (Protop.Proof.sym (ratHalfAddSelf_cong kf)) (Protop.Proof.refl _) ⟫
         ratPoly1 (ratHalf kf) (.sub (.add (.atom 0) (.atom 0)) (.atom 0)) (.atom 0) rfl) (Protop.Proof.refl (kf -ᵣ eps)))
         (ratAddLeMonoR kf (iffValidFwd (ratNegLeIff eps (ratHalf kf)) hEpsLe1))
     let hKfMPos : D2 ⊢ₜ (ratZeroT <ᵣ (kf -ᵣ eps)) := ratLtOfLtOfLe hHKfPos hHalfLeKfM
     let hKfPPos : D2 ⊢ₜ (ratZeroT <ᵣ (kf +ᵣ eps)) := ratLtTrans hKfMPos (ratLtTrans hKfMLtKf hKfLtKfP)
     let hB1LeB2 := ratLeOfLt (realDOrdered hB1L hB2U)
     let hDivGapB : D2 ⊢ₜ ((gap *ᵣ ratInvTotalT B) *ᵣ B =ₜ gap) := ratDivMulSelf gap hBPos
     let hBoundB : D2 ⊢ₜ ((ratHalf (gap *ᵣ ratInvTotalT B) *ᵣ B) =ₜ hGap) :=
       eqTrans (entailsOfValid D2 (eqOfProof (ratPoly4 gap (ratInvTotalT B) (ratPow2InvT (natSucT natZeroT)) B
         (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.atom 3))
         (.mul (.mul (.mul (.atom 0) (.atom 1)) (.atom 3)) (.atom 2)) rfl)))
         (eqBinCong ratMul hDivGapB (eqReflEntails D2 (ratPow2InvT (natSucT natZeroT))))
     let checkA (a : Γ₂ ⟶ ℚₜ) (haPos : D2 ⊢ₜ (ratZeroT <ᵣ a))
         (hDiffLe : D2 ⊢ₜ (ratAbsT (a -ᵣ kf) ≤ᵣ eps)) : D2 ⊢ₜ ((mid ≤ᵣ (a *ᵣ b₁)) ∧ₜ (mid ≤ᵣ (a *ᵣ b₂))) :=
       let hLeBd := ratLeTrans hDiffLe hEpsLe2
       let hProdLe0 : D2 ⊢ₜ (ratAbsT ((a -ᵣ kf) *ᵣ b₁) ≤ᵣ (ratHalf (gap *ᵣ ratInvTotalT B) *ᵣ B)) :=
         predCong (ratLeCong (Protop.Proof.sym (ratAbsMul_cong (a -ᵣ kf) b₁)) (Protop.Proof.refl _))
           (ratMulLeMono hLeBd hB1B (ratAbsNonneg D2 b₁) (ratLeOfLt hBoundPos))
       let hProdLe : D2 ⊢ₜ (ratAbsT ((a -ᵣ kf) *ᵣ b₁) ≤ᵣ hGap) := predEqCongR ratLeOp _ hBoundB hProdLe0
       let hNegProd0 := iffValidFwd (ratNegLeIff (ratAbsT ((a -ᵣ kf) *ᵣ b₁)) hGap) hProdLe
       let hAbsNeg := predCong (ratLeCong (Protop.Proof.refl _) (ratNegNeg_cong ((a -ᵣ kf) *ᵣ b₁)))
         (iffValidFwd (ratNegLeIff (ratNegT ((a -ᵣ kf) *ᵣ b₁)) (ratAbsT ((a -ᵣ kf) *ᵣ b₁)))
           (andElim2Ctx (ratAbsBound D2 ((a -ᵣ kf) *ᵣ b₁))))
       let hNegProd := ratLeTrans hNegProd0 hAbsNeg
       let hAdd := ratAddLeMonoR (kf *ᵣ b₁) hNegProd
       let eqL : ((kf *ᵣ b₁) +ᵣ ratNegT hGap) ≅ mid :=
         binCong ratAdd
           (ratPoly2 (kf *ᵣ b₁) q2 (.atom 0) (.add (.atom 1) (.sub (.atom 0) (.atom 1))) rfl ⟫
            binCong ratAdd (Protop.Proof.refl q2) (Protop.Proof.sym (ratHalfAddSelf_cong gap)))
           (Protop.Proof.refl (ratNegT hGap)) ⟫
         ratPoly2 q2 hGap (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl
       let eqR : ((kf *ᵣ b₁) +ᵣ ((a -ᵣ kf) *ᵣ b₁)) ≅ (a *ᵣ b₁) :=
         ratPoly3 kf b₁ a (.add (.mul (.atom 0) (.atom 1)) (.mul (.sub (.atom 2) (.atom 0)) (.atom 1))) (.mul (.atom 2) (.atom 1)) rfl
       let h1 : D2 ⊢ₜ (mid ≤ᵣ (a *ᵣ b₁)) := predCong (ratLeCong eqL eqR) hAdd
       let h2 : D2 ⊢ₜ (mid ≤ᵣ (a *ᵣ b₂)) := ratLeTrans h1 (ratMulLeMonoL a (ratLeOfLt haPos) hB1LeB2)
       andIntro h1 h2
     let hEpsBound := andIntro (ratLeRefl D2 eps) (ratLeOfLt (ratLtTrans hNegEpsLt0 hEpsPos))
     let hAbsNegDiff : D2 ⊢ₜ (ratAbsT ((kf -ᵣ eps) -ᵣ kf) ≤ᵣ eps) :=
       predCong (ratLeCong (Protop.Proof.sym (ratAbsNeg_cong eps) ⟫
         Proof.compCongR ratAbs (ratPoly2 kf eps (.neg (.atom 1)) (.sub (.sub (.atom 0) (.atom 1)) (.atom 0)) rfl)) (Protop.Proof.refl eps))
         (iffValidBwd (ratAbsLeIff eps eps) hEpsBound)
     let hAbsPosDiff : D2 ⊢ₜ (ratAbsT ((kf +ᵣ eps) -ᵣ kf) ≤ᵣ eps) :=
       predCong (ratLeCong (Proof.compCongR ratAbs (ratPoly2 kf eps (.atom 1) (.sub (.add (.atom 0) (.atom 1)) (.atom 0)) rfl)) (Protop.Proof.refl eps))
         (iffValidBwd (ratAbsLeIff eps eps) hEpsBound)
     let c1 := checkA (kf -ᵣ eps) hKfMPos hAbsNegDiff
     let c2 := checkA (kf +ᵣ eps) hKfPPos hAbsPosDiff
     let hMinGeMid := ratMinGlb (ratMinGlb (andElim1Ctx c1) (andElim2Ctx c1)) (ratMinGlb (andElim1Ctx c2) (andElim2Ctx c2))
     let hCut := mulCutLBodyIntro hAL hAU hB1L hB2U (ratLtOfLtOfLe hQLtMid hMinGeMid)
     let eqOut : (rhsP ∘ Mor.fst) ∘ Mor.fst ≅ cutL (realDOfNat k2 *d y2) q2 :=
       Protop.Proof.ass rhsP Mor.fst Mor.fst ⟫ cutLSubst (Mor.fst ∘ Mor.fst) (realDOfNat k *d y) q ⟫ cutLCong
         (Protop.Proof.ass realDMul (Mor.pair (realDOfNat k) y) (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDMul
           (Protop.Proof.pairComp (realDOfNat k) y (Mor.fst ∘ Mor.fst) ⟫
             Protop.Proof.pairCong
               (Protop.Proof.ass realDOfNatMor k (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDOfNatMor (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst)))
               (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))))
         (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst))
     entailsCong (Protop.Proof.refl D2) (Protop.Proof.sym (eqOut ⟫ realDMulL_cong (realDOfNat k2) y2 q2)) hCut)))
  (by dsimp only; exact existsElimCtx_extEq _ _)

private def realDScaleNatEqMulBwd :
    let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
    let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
    let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
    let q : Γ₀ ⟶ ℚₜ := Mor.snd
    cutL (realDOfNat k *d y) q ⊢ₜ cutL (realDScaleNatT k y) q := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := (Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ
  let ΓQ := Γ₀ ×ₜ Q4
  let ΓS := ΓQ ×ₜ Ob.nat
  let k : Γ₀ ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let y : Γ₀ ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.snd
  let lhsP := cutL (realDScaleNatT k y) q
  let rhsP := cutL (realDOfNat k *d y) q
  let hEx := entailsCong (Protop.Proof.refl rhsP) (realDMulL_cong (realDOfNat k) y q) (entailsRefl rhsP)
  let C : Pred ΓQ := (rhsP ∘ Mor.fst) ∧ₜ mulCutLBody (realDOfNat k) y q
  let hBodyConj := andElim2 (rhsP ∘ Mor.fst) (mulCutLBody (realDOfNat k) y q)
  let m1 := andElim2Ctx hBodyConj; let m2 := andElim2Ctx m1
  let m3 := andElim2Ctx m2; let m4 := andElim2Ctx m3
  let k1 := k ∘ Mor.fst (Y := Q4); let y1 := y ∘ Mor.fst (Y := Q4); let q1 := q ∘ Mor.fst (Y := Q4)
  let hA1 : C ⊢ₜ (q4A1 <ᵣ ratOfNat k1) :=
    entailsCong (Protop.Proof.refl C)
      (cutLCong (Protop.Proof.ass realDOfNatMor k Mor.fst ⟫ Protop.Proof.ass realDOfRatMor ratOfNatMor k1) (Protop.Proof.refl q4A1) ⟫
        realDOfRatL_cong (ratOfNat k1) q4A1) (andElim1Ctx hBodyConj)
  let hA2 : C ⊢ₜ (ratOfNat k1 <ᵣ q4A2) :=
    entailsCong (Protop.Proof.refl C)
      (cutUCong (Protop.Proof.ass realDOfNatMor k Mor.fst ⟫ Protop.Proof.ass realDOfRatMor ratOfNatMor k1) (Protop.Proof.refl q4A2) ⟫
        realDOfRatU_cong (ratOfNat k1) q4A2) (andElim1Ctx m1)
  let hB1L := andElim1Ctx m2
  let hB2U := andElim1Ctx m3
  let hQMin := m4
  let hB1LtB2 := realDOrdered hB1L hB2U
  let hCorner := andElim1Ctx (ratCornerBounds (ratLeOfLt hA1) (ratLeOfLt hA2) (ratLeRefl C q4B1) (ratLeOfLt hB1LtB2))
  let hQLtKB1 : C ⊢ₜ (q1 <ᵣ (ratOfNat k1 *ᵣ q4B1)) := ratLtOfLtOfLe hQMin hCorner
  let tg : Pred ΓQ := lhsP ∘ Mor.fst
  let eqTg : tg ≅ (((k1 =ₜ natZeroT) ∧ₜ (q1 <ᵣ ratZeroT)) ∨ₜ ((natZeroT <ₙ k1) ∧ₜ cutL y1 (q1 *ᵣ ratInvTotalT (ratOfNat k1)))) :=
    cutLSubst Mor.fst (realDScaleNatT k y) q ⟫
    cutLCong (Protop.Proof.ass realDScaleNat (Mor.pair k y) Mor.fst ⟫ Proof.compCongR realDScaleNat (Protop.Proof.pairComp k y Mor.fst)) (Protop.Proof.refl q1) ⟫
    realDScaleNatL_cong k1 y1 q1
  let h0 : (C ∧ₜ (k1 =ₜ natZeroT)) ⊢ₜ tg :=
    let C0 := C ∧ₜ (k1 =ₜ natZeroT)
    let hKF0 : C0 ⊢ₜ (ratOfNat k1 =ₜ ratZeroT) :=
      eqTrans (eqCong ratOfNatMor (andElim2 C (k1 =ₜ natZeroT))) (entailsOfValid C0 (eqOfProof ratOfNatZero_cong))
    let hProd0 : C0 ⊢ₜ ((ratOfNat k1 *ᵣ q4B1) =ₜ ratZeroT) :=
      eqTrans (eqBinCong ratMul hKF0 (eqReflEntails C0 q4B1)) (entailsOfValid C0 (eqOfProof (ratMulZeroL_cong q4B1)))
    let hQLt0 := predEqCongR ratLtOp q1 hProd0 (entailsTrans (andElim1 C (k1 =ₜ natZeroT)) hQLtKB1)
    entailsCong (Protop.Proof.refl C0) (Protop.Proof.sym eqTg) (orIntro1Ctx (andIntro (andElim2 C (k1 =ₜ natZeroT)) hQLt0))
  let hS : ((C ∘ Mor.fst) ∧ₜ (k1 ∘ Mor.fst =ₜ natSucT Mor.snd)) ⊢ₜ (tg ∘ Mor.fst) :=
    let CS : Pred ΓS := (C ∘ Mor.fst) ∧ₜ (k1 ∘ Mor.fst =ₜ natSucT Mor.snd)
    let k2 := k1 ∘ Mor.fst; let y2 := y1 ∘ Mor.fst; let q2 := q1 ∘ Mor.fst
    let b₁₂ : ΓS ⟶ ℚₜ := (q4B1 : ΓQ ⟶ ℚₜ) ∘ Mor.fst
    let hKPos : CS ⊢ₜ (natZeroT <ₙ k2) := natZeroLtOfEqSuc (andElim2 (C ∘ Mor.fst) (k1 ∘ Mor.fst =ₜ natSucT Mor.snd))
    let hKfPos : CS ⊢ₜ (ratZeroT <ᵣ ratOfNat k2) := ratOfNatPosOfPos hKPos
    let hQLtKB2 : CS ⊢ₜ (q2 <ᵣ (b₁₂ *ᵣ ratOfNat k2)) :=
      entailsTrans (andElim1 (C ∘ Mor.fst) _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst))
        (ratLtSubst Mor.fst q1 (ratOfNat k1 *ᵣ q4B1) ⟫ ratLtCong (Protop.Proof.refl q2)
          (binComp ratMul Mor.fst _ _ ⟫ binCong ratMul (Protop.Proof.ass ratOfNatMor k1 Mor.fst) (Protop.Proof.refl b₁₂) ⟫
            ratMulComm_cong (ratOfNat k2) b₁₂)) (entailsSubst Mor.fst hQLtKB1))
    let hDivLt : CS ⊢ₜ ((q2 *ᵣ ratInvTotalT (ratOfNat k2)) <ᵣ b₁₂) :=
      predEqCongR ratLtOp (q2 *ᵣ ratInvTotalT (ratOfNat k2)) (ratMulDivSelf b₁₂ hKfPos)
        (ratMulLtMonoR hQLtKB2 (ratInvPos hKfPos))
    let hB1L2 : CS ⊢ₜ cutL y2 b₁₂ :=
      entailsTrans (andElim1 (C ∘ Mor.fst) _) (entailsCong (Protop.Proof.refl (C ∘ Mor.fst)) (cutLSubst Mor.fst y1 q4B1) (entailsSubst Mor.fst hB1L))
    let hCutDiv : CS ⊢ₜ cutL y2 (q2 *ᵣ ratInvTotalT (ratOfNat k2)) := realDDownL (ratLeOfLt hDivLt) hB1L2
    let eqSubS : (tg ∘ Mor.fst) ≅ (((k2 =ₜ natZeroT) ∧ₜ (q2 <ᵣ ratZeroT)) ∨ₜ ((natZeroT <ₙ k2) ∧ₜ cutL y2 (q2 *ᵣ ratInvTotalT (ratOfNat k2)))) :=
      Protop.Proof.ass lhsP Mor.fst Mor.fst ⟫ cutLSubst (Mor.fst ∘ Mor.fst) (realDScaleNatT k y) q ⟫
      cutLCong
        (Protop.Proof.ass realDScaleNat (Mor.pair k y) (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDScaleNat
          (Protop.Proof.pairComp k y (Mor.fst ∘ Mor.fst) ⟫
            Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass k Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass y Mor.fst Mor.fst))))
        (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) ⟫
      realDScaleNatL_cong k2 y2 q2
    entailsCong (Protop.Proof.refl CS) (Protop.Proof.sym eqSubS) (orIntro2Ctx (andIntro hKPos hCutDiv))
  existsElimCtx hEx (natCaseAt k1 h0 hS))
  (by dsimp only; exact existsElimCtx_extEq _ _)

private theorem realDScaleNatEqMulHelpers_isPure :
    realDScaleNatEqMulZeroFwd.isPure = Bool.true ∧
    realDScaleNatEqMulPosFwd.isPure = Bool.true ∧
    realDScaleNatEqMulBwd.isPure = Bool.true := by
  have ⟨_, _, hNatPosOfSuc, _⟩ := scaleNatHelpers_isPure
  have _ := @realDScaleNatL_cong_isPure; have _ := @realDMulL_cong_isPure
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure; have _ := @realDRoundedLFwd_isPure
  have _ := @realDOrdered_isPure; have _ := @realDDownL_isPure; have _ := @natCaseAt_isPure
  have ⟨_, _, _, _, _⟩ := @mulCutHelpers_isPure; have _ := @ratCornerBounds_isPure; have _ := @ratOfNatZero_cong_isPure
  have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure; have _ := @ratMinGlb_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratMulPos_isPure; have _ := @ratInvPos_isPure
  have _ := @ratDivMulSelf_isPure; have _ := @ratMulDivSelf_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratSubPosIff_isPure
  have _ := @ratNegLeIff_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @ratHalf_isPure; have _ := @ratAbsNeg_cong_isPure; have _ := @ratAbsMul_cong_isPure
  have _ := @ratAbsLeIff_isPure; have _ := @ratAbsBound_isPure; have _ := @ratAbsNonneg_isPure
  have _ := @rNegNeg_cong_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @ratAddLeMono_isPure; have _ := @ratMulLtMonoR_isPure
  have _ := @ratMulLeMonoL_isPure; have _ := @ratMulLeMono_isPure
  have _ := @ratLeOfLt_isPure; have _ := @ratLeRefl_isPure; have _ := @ratLeTrans_isPure
  have _ := @ratLtTrans_isPure; have _ := @ratLtOfLtOfLe_isPure
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure; have _ := @predCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @natZeroSubst_isPure; have _ := @natLtSubst_isPure; have _ := @natLtCong_isPure; have _ := @ratZeroSubst_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := realDScaleNat_isPure; have _ := realDMul_isPure; have _ := realDOfNatMor_isPure; have _ := realDOfRatMor_isPure
  have _ := ratOfNatMor_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure; have _ := ratAbs_isPure
  have _ := ratInvTotal_isPure; have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

private def realDScaleNatEqMulUniv :
    Valid (forallₜ (Γ := Ob.nat ×ₜ ℝ_D) (X := ℚₜ)
      (cutL (realDScaleNatT (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) Mor.snd ⇔ₜ
       cutL (realDOfNat (Mor.fst ∘ Mor.fst) *d (Mor.snd ∘ Mor.fst)) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let k : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ Ob.nat := Mor.fst ∘ Mor.fst
  let y : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℝ_D := Mor.snd ∘ Mor.fst
  let q : ((Ob.nat ×ₜ ℝ_D) ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
  let lhsP := cutL (realDScaleNatT k y) q
  let hL := entailsCong (Protop.Proof.refl lhsP) (realDScaleNatL_cong k y q) (entailsRefl lhsP)
  let hFwd := orElimCtx hL realDScaleNatEqMulZeroFwd realDScaleNatEqMulPosFwd
  forallIntroValid (iffIntroValid hFwd realDScaleNatEqMulBwd))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem realDScaleNatEqMulUniv_isPure : realDScaleNatEqMulUniv.isPure = Bool.true := by
  have ⟨_, _, _⟩ := realDScaleNatEqMulHelpers_isPure
  have _ := @realDScaleNatL_cong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := realDScaleNat_isPure; have _ := realDMul_isPure; have _ := realDOfNatMor_isPure
  have _ := ratLtOp_isPure; have _ := ratMul_isPure; have _ := ratInvTotal_isPure
  have _ := ratOfNatMor_isPure; have _ := ratZeroUniv_isPure
  prove_pure

def realDScaleNatEqMul {Γ : Ob} (k : Γ ⟶ Ob.nat) (y : Γ ⟶ ℝ_D) :
    realDScaleNatT k y ≅ (realDOfNat k *d y) :=
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let k1 := k ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ)
     let eqL := cutLCong (Protop.Proof.ass realDScaleNat (Mor.pair k y) Mor.fst ⟫ Proof.compCongR realDScaleNat (Protop.Proof.pairComp k y Mor.fst)) (Protop.Proof.refl q)
     let eqR := cutLCong (Protop.Proof.ass realDMul (Mor.pair (realDOfNat k) y) Mor.fst ⟫ Proof.compCongR realDMul
       (Protop.Proof.pairComp (realDOfNat k) y Mor.fst ⟫ Protop.Proof.pairCong (Protop.Proof.ass realDOfNatMor k Mor.fst) (Protop.Proof.refl y1))) (Protop.Proof.refl q)
     let σ := Mor.pair k1 y1
     let eqBody : ((cutL (realDScaleNatT (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) Mor.snd ⇔ₜ
         cutL (realDOfNat (Mor.fst ∘ Mor.fst) *d (Mor.snd ∘ Mor.fst)) Mor.snd) ∘ Mor.pair σ q) ≅
         (cutL (realDScaleNatT k1 y1) q ⇔ₜ cutL (realDOfNat k1 *d y1) q) :=
       let pK := Protop.Proof.ass Mor.fst Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair1 k1 y1
       let pY := Protop.Proof.ass Mor.snd Mor.fst (Mor.pair σ q) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 σ q) ⟫ Protop.Proof.pair2 k1 y1
       let pQ := Protop.Proof.pair2 σ q
       iffSubst (Mor.pair σ q) _ _ ⟫ iffCong
         (cutLSubst (Mor.pair σ q) _ _ ⟫ cutLCong (Protop.Proof.ass realDScaleNat _ _ ⟫ Proof.compCongR realDScaleNat
           (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) _ ⟫ Protop.Proof.pairCong pK pY)) pQ)
         (cutLSubst (Mor.pair σ q) _ _ ⟫ cutLCong (Protop.Proof.ass realDMul _ _ ⟫ Proof.compCongR realDMul
           (Protop.Proof.pairComp _ _ _ ⟫ Protop.Proof.pairCong (Protop.Proof.ass realDOfNatMor _ _ ⟫ Proof.compCongR realDOfNatMor pK) pY)) pQ)
     let hInst := validCong eqBody (forallElimPair realDScaleNatEqMulUniv σ q)
     iffIntro
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqR) (iffValidFwd hInst (entailsCong (Protop.Proof.refl _) eqL (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqL) (iffValidBwd hInst (entailsCong (Protop.Proof.refl _) eqR (andElim2 _ _))))))))

theorem realDScaleNatEqMul_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {y : Γ ⟶ ℝ_D}
    (hk : k.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (realDScaleNatEqMul k y).isPure = Bool.true := by
  have _ := realDScaleNatEqMulUniv_isPure; have _ := @realDExtL_isPure; have _ := @forallElimPair_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @proofOfEq_isPure
  have _ := realDScaleNat_isPure; have _ := realDMul_isPure; have _ := realDOfNatMor_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  prove_pure

def cauchyToDedekindScaleNat {Γ : Ob} (k : Γ ⟶ Ob.nat) (x : Γ ⟶ ℝ_C) :
    (cauchyToDedekind ∘ realCScaleNatT k x) ≅ realDScaleNatT k (cauchyToDedekind ∘ x) :=
  Proof.compCongR cauchyToDedekind (realCScaleNatEqMul k x) ⟫
  cauchyToDedekindMul (realCOfNat k) x ⟫
  Proof.compCongR realDMul (Protop.Proof.pairCong (cauchyToDedekindOfNat k) (Protop.Proof.refl (cauchyToDedekind ∘ x))) ⟫
  Protop.Proof.sym (realDScaleNatEqMul k (cauchyToDedekind ∘ x))

theorem cauchyToDedekindScaleNat_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} {x : Γ ⟶ ℝ_C}
    (hk : k.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (cauchyToDedekindScaleNat k x).isPure = Bool.true := by
  have _ := @realCScaleNatEqMul_isPure; have _ := @cauchyToDedekindMul_isPure
  have _ := @cauchyToDedekindOfNat_isPure; have _ := @realDScaleNatEqMul_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCScaleNat_isPure; have _ := realCOfNatMor_isPure; have _ := realCMul_isPure
  have _ := realDScaleNat_isPure; have _ := realDOfNatMor_isPure; have _ := realDMul_isPure
  prove_pure

private def realDAddComm_cong {Γ : Ob} (a b : Γ ⟶ ℝ_D) : (a +d b) ≅ (b +d a) :=
  let flip {θ : Pred (Γ ×ₜ ℚₜ)} (X Y : (Γ ×ₜ ℚₜ) ⟶ ℝ_D) (q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ)
      (h : θ ⊢ₜ existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody X Y q)) :
      θ ⊢ₜ existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody Y X q) :=
    let C := (θ ∘ Mor.fst) ∧ₜ addCutLBody X Y q
    let hBody := andElim2 (θ ∘ Mor.fst) (addCutLBody X Y q)
    let a0 : ((Γ ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.fst ∘ Mor.snd
    let b0 : ((Γ ×ₜ ℚₜ) ×ₜ (ℚₜ ×ₜ ℚₜ)) ⟶ ℚₜ := Mor.snd ∘ Mor.snd
    let h1 := andElim1Ctx hBody
    let h23 := andElim2Ctx hBody
    let h2 := andElim1Ctx h23
    let hLt := predCong (ratLtCong (Protop.Proof.refl _) (ratAddComm_cong a0 b0)) (andElim2Ctx h23)
    let hExSub : C ⊢ₜ existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody (Y ∘ Mor.fst) (X ∘ Mor.fst) (q ∘ Mor.fst)) :=
      addCutLBodyIntro h2 h1 hLt
    let m := Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ) ×ₘ (Mor.id (X := ℚₜ ×ₜ ℚₜ))
    let eqFst := Proof.fstProdMap (Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.id (X := ℚₜ ×ₜ ℚₜ))
    let eqSnd := Proof.sndProdMap (Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ)) (Mor.id (X := ℚₜ ×ₜ ℚₜ)) ⟫ Protop.Proof.leftId Mor.snd
    let eqY := Protop.Proof.ass Y Mor.fst m ⟫ Proof.compCongR Y eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass Y Mor.fst Mor.fst)
    let eqX := Protop.Proof.ass X Mor.fst m ⟫ Proof.compCongR X eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass X Mor.fst Mor.fst)
    let eqQ := Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q eqFst ⟫ Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
    let eqA := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst eqSnd
    let eqB := Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd eqSnd
    let eqEx : (existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody Y X q) ∘ Mor.fst) ≅
        existsₜ (X := ℚₜ ×ₜ ℚₜ) (addCutLBody (Y ∘ Mor.fst) (X ∘ Mor.fst) (q ∘ Mor.fst)) :=
      existsSubst (Mor.fst (X := Γ ×ₜ ℚₜ) (Y := ℚₜ ×ₜ ℚₜ)) (addCutLBody Y X q) ⟫ existsCong
        (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqY eqA)
          (andSubst m _ _ ⟫ andCong (cutLSubst m _ _ ⟫ cutLCong eqX eqB)
            (ratLtSubst m _ _ ⟫ ratLtCong eqQ (binComp ratAdd m _ _ ⟫ binCong ratAdd eqA eqB))))
    existsElimCtx h (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx) hExSub)
  proofOfEq (validOfTtEntails (realDExtL (forallIntro (θ := tt)
    (let q : (Γ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
     let a1 := a ∘ Mor.fst (Y := ℚₜ); let b1 := b ∘ Mor.fst (Y := ℚₜ)
     let eqL := cutLCong (Protop.Proof.ass realDAdd (Mor.pair a b) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp a b Mor.fst)) (Protop.Proof.refl q) ⟫ realDAddL_cong a1 b1 q
     let eqR := cutLCong (Protop.Proof.ass realDAdd (Mor.pair b a) Mor.fst ⟫ Proof.compCongR realDAdd (Protop.Proof.pairComp b a Mor.fst)) (Protop.Proof.refl q) ⟫ realDAddL_cong b1 a1 q
     let c1 := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ cutL ((a +d b) ∘ Mor.fst) q
     let c2 := (tt (Γ := Γ) ∘ Mor.fst) ∧ₜ cutL ((b +d a) ∘ Mor.fst) q
     iffIntro
       (entailsCong (Protop.Proof.refl c1) (Protop.Proof.sym eqR)
         (flip a1 b1 q (entailsCong (Protop.Proof.refl c1) eqL (andElim2 _ _))))
       (entailsCong (Protop.Proof.refl c2) (Protop.Proof.sym eqL)
         (flip b1 a1 q (entailsCong (Protop.Proof.refl c2) eqR (andElim2 _ _))))))))

private theorem realDAddComm_cong_isPure {Γ : Ob} {a b : Γ ⟶ ℝ_D}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (realDAddComm_cong a b).isPure = Bool.true := by
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := @realDExtL_isPure; have _ := @realDAddL_cong_isPure; have _ := @addCutLBodyIntro_isPure
  have _ := @rAddComm_cong_isPure; have _ := ratRingOps_isPure; have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @predCong_isPure; have _ := @proofOfEq_isPure
  have _ := realDAdd_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := ratLtOp_isPure; have _ := ratAdd_isPure
  prove_pure

def cauchyToDedekindDistLe {Γ : Ob} (x y : Γ ⟶ ℝ_C) (ε : Γ ⟶ ℚₜ) :
    Valid (realDDistLe (cauchyToDedekind ∘ x) (cauchyToDedekind ∘ y) ε ⇔ₜ realCDistLe x y ε) :=
  let X := cauchyToDedekind ∘ x; let Y := cauchyToDedekind ∘ y
  let eD := realDOfRat ε; let eC := realCOfRat ε
  let eq1' : (X ≤d (Y +d eD)) ≅ (cauchyToDedekind ∘ x ≤d (cauchyToDedekind ∘ (y +c eC))) :=
    realDLeCong (Protop.Proof.refl X)
      (Proof.compCongR realDAdd (Protop.Proof.pairCong (Protop.Proof.refl Y) (Protop.Proof.sym (cauchyToDedekindOfRat ε))) ⟫
       Protop.Proof.sym (cauchyToDedekindAdd y eC))
  let h1Fwd : ((X -d Y) ≤d eD) ⊢ₜ (x ≤c (y +c eC)) :=
    iffValidFwd (cauchyToDedekindLeIff x (y +c eC))
      (entailsCong (Protop.Proof.refl _) eq1' (iffValidFwd (realDSubLeIff X Y eD) (entailsRefl _)))
  let h1Bwd : (x ≤c (y +c eC)) ⊢ₜ ((X -d Y) ≤d eD) :=
    iffValidBwd (realDSubLeIff X Y eD)
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq1') (iffValidBwd (cauchyToDedekindLeIff x (y +c eC)) (entailsRefl _)))
  let eq2L : (Y ≤d (X +d eD)) ≅ (Y ≤d (eD +d X)) := realDLeCong (Protop.Proof.refl Y) (realDAddComm_cong X eD)
  let eq2Sub : ((Y -d eD) ≤d X) ≅ ((cauchyToDedekind ∘ (y -c eC)) ≤d X) :=
    realDLeCong (Proof.compCongR realDAdd (Protop.Proof.pairCong (Protop.Proof.refl Y) (Proof.compCongR realDNeg (Protop.Proof.sym (cauchyToDedekindOfRat ε)))) ⟫
      Protop.Proof.sym (cauchyToDedekindSub y eC)) (Protop.Proof.refl X)
  let h2Fwd : ((Y -d X) ≤d eD) ⊢ₜ ((y -c eC) ≤c x) :=
    iffValidFwd (cauchyToDedekindLeIff (y -c eC) x)
      (entailsCong (Protop.Proof.refl _) eq2Sub (iffValidBwd (realDSubLeIff Y eD X)
        (entailsCong (Protop.Proof.refl _) eq2L (iffValidFwd (realDSubLeIff Y X eD) (entailsRefl _)))))
  let h2Bwd : ((y -c eC) ≤c x) ⊢ₜ ((Y -d X) ≤d eD) :=
    iffValidBwd (realDSubLeIff Y X eD)
      (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq2L)
        (iffValidFwd (realDSubLeIff Y eD X) (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq2Sub)
          (iffValidBwd (cauchyToDedekindLeIff (y -c eC) x) (entailsRefl _)))))
  iffIntroValid
    (andIntro (entailsTrans (andElim1 _ _) h1Fwd) (entailsTrans (andElim2 _ _) h2Fwd))
    (andIntro (entailsTrans (andElim1 _ _) h1Bwd) (entailsTrans (andElim2 _ _) h2Bwd))

theorem cauchyToDedekindDistLe_isPure {Γ : Ob} {x y : Γ ⟶ ℝ_C} {ε : Γ ⟶ ℚₜ}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) (hε : ε.isPure = Bool.true) :
    (cauchyToDedekindDistLe x y ε).isPure = Bool.true := by
  have _ := @realDSubLeIff_isPure; have _ := @realDAddComm_cong_isPure
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindAdd_isPure
  have _ := @cauchyToDedekindSub_isPure; have _ := @cauchyToDedekindOfRat_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := cauchyToDedekind_isPure; have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDLeOp_isPure; have _ := realDOfRatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLeOp_isPure
  prove_pure

def sqrt2D : Ob.top ⟶ ℝ_D := Mor.delayOther (fun () =>
  cauchyToDedekind ∘ sqrt2C)
  (Mor.comp_shape_other _ _ cauchyToDedekind_shape)

theorem sqrt2D_isPure : sqrt2D.isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure; have _ := sqrt2C_isPure; prove_pure

def sqrt2D_sq : (sqrt2D *d sqrt2D) ≅ realDOfNat (natNumT 2) := Protop.Proof.delayFalse (fun () =>
  Protop.Proof.sym (cauchyToDedekindMul sqrt2C sqrt2C) ⟫
  Proof.compCongR cauchyToDedekind sqrt2C_sq ⟫
  cauchyToDedekindOfNat (natNumT 2))
  (by dsimp only [cauchyToDedekindOfNat, cauchyToDedekindOfRat]; exact Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_left _ _ rfl (proofOfEq_extEq _ rfl)))))

theorem sqrt2D_sq_isPure : sqrt2D_sq.isPure = Bool.true := by
  have _ := cauchyToDedekind_isPure; have _ := sqrt2C_isPure
  have _ := @cauchyToDedekindMul_isPure; have _ := sqrt2C_sq_isPure; have _ := @cauchyToDedekindOfNat_isPure
  have _ := realDMul_isPure; have _ := realCMul_isPure; have _ := realCOfNatMor_isPure
  prove_pure

-- ============================================================
-- 4C. Pure Dedekind Cauchy completeness (realDLim)
-- ============================================================

def realDDistCutL {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε q : Γ ⟶ ℚₜ}
    (hd : θ ⊢ₜ realDDistLe x y ε) (hq : θ ⊢ₜ cutL x q) :
    θ ⊢ₜ cutL y (q -ᵣ ε) :=
  let hLe : θ ⊢ₜ (x ≤d (y +d realDOfRat ε)) :=
    iffValidFwd (realDSubLeIff x y (realDOfRat ε)) (andElim1Ctx hd)
  let hEx := entailsCong (Protop.Proof.refl θ) (realDAddL_cong y (realDOfRat ε) q) (realDLeElim hLe hq)
  let Γ₁ := Γ ×ₜ (ℚₜ ×ₜ ℚₜ)
  let C : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ addCutLBody y (realDOfRat ε) q
  let hB := andElim2 (θ ∘ Mor.fst) (addCutLBody y (realDOfRat ε) q)
  let a : Γ₁ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let b : Γ₁ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let q1 := q ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let ε1 := ε ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let y1 := y ∘ Mor.fst (Y := ℚₜ ×ₜ ℚₜ)
  let hB2 := andElim2Ctx hB
  let hLY : C ⊢ₜ cutL y1 a := andElim1Ctx hB
  let hLEps : C ⊢ₜ (b <ᵣ ε1) :=
    entailsCong (Protop.Proof.refl C)
      (cutLCong (Protop.Proof.ass realDOfRatMor ε Mor.fst) (Protop.Proof.refl b) ⟫ realDOfRatL_cong ε1 b)
      (andElim1Ctx hB2)
  let hQLt : C ⊢ₜ (q1 <ᵣ (a +ᵣ b)) := andElim2Ctx hB2
  let hQLtAEps := ratLtTrans hQLt (ratAddLtMonoR a hLEps)
  let hQSubLtA : C ⊢ₜ ((q1 -ᵣ ε1) <ᵣ a) :=
    predCong (ratLtCong (Protop.Proof.refl (q1 -ᵣ ε1))
      (ratPoly2 a ε1 (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoL hQLtAEps (ratNegT ε1))
  let hLYSub : C ⊢ₜ cutL y1 (q1 -ᵣ ε1) := realDDownL (ratLeOfLt hQSubLtA) hLY
  let eqOut : (cutL y (q -ᵣ ε) ∘ Mor.fst) ≅ cutL y1 (q1 -ᵣ ε1) :=
    cutLSubst Mor.fst y (q -ᵣ ε) ⟫
    cutLCong (Protop.Proof.refl y1)
      (binComp ratAdd Mor.fst q (ratNegT ε) ⟫ binCong ratAdd (Protop.Proof.refl q1) (Protop.Proof.ass ratNeg ε Mor.fst))
  existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) hLYSub)

theorem realDDistCutL_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε q : Γ ⟶ ℚₜ}
    {hd : θ ⊢ₜ realDDistLe x y ε} {hq : θ ⊢ₜ cutL x q}
    (hhd : hd.isPure = Bool.true) (hhq : hq.isPure = Bool.true) :
    (realDDistCutL hd hq).isPure = Bool.true := by
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := @realDSubLeIff_isPure; have _ := @realDAddL_cong_isPure; have _ := @realDLeElim_isPure
  have _ := @realDOfRatL_cong_isPure; have _ := @realDDownL_isPure; have _ := @ratLtTrans_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure; have _ := @predCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDLeOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  prove_pure

def realDDistCutU {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε r : Γ ⟶ ℚₜ}
    (hd : θ ⊢ₜ realDDistLe x y ε) (hr : θ ⊢ₜ cutU x r) :
    θ ⊢ₜ cutU y (r +ᵣ ε) :=
  let hEx := realDRoundedUFwd hr
  let Γ₁ := Γ ×ₜ ℚₜ
  let C : Pred Γ₁ := (θ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ cutU (x ∘ Mor.fst) Mor.snd)
  let r' : Γ₁ ⟶ ℚₜ := Mor.snd
  let x1 := x ∘ Mor.fst (Y := ℚₜ); let y1 := y ∘ Mor.fst (Y := ℚₜ)
  let ε1 := ε ∘ Mor.fst (Y := ℚₜ); let r1 := r ∘ Mor.fst (Y := ℚₜ)
  let hC2 := andElim2 (θ ∘ Mor.fst) ((Mor.snd <ᵣ r1) ∧ₜ cutU x1 Mor.snd)
  let hR'LtR := andElim1Ctx hC2; let hUr' := andElim2Ctx hC2
  let hSub : C ⊢ₜ ((y1 -d x1) ≤d realDOfRat ε1) :=
    entailsTrans (andElim1 (θ ∘ Mor.fst) _)
      (entailsCong (Protop.Proof.refl (θ ∘ Mor.fst))
        (realDLeSubst Mor.fst (y -d x) (realDOfRat ε) ⟫
         realDLeCong (Protop.Proof.ass realDAdd (Mor.pair y (realDNegT x)) Mor.fst ⟫
           Proof.compCongR realDAdd (Protop.Proof.pairComp y (realDNegT x) Mor.fst ⟫
             Protop.Proof.pairCong (Protop.Proof.refl y1) (Protop.Proof.ass realDNeg x Mor.fst)))
           (Protop.Proof.ass realDOfRatMor ε Mor.fst))
        (entailsSubst Mor.fst (andElim2Ctx hd)))
  let hYLe := iffValidFwd (realDSubLeIff y1 x1 (realDOfRat ε1)) hSub
  let δ := r1 -ᵣ r'
  let hDeltaPos : C ⊢ₜ (ratZeroT <ᵣ δ) := iffValidFwd (ratSubPosIff r' r1) hR'LtR
  let hDelta := ratHalf δ
  let hHPos : C ⊢ₜ (ratZeroT <ᵣ hDelta) := ratMulPos hDeltaPos (ratPow2InvPos C (natSucT natZeroT))
  let b := ε1 +ᵣ hDelta
  let hEpsLtB : C ⊢ₜ (ε1 <ᵣ b) :=
    predCong (ratLtCong (ratAddZeroR_cong ε1) (Protop.Proof.refl b)) (ratAddLtMonoR ε1 hHPos)
  let hUb : C ⊢ₜ cutU (realDOfRat ε1) b :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDOfRatU_cong ε1 b)) hEpsLtB
  let hHDeltaLt : C ⊢ₜ (hDelta <ᵣ δ) :=
    predCong (ratLtCong (ratAddZeroR_cong hDelta) (ratHalfAddSelf_cong δ)) (ratAddLtMonoR hDelta hHPos)
  let hSumLt : C ⊢ₜ ((r' +ᵣ b) <ᵣ (r1 +ᵣ ε1)) :=
    predCong (ratLtCong (Protop.Proof.refl (r' +ᵣ b))
      (ratPoly3 r' r1 ε1 (.add (.atom 0) (.add (.atom 2) (.sub (.atom 1) (.atom 0)))) (.add (.atom 1) (.atom 2)) rfl))
      (ratAddLtMonoR r' (ratAddLtMonoR ε1 hHDeltaLt))
  let hUSum : C ⊢ₜ cutU (x1 +d realDOfRat ε1) (r1 +ᵣ ε1) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (realDAddU_cong x1 (realDOfRat ε1) (r1 +ᵣ ε1)))
      (addCutUBodyIntro hUr' hUb hSumLt)
  let hUY : C ⊢ₜ cutU y1 (r1 +ᵣ ε1) := realDLeElimU hYLe hUSum
  let eqOut : (cutU y (r +ᵣ ε) ∘ Mor.fst) ≅ cutU y1 (r1 +ᵣ ε1) :=
    cutUSubst Mor.fst y (r +ᵣ ε) ⟫ cutUCong (Protop.Proof.refl y1) (binComp ratAdd Mor.fst r ε)
  existsElimCtx hEx (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqOut) hUY)

theorem realDDistCutU_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} {ε r : Γ ⟶ ℚₜ}
    {hd : θ ⊢ₜ realDDistLe x y ε} {hr : θ ⊢ₜ cutU x r}
    (hhd : hd.isPure = Bool.true) (hhr : hr.isPure = Bool.true) :
    (realDDistCutU hd hr).isPure = Bool.true := by
  have ⟨_, _⟩ := addCutHelpers_isPure
  have _ := @realDRoundedUFwd_isPure; have _ := @realDSubLeIff_isPure; have _ := @realDLeElimU_isPure
  have _ := @realDAddU_cong_isPure; have _ := @addCutUBodyIntro_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratMulPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @ratAddLtMonoR_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @ratHalfAddSelf_cong_isPure
  have _ := @ratHalf_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := @iffValidFwd_isPure; have _ := @predCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDLeOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratPow2Inv_isPure; have _ := @natZeroT_isPure; have _ := @natSucT_isPure
  prove_pure

def DSeq : Ob := ℝ_D ^ₜ Ob.nat

theorem dSeq_isPure : DSeq.isPure = Bool.true := by
  have _ := realDOb_isPure; prove_pure

def dSeqAt {Γ : Ob} (s : Γ ⟶ DSeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_D :=
  Mor.eval ∘ Mor.pair s n

theorem dSeqAt_isPure {Γ : Ob} {s : Γ ⟶ DSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (dSeqAt s n).isPure = Bool.true := by
  have _ := realDOb_isPure; prove_pure

def dSeqAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ DSeq) (n : Γ ⟶ Ob.nat) :
    (dSeqAt s n ∘ σ) ≅ dSeqAt (s ∘ σ) (n ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair s n) σ ⟫
  Proof.compCongR Mor.eval (Protop.Proof.pairComp s n σ)

def dSeqAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ DSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : dSeqAt s₁ n₁ ≅ dSeqAt s₂ n₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hs hn)

theorem dSeqAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ DSeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (dSeqAtSubst σ s n).isPure = Bool.true := by
  have _ := realDOb_isPure; prove_pure

theorem dSeqAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ DSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (dSeqAtCong hs hn).isPure = Bool.true := by
  have _ := realDOb_isPure; prove_pure

def isCauchyDSeq : Pred DSeq := Mor.delayOther (fun () =>
  forallₜ (Γ := DSeq) (X := Ob.nat)
    (forallₜ (Γ := DSeq ×ₜ Ob.nat) (X := Ob.nat)
      (realDDistLe
        (dSeqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
        (dSeqAt (Mor.fst ∘ Mor.fst) Mor.snd)
        (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd))))
  (by dsimp only [forallₜ, forallOp, eq]; exact Mor.comp_comp_shape_other _ _ _)

theorem isCauchyDSeq_isPure : isCauchyDSeq.isPure = Bool.true := by
  have _ := dSeq_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure
  prove_pure

def CauchyDSeq : Ob := Comp isCauchyDSeq

theorem cauchyDSeq_isPure : CauchyDSeq.isPure = Bool.true := by
  have _ := isCauchyDSeq_isPure; prove_pure

def cauchyDInc : CauchyDSeq ⟶ DSeq := compInc isCauchyDSeq

theorem cauchyDInc_isPure : cauchyDInc.isPure = Bool.true := by
  have _ := isCauchyDSeq_isPure; prove_pure

def cauchyDAt {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (n : Γ ⟶ Ob.nat) : Γ ⟶ ℝ_D :=
  dSeqAt (cauchyDInc ∘ s) n

theorem cauchyDAt_isPure {Γ : Ob} {s : Γ ⟶ CauchyDSeq} {n : Γ ⟶ Ob.nat}
    (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyDAt s n).isPure = Bool.true := by
  have _ := cauchyDInc_isPure; have _ := realDOb_isPure; prove_pure

def cauchyDAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (s : Γ ⟶ CauchyDSeq) (n : Γ ⟶ Ob.nat) :
    (cauchyDAt s n ∘ σ) ≅ cauchyDAt (s ∘ σ) (n ∘ σ) :=
  dSeqAtSubst σ (cauchyDInc ∘ s) n ⟫
  dSeqAtCong (Protop.Proof.ass cauchyDInc s σ) (Protop.Proof.refl (n ∘ σ))

def cauchyDAtCong {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchyDSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    (hs : s₁ ≅ s₂) (hn : n₁ ≅ n₂) : cauchyDAt s₁ n₁ ≅ cauchyDAt s₂ n₂ :=
  dSeqAtCong (Proof.compCongR cauchyDInc hs) hn

theorem cauchyDAtSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {s : Γ ⟶ CauchyDSeq} {n : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyDAtSubst σ s n).isPure = Bool.true := by
  have _ := cauchyDInc_isPure; have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure; prove_pure

theorem cauchyDAtCong_isPure {Γ : Ob} {s₁ s₂ : Γ ⟶ CauchyDSeq} {n₁ n₂ : Γ ⟶ Ob.nat}
    {hs : s₁ ≅ s₂} {hn : n₁ ≅ n₂}
    (hhs : hs.isPure = Bool.true) (hhn : hn.isPure = Bool.true) :
    (cauchyDAtCong hs hn).isPure = Bool.true := by
  have _ := cauchyDInc_isPure; have _ := @dSeqAtCong_isPure; prove_pure

def cauchyDModulus {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchyDSeq) (m n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ realDDistLe (cauchyDAt s m) (cauchyDAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
  let ds := cauchyDInc ∘ s
  let body2 : Pred ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) :=
    realDDistLe (dSeqAt (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) (dSeqAt (Mor.fst ∘ Mor.fst) Mor.snd)
      (ratPow2InvT (Mor.snd ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)
  let hAll : Valid (isCauchyDSeq ∘ ds) :=
    validCong (Protop.Proof.ass isCauchyDSeq cauchyDInc s) (validSubst s (compIncValid isCauchyDSeq))
  let hF1 : Valid (forallₜ (Γ := Γ) (X := Ob.nat) (forallₜ (Γ := DSeq ×ₜ Ob.nat) (X := Ob.nat) body2 ∘ (ds ×ₘ Mor.id))) :=
    validCong (forallSubst ds _) hAll
  let hEl1 := forallElimValid hF1 m
  let τ₁ : Γ ⟶ (DSeq ×ₜ Ob.nat) := (ds ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id m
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
  let τ₂ : Γ ⟶ ((DSeq ×ₜ Ob.nat) ×ₜ Ob.nat) := (τ₁ ×ₘ (Mor.id (X := Ob.nat))) ∘ Mor.pair Mor.id n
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
  let eqBody : (body2 ∘ τ₂) ≅ realDDistLe (cauchyDAt s m) (cauchyDAt s n) (ratPow2InvT m +ᵣ ratPow2InvT n) :=
    realDDistLeSubst τ₂ _ _ _ ⟫
    realDDistLeCong
      (dSeqAtSubst τ₂ _ _ ⟫ dSeqAtCong pS2 pM2)
      (dSeqAtSubst τ₂ _ _ ⟫ dSeqAtCong pS2 pN2)
      (binComp ratAdd τ₂ _ _ ⟫ binCong ratAdd
        (ratPow2InvSubst τ₂ _ ⟫ ratPow2InvCong pM2) (ratPow2InvSubst τ₂ _ ⟫ ratPow2InvCong pN2))
  entailsOfValid θ (validCong (Protop.Proof.ass body2 (τ₁ ×ₘ Mor.id) _ ⟫ eqBody) hEl2)

theorem cauchyDModulus_isPure {Γ : Ob} (θ : Pred Γ) (s : Γ ⟶ CauchyDSeq) (m n : Γ ⟶ Ob.nat)
    (hθ : θ.isPure = Bool.true) (hs : s.isPure = Bool.true) (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (cauchyDModulus θ s m n).isPure = Bool.true := by
  have _ := isCauchyDSeq_isPure; have _ := cauchyDInc_isPure; have _ := dSeq_isPure
  have _ := @dSeqAtSubst_isPure; have _ := @dSeqAtCong_isPure
  have _ := @realDDistLeSubst_isPure; have _ := @realDDistLeCong_isPure; have _ := @ratPow2InvSubst_isPure
  have _ := @ratPow2InvCong_isPure; have _ := realDAdd_isPure; have _ := realDNeg_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure; have _ := ratAdd_isPure
  prove_pure

private def limCutLBody {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (q : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ Ob.nat) :=
  cutL (cauchyDAt (s ∘ Mor.fst) Mor.snd) ((q ∘ Mor.fst) +ᵣ ratPow2InvT Mor.snd)

private def limCutUBody {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (r : Γ ⟶ ℚₜ) : Pred (Γ ×ₜ Ob.nat) :=
  cutU (cauchyDAt (s ∘ Mor.fst) Mor.snd) ((r ∘ Mor.fst) -ᵣ ratPow2InvT Mor.snd)

private def limCutL : Pred (CauchyDSeq ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := Ob.nat) (limCutLBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) Mor.snd))
  (existsₜ_shape _)

private def limCutU : Pred (CauchyDSeq ×ₜ ℚₜ) := Mor.delayOther (fun () =>
  existsₜ (X := Ob.nat) (limCutUBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) Mor.snd))
  (existsₜ_shape _)

private def limCutLSubst {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (q : Γ ⟶ ℚₜ) :
    (limCutL ∘ Mor.pair s q) ≅ existsₜ (X := Ob.nat) (limCutLBody s q) :=
  let σ := Mor.pair s q
  let m := σ ×ₘ (Mor.id (X := Ob.nat))
  let eqFst : (Mor.fst (X := CauchyDSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqSnd : (Mor.snd (X := CauchyDSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqS : ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ m) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 s q) Mor.fst
  let eqQ : ((Mor.snd (X := CauchyDSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ m) ≅ (q ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 s q) Mor.fst
  existsSubst σ _ ⟫ existsCong
    (cutLSubst m _ _ ⟫ cutLCong (cauchyDAtSubst m _ _ ⟫ cauchyDAtCong eqS eqSnd)
      (binComp ratAdd m _ _ ⟫ binCong ratAdd eqQ (ratPow2InvSubst m Mor.snd ⟫ ratPow2InvCong eqSnd)))

private def limCutUSubst {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (r : Γ ⟶ ℚₜ) :
    (limCutU ∘ Mor.pair s r) ≅ existsₜ (X := Ob.nat) (limCutUBody s r) :=
  let σ := Mor.pair s r
  let m := σ ×ₘ (Mor.id (X := Ob.nat))
  let eqFst : (Mor.fst (X := CauchyDSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ m) ≅ (σ ∘ Mor.fst) := Proof.fstProdMap σ Mor.id
  let eqSnd : (Mor.snd (X := CauchyDSeq ×ₜ ℚₜ) (Y := Ob.nat) ∘ m) ≅ Mor.snd := Proof.sndProdMap σ Mor.id ⟫ Protop.Proof.leftId Mor.snd
  let eqS : ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ m) ≅ (s ∘ Mor.fst) :=
    Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.fst σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair1 s r) Mor.fst
  let eqR : ((Mor.snd (X := CauchyDSeq) (Y := ℚₜ) ∘ Mor.fst) ∘ m) ≅ (r ∘ Mor.fst) :=
    Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd eqFst ⟫
    Protop.Proof.sym (Protop.Proof.ass Mor.snd σ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 s r) Mor.fst
  existsSubst σ _ ⟫ existsCong
    (cutUSubst m _ _ ⟫ cutUCong (cauchyDAtSubst m _ _ ⟫ cauchyDAtCong eqS eqSnd)
      (binComp ratAdd m _ _ ⟫ binCong ratAdd eqR
        (Protop.Proof.ass ratNeg _ m ⟫ Proof.compCongR ratNeg (ratPow2InvSubst m Mor.snd ⟫ ratPow2InvCong eqSnd))))

private theorem limCutHelpers_isPure :
    (limCutL.isPure = Bool.true) ∧ (limCutU.isPure = Bool.true) ∧
    (∀ {Γ : Ob} {s : Γ ⟶ CauchyDSeq} {q : Γ ⟶ ℚₜ},
      s.isPure = Bool.true → q.isPure = Bool.true →
      (limCutLSubst s q).isPure = Bool.true ∧ (limCutUSubst s q).isPure = Bool.true) := by
  have _ := cauchyDSeq_isPure; have _ := cauchyDInc_isPure; have _ := @cauchyDAtSubst_isPure; have _ := @cauchyDAtCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  refine ⟨by prove_pure, by prove_pure, ?_⟩
  intro Γ s q hs hq; exact ⟨by prove_pure, by prove_pure⟩

private def limInhL : Valid (existsₜ (Γ := CauchyDSeq) (X := ℚₜ) limCutL) := Protop.Proof.delayFalse (fun () =>
  let s0 := cauchyDAt (Mor.id (X := CauchyDSeq)) natZeroT
  let hEx := realDInhabitedL (tt (Γ := CauchyDSeq)) s0
  let Γ₁ := CauchyDSeq ×ₜ ℚₜ
  let C : Pred Γ₁ := (tt (Γ := CauchyDSeq) ∘ Mor.fst) ∧ₜ cutL (s0 ∘ Mor.fst) Mor.snd
  let a : Γ₁ ⟶ ℚₜ := Mor.snd
  let q := a -ᵣ ratPow2InvT (natZeroT (Γ := Γ₁))
  let hLa : C ⊢ₜ cutL (s0 ∘ Mor.fst) a := andElim2 (tt (Γ := CauchyDSeq) ∘ Mor.fst) (cutL (s0 ∘ Mor.fst) Mor.snd)
  let σ : Γ₁ ⟶ (Γ₁ ×ₜ Ob.nat) := Mor.pair (Mor.id (X := Γ₁)) (natZeroT (Γ := Γ₁))
  let eqBody : (limCutLBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) q ∘ σ) ≅ cutL (s0 ∘ Mor.fst) a :=
    cutLSubst σ _ _ ⟫
    cutLCong
      (cauchyDAtSubst σ (Mor.fst ∘ Mor.fst) Mor.snd ⟫
       cauchyDAtCong (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId _)
         (Protop.Proof.pair2 _ _) ⟫
       Protop.Proof.sym (cauchyDAtSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) (Mor.id (X := CauchyDSeq)) natZeroT ⟫
         cauchyDAtCong (Protop.Proof.leftId Mor.fst) (natZeroSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)))))
      (binComp ratAdd σ _ _ ⟫
       binCong ratAdd (Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q)
         (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)) ⟫
       ratPoly2 a (ratPow2InvT (natZeroT (Γ := Γ₁))) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
  let hLim : C ⊢ₜ existsₜ (X := Ob.nat) (limCutLBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) q) :=
    existsIntroCtx (natZeroT (Γ := Γ₁)) (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqBody) hLa)
  let hLimPair : C ⊢ₜ (limCutL ∘ Mor.pair Mor.fst q) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (limCutLSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) q)) hLim
  let eqEx : (existsₜ (X := ℚₜ) limCutL ∘ Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ≅
      existsₜ (X := ℚₜ) (limCutL ∘ ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ)))) :=
    existsSubst Mor.fst limCutL
  let σQ := Mor.pair (Mor.id (X := Γ₁)) q
  let eqPairQ : ((limCutL ∘ ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ×ₘ Mor.id)) ∘ σQ) ≅ (limCutL ∘ Mor.pair Mor.fst q) :=
    Protop.Proof.ass limCutL _ σQ ⟫ Proof.compCongR limCutL
      (Proof.prodMapPair (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) Mor.id Mor.id q ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId q))
  let hStep : C ⊢ₜ (existsₜ (X := ℚₜ) limCutL ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx)
      (existsIntroCtx q (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqPairQ) hLimPair))
  validOfTtEntails (existsElimCtx hEx hStep))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def limInhU : Valid (existsₜ (Γ := CauchyDSeq) (X := ℚₜ) limCutU) := Protop.Proof.delayFalse (fun () =>
  let s0 := cauchyDAt (Mor.id (X := CauchyDSeq)) natZeroT
  let hEx := realDInhabitedU (tt (Γ := CauchyDSeq)) s0
  let Γ₁ := CauchyDSeq ×ₜ ℚₜ
  let C : Pred Γ₁ := (tt (Γ := CauchyDSeq) ∘ Mor.fst) ∧ₜ cutU (s0 ∘ Mor.fst) Mor.snd
  let b : Γ₁ ⟶ ℚₜ := Mor.snd
  let r := b +ᵣ ratPow2InvT (natZeroT (Γ := Γ₁))
  let hUb : C ⊢ₜ cutU (s0 ∘ Mor.fst) b := andElim2 (tt (Γ := CauchyDSeq) ∘ Mor.fst) (cutU (s0 ∘ Mor.fst) Mor.snd)
  let σ : Γ₁ ⟶ (Γ₁ ×ₜ Ob.nat) := Mor.pair (Mor.id (X := Γ₁)) (natZeroT (Γ := Γ₁))
  let eqBody : (limCutUBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) r ∘ σ) ≅ cutU (s0 ∘ Mor.fst) b :=
    cutUSubst σ _ _ ⟫
    cutUCong
      (cauchyDAtSubst σ (Mor.fst ∘ Mor.fst) Mor.snd ⟫
       cauchyDAtCong (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId _)
         (Protop.Proof.pair2 _ _) ⟫
       Protop.Proof.sym (cauchyDAtSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) (Mor.id (X := CauchyDSeq)) natZeroT ⟫
         cauchyDAtCong (Protop.Proof.leftId Mor.fst) (natZeroSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)))))
      (binComp ratAdd σ _ _ ⟫
       binCong ratAdd (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r)
         (Protop.Proof.ass ratNeg _ σ ⟫ Proof.compCongR ratNeg (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _))) ⟫
       ratPoly2 b (ratPow2InvT (natZeroT (Γ := Γ₁))) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
  let hLim : C ⊢ₜ existsₜ (X := Ob.nat) (limCutUBody (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) r) :=
    existsIntroCtx (natZeroT (Γ := Γ₁)) (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqBody) hUb)
  let hLimPair : C ⊢ₜ (limCutU ∘ Mor.pair Mor.fst r) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym (limCutUSubst (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) r)) hLim
  let eqEx : (existsₜ (X := ℚₜ) limCutU ∘ Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ≅
      existsₜ (X := ℚₜ) (limCutU ∘ ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ×ₘ (Mor.id (X := ℚₜ)))) :=
    existsSubst Mor.fst limCutU
  let σQ := Mor.pair (Mor.id (X := Γ₁)) r
  let eqPairQ : ((limCutU ∘ ((Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) ×ₘ Mor.id)) ∘ σQ) ≅ (limCutU ∘ Mor.pair Mor.fst r) :=
    Protop.Proof.ass limCutU _ σQ ⟫ Proof.compCongR limCutU
      (Proof.prodMapPair (Mor.fst (X := CauchyDSeq) (Y := ℚₜ)) Mor.id Mor.id r ⟫
       Protop.Proof.pairCong (Protop.Proof.rightId Mor.fst) (Protop.Proof.leftId r))
  let hStep : C ⊢ₜ (existsₜ (X := ℚₜ) limCutU ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqEx)
      (existsIntroCtx r (entailsCong (Protop.Proof.refl C) (Protop.Proof.sym eqPairQ) hLimPair))
  validOfTtEntails (existsElimCtx hEx hStep))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (existsElimCtx_extEq _ _))

private def limRoundL :
    Valid (forallₜ (Γ := CauchyDSeq) (X := ℚₜ)
      (limCutL ⇔ₜ existsₜ (((Mor.snd ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (limCutL ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ ℚₜ
  let Γ₁ := Γ₀ ×ₜ Ob.nat
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.snd
  let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := ((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (limCutL ∘ Mor.pair (s ∘ Mor.fst) Mor.snd)
  let hExRhs : (limCutL : Pred Γ₀) ⊢ₜ existsₜ (X := ℚₜ) rhsBody :=
    let hExN := entailsCong (Protop.Proof.refl limCutL) (Protop.Proof.sym (Protop.Proof.rightId limCutL) ⟫ Proof.compCongR limCutL (Protop.Proof.sym Proof.pairEta) ⟫ limCutLSubst s q) (entailsRefl limCutL)
    let C₁ : Pred Γ₁ := (limCutL ∘ Mor.fst) ∧ₜ limCutLBody s q
    let n1 : Γ₁ ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat)
    let hRd := realDRoundedLFwd (andElim2 (limCutL ∘ Mor.fst) (limCutLBody s q))
    let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ ((((q1 +ᵣ ratPow2InvT n1) ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (cauchyDAt s1 n1 ∘ Mor.fst) Mor.snd)
    let p : Γ₂ ⟶ ℚₜ := Mor.snd
    let n2 := n1 ∘ Mor.fst (Y := ℚₜ); let s2 := s1 ∘ Mor.fst (Y := ℚₜ); let q2 := q1 ∘ Mor.fst (Y := ℚₜ)
    let hConj := andElim2 (C₁ ∘ Mor.fst) _
    let pn2 := ratPow2InvT n2
    let hQ2SumLtP : C₂ ⊢ₜ ((q2 +ᵣ pn2) <ᵣ p) :=
      entailsCong (Protop.Proof.refl C₂)
        (ratLtCong
          (binComp ratAdd Mor.fst q1 (ratPow2InvT n1) ⟫ binCong ratAdd (Protop.Proof.refl q2) (ratPow2InvSubst Mor.fst n1))
          (Protop.Proof.refl p))
        (andElim1Ctx hConj)
    let hCutP : C₂ ⊢ₜ cutL (cauchyDAt s2 n2) p :=
      entailsCong (Protop.Proof.refl C₂) (cutLCong (cauchyDAtSubst Mor.fst s1 n1) (Protop.Proof.refl p)) (andElim2Ctx hConj)
    let q' := p -ᵣ pn2
    let hQ2LtQ' : C₂ ⊢ₜ (q2 <ᵣ q') :=
      predCong (ratLtCong (ratPoly2 q2 pn2 (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl q'))
        (ratAddLtMonoL hQ2SumLtP (ratNegT pn2))
    let hCutSub : C₂ ⊢ₜ cutL (cauchyDAt s2 n2) (q' +ᵣ pn2) :=
      entailsCong (Protop.Proof.refl C₂)
        (cutLCong (Protop.Proof.refl (cauchyDAt s2 n2))
          (ratPoly2 p pn2 (.atom 0) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) rfl))
        hCutP
    let σN := Mor.pair (Mor.id (X := Γ₂)) n2
    let eqBodyN : (limCutLBody s2 q' ∘ σN) ≅ cutL (cauchyDAt s2 n2) (q' +ᵣ pn2) :=
      cutLSubst σN _ _ ⟫
      cutLCong
        (cauchyDAtSubst σN (s2 ∘ Mor.fst) Mor.snd ⟫
         cauchyDAtCong (Protop.Proof.ass s2 Mor.fst σN ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2)
           (Protop.Proof.pair2 _ _))
        (binComp ratAdd σN _ _ ⟫
         binCong ratAdd (Protop.Proof.ass q' Mor.fst σN ⟫ Proof.compCongR q' (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q')
           (ratPow2InvSubst σN Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)))
    let hLimQ' : C₂ ⊢ₜ (limCutL ∘ Mor.pair s2 q') :=
      entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (limCutLSubst s2 q'))
        (existsIntroCtx n2 (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqBodyN) hCutSub))
    let eqRhsSubst : (existsₜ (X := ℚₜ) rhsBody ∘ (Mor.fst (X := Γ₀) (Y := Ob.nat) ∘ Mor.fst)) ≅
        existsₜ (X := ℚₜ) (((q2 ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (limCutL ∘ Mor.pair (s2 ∘ Mor.fst) Mor.snd)) :=
      let f := Mor.fst (X := Γ₀) (Y := Ob.nat) ∘ Mor.fst (X := Γ₁) (Y := ℚₜ)
      let m := f ×ₘ (Mor.id (X := ℚₜ))
      let eqF : (Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ m) ≅ (f ∘ Mor.fst) := Proof.fstProdMap f Mor.id
      let eqSnd : (Mor.snd (X := Γ₀) (Y := ℚₜ) ∘ m) ≅ Mor.snd := Proof.sndProdMap f Mor.id ⟫ Protop.Proof.leftId Mor.snd
      existsSubst f rhsBody ⟫ existsCong
        (andSubst m _ _ ⟫ andCong
          (ratLtSubst m _ _ ⟫ ratLtCong (Protop.Proof.ass q Mor.fst m ⟫ Proof.compCongR q eqF ⟫
            Protop.Proof.sym (Protop.Proof.ass q f Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) Mor.fst) eqSnd)
          (Protop.Proof.ass limCutL _ m ⟫ Proof.compCongR limCutL
            (Protop.Proof.pairComp (s ∘ Mor.fst) Mor.snd m ⟫
             Protop.Proof.pairCong (Protop.Proof.ass s Mor.fst m ⟫ Proof.compCongR s eqF ⟫
               Protop.Proof.sym (Protop.Proof.ass s f Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst)) Mor.fst) eqSnd)))
    let σQ' := Mor.pair (Mor.id (X := Γ₂)) q'
    let eqSubQ' : ((((q2 ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ (limCutL ∘ Mor.pair (s2 ∘ Mor.fst) Mor.snd)) ∘ σQ') ≅
        ((q2 <ᵣ q') ∧ₜ (limCutL ∘ Mor.pair s2 q')) :=
      andSubst σQ' _ _ ⟫ andCong
        (ratLtSubst σQ' _ _ ⟫ ratLtCong (Protop.Proof.ass q2 Mor.fst σQ' ⟫ Proof.compCongR q2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q2) (Protop.Proof.pair2 _ _))
        (Protop.Proof.ass limCutL _ σQ' ⟫ Proof.compCongR limCutL
          (Protop.Proof.pairComp (s2 ∘ Mor.fst) Mor.snd σQ' ⟫
           Protop.Proof.pairCong (Protop.Proof.ass s2 Mor.fst σQ' ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2) (Protop.Proof.pair2 _ _)))
    let hStep2 : C₂ ⊢ₜ (existsₜ (X := ℚₜ) rhsBody ∘ (Mor.fst ∘ Mor.fst)) :=
      entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqRhsSubst)
        (existsIntroCtx q' (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqSubQ') (andIntro hQ2LtQ' hLimQ')))
    let hStep1 : C₁ ⊢ₜ (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) :=
      existsElimCtx hRd (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (Protop.Proof.ass (existsₜ rhsBody) Mor.fst Mor.fst)) hStep2)
    existsElimCtx hExN hStep1
  let hRhsEx : existsₜ (X := ℚₜ) rhsBody ⊢ₜ (limCutL : Pred Γ₀) :=
    let D₁ : Pred (Γ₀ ×ₜ ℚₜ) := (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) ∧ₜ rhsBody
    let q' : (Γ₀ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let s1 := s ∘ Mor.fst (Y := ℚₜ); let q1 := q ∘ Mor.fst (Y := ℚₜ)
    let hBody1 := andElim2 (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) rhsBody
    let hQ1LtQ' := andElim1Ctx hBody1
    let hExN : D₁ ⊢ₜ existsₜ (X := Ob.nat) (limCutLBody s1 q') :=
      entailsCong (Protop.Proof.refl D₁) (limCutLSubst s1 q') (andElim2Ctx hBody1)
    let Γ₃ := (Γ₀ ×ₜ ℚₜ) ×ₜ Ob.nat
    let D₂ : Pred Γ₃ := (D₁ ∘ Mor.fst) ∧ₜ limCutLBody s1 q'
    let n : Γ₃ ⟶ Ob.nat := Mor.snd
    let q2 := q1 ∘ Mor.fst (Y := Ob.nat); let q'2 := q' ∘ Mor.fst (Y := Ob.nat); let s2 := s1 ∘ Mor.fst (Y := Ob.nat)
    let hQ2LtQ'2 : D₂ ⊢ₜ (q2 <ᵣ q'2) :=
      entailsTrans (andElim1 (D₁ ∘ Mor.fst) _)
        (entailsCong (Protop.Proof.refl (D₁ ∘ Mor.fst)) (ratLtSubst Mor.fst q1 q') (entailsSubst Mor.fst hQ1LtQ'))
    let hCutQ' : D₂ ⊢ₜ cutL (cauchyDAt s2 n) (q'2 +ᵣ ratPow2InvT n) := andElim2 (D₁ ∘ Mor.fst) (limCutLBody s1 q')
    let hCutQ : D₂ ⊢ₜ cutL (cauchyDAt s2 n) (q2 +ᵣ ratPow2InvT n) :=
      realDDownL (ratLeOfLt (ratAddLtMonoL hQ2LtQ'2 (ratPow2InvT n))) hCutQ'
    let σN := Mor.pair (Mor.id (X := Γ₃)) n
    let eqLimN : (limCutLBody s2 q2 ∘ σN) ≅ cutL (cauchyDAt s2 n) (q2 +ᵣ ratPow2InvT n) :=
      cutLSubst σN _ _ ⟫
      cutLCong
        (cauchyDAtSubst σN (s2 ∘ Mor.fst) Mor.snd ⟫
         cauchyDAtCong (Protop.Proof.ass s2 Mor.fst σN ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2) (Protop.Proof.pair2 _ _))
        (binComp ratAdd σN _ _ ⟫
         binCong ratAdd (Protop.Proof.ass q2 Mor.fst σN ⟫ Proof.compCongR q2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q2)
           (ratPow2InvSubst σN Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)))
    let eqLimOut : (limCutL ∘ (Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst)) ≅ (limCutL ∘ Mor.pair s2 q2) :=
      Proof.compCongR limCutL (Protop.Proof.sym (Protop.Proof.leftId (Mor.fst ∘ Mor.fst)) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst ∘ Mor.fst) ⟫
        Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst ∘ Mor.fst) ⟫
        Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)))
    let hStep2 : D₂ ⊢ₜ (limCutL ∘ (Mor.fst ∘ Mor.fst)) :=
      entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym (eqLimOut ⟫ limCutLSubst s2 q2))
        (existsIntroCtx n (entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym eqLimN) hCutQ))
    existsElimCtx (entailsRefl (existsₜ rhsBody))
      (existsElimCtx hExN (entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym (Protop.Proof.ass limCutL Mor.fst Mor.fst)) hStep2))
  forallIntroValid (iffIntroValid hExRhs hRhsEx))
  (by dsimp only; exact forallIntroValid_extEq _)

private def limRoundU :
    Valid (forallₜ (Γ := CauchyDSeq) (X := ℚₜ)
      (limCutU ⇔ₜ existsₜ ((Mor.snd <ᵣ (Mor.snd ∘ Mor.fst)) ∧ₜ (limCutU ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ ℚₜ
  let Γ₁ := Γ₀ ×ₜ Ob.nat
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let r : Γ₀ ⟶ ℚₜ := Mor.snd
  let rhsBody : Pred (Γ₀ ×ₜ ℚₜ) := (Mor.snd <ᵣ (r ∘ Mor.fst)) ∧ₜ (limCutU ∘ Mor.pair (s ∘ Mor.fst) Mor.snd)
  let hExRhs : (limCutU : Pred Γ₀) ⊢ₜ existsₜ (X := ℚₜ) rhsBody :=
    let hExN := entailsCong (Protop.Proof.refl limCutU) (Protop.Proof.sym (Protop.Proof.rightId limCutU) ⟫ Proof.compCongR limCutU (Protop.Proof.sym Proof.pairEta) ⟫ limCutUSubst s r) (entailsRefl limCutU)
    let C₁ : Pred Γ₁ := (limCutU ∘ Mor.fst) ∧ₜ limCutUBody s r
    let n1 : Γ₁ ⟶ Ob.nat := Mor.snd
    let s1 := s ∘ Mor.fst (Y := Ob.nat); let r1 := r ∘ Mor.fst (Y := Ob.nat)
    let hRd := realDRoundedUFwd (andElim2 (limCutU ∘ Mor.fst) (limCutUBody s r))
    let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ ((Mor.snd <ᵣ ((r1 -ᵣ ratPow2InvT n1) ∘ Mor.fst)) ∧ₜ cutU (cauchyDAt s1 n1 ∘ Mor.fst) Mor.snd)
    let p : Γ₂ ⟶ ℚₜ := Mor.snd
    let n2 := n1 ∘ Mor.fst (Y := ℚₜ); let s2 := s1 ∘ Mor.fst (Y := ℚₜ); let r2 := r1 ∘ Mor.fst (Y := ℚₜ)
    let hConj := andElim2 (C₁ ∘ Mor.fst) _
    let pn2 := ratPow2InvT n2
    let hPLtR2Sub : C₂ ⊢ₜ (p <ᵣ (r2 -ᵣ pn2)) :=
      entailsCong (Protop.Proof.refl C₂)
        (ratLtCong (Protop.Proof.refl p)
          (binComp ratAdd Mor.fst r1 (ratNegT (ratPow2InvT n1)) ⟫ binCong ratAdd (Protop.Proof.refl r2) (Protop.Proof.ass ratNeg _ Mor.fst ⟫ Proof.compCongR ratNeg (ratPow2InvSubst Mor.fst n1))))
        (andElim1Ctx hConj)
    let hCutP : C₂ ⊢ₜ cutU (cauchyDAt s2 n2) p :=
      entailsCong (Protop.Proof.refl C₂) (cutUCong (cauchyDAtSubst Mor.fst s1 n1) (Protop.Proof.refl p)) (andElim2Ctx hConj)
    let r' := p +ᵣ pn2
    let hR'LtR2 : C₂ ⊢ₜ (r' <ᵣ r2) :=
      predCong (ratLtCong (Protop.Proof.refl r') (ratPoly2 r2 pn2 (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (ratAddLtMonoL hPLtR2Sub pn2)
    let hCutSub : C₂ ⊢ₜ cutU (cauchyDAt s2 n2) (r' -ᵣ pn2) :=
      entailsCong (Protop.Proof.refl C₂)
        (cutUCong (Protop.Proof.refl (cauchyDAt s2 n2))
          (ratPoly2 p pn2 (.atom 0) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) rfl))
        hCutP
    let σN := Mor.pair (Mor.id (X := Γ₂)) n2
    let eqBodyN : (limCutUBody s2 r' ∘ σN) ≅ cutU (cauchyDAt s2 n2) (r' -ᵣ pn2) :=
      cutUSubst σN _ _ ⟫
      cutUCong
        (cauchyDAtSubst σN (s2 ∘ Mor.fst) Mor.snd ⟫
         cauchyDAtCong (Protop.Proof.ass s2 Mor.fst σN ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2)
           (Protop.Proof.pair2 _ _))
        (binComp ratAdd σN _ _ ⟫
         binCong ratAdd (Protop.Proof.ass r' Mor.fst σN ⟫ Proof.compCongR r' (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r')
           (Protop.Proof.ass ratNeg _ σN ⟫ Proof.compCongR ratNeg (ratPow2InvSubst σN Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _))))
    let hLimR' : C₂ ⊢ₜ (limCutU ∘ Mor.pair s2 r') :=
      entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (limCutUSubst s2 r'))
        (existsIntroCtx n2 (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqBodyN) hCutSub))
    let eqRhsSubst : (existsₜ (X := ℚₜ) rhsBody ∘ (Mor.fst (X := Γ₀) (Y := Ob.nat) ∘ Mor.fst)) ≅
        existsₜ (X := ℚₜ) ((Mor.snd <ᵣ (r2 ∘ Mor.fst)) ∧ₜ (limCutU ∘ Mor.pair (s2 ∘ Mor.fst) Mor.snd)) :=
      let f := Mor.fst (X := Γ₀) (Y := Ob.nat) ∘ Mor.fst (X := Γ₁) (Y := ℚₜ)
      let m := f ×ₘ (Mor.id (X := ℚₜ))
      let eqF : (Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ m) ≅ (f ∘ Mor.fst) := Proof.fstProdMap f Mor.id
      let eqSnd : (Mor.snd (X := Γ₀) (Y := ℚₜ) ∘ m) ≅ Mor.snd := Proof.sndProdMap f Mor.id ⟫ Protop.Proof.leftId Mor.snd
      existsSubst f rhsBody ⟫ existsCong
        (andSubst m _ _ ⟫ andCong
          (ratLtSubst m _ _ ⟫ ratLtCong eqSnd (Protop.Proof.ass r Mor.fst m ⟫ Proof.compCongR r eqF ⟫
            Protop.Proof.sym (Protop.Proof.ass r f Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst)) Mor.fst))
          (Protop.Proof.ass limCutU _ m ⟫ Proof.compCongR limCutU
            (Protop.Proof.pairComp (s ∘ Mor.fst) Mor.snd m ⟫
             Protop.Proof.pairCong (Protop.Proof.ass s Mor.fst m ⟫ Proof.compCongR s eqF ⟫
               Protop.Proof.sym (Protop.Proof.ass s f Mor.fst) ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst)) Mor.fst) eqSnd)))
    let σR' := Mor.pair (Mor.id (X := Γ₂)) r'
    let eqSubR' : (((Mor.snd <ᵣ (r2 ∘ Mor.fst)) ∧ₜ (limCutU ∘ Mor.pair (s2 ∘ Mor.fst) Mor.snd)) ∘ σR') ≅
        ((r' <ᵣ r2) ∧ₜ (limCutU ∘ Mor.pair s2 r')) :=
      andSubst σR' _ _ ⟫ andCong
        (ratLtSubst σR' _ _ ⟫ ratLtCong (Protop.Proof.pair2 _ _) (Protop.Proof.ass r2 Mor.fst σR' ⟫ Proof.compCongR r2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r2))
        (Protop.Proof.ass limCutU _ σR' ⟫ Proof.compCongR limCutU
          (Protop.Proof.pairComp (s2 ∘ Mor.fst) Mor.snd σR' ⟫
           Protop.Proof.pairCong (Protop.Proof.ass s2 Mor.fst σR' ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2) (Protop.Proof.pair2 _ _)))
    let hStep2 : C₂ ⊢ₜ (existsₜ (X := ℚₜ) rhsBody ∘ (Mor.fst ∘ Mor.fst)) :=
      entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqRhsSubst)
        (existsIntroCtx r' (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqSubR') (andIntro hR'LtR2 hLimR')))
    let hStep1 : C₁ ⊢ₜ (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) :=
      existsElimCtx hRd (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (Protop.Proof.ass (existsₜ rhsBody) Mor.fst Mor.fst)) hStep2)
    existsElimCtx hExN hStep1
  let hRhsEx : existsₜ (X := ℚₜ) rhsBody ⊢ₜ (limCutU : Pred Γ₀) :=
    let D₁ : Pred (Γ₀ ×ₜ ℚₜ) := (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) ∧ₜ rhsBody
    let r' : (Γ₀ ×ₜ ℚₜ) ⟶ ℚₜ := Mor.snd
    let s1 := s ∘ Mor.fst (Y := ℚₜ); let r1 := r ∘ Mor.fst (Y := ℚₜ)
    let hBody1 := andElim2 (existsₜ (X := ℚₜ) rhsBody ∘ Mor.fst) rhsBody
    let hR'LtR1 := andElim1Ctx hBody1
    let hExN : D₁ ⊢ₜ existsₜ (X := Ob.nat) (limCutUBody s1 r') :=
      entailsCong (Protop.Proof.refl D₁) (limCutUSubst s1 r') (andElim2Ctx hBody1)
    let Γ₃ := (Γ₀ ×ₜ ℚₜ) ×ₜ Ob.nat
    let D₂ : Pred Γ₃ := (D₁ ∘ Mor.fst) ∧ₜ limCutUBody s1 r'
    let n : Γ₃ ⟶ Ob.nat := Mor.snd
    let r2 := r1 ∘ Mor.fst (Y := Ob.nat); let r'2 := r' ∘ Mor.fst (Y := Ob.nat); let s2 := s1 ∘ Mor.fst (Y := Ob.nat)
    let hR'2LtR2 : D₂ ⊢ₜ (r'2 <ᵣ r2) :=
      entailsTrans (andElim1 (D₁ ∘ Mor.fst) _)
        (entailsCong (Protop.Proof.refl (D₁ ∘ Mor.fst)) (ratLtSubst Mor.fst r' r1) (entailsSubst Mor.fst hR'LtR1))
    let hCutR' : D₂ ⊢ₜ cutU (cauchyDAt s2 n) (r'2 -ᵣ ratPow2InvT n) := andElim2 (D₁ ∘ Mor.fst) (limCutUBody s1 r')
    let hCutR : D₂ ⊢ₜ cutU (cauchyDAt s2 n) (r2 -ᵣ ratPow2InvT n) :=
      realDUpU (ratLeOfLt (ratAddLtMonoL hR'2LtR2 (ratNegT (ratPow2InvT n)))) hCutR'
    let σN := Mor.pair (Mor.id (X := Γ₃)) n
    let eqLimN : (limCutUBody s2 r2 ∘ σN) ≅ cutU (cauchyDAt s2 n) (r2 -ᵣ ratPow2InvT n) :=
      cutUSubst σN _ _ ⟫
      cutUCong
        (cauchyDAtSubst σN (s2 ∘ Mor.fst) Mor.snd ⟫
         cauchyDAtCong (Protop.Proof.ass s2 Mor.fst σN ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2) (Protop.Proof.pair2 _ _))
        (binComp ratAdd σN _ _ ⟫
         binCong ratAdd (Protop.Proof.ass r2 Mor.fst σN ⟫ Proof.compCongR r2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r2)
           (Protop.Proof.ass ratNeg _ σN ⟫ Proof.compCongR ratNeg (ratPow2InvSubst σN Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _))))
    let eqLimOut : (limCutU ∘ (Mor.fst (X := Γ₀) (Y := ℚₜ) ∘ Mor.fst)) ≅ (limCutU ∘ Mor.pair s2 r2) :=
      Proof.compCongR limCutU (Protop.Proof.sym (Protop.Proof.leftId (Mor.fst ∘ Mor.fst)) ⟫
        Proof.compCongL (Protop.Proof.sym Proof.pairEta) (Mor.fst ∘ Mor.fst) ⟫
        Protop.Proof.pairComp Mor.fst Mor.snd (Mor.fst ∘ Mor.fst) ⟫
        Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst)))
    let hStep2 : D₂ ⊢ₜ (limCutU ∘ (Mor.fst ∘ Mor.fst)) :=
      entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym (eqLimOut ⟫ limCutUSubst s2 r2))
        (existsIntroCtx n (entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym eqLimN) hCutR))
    existsElimCtx (entailsRefl (existsₜ rhsBody))
      (existsElimCtx hExN (entailsCong (Protop.Proof.refl D₂) (Protop.Proof.sym (Protop.Proof.ass limCutU Mor.fst Mor.fst)) hStep2))
  forallIntroValid (iffIntroValid hExRhs hRhsEx))
  (by dsimp only; exact forallIntroValid_extEq _)

private def limOrd :
    Valid (forallₜ (Γ := CauchyDSeq) (X := ℚₜ ×ₜ ℚₜ)
      (((limCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∧ₜ (limCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) ⇒ₜ
       ((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ (ℚₜ ×ₜ ℚₜ)
  let Γ₁ := Γ₀ ×ₜ Ob.nat
  let Γ₂ := Γ₁ ×ₜ Ob.nat
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let ant : Pred Γ₀ := (limCutL ∘ Mor.pair s q) ∧ₜ (limCutU ∘ Mor.pair s r)
  let hExM : ant ⊢ₜ existsₜ (X := Ob.nat) (limCutLBody s q) :=
    entailsCong (Protop.Proof.refl ant) (limCutLSubst s q) (andElim1 _ _)
  let C₁ : Pred Γ₁ := (ant ∘ Mor.fst) ∧ₜ limCutLBody s q
  let s1 := s ∘ Mor.fst (Y := Ob.nat); let q1 := q ∘ Mor.fst (Y := Ob.nat); let r1 := r ∘ Mor.fst (Y := Ob.nat)
  let m1 : Γ₁ ⟶ Ob.nat := Mor.snd
  let hExN : C₁ ⊢ₜ existsₜ (X := Ob.nat) (limCutUBody s1 r1) :=
    entailsTrans (andElim1 (ant ∘ Mor.fst) _)
      (entailsCong (Protop.Proof.refl (ant ∘ Mor.fst)) (limCutUSubst s1 r1)
        (entailsCong (Protop.Proof.refl (ant ∘ Mor.fst))
          (Protop.Proof.ass limCutU _ Mor.fst ⟫ Proof.compCongR limCutU (Protop.Proof.pairComp s r Mor.fst))
          (entailsSubst Mor.fst (andElim2 _ _))))
  let C₂ : Pred Γ₂ := (C₁ ∘ Mor.fst) ∧ₜ limCutUBody s1 r1
  let s2 := s1 ∘ Mor.fst (Y := Ob.nat); let q2 := q1 ∘ Mor.fst (Y := Ob.nat)
  let r2 := r1 ∘ Mor.fst (Y := Ob.nat); let m2 := m1 ∘ Mor.fst (Y := Ob.nat); let n2 : Γ₂ ⟶ Ob.nat := Mor.snd
  let hLm : C₂ ⊢ₜ cutL (cauchyDAt s2 m2) (q2 +ᵣ ratPow2InvT m2) :=
    entailsTrans (andElim1 (C₁ ∘ Mor.fst) _)
      (entailsCong (Protop.Proof.refl (C₁ ∘ Mor.fst))
        (cutLSubst Mor.fst _ _ ⟫ cutLCong (cauchyDAtSubst Mor.fst s1 m1)
          (binComp ratAdd Mor.fst q1 (ratPow2InvT m1) ⟫ binCong ratAdd (Protop.Proof.refl q2) (ratPow2InvSubst Mor.fst m1)))
        (entailsSubst Mor.fst (andElim2 (ant ∘ Mor.fst) _)))
  let hUn : C₂ ⊢ₜ cutU (cauchyDAt s2 n2) (r2 -ᵣ ratPow2InvT n2) := andElim2 (C₁ ∘ Mor.fst) _
  let hMod := cauchyDModulus C₂ s2 m2 n2
  let hLnRaw := realDDistCutL hMod hLm
  let pSubEq : ((q2 +ᵣ ratPow2InvT m2) -ᵣ (ratPow2InvT m2 +ᵣ ratPow2InvT n2)) ≅ (q2 -ᵣ ratPow2InvT n2) :=
    ratPoly3 q2 (ratPow2InvT m2) (ratPow2InvT n2) (.sub (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 2))) (.sub (.atom 0) (.atom 2)) rfl
  let hLn : C₂ ⊢ₜ cutL (cauchyDAt s2 n2) (q2 -ᵣ ratPow2InvT n2) :=
    entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.refl (cauchyDAt s2 n2)) pSubEq) hLnRaw
  let hOrdN : C₂ ⊢ₜ ((q2 -ᵣ ratPow2InvT n2) <ᵣ (r2 -ᵣ ratPow2InvT n2)) := realDOrdered hLn hUn
  let hQ2LtR2 : C₂ ⊢ₜ (q2 <ᵣ r2) :=
    predCong (ratLtCong
      (ratPoly2 q2 (ratPow2InvT n2) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl)
      (ratPoly2 r2 (ratPow2InvT n2) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
      (ratAddLtMonoL hOrdN (ratPow2InvT n2))
  let hTarget2 : C₂ ⊢ₜ ((q <ᵣ r) ∘ (Mor.fst ∘ Mor.fst)) :=
    entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (ratLtSubst (Mor.fst ∘ Mor.fst) q r ⟫
      ratLtCong (Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)) (Protop.Proof.sym (Protop.Proof.ass r Mor.fst Mor.fst)))) hQ2LtR2
  let hStep1 : C₁ ⊢ₜ ((q <ᵣ r) ∘ Mor.fst) :=
    existsElimCtx hExN (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (Protop.Proof.ass (q <ᵣ r) Mor.fst Mor.fst)) hTarget2)
  forallIntroValid (impIntroValid (existsElimCtx hExM hStep1)))
  (by dsimp only; exact forallIntroValid_extEq _)

private def limLoc :
    Valid (forallₜ (Γ := CauchyDSeq) (X := ℚₜ ×ₜ ℚₜ)
      (((Mor.fst ∘ Mor.snd) <ᵣ (Mor.snd ∘ Mor.snd)) ⇒ₜ
       ((limCutL ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) ∨ₜ (limCutU ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ (ℚₜ ×ₜ ℚₜ)
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let q : Γ₀ ⟶ ℚₜ := Mor.fst ∘ Mor.snd
  let r : Γ₀ ⟶ ℚₜ := Mor.snd ∘ Mor.snd
  let C : Pred Γ₀ := q <ᵣ r
  let δ := r -ᵣ q
  let hDeltaPos : C ⊢ₜ (ratZeroT <ᵣ δ) := iffValidFwd (ratSubPosIff q r) (entailsRefl C)
  let k := ratPow2InvWitnessFast δ
  let n := natSucT k
  let pn := ratPow2InvT n
  let h2PnLtDelta : C ⊢ₜ ((pn +ᵣ pn) <ᵣ δ) :=
    predCong (ratLtCong (Protop.Proof.sym (ratPow2InvHalf_cong k)) (Protop.Proof.refl δ)) (ratPow2InvLtFast hDeltaPos)
  let hQLtRSub : C ⊢ₜ ((q +ᵣ pn) <ᵣ (r -ᵣ pn)) :=
    predCong (ratLtCong
      (ratPoly2 q pn (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl)
      (ratPoly3 q pn r (.sub (.add (.atom 0) (.sub (.atom 2) (.atom 0))) (.atom 1)) (.sub (.atom 2) (.atom 1)) rfl))
      (ratAddLtMonoL (ratAddLtMonoR q h2PnLtDelta) (ratNegT pn))
  let hLoc := realDLocated (cauchyDAt s n) hQLtRSub
  let σ : Γ₀ ⟶ (Γ₀ ×ₜ Ob.nat) := Mor.pair (Mor.id (X := Γ₀)) n
  let eqBodyL : (limCutLBody s q ∘ σ) ≅ cutL (cauchyDAt s n) (q +ᵣ pn) :=
    cutLSubst σ _ _ ⟫
    cutLCong (cauchyDAtSubst σ _ _ ⟫
      cauchyDAtCong (Protop.Proof.ass s Mor.fst σ ⟫ Proof.compCongR s (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s) (Protop.Proof.pair2 _ _))
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd (Protop.Proof.ass q Mor.fst σ ⟫ Proof.compCongR q (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId q)
        (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)))
  let eqBodyU : (limCutUBody s r ∘ σ) ≅ cutU (cauchyDAt s n) (r -ᵣ pn) :=
    cutUSubst σ _ _ ⟫
    cutUCong (cauchyDAtSubst σ _ _ ⟫
      cauchyDAtCong (Protop.Proof.ass s Mor.fst σ ⟫ Proof.compCongR s (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s) (Protop.Proof.pair2 _ _))
      (binComp ratAdd σ _ _ ⟫ binCong ratAdd (Protop.Proof.ass r Mor.fst σ ⟫ Proof.compCongR r (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId r)
        (Protop.Proof.ass ratNeg _ σ ⟫ Proof.compCongR ratNeg (ratPow2InvSubst σ Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _))))
  let hLeft : (C ∧ₜ cutL (cauchyDAt s n) (q +ᵣ pn)) ⊢ₜ ((limCutL ∘ Mor.pair s q) ∨ₜ (limCutU ∘ Mor.pair s r)) :=
    orIntro1Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (limCutLSubst s q))
      (existsIntroCtx n (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyL) (andElim2 _ _))))
  let hRight : (C ∧ₜ cutU (cauchyDAt s n) (r -ᵣ pn)) ⊢ₜ ((limCutL ∘ Mor.pair s q) ∨ₜ (limCutU ∘ Mor.pair s r)) :=
    orIntro2Ctx (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (limCutUSubst s r))
      (existsIntroCtx n (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyU) (andElim2 _ _))))
  forallIntroValid (impIntroValid (orElimCtx hLoc hLeft hRight)))
  (by dsimp only; exact forallIntroValid_extEq _)

private theorem limAxioms_isPure :
    limInhL.isPure = Bool.true ∧ limInhU.isPure = Bool.true ∧
    limRoundL.isPure = Bool.true ∧ limRoundU.isPure = Bool.true ∧
    limOrd.isPure = Bool.true ∧ limLoc.isPure = Bool.true := by
  have ⟨_, _, _⟩ := @limCutHelpers_isPure
  have _ := @realDInhabitedL_isPure; have _ := @realDInhabitedU_isPure
  have _ := @realDRoundedLFwd_isPure; have _ := @realDRoundedUFwd_isPure
  have _ := @realDDownL_isPure; have _ := @realDUpU_isPure; have _ := @realDOrdered_isPure; have _ := @realDLocated_isPure
  have _ := @cauchyDModulus_isPure; have _ := @realDDistCutL_isPure
  have _ := @cauchyDAtSubst_isPure; have _ := @cauchyDAtCong_isPure
  have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratPow2InvLtFast_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @ratPow2InvWitnessFast_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure
  have _ := @iffValidFwd_isPure; have _ := @predCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure; have _ := @cutUSubst_isPure; have _ := @cutUCong_isPure
  have _ := @natZeroSubst_isPure; have _ := @natZeroT_isPure; have _ := @natSucT_isPure
  have _ := cauchyDSeq_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := ratLtOp_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def realDLim : CauchyDSeq ⟶ ℝ_D := Mor.delayOther (fun () =>
  realDMk limCutL limCutU limInhL limInhU limRoundL limRoundU limOrd limLoc)
  (by dsimp only [realDMk, compLift]; rfl)

theorem realDLim_isPure : realDLim.isPure = Bool.true := by
  have ⟨_, _, _⟩ := @limCutHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := limAxioms_isPure
  have _ := @realDMk_isPure; have _ := cauchyDSeq_isPure; have _ := ratOb_isPure
  prove_pure

def realDLimL_cong {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (q : Γ ⟶ ℚₜ) :
    cutL (realDLim ∘ s) q ≅ existsₜ (X := Ob.nat) (limCutLBody s q) :=
  realDMkCompL_cong limCutL limCutU s q ⟫ limCutLSubst s q

def realDLimU_cong {Γ : Ob} (s : Γ ⟶ CauchyDSeq) (r : Γ ⟶ ℚₜ) :
    cutU (realDLim ∘ s) r ≅ existsₜ (X := Ob.nat) (limCutUBody s r) :=
  realDMkCompU_cong limCutL limCutU s r ⟫ limCutUSubst s r

theorem realDLimL_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchyDSeq} {q : Γ ⟶ ℚₜ}
    (hs : s.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (realDLimL_cong s q).isPure = Bool.true := by
  have ⟨_, _, _⟩ := @limCutHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := limAxioms_isPure
  have _ := @realDMkCompL_cong_isPure; have _ := cauchyDSeq_isPure; have _ := ratOb_isPure
  prove_pure

theorem realDLimU_cong_isPure {Γ : Ob} {s : Γ ⟶ CauchyDSeq} {r : Γ ⟶ ℚₜ}
    (hs : s.isPure = Bool.true) (hr : r.isPure = Bool.true) :
    (realDLimU_cong s r).isPure = Bool.true := by
  have ⟨_, _, _⟩ := @limCutHelpers_isPure
  have ⟨_, _, _, _, _, _⟩ := limAxioms_isPure
  have _ := @realDMkCompU_cong_isPure; have _ := cauchyDSeq_isPure; have _ := ratOb_isPure
  prove_pure

private def realDLimSpecHalf1 :
    let Γ₀ := CauchyDSeq ×ₜ Ob.nat
    let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
    let n : Γ₀ ⟶ Ob.nat := Mor.snd
    tt (Γ := Γ₀) ⊢ₜ ((realDLim ∘ s) ≤d (cauchyDAt s n +d realDOfRat (ratPow2InvT n))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ Ob.nat
  let Γ₁ := Γ₀ ×ₜ ℚₜ
  let Γ₂ := Γ₁ ×ₜ Ob.nat
  let Γ₃ := Γ₂ ×ₜ ℚₜ
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let n : Γ₀ ⟶ Ob.nat := Mor.snd
  let e_n := ratPow2InvT n
  let s1 := s ∘ Mor.fst (Y := ℚₜ); let n1 := n ∘ Mor.fst (Y := ℚₜ); let q : Γ₁ ⟶ ℚₜ := Mor.snd
  let lhs1 := (tt (Γ := Γ₀) ∘ Mor.fst) ∧ₜ cutL ((realDLim ∘ s) ∘ Mor.fst) q
  let hExM : lhs1 ⊢ₜ existsₜ (X := Ob.nat) (limCutLBody s1 q) :=
    entailsCong (Protop.Proof.refl lhs1) (cutLCong (Protop.Proof.ass realDLim s Mor.fst) (Protop.Proof.refl q) ⟫ realDLimL_cong s1 q)
      (andElim2 (tt (Γ := Γ₀) ∘ Mor.fst) (cutL ((realDLim ∘ s) ∘ Mor.fst) q))
  let C₂ : Pred Γ₂ := (lhs1 ∘ Mor.fst) ∧ₜ limCutLBody s1 q
  let s2 := s1 ∘ Mor.fst (Y := Ob.nat); let n2 := n1 ∘ Mor.fst (Y := Ob.nat)
  let q2 := q ∘ Mor.fst (Y := Ob.nat); let m2 : Γ₂ ⟶ Ob.nat := Mor.snd
  let hRd := realDRoundedLFwd (andElim2 (lhs1 ∘ Mor.fst) (limCutLBody s1 q))
  let C₃ : Pred Γ₃ := (C₂ ∘ Mor.fst) ∧ₜ ((((q2 +ᵣ ratPow2InvT m2) ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (cauchyDAt s2 m2 ∘ Mor.fst) Mor.snd)
  let p : Γ₃ ⟶ ℚₜ := Mor.snd
  let s3 := s2 ∘ Mor.fst (Y := ℚₜ); let n3 := n2 ∘ Mor.fst (Y := ℚₜ)
  let q3 := q2 ∘ Mor.fst (Y := ℚₜ); let m3 := m2 ∘ Mor.fst (Y := ℚₜ)
  let e3 := ratPow2InvT n3
  let hConj := andElim2 (C₂ ∘ Mor.fst) _
  let hQSumLtP : C₃ ⊢ₜ ((q3 +ᵣ ratPow2InvT m3) <ᵣ p) :=
    entailsCong (Protop.Proof.refl C₃)
      (ratLtCong (binComp ratAdd Mor.fst q2 (ratPow2InvT m2) ⟫ binCong ratAdd (Protop.Proof.refl q3) (ratPow2InvSubst Mor.fst m2)) (Protop.Proof.refl p))
      (andElim1Ctx hConj)
  let hLmP : C₃ ⊢ₜ cutL (cauchyDAt s3 m3) p :=
    entailsCong (Protop.Proof.refl C₃) (cutLCong (cauchyDAtSubst Mor.fst s2 m2) (Protop.Proof.refl p)) (andElim2Ctx hConj)
  let hMod := cauchyDModulus C₃ s3 m3 n3
  let hLnA : C₃ ⊢ₜ cutL (cauchyDAt s3 n3) (p -ᵣ (ratPow2InvT m3 +ᵣ e3)) := realDDistCutL hMod hLmP
  let a := p -ᵣ (ratPow2InvT m3 +ᵣ e3)
  let δ := p -ᵣ (q3 +ᵣ ratPow2InvT m3)
  let hDeltaPos : C₃ ⊢ₜ (ratZeroT <ᵣ δ) := iffValidFwd (ratSubPosIff (q3 +ᵣ ratPow2InvT m3) p) hQSumLtP
  let hE3Pos : C₃ ⊢ₜ (ratZeroT <ᵣ e3) := ratPow2InvPos C₃ n3
  let m_min := ratMin e3 δ
  let hMinPos : C₃ ⊢ₜ (ratZeroT <ᵣ m_min) := ratMinPos hE3Pos hDeltaPos
  let hM := ratHalf m_min
  let hHMPos : C₃ ⊢ₜ (ratZeroT <ᵣ hM) := ratMulPos hMinPos (ratPow2InvPos C₃ (natSucT natZeroT))
  let hHMLtM : C₃ ⊢ₜ (hM <ᵣ m_min) :=
    predCong (ratLtCong (ratAddZeroR_cong hM) (ratHalfAddSelf_cong m_min)) (ratAddLtMonoR hM hHMPos)
  let hMinSpec := andElim1Ctx (ratMinSpec C₃ e3 δ)
  let hHMLtDelta : C₃ ⊢ₜ (hM <ᵣ δ) := ratLtOfLtOfLe hHMLtM (andElim2Ctx hMinSpec)
  let b := e3 -ᵣ hM
  let hBLtE3 : C₃ ⊢ₜ (b <ᵣ e3) :=
    let hNegHMLt0 : C₃ ⊢ₜ (ratNegT hM <ᵣ ratZeroT) :=
      predCong (ratLtCong (ratAddZeroL_cong (ratNegT hM)) (ratPoly1 hM (.add (.atom 0) (.neg (.atom 0))) .zero rfl))
        (ratAddLtMonoL hHMPos (ratNegT hM))
    predCong (ratLtCong (Protop.Proof.refl b) (ratAddZeroR_cong e3)) (ratAddLtMonoR e3 hNegHMLt0)
  let hCutB : C₃ ⊢ₜ cutL (realDOfRat e3) b :=
    entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (realDOfRatL_cong e3 b)) hBLtE3
  let hQLtAB : C₃ ⊢ₜ (q3 <ᵣ (a +ᵣ b)) :=
    let hAdd := ratAddLtMonoR (q3 -ᵣ hM) hHMLtDelta
    let eqL : ((q3 -ᵣ hM) +ᵣ hM) ≅ q3 := ratPoly2 q3 hM (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
    let eqR : ((q3 -ᵣ hM) +ᵣ δ) ≅ (a +ᵣ b) :=
      ratPoly4 q3 hM p (ratPow2InvT m3)
        (.add (.sub (.atom 0) (.atom 1)) (.sub (.atom 2) (.add (.atom 0) (.atom 3))))
        (.sub (.atom 2) (.add (.atom 3) (.atom 1))) rfl ⟫
      ratPoly4 p (ratPow2InvT m3) e3 hM
        (.sub (.atom 0) (.add (.atom 1) (.atom 3)))
        (.add (.sub (.atom 0) (.add (.atom 1) (.atom 2))) (.sub (.atom 2) (.atom 3))) rfl
    predCong (ratLtCong eqL eqR) hAdd
  let hSum3 : C₃ ⊢ₜ cutL (cauchyDAt s3 n3 +d realDOfRat e3) q3 :=
    entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym (realDAddL_cong (cauchyDAt s3 n3) (realDOfRat e3) q3))
      (addCutLBodyIntro hLnA hCutB hQLtAB)
  let pS3 : (s ∘ (Mor.fst ∘ (Mor.fst ∘ Mor.fst))) ≅ s3 :=
    Protop.Proof.sym (Protop.Proof.ass s Mor.fst (Mor.fst ∘ Mor.fst)) ⟫
    Protop.Proof.sym (Protop.Proof.ass s1 Mor.fst Mor.fst)
  let pN3 : (n ∘ (Mor.fst ∘ (Mor.fst ∘ Mor.fst))) ≅ n3 :=
    Protop.Proof.sym (Protop.Proof.ass n Mor.fst (Mor.fst ∘ Mor.fst)) ⟫
    Protop.Proof.sym (Protop.Proof.ass n1 Mor.fst Mor.fst)
  let pQ3 : (q ∘ (Mor.fst ∘ Mor.fst)) ≅ q3 := Protop.Proof.sym (Protop.Proof.ass q Mor.fst Mor.fst)
  let eqOut3 : ((cutL ((cauchyDAt s n +d realDOfRat e_n) ∘ Mor.fst) q ∘ Mor.fst) ∘ Mor.fst) ≅
      cutL (cauchyDAt s3 n3 +d realDOfRat e3) q3 :=
    Protop.Proof.ass (cutL ((cauchyDAt s n +d realDOfRat e_n) ∘ Mor.fst) q) Mor.fst Mor.fst ⟫
    cutLSubst (Mor.fst ∘ Mor.fst) _ q ⟫ cutLCong
      (Protop.Proof.ass (cauchyDAt s n +d realDOfRat e_n) Mor.fst (Mor.fst ∘ Mor.fst) ⟫
       Protop.Proof.ass realDAdd (Mor.pair (cauchyDAt s n) (realDOfRat e_n)) _ ⟫ Proof.compCongR realDAdd
        (Protop.Proof.pairComp (cauchyDAt s n) (realDOfRat e_n) _ ⟫ Protop.Proof.pairCong
          (cauchyDAtSubst _ s n ⟫ cauchyDAtCong pS3 pN3)
          (Protop.Proof.ass realDOfRatMor e_n _ ⟫ Proof.compCongR realDOfRatMor
            (ratPow2InvSubst _ n ⟫ ratPow2InvCong pN3)))) pQ3
  let hStep3 : C₃ ⊢ₜ ((cutL ((cauchyDAt s n +d realDOfRat e_n) ∘ Mor.fst) q ∘ Mor.fst) ∘ Mor.fst) :=
    entailsCong (Protop.Proof.refl C₃) (Protop.Proof.sym eqOut3) hSum3
  let hStep2 : C₂ ⊢ₜ (cutL ((cauchyDAt s n +d realDOfRat e_n) ∘ Mor.fst) q ∘ Mor.fst) :=
    existsElimCtx hRd hStep3
  realDLeIntro (existsElimCtx hExM hStep2))
  (by dsimp only [realDLeIntro]; exact entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _))

private def realDLimSpecHalf2 :
    let Γ₀ := CauchyDSeq ×ₜ Ob.nat
    let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
    let n : Γ₀ ⟶ Ob.nat := Mor.snd
    tt (Γ := Γ₀) ⊢ₜ (cauchyDAt s n ≤d ((realDLim ∘ s) +d realDOfRat (ratPow2InvT n))) := Protop.Proof.delayFalse (fun () =>
  let Γ₀ := CauchyDSeq ×ₜ Ob.nat
  let Γ₁ := Γ₀ ×ₜ ℚₜ
  let Γ₂ := Γ₁ ×ₜ ℚₜ
  let s : Γ₀ ⟶ CauchyDSeq := Mor.fst
  let n : Γ₀ ⟶ Ob.nat := Mor.snd
  let e_n := ratPow2InvT n
  let s1 := s ∘ Mor.fst (Y := ℚₜ); let n1 := n ∘ Mor.fst (Y := ℚₜ); let q : Γ₁ ⟶ ℚₜ := Mor.snd
  let lhs1 := (tt (Γ := Γ₀) ∘ Mor.fst) ∧ₜ cutL (cauchyDAt s n ∘ Mor.fst) q
  let hRd := realDRoundedLFwd (entailsCong (Protop.Proof.refl lhs1) (cutLCong (cauchyDAtSubst Mor.fst s n) (Protop.Proof.refl q))
    (andElim2 (tt (Γ := Γ₀) ∘ Mor.fst) (cutL (cauchyDAt s n ∘ Mor.fst) q)))
  let C₂ : Pred Γ₂ := (lhs1 ∘ Mor.fst) ∧ₜ (((q ∘ Mor.fst) <ᵣ Mor.snd) ∧ₜ cutL (cauchyDAt s1 n1 ∘ Mor.fst) Mor.snd)
  let p : Γ₂ ⟶ ℚₜ := Mor.snd
  let s2 := s1 ∘ Mor.fst (Y := ℚₜ); let n2 := n1 ∘ Mor.fst (Y := ℚₜ); let q2 := q ∘ Mor.fst (Y := ℚₜ)
  let e2 := ratPow2InvT n2
  let hConj := andElim2 (lhs1 ∘ Mor.fst) _
  let hQ2LtP := andElim1Ctx hConj
  let hLnP : C₂ ⊢ₜ cutL (cauchyDAt s2 n2) p :=
    entailsCong (Protop.Proof.refl C₂) (cutLCong (cauchyDAtSubst Mor.fst s1 n1) (Protop.Proof.refl p)) (andElim2Ctx hConj)
  let δ := p -ᵣ q2
  let hDeltaPos : C₂ ⊢ₜ (ratZeroT <ᵣ δ) := iffValidFwd (ratSubPosIff q2 p) hQ2LtP
  let hDelta2 := ratHalf δ
  let hHD2Pos : C₂ ⊢ₜ (ratZeroT <ᵣ hDelta2) := ratMulPos hDeltaPos (ratPow2InvPos C₂ (natSucT natZeroT))
  let hDelta4 := ratHalf hDelta2
  let hHD4Pos : C₂ ⊢ₜ (ratZeroT <ᵣ hDelta4) := ratMulPos hHD2Pos (ratPow2InvPos C₂ (natSucT natZeroT))
  let k := ratPow2InvWitnessFast hDelta4
  let pk := ratPow2InvT k
  let hPkLtD4 : C₂ ⊢ₜ (pk <ᵣ hDelta4) := ratPow2InvLtFast hHD4Pos
  let h2PkLtD2 : C₂ ⊢ₜ ((pk +ᵣ pk) <ᵣ hDelta2) :=
    predCong (ratLtCong (Protop.Proof.refl (pk +ᵣ pk)) (ratHalfAddSelf_cong hDelta2))
      (ratLtTrans (ratAddLtMonoL hPkLtD4 pk) (ratAddLtMonoR hDelta4 hPkLtD4))
  let hMod := cauchyDModulus C₂ s2 n2 k
  let hLkSub := realDDistCutL hMod hLnP
  let a := p -ᵣ (e2 +ᵣ (pk +ᵣ pk))
  let σK := Mor.pair (Mor.id (X := Γ₂)) k
  let eqBodyK : (limCutLBody s2 a ∘ σK) ≅ cutL (cauchyDAt s2 k) (a +ᵣ pk) :=
    cutLSubst σK _ _ ⟫ cutLCong
      (cauchyDAtSubst σK (s2 ∘ Mor.fst) Mor.snd ⟫
       cauchyDAtCong (Protop.Proof.ass s2 Mor.fst σK ⟫ Proof.compCongR s2 (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId s2) (Protop.Proof.pair2 _ _))
      (binComp ratAdd σK _ _ ⟫ binCong ratAdd (Protop.Proof.ass a Mor.fst σK ⟫ Proof.compCongR a (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId a)
        (ratPow2InvSubst σK Mor.snd ⟫ ratPow2InvCong (Protop.Proof.pair2 _ _)))
  let hLkAPk : C₂ ⊢ₜ cutL (cauchyDAt s2 k) (a +ᵣ pk) :=
    entailsCong (Protop.Proof.refl C₂) (cutLCong (Protop.Proof.refl (cauchyDAt s2 k))
      (ratPoly3 p e2 pk (.sub (.atom 0) (.add (.atom 1) (.atom 2))) (.add (.sub (.atom 0) (.add (.atom 1) (.add (.atom 2) (.atom 2)))) (.atom 2)) rfl)) hLkSub
  let hCutLimA : C₂ ⊢ₜ cutL (realDLim ∘ s2) a :=
    entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDLimL_cong s2 a))
      (existsIntroCtx k (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqBodyK) hLkAPk))
  let hE2Pos : C₂ ⊢ₜ (ratZeroT <ᵣ e2) := ratPow2InvPos C₂ n2
  let m_min := ratMin e2 hDelta2
  let hMinPos : C₂ ⊢ₜ (ratZeroT <ᵣ m_min) := ratMinPos hE2Pos hHD2Pos
  let hM := ratHalf m_min
  let hHMPos : C₂ ⊢ₜ (ratZeroT <ᵣ hM) := ratMulPos hMinPos (ratPow2InvPos C₂ (natSucT natZeroT))
  let hHMLtM : C₂ ⊢ₜ (hM <ᵣ m_min) :=
    predCong (ratLtCong (ratAddZeroR_cong hM) (ratHalfAddSelf_cong m_min)) (ratAddLtMonoR hM hHMPos)
  let hMinSpec := andElim1Ctx (ratMinSpec C₂ e2 hDelta2)
  let hHMLtD2 : C₂ ⊢ₜ (hM <ᵣ hDelta2) := ratLtOfLtOfLe hHMLtM (andElim2Ctx hMinSpec)
  let b := e2 -ᵣ hM
  let hBLtE2 : C₂ ⊢ₜ (b <ᵣ e2) :=
    let hNegHMLt0 : C₂ ⊢ₜ (ratNegT hM <ᵣ ratZeroT) :=
      predCong (ratLtCong (ratAddZeroL_cong (ratNegT hM)) (ratPoly1 hM (.add (.atom 0) (.neg (.atom 0))) .zero rfl))
        (ratAddLtMonoL hHMPos (ratNegT hM))
    predCong (ratLtCong (Protop.Proof.refl b) (ratAddZeroR_cong e2)) (ratAddLtMonoR e2 hNegHMLt0)
  let hCutB : C₂ ⊢ₜ cutL (realDOfRat e2) b :=
    entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDOfRatL_cong e2 b)) hBLtE2
  let hSumSmall : C₂ ⊢ₜ (((pk +ᵣ pk) +ᵣ hM) <ᵣ δ) :=
    predCong (ratLtCong (Protop.Proof.refl ((pk +ᵣ pk) +ᵣ hM)) (ratHalfAddSelf_cong δ))
      (ratLtTrans (ratAddLtMonoL h2PkLtD2 hM) (ratAddLtMonoR hDelta2 hHMLtD2))
  let hQLtAB : C₂ ⊢ₜ (q2 <ᵣ (a +ᵣ b)) :=
    let hSub := ratAddLtMonoR (q2 -ᵣ ((pk +ᵣ pk) +ᵣ hM)) hSumSmall
    let eqL : ((q2 -ᵣ ((pk +ᵣ pk) +ᵣ hM)) +ᵣ ((pk +ᵣ pk) +ᵣ hM)) ≅ q2 :=
      ratPoly2 q2 ((pk +ᵣ pk) +ᵣ hM) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
    let eqR : ((q2 -ᵣ ((pk +ᵣ pk) +ᵣ hM)) +ᵣ δ) ≅ (a +ᵣ b) :=
      ratPoly4 q2 pk hM p
        (.add (.sub (.atom 0) (.add (.add (.atom 1) (.atom 1)) (.atom 2))) (.sub (.atom 3) (.atom 0)))
        (.sub (.atom 3) (.add (.add (.atom 1) (.atom 1)) (.atom 2))) rfl ⟫
      ratPoly4 p e2 pk hM
        (.sub (.atom 0) (.add (.add (.atom 2) (.atom 2)) (.atom 3)))
        (.add (.sub (.atom 0) (.add (.atom 1) (.add (.atom 2) (.atom 2)))) (.sub (.atom 1) (.atom 3))) rfl
    predCong (ratLtCong eqL eqR) hSub
  let hSum2 : C₂ ⊢ₜ cutL ((realDLim ∘ s2) +d realDOfRat e2) q2 :=
    entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym (realDAddL_cong (realDLim ∘ s2) (realDOfRat e2) q2))
      (addCutLBodyIntro hCutLimA hCutB hQLtAB)
  let pS2 : (s ∘ (Mor.fst ∘ Mor.fst)) ≅ s2 := Protop.Proof.sym (Protop.Proof.ass s Mor.fst Mor.fst)
  let pN2 : (n ∘ (Mor.fst ∘ Mor.fst)) ≅ n2 := Protop.Proof.sym (Protop.Proof.ass n Mor.fst Mor.fst)
  let eqOut2 : (cutL (((realDLim ∘ s) +d realDOfRat e_n) ∘ Mor.fst) q ∘ Mor.fst) ≅
      cutL ((realDLim ∘ s2) +d realDOfRat e2) q2 :=
    cutLSubst Mor.fst _ q ⟫ cutLCong
      (Protop.Proof.ass ((realDLim ∘ s) +d realDOfRat e_n) Mor.fst Mor.fst ⟫
       Protop.Proof.ass realDAdd _ (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDAdd
        (Protop.Proof.pairComp (realDLim ∘ s) (realDOfRat e_n) (Mor.fst ∘ Mor.fst) ⟫ Protop.Proof.pairCong
          (Protop.Proof.ass realDLim s (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDLim pS2)
          (Protop.Proof.ass realDOfRatMor e_n (Mor.fst ∘ Mor.fst) ⟫ Proof.compCongR realDOfRatMor
            (ratPow2InvSubst (Mor.fst ∘ Mor.fst) n ⟫ ratPow2InvCong pN2))))
      (Protop.Proof.refl q2)
  realDLeIntro (existsElimCtx hRd (entailsCong (Protop.Proof.refl C₂) (Protop.Proof.sym eqOut2) hSum2)))
  (by dsimp only [realDLeIntro]; exact entailsCong_extEq_of_h _ _ _ (forallIntro_extEq _))

private theorem realDLimSpecHelpers_isPure :
    realDLimSpecHalf1.isPure = Bool.true ∧ realDLimSpecHalf2.isPure = Bool.true := by
  have ⟨_, _⟩ := addCutHelpers_isPure
  have ⟨_, _, _⟩ := @limCutHelpers_isPure
  have _ := realDLim_isPure; have _ := @realDLimL_cong_isPure
  have _ := @realDLeIntro_isPure; have _ := @realDRoundedLFwd_isPure
  have _ := @cauchyDModulus_isPure; have _ := @realDDistCutL_isPure
  have _ := @realDAddL_cong_isPure; have _ := @addCutLBodyIntro_isPure; have _ := @realDOfRatL_cong_isPure
  have _ := @ratSubPosIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvLtFast_isPure
  have _ := @ratPow2InvWitnessFast_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have _ := @ratMinPos_isPure; have _ := @ratMinSpec_isPure; have _ := @ratMulPos_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratLtTrans_isPure; have _ := @ratAddLtMonoL_isPure; have _ := @ratAddLtMonoR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure; have _ := @ratHalfAddSelf_cong_isPure; have _ := @ratHalf_isPure
  have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := ratRingOps_isPure; have _ := @iffValidFwd_isPure; have _ := @predCong_isPure
  have _ := @cutLSubst_isPure; have _ := @cutLCong_isPure
  have _ := @cauchyDAtSubst_isPure; have _ := @cauchyDAtCong_isPure
  have _ := @natZeroT_isPure; have _ := @natSucT_isPure
  have _ := cauchyDSeq_isPure; have _ := realDOb_isPure; have _ := ratOb_isPure; have _ := realDInc_isPure
  have _ := realDAdd_isPure; have _ := realDOfRatMor_isPure; have _ := ratLtOp_isPure; have _ := ratAdd_isPure
  have _ := ratNeg_isPure; have _ := ratPow2Inv_isPure
  exact ⟨by prove_pure, by prove_pure⟩

def realDLimSpec :
    Valid (forallₜ (Γ := CauchyDSeq) (X := Ob.nat)
      (realDDistLe (realDLim ∘ Mor.fst) (cauchyDAt Mor.fst Mor.snd) (ratPow2InvT Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let s : (CauchyDSeq ×ₜ Ob.nat) ⟶ CauchyDSeq := Mor.fst
  let n : (CauchyDSeq ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let e_n := ratPow2InvT n
  let h1 := validOfTtEntails (iffValidBwd (realDSubLeIff (realDLim ∘ s) (cauchyDAt s n) (realDOfRat e_n)) realDLimSpecHalf1)
  let h2 := validOfTtEntails (iffValidBwd (realDSubLeIff (cauchyDAt s n) (realDLim ∘ s) (realDOfRat e_n)) realDLimSpecHalf2)
  forallIntroValid (andIntroValid h1 h2))
  (by dsimp only; exact forallIntroValid_extEq _)

theorem realDLimSpec_isPure : realDLimSpec.isPure = Bool.true := by
  have ⟨_, _⟩ := realDLimSpecHelpers_isPure
  have _ := @realDSubLeIff_isPure; have _ := @iffValidBwd_isPure
  have _ := cauchyDSeq_isPure; have _ := cauchyDInc_isPure; have _ := realDLim_isPure
  have _ := realDOb_isPure; have _ := ratOb_isPure
  have _ := realDAdd_isPure; have _ := realDNeg_isPure; have _ := realDLeOp_isPure; have _ := realDOfRatMor_isPure
  have _ := ratPow2Inv_isPure
  prove_pure

end Protop.Analysis



