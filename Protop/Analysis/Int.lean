import Protop.Analysis.Nat
import Protop.Internal.Colimits

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop.Internal

-- ============================================================
-- 1. Raw Integers as Pairs of Naturals and Quotient `ℤₜ`
-- ============================================================

def intRaw : Ob := Ob.nat ×ₜ Ob.nat

theorem intRaw_isPure : intRaw.isPure = Bool.true := rfl

def intRel : Pred (intRaw ×ₜ intRaw) :=
  ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) =ₜ
  ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst))

theorem intRel_isPure : intRel.isPure = Bool.true := by prove_pure

private def intRelRefl : Valid (intRel ∘ diag intRaw) := Protop.Proof.delay fun () =>
  let d := diag intRaw
  let lhsEq : (((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) ∘ d) ≅ (Mor.fst +ₙ Mor.snd) :=
    binComp add d (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
    binCong add
      (Protop.Proof.ass Mor.fst Mor.fst d ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst)
      (Protop.Proof.ass Mor.snd Mor.snd d ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd)
  let rhsEq : (((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)) ∘ d) ≅ (Mor.fst +ₙ Mor.snd) :=
    binComp add d (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
    binCong add
      (Protop.Proof.ass Mor.fst Mor.snd d ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.fst)
      (Protop.Proof.ass Mor.snd Mor.fst d ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id Mor.id) ⟫ Protop.Proof.rightId Mor.snd)
  let eqSub : (intRel ∘ d) ≅ ((Mor.fst +ₙ Mor.snd) =ₜ (Mor.fst +ₙ Mor.snd)) :=
    eqSubstMap d _ _ ⟫ eqCongTerm lhsEq rhsEq
  validCong (Protop.Proof.sym eqSub) (eqRefl (Mor.fst +ₙ Mor.snd))

private def intRelSymm : intRel ⊢ₜ (intRel ∘ swap) := Protop.Proof.delay fun () =>
  let s := swap (X := intRaw) (Y := intRaw)
  let lhsEq : (((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) ∘ s) ≅ ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)) :=
    binComp add s (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
    binCong add
      (Protop.Proof.ass Mor.fst Mor.fst s ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 Mor.snd Mor.fst))
      (Protop.Proof.ass Mor.snd Mor.snd s ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 Mor.snd Mor.fst))
  let rhsEq : (((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)) ∘ s) ≅ ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) :=
    binComp add s (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
    binCong add
      (Protop.Proof.ass Mor.fst Mor.snd s ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 Mor.snd Mor.fst))
      (Protop.Proof.ass Mor.snd Mor.fst s ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.snd Mor.fst))
  let eqSub : (intRel ∘ s) ≅ (((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)) =ₜ ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd))) :=
    eqSubstMap s _ _ ⟫ eqCongTerm lhsEq rhsEq
  entailsCong (Protop.Proof.refl intRel) (Protop.Proof.sym eqSub) (eqSymm (entailsRefl intRel))

private def intRelTrans :
    ((intRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst)) ∧ₜ
     (intRel ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ⊢ₜ
    (intRel ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) := Protop.Proof.delay fun () =>
  let ctx := (intRaw ×ₜ intRaw) ×ₜ intRaw
  let x : ctx ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ctx ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ctx ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let ant : Pred ctx := (intRel ∘ Mor.pair x y) ∧ₜ (intRel ∘ Mor.pair y z)
  let eqXY : (intRel ∘ Mor.pair x y) ≅ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    eqSubstMap (Mor.pair x y) _ _ ⟫
    eqCongTerm
      (binComp add (Mor.pair x y) (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 x y))
         (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 x y)))
      (binComp add (Mor.pair x y) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 x y))
         (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 x y)))
  let eqYZ : (intRel ∘ Mor.pair y z) ≅ ((a₂ +ₙ b₃) =ₜ (a₃ +ₙ b₂)) :=
    eqSubstMap (Mor.pair y z) _ _ ⟫
    eqCongTerm
      (binComp add (Mor.pair y z) (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 y z))
         (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 y z)))
      (binComp add (Mor.pair y z) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 y z))
         (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 y z)))
  let eqXZ : (intRel ∘ Mor.pair x z) ≅ ((a₁ +ₙ b₃) =ₜ (a₃ +ₙ b₁)) :=
    eqSubstMap (Mor.pair x z) _ _ ⟫
    eqCongTerm
      (binComp add (Mor.pair x z) (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 x z))
         (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 x z)))
      (binComp add (Mor.pair x z) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
       binCong add (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 x z))
         (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 x z)))
  let h1 : ant ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) := entailsCong (Protop.Proof.refl ant) eqXY (andElim1 _ _)
  let h2 : ant ⊢ₜ ((a₂ +ₙ b₃) =ₜ (a₃ +ₙ b₂)) := entailsCong (Protop.Proof.refl ant) eqYZ (andElim2 _ _)
  let hSum : ant ⊢ₜ (((a₁ +ₙ b₂) +ₙ (a₂ +ₙ b₃)) =ₜ ((a₂ +ₙ b₁) +ₙ (a₃ +ₙ b₂))) := eqBinCong add h1 h2
  let k := a₂ +ₙ b₂
  let hCancel : ant ⊢ₜ (((a₁ +ₙ b₃) +ₙ k) =ₜ ((a₃ +ₙ b₁) +ₙ k)) :=
    eqTrans
      (entailsOfValid ant (eqOfProof (natPoly4 a₁ b₂ a₂ b₃
        (.add (.add (.atom 0) (.atom 3)) (.add (.atom 2) (.atom 1)))
        (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))))
      (eqTrans hSum
        (entailsOfValid ant (eqOfProof (natPoly4 a₂ b₁ a₃ b₂
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.add (.atom 2) (.atom 1)) (.add (.atom 0) (.atom 3)))))))
  let h13 : ant ⊢ₜ ((a₁ +ₙ b₃) =ₜ (a₃ +ₙ b₁)) := addCancelR hCancel
  entailsCong (Protop.Proof.refl ant) (Protop.Proof.sym eqXZ) h13

private theorem intRelRefl_isPure : intRelRefl.isPure = Bool.true := by prove_pure
private theorem intRelSymm_isPure : intRelSymm.isPure = Bool.true := by prove_pure
private theorem intRelTrans_isPure : intRelTrans.isPure = Bool.true := by
  have _ := @addCancelR_isPure
  prove_pure

def intEquiv : EquivRel intRaw :=
  EquivRel.mk intRel intRelRefl intRelSymm intRelTrans

theorem intEquiv_isPure : intEquiv.isPure = Bool.true :=
  EquivRel.mk_isPure intRel_isPure intRelRefl_isPure intRelSymm_isPure intRelTrans_isPure

def ℤₜ : Ob := quotOb intEquiv

theorem intOb_isPure : ℤₜ.isPure = Bool.true :=
  quotOb_isPure intEquiv_isPure

def intProj : intRaw ⟶ ℤₜ := Mor.delayOther (fun () => quotProj intEquiv)
  (by dsimp only [quotProj, compLift]; rfl)

private theorem intProj_shape : intProj.shape = .other :=
  Mor.delayOther_shape _ _

theorem intProj_isPure : intProj.isPure = Bool.true :=
  Mor.delayOther_isPure (quotProj_isPure intEquiv_isPure)

def intPair {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ ℤₜ :=
  intProj ∘ Mor.pair a b

def intOfNatMor : Ob.nat ⟶ ℤₜ := Mor.delayOther (fun () =>
  intProj ∘ Mor.pair Mor.id natZeroT)
  (Mor.comp_shape_other _ _ intProj_shape)

private theorem intOfNatMor_shape : intOfNatMor.shape = .other :=
  Mor.delayOther_shape _ _

def intOfNat {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℤₜ :=
  intOfNatMor ∘ n

def intZeroUniv : Ob.top ⟶ ℤₜ := Mor.delayOther (fun () => intOfNatMor ∘ Mor.zero)
  (Mor.comp_shape_other _ _ intOfNatMor_shape)
def intOneUniv  : Ob.top ⟶ ℤₜ := Mor.delayOther (fun () => intOfNatMor ∘ Mor.numeral 1)
  (Mor.comp_shape_other _ _ intOfNatMor_shape)

def intZeroT {Γ : Ob} : Γ ⟶ ℤₜ := intZeroUniv ∘ Mor.bang Γ
def intOneT  {Γ : Ob} : Γ ⟶ ℤₜ := intOneUniv ∘ Mor.bang Γ
def intNumT  {Γ : Ob} (n : Nat) : Γ ⟶ ℤₜ := intOfNat (natNumT n)

theorem intPair_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intPair a b).isPure = Bool.true := by
  have _ := intProj_isPure
  prove_pure

theorem intOfNatMor_isPure : intOfNatMor.isPure = Bool.true := by
  have _ := intProj_isPure
  prove_pure

theorem intOfNat_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (intOfNat n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

theorem intZeroUniv_isPure : intZeroUniv.isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

theorem intOneUniv_isPure : intOneUniv.isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

theorem intZeroT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intZeroT (Γ := Γ)).isPure = Bool.true := by
  have _ := intZeroUniv_isPure
  prove_pure

theorem intOneT_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intOneT (Γ := Γ)).isPure = Bool.true := by
  have _ := intOneUniv_isPure
  prove_pure

theorem intNumT_isPure {Γ : Ob} (n : Nat) (hΓ : Γ.isPure = Bool.true) :
    (intNumT (Γ := Γ) n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

def intOfNatPair_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    intOfNat n ≅ intPair n natZeroT :=
  Protop.Proof.ass intProj (Mor.pair Mor.id natZeroT) n ⟫
  Proof.compCongR intProj
    (Protop.Proof.pairComp Mor.id natZeroT n ⟫
     Protop.Proof.pairCong (Protop.Proof.leftId n) (natZeroSubst n))

def intZeroPair_cong {Γ : Ob} :
    intZeroT (Γ := Γ) ≅ intPair natZeroT natZeroT :=
  Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ) ⟫ intOfNatPair_cong natZeroT

def intOnePair_cong {Γ : Ob} :
    intOneT (Γ := Γ) ≅ intPair (natNumT 1) natZeroT :=
  Protop.Proof.ass intOfNatMor (Mor.numeral 1) (Mor.bang Γ) ⟫ intOfNatPair_cong (natNumT 1)

theorem intOfNatPair_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (intOfNatPair_cong n).isPure = Bool.true := by
  have _ := intProj_isPure
  prove_pure

theorem intZeroPair_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intZeroPair_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  have _ := @intOfNatPair_cong_isPure
  prove_pure

theorem intOnePair_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intOnePair_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  have _ := @intOfNatPair_cong_isPure
  prove_pure

def intPairComp {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    (intPair a b ∘ σ) ≅ intPair (a ∘ σ) (b ∘ σ) :=
  binComp intProj σ a b

def intOfNatSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (intOfNat n ∘ σ) ≅ intOfNat (n ∘ σ) :=
  Protop.Proof.ass intOfNatMor n σ

def intZeroSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) :
    (intZeroT (Γ := Γ) ∘ σ) ≅ intZeroT :=
  Protop.Proof.ass intZeroUniv (Mor.bang Γ) σ ⟫
  Proof.compCongR intZeroUniv (Proof.bangComp σ)

def intOneSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) :
    (intOneT (Γ := Γ) ∘ σ) ≅ intOneT :=
  Protop.Proof.ass intOneUniv (Mor.bang Γ) σ ⟫
  Proof.compCongR intOneUniv (Proof.bangComp σ)

def intNumSubst {Δ Γ : Ob} (n : Nat) (σ : Δ ⟶ Γ) :
    (intNumT (Γ := Γ) n ∘ σ) ≅ intNumT n :=
  intOfNatSubst σ (natNumT n) ⟫ Proof.compCongR intOfNatMor (natNumSubst n σ)

theorem intZeroSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (intZeroSubst σ).isPure = Bool.true := by
  have _ := intZeroUniv_isPure
  prove_pure

theorem intOneSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (intOneSubst σ).isPure = Bool.true := by
  have _ := intOneUniv_isPure
  prove_pure

theorem intNumSubst_isPure {Δ Γ : Ob} (n : Nat) {σ : Δ ⟶ Γ} (hσ : σ.isPure = Bool.true) :
    (intNumSubst n σ).isPure = Bool.true := by
  have _ := intOfNatMor_isPure
  prove_pure

def intPairSound {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁))) :
    θ ⊢ₜ (intPair a₁ b₁ =ₜ intPair a₂ b₂) :=
  let σ : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  let eqRelSub : (intRel ∘ σ) ≅ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (binComp add σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
       binCong add
         (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
         (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂))
      (binComp add σ (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
       binCong add
         (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂)
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁))
  let hRel : θ ⊢ₜ (intRel ∘ σ) := entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqRelSub) h
  let hQ := entailsTrans hRel (entailsSubst σ (quotSound intEquiv))
  let eqPair : (((intProj ∘ Mor.fst) =ₜ (intProj ∘ Mor.snd)) ∘ σ) ≅ (intPair a₁ b₁ =ₜ intPair a₂ b₂) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass intProj Mor.fst σ ⟫ Proof.compCongR intProj (Protop.Proof.pair1 _ _))
      (Protop.Proof.ass intProj Mor.snd σ ⟫ Proof.compCongR intProj (Protop.Proof.pair2 _ _))
  entailsCong (Protop.Proof.refl θ) eqPair hQ

def intRelOfPairEq {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (intPair a₁ b₁ =ₜ intPair a₂ b₂)) :
    θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
  let σ : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  let eqPair : (((intProj ∘ Mor.fst) =ₜ (intProj ∘ Mor.snd)) ∘ σ) ≅ (intPair a₁ b₁ =ₜ intPair a₂ b₂) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass intProj Mor.fst σ ⟫ Proof.compCongR intProj (Protop.Proof.pair1 _ _))
      (Protop.Proof.ass intProj Mor.snd σ ⟫ Proof.compCongR intProj (Protop.Proof.pair2 _ _))
  let hRel : θ ⊢ₜ (intRel ∘ σ) :=
    entailsTrans (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym eqPair) h)
      (entailsSubst σ (quotRelOfProjEq intEquiv))
  let eqRelSub : (intRel ∘ σ) ≅ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (binComp add σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
       binCong add
         (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
         (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂))
      (binComp add σ (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
       binCong add
         (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂)
         (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁))
  entailsCong (Protop.Proof.refl θ) eqRelSub hRel

theorem intPairSound_isPure {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁))} (hh : h.isPure = Bool.true) :
    (intPairSound h).isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  prove_pure

private theorem intPairSound_extEq {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁))) :
    (intPairSound h).extEq = false := by
  dsimp only [intPairSound]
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

theorem intRelOfPairEq_isPure {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (intPair a₁ b₁ =ₜ intPair a₂ b₂)} (hh : h.isPure = Bool.true) :
    (intRelOfPairEq h).isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotRelOfProjEq_isPure intEquiv_isPure
  prove_pure

-- ============================================================
-- 2. Lifted Arithmetic (`neg`, `add`, `mul`, `sub`) on `ℤₜ`
-- ============================================================

private def rawPairEta {Γ : Ob} (p : Γ ⟶ intRaw) :
    p ≅ Mor.pair (Mor.fst ∘ p) (Mor.snd ∘ p) :=
  Protop.Proof.sym (Protop.Proof.leftId p) ⟫
  Proof.compCongL (Protop.Proof.sym Proof.pairEta) p ⟫
  Protop.Proof.pairComp Mor.fst Mor.snd p

private theorem rawPairEta_isPure {Γ : Ob} {p : Γ ⟶ intRaw} (hp : p.isPure = Bool.true) :
    (rawPairEta p).isPure = Bool.true := by prove_pure

private def intNegRaw : intRaw ⟶ ℤₜ := Mor.delayOther (fun () => intProj ∘ swap)
  (Mor.comp_shape_other _ _ intProj_shape)

private def intNegResp : intRel ⊢ₜ ((intNegRaw ∘ Mor.fst) =ₜ (intNegRaw ∘ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let a₁ := Mor.fst ∘ (Mor.fst (X := intRaw) (Y := intRaw))
  let b₁ := Mor.snd ∘ (Mor.fst (X := intRaw) (Y := intRaw))
  let a₂ := Mor.fst ∘ (Mor.snd (X := intRaw) (Y := intRaw))
  let b₂ := Mor.snd ∘ (Mor.snd (X := intRaw) (Y := intRaw))
  let hRel : intRel ⊢ₜ ((b₁ +ₙ a₂) =ₜ (b₂ +ₙ a₁)) :=
    eqTrans
      (eqTrans (entailsOfValid intRel (eqOfProof (addComm_cong b₁ a₂)))
        (eqSymm (entailsRefl intRel)))
      (entailsOfValid intRel (eqOfProof (addComm_cong a₁ b₂)))
  let hP := intPairSound hRel
  let lhsEq : intPair b₁ a₁ ≅ (intNegRaw ∘ Mor.fst) :=
    Proof.compCongR intProj (Protop.Proof.sym (Proof.swapPair a₁ b₁) ⟫
      Proof.compCongR swap (Protop.Proof.sym (rawPairEta Mor.fst))) ⟫
    Protop.Proof.sym (Protop.Proof.ass intProj swap Mor.fst)
  let rhsEq : intPair b₂ a₂ ≅ (intNegRaw ∘ Mor.snd) :=
    Proof.compCongR intProj (Protop.Proof.sym (Proof.swapPair a₂ b₂) ⟫
      Proof.compCongR swap (Protop.Proof.sym (rawPairEta Mor.snd))) ⟫
    Protop.Proof.sym (Protop.Proof.ass intProj swap Mor.snd)
  entailsCong (Protop.Proof.refl intRel) (eqCongTerm lhsEq rhsEq) hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (intPairSound_extEq _))

def intNeg : ℤₜ ⟶ ℤₜ := Mor.delayOther (fun () =>
  quotLift intEquiv intNegRaw intNegResp)
  (quotLift_shape _ _ _)

theorem intNeg_isPure : intNeg.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotLift_isPure
  prove_pure

private def intAddRaw : (intRaw ×ₜ intRaw) ⟶ ℤₜ := Mor.delayOther (fun () =>
  let x := Mor.fst (X := intRaw) (Y := intRaw)
  let y := Mor.snd (X := intRaw) (Y := intRaw)
  intPair ((Mor.fst ∘ x) +ₙ (Mor.fst ∘ y)) ((Mor.snd ∘ x) +ₙ (Mor.snd ∘ y)))
  (by dsimp only [intPair]; exact Mor.comp_shape_other _ _ intProj_shape)

private def intAddResp₁ :
    (intRel ∘ Mor.fst : Pred ((intRaw ×ₜ intRaw) ×ₜ intRaw)) ⊢ₜ
      ((intAddRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (intAddRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (intRaw ×ₜ intRaw) ×ₜ intRaw
  let θ : Pred ctx := intRel ∘ Mor.fst
  let p₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ p₁; let b₁ := Mor.snd ∘ p₁
  let a₂ := Mor.fst ∘ p₂; let b₂ := Mor.snd ∘ p₂
  let a₃ := Mor.fst ∘ q;  let b₃ := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp add Mor.fst (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))
         (binComp add Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.fst) (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
      (entailsRefl θ)
  let hSum : θ ⊢ₜ (((a₁ +ₙ a₃) +ₙ (b₂ +ₙ b₃)) =ₜ ((a₂ +ₙ a₃) +ₙ (b₁ +ₙ b₃))) :=
    eqTrans (entailsOfValid θ (eqOfProof (natPoly4 a₁ b₂ a₃ b₃
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))))
      (eqTrans (eqBinCong add hSubRel (eqReflEntails θ (a₃ +ₙ b₃)))
        (entailsOfValid θ (eqOfProof (natPoly4 a₂ b₁ a₃ b₃
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))))))
  let hP := intPairSound hSum
  let compEq := fun (u : ctx ⟶ intRaw) =>
    Protop.Proof.ass intProj _ (Mor.pair u q) ⟫
    Proof.compCongR intProj
      (Protop.Proof.pairComp _ _ (Mor.pair u q) ⟫
       Protop.Proof.pairCong
         (binComp add (Mor.pair u q) _ _ ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u q))
            (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u q)))
         (binComp add (Mor.pair u q) _ _ ⟫
          binCong add (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (intPairSound_extEq _))

private def intAddResp₂ :
    (intRel ∘ Mor.snd : Pred (intRaw ×ₜ (intRaw ×ₜ intRaw))) ⊢ₜ
      ((intAddRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (intAddRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := intRaw ×ₜ (intRaw ×ₜ intRaw)
  let θ : Pred ctx := intRel ∘ Mor.snd
  let p  : ctx ⟶ intRaw := Mor.fst
  let q₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.snd
  let a₁ := Mor.fst ∘ p;  let b₁ := Mor.snd ∘ p
  let a₂ := Mor.fst ∘ q₁; let b₂ := Mor.snd ∘ q₁
  let a₃ := Mor.fst ∘ q₂; let b₃ := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((a₂ +ₙ b₃) =ₜ (a₃ +ₙ b₂)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp add Mor.snd (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.snd) (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))
         (binComp add Mor.snd (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.snd) (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))
      (entailsRefl θ)
  let hSum : θ ⊢ₜ (((a₁ +ₙ a₂) +ₙ (b₁ +ₙ b₃)) =ₜ ((a₁ +ₙ a₃) +ₙ (b₁ +ₙ b₂))) :=
    eqTrans (entailsOfValid θ (eqOfProof (natPoly4 a₁ b₁ a₂ b₃
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))))
      (eqTrans (eqBinCong add (eqReflEntails θ (a₁ +ₙ b₁)) hSubRel)
        (entailsOfValid θ (eqOfProof (natPoly4 a₁ b₁ a₃ b₂
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))))))
  let hP := intPairSound hSum
  let compEq := fun (v : ctx ⟶ intRaw) =>
    Protop.Proof.ass intProj _ (Mor.pair p v) ⟫
    Proof.compCongR intProj
      (Protop.Proof.pairComp _ _ (Mor.pair p v) ⟫
       Protop.Proof.pairCong
         (binComp add (Mor.pair p v) _ _ ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p v))
            (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p v)))
         (binComp add (Mor.pair p v) _ _ ⟫
          binCong add (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))
            (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (intPairSound_extEq _))

def intAdd : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.delayOther (fun () =>
  quotLift2 intEquiv intEquiv intAddRaw intAddResp₁ intAddResp₂)
  (quotLift2_shape _ _ _ _ _)

private theorem intAdd_shape : intAdd.shape = .other :=
  Mor.delayOther_shape _ _

theorem intAdd_isPure : intAdd.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotLift2_isPure
  prove_pure

private def intMulRaw : (intRaw ×ₜ intRaw) ⟶ ℤₜ := Mor.delayOther (fun () =>
  let x := Mor.fst (X := intRaw) (Y := intRaw)
  let y := Mor.snd (X := intRaw) (Y := intRaw)
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  intPair ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)))
  (by dsimp only [intPair]; exact Mor.comp_shape_other _ _ intProj_shape)

private def intMulResp₁ :
    (intRel ∘ Mor.fst : Pred ((intRaw ×ₜ intRaw) ×ₜ intRaw)) ⊢ₜ
      ((intMulRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (intMulRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (intRaw ×ₜ intRaw) ×ₜ intRaw
  let θ : Pred ctx := intRel ∘ Mor.fst
  let p₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ p₁; let b₁ := Mor.snd ∘ p₁
  let a₂ := Mor.fst ∘ p₂; let b₂ := Mor.snd ∘ p₂
  let c  := Mor.fst ∘ q;  let d  := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp add Mor.fst (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))
         (binComp add Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.fst) (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
      (entailsRefl θ)
  let hMulC : θ ⊢ₜ (((a₁ +ₙ b₂) *ₙ c) =ₜ ((a₂ +ₙ b₁) *ₙ c)) := eqBinCong mul hSubRel (eqReflEntails θ c)
  let hMulD : θ ⊢ₜ (((a₂ +ₙ b₁) *ₙ d) =ₜ ((a₁ +ₙ b₂) *ₙ d)) := eqBinCong mul (eqSymm hSubRel) (eqReflEntails θ d)
  let hMulSum : θ ⊢ₜ (((a₁ *ₙ c) +ₙ (b₂ *ₙ c) +ₙ ((a₂ *ₙ d) +ₙ (b₁ *ₙ d))) =ₜ
                     ((a₂ *ₙ c) +ₙ (b₁ *ₙ c) +ₙ ((a₁ *ₙ d) +ₙ (b₂ *ₙ d)))) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (binCong add (mulDistribR_cong a₁ b₂ c) (mulDistribR_cong a₂ b₁ d)))))
      (eqTrans (eqBinCong add hMulC hMulD)
        (entailsOfValid θ (eqOfProof (binCong add (mulDistribR_cong a₂ b₁ c) (mulDistribR_cong a₁ b₂ d)))))
  let hGoalNat : θ ⊢ₜ ((((a₁ *ₙ c) +ₙ (b₁ *ₙ d)) +ₙ ((a₂ *ₙ d) +ₙ (b₂ *ₙ c))) =ₜ
                      (((a₂ *ₙ c) +ₙ (b₂ *ₙ d)) +ₙ ((a₁ *ₙ d) +ₙ (b₁ *ₙ c)))) :=
    eqTrans (entailsOfValid θ (eqOfProof (natPoly4 (a₁ *ₙ c) (b₂ *ₙ c) (a₂ *ₙ d) (b₁ *ₙ d)
      (.add (.add (.atom 0) (.atom 3)) (.add (.atom 2) (.atom 1)))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))))
      (eqTrans hMulSum
        (entailsOfValid θ (eqOfProof (natPoly4 (a₂ *ₙ c) (b₁ *ₙ c) (a₁ *ₙ d) (b₂ *ₙ d)
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.add (.atom 0) (.atom 3)) (.add (.atom 2) (.atom 1)))))))
  let hP := intPairSound hGoalNat
  let compEq := fun (u : ctx ⟶ intRaw) =>
    let ua := Mor.fst ∘ u; let ub := Mor.snd ∘ u
    Protop.Proof.ass intProj _ (Mor.pair u q) ⟫
    Proof.compCongR intProj
      (Protop.Proof.pairComp _ _ (Mor.pair u q) ⟫
       Protop.Proof.pairCong
         (binComp add (Mor.pair u q) _ _ ⟫
          binCong add
            (binComp mul (Mor.pair u q) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u q))
               (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u q)))
            (binComp mul (Mor.pair u q) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))
               (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q))))
         (binComp add (Mor.pair u q) _ _ ⟫
          binCong add
            (binComp mul (Mor.pair u q) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u q))
               (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u q)))
            (binComp mul (Mor.pair u q) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u q))
               (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u q)))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (intPairSound_extEq _))

private def intMulResp₂ :
    (intRel ∘ Mor.snd : Pred (intRaw ×ₜ (intRaw ×ₜ intRaw))) ⊢ₜ
      ((intMulRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (intMulRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := intRaw ×ₜ (intRaw ×ₜ intRaw)
  let θ : Pred ctx := intRel ∘ Mor.snd
  let p  : ctx ⟶ intRaw := Mor.fst
  let q₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.snd
  let c  := Mor.fst ∘ p;  let d  := Mor.snd ∘ p
  let a₁ := Mor.fst ∘ q₁; let b₁ := Mor.snd ∘ q₁
  let a₂ := Mor.fst ∘ q₂; let b₂ := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp add Mor.snd (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.snd) (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))
         (binComp add Mor.snd (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.snd) (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))
      (entailsRefl θ)
  let hMulC : θ ⊢ₜ ((c *ₙ (a₁ +ₙ b₂)) =ₜ (c *ₙ (a₂ +ₙ b₁))) := eqBinCong mul (eqReflEntails θ c) hSubRel
  let hMulD : θ ⊢ₜ ((d *ₙ (a₂ +ₙ b₁)) =ₜ (d *ₙ (a₁ +ₙ b₂))) := eqBinCong mul (eqReflEntails θ d) (eqSymm hSubRel)
  let hMulSum : θ ⊢ₜ (((c *ₙ a₁) +ₙ (c *ₙ b₂) +ₙ ((d *ₙ a₂) +ₙ (d *ₙ b₁))) =ₜ
                     ((c *ₙ a₂) +ₙ (c *ₙ b₁) +ₙ ((d *ₙ a₁) +ₙ (d *ₙ b₂)))) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (binCong add (mulDistribL_cong c a₁ b₂) (mulDistribL_cong d a₂ b₁)))))
      (eqTrans (eqBinCong add hMulC hMulD)
        (entailsOfValid θ (eqOfProof (binCong add (mulDistribL_cong c a₂ b₁) (mulDistribL_cong d a₁ b₂)))))
  let hGoalNat : θ ⊢ₜ ((((c *ₙ a₁) +ₙ (d *ₙ b₁)) +ₙ ((c *ₙ b₂) +ₙ (d *ₙ a₂))) =ₜ
                      (((c *ₙ a₂) +ₙ (d *ₙ b₂)) +ₙ ((c *ₙ b₁) +ₙ (d *ₙ a₁)))) :=
    eqTrans (entailsOfValid θ (eqOfProof (natPoly4 (c *ₙ a₁) (c *ₙ b₂) (d *ₙ a₂) (d *ₙ b₁)
      (.add (.add (.atom 0) (.atom 3)) (.add (.atom 1) (.atom 2)))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))))
      (eqTrans hMulSum
        (entailsOfValid θ (eqOfProof (natPoly4 (c *ₙ a₂) (c *ₙ b₁) (d *ₙ a₁) (d *ₙ b₂)
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
          (.add (.add (.atom 0) (.atom 3)) (.add (.atom 1) (.atom 2)))))))
  let hP := intPairSound hGoalNat
  let compEq := fun (v : ctx ⟶ intRaw) =>
    Protop.Proof.ass intProj _ (Mor.pair p v) ⟫
    Proof.compCongR intProj
      (Protop.Proof.pairComp _ _ (Mor.pair p v) ⟫
       Protop.Proof.pairCong
         (binComp add (Mor.pair p v) _ _ ⟫
          binCong add
            (binComp mul (Mor.pair p v) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p v))
               (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p v)))
            (binComp mul (Mor.pair p v) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))
               (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v))))
         (binComp add (Mor.pair p v) _ _ ⟫
          binCong add
            (binComp mul (Mor.pair p v) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.fst Mor.fst _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 p v))
               (Protop.Proof.ass Mor.snd Mor.snd _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 p v)))
            (binComp mul (Mor.pair p v) _ _ ⟫
             binCong mul (Protop.Proof.ass Mor.snd Mor.fst _ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 p v))
               (Protop.Proof.ass Mor.fst Mor.snd _ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 p v)))))
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hP)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (intPairSound_extEq _))

def intMul : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.delayOther (fun () =>
  quotLift2 intEquiv intEquiv intMulRaw intMulResp₁ intMulResp₂)
  (quotLift2_shape _ _ _ _ _)

theorem intMul_isPure : intMul.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotLift2_isPure
  prove_pure

def intSub : (ℤₜ ×ₜ ℤₜ) ⟶ ℤₜ := Mor.delayOther (fun () =>
  intAdd ∘ Mor.pair Mor.fst (intNeg ∘ Mor.snd))
  (Mor.comp_shape_other _ _ intAdd_shape)

theorem intSub_isPure : intSub.isPure = Bool.true := by
  have _ := intAdd_isPure
  have _ := intNeg_isPure
  prove_pure

def intNegT {Γ : Ob} (a : Γ ⟶ ℤₜ) : Γ ⟶ ℤₜ := intNeg ∘ a
def intAddT {Γ : Ob} (a b : Γ ⟶ ℤₜ) : Γ ⟶ ℤₜ := intAdd ∘ Mor.pair a b
def intMulT {Γ : Ob} (a b : Γ ⟶ ℤₜ) : Γ ⟶ ℤₜ := intMul ∘ Mor.pair a b
def intSubT {Γ : Ob} (a b : Γ ⟶ ℤₜ) : Γ ⟶ ℤₜ := intAddT a (intNegT b)

scoped infixl:65 " +ᵢ " => intAddT
scoped infixl:65 " -ᵢ " => intSubT
scoped infixl:70 " *ᵢ " => intMulT

theorem intNegT_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intNegT a).isPure = Bool.true := by
  have _ := intNeg_isPure
  prove_pure

theorem intAddT_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a +ᵢ b).isPure = Bool.true := by
  have _ := intAdd_isPure
  prove_pure

theorem intMulT_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a *ᵢ b).isPure = Bool.true := by
  have _ := intMul_isPure
  prove_pure

theorem intSubT_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a -ᵢ b).isPure = Bool.true := by
  have _ := intAdd_isPure
  have _ := intNeg_isPure
  prove_pure

private def intNegBeta : (intNeg ∘ intProj) ≅ intNegRaw := Protop.Proof.delayFalse (fun () =>
  quotBeta intEquiv intNegRaw intNegResp)
  (quotBeta_extEq _ _ _ rfl)

private def intAddBeta : (intAdd ∘ (intProj ×ₘ intProj)) ≅ intAddRaw := Protop.Proof.delayFalse (fun () =>
  quotBeta2 intEquiv intEquiv intAddRaw intAddResp₁ intAddResp₂)
  (quotBeta2_extEq _ _ _ _ _ rfl)

private def intMulBeta : (intMul ∘ (intProj ×ₘ intProj)) ≅ intMulRaw := Protop.Proof.delayFalse (fun () =>
  quotBeta2 intEquiv intEquiv intMulRaw intMulResp₁ intMulResp₂)
  (quotBeta2_extEq _ _ _ _ _ rfl)

def intNegPair_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    intNegT (intPair a b) ≅ intPair b a :=
  Protop.Proof.sym (Protop.Proof.ass intNeg intProj (Mor.pair a b)) ⟫
  Proof.compCongL intNegBeta (Mor.pair a b) ⟫
  Protop.Proof.ass intProj swap (Mor.pair a b) ⟫
  Proof.compCongR intProj (Proof.swapPair a b)

def intAddPair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intPair a₁ b₁ +ᵢ intPair a₂ b₂) ≅ intPair (a₁ +ₙ a₂) (b₁ +ₙ b₂) :=
  let m : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  Proof.compCongR intAdd
    (Protop.Proof.sym (Proof.prodMapPair intProj intProj (Mor.pair a₁ b₁) (Mor.pair a₂ b₂))) ⟫
  Protop.Proof.sym (Protop.Proof.ass intAdd (intProj ×ₘ intProj) m) ⟫
  Proof.compCongL intAddBeta m ⟫
  Protop.Proof.ass intProj _ m ⟫
  Proof.compCongR intProj
    (Protop.Proof.pairComp _ _ m ⟫
     Protop.Proof.pairCong
       (binComp add m _ _ ⟫
        binCong add
          (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
          (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂))
       (binComp add m _ _ ⟫
        binCong add
          (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁)
          (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂)))

def intMulPair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intPair a₁ b₁ *ᵢ intPair a₂ b₂) ≅ intPair ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) :=
  let m : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  Proof.compCongR intMul
    (Protop.Proof.sym (Proof.prodMapPair intProj intProj (Mor.pair a₁ b₁) (Mor.pair a₂ b₂))) ⟫
  Protop.Proof.sym (Protop.Proof.ass intMul (intProj ×ₘ intProj) m) ⟫
  Proof.compCongL intMulBeta m ⟫
  Protop.Proof.ass intProj _ m ⟫
  Proof.compCongR intProj
    (Protop.Proof.pairComp _ _ m ⟫
     Protop.Proof.pairCong
       (binComp add m _ _ ⟫
        binCong add
          (binComp mul m _ _ ⟫
           binCong mul
             (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
             (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂))
          (binComp mul m _ _ ⟫
           binCong mul
             (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁)
             (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂)))
       (binComp add m _ _ ⟫
        binCong add
          (binComp mul m _ _ ⟫
           binCong mul
             (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
             (Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂))
          (binComp mul m _ _ ⟫
           binCong mul
             (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁)
             (Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂))))

private theorem intMulPair_cong_extEq {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intMulPair_cong a₁ b₁ a₂ b₂).extEq = false := by
  dsimp only [intMulPair_cong]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl rfl)))

private theorem intNegBeta_isPure : intNegBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotBeta_isPure
  prove_pure

private theorem intAddBeta_isPure : intAddBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotBeta2_isPure
  prove_pure

private theorem intMulBeta_isPure : intMulBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := intProj_isPure
  have _ := quotSound_isPure intEquiv_isPure
  have _ := @quotBeta2_isPure
  prove_pure

theorem intNegPair_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intNegPair_cong a b).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intNeg_isPure
  have _ := intNegBeta_isPure
  prove_pure

theorem intAddPair_cong_isPure {Γ : Ob} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h1 : a₁.isPure = Bool.true) (h2 : b₁.isPure = Bool.true)
    (h3 : a₂.isPure = Bool.true) (h4 : b₂.isPure = Bool.true) :
    (intAddPair_cong a₁ b₁ a₂ b₂).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intAdd_isPure
  have _ := intAddBeta_isPure
  prove_pure

theorem intMulPair_cong_isPure {Γ : Ob} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h1 : a₁.isPure = Bool.true) (h2 : b₁.isPure = Bool.true)
    (h3 : a₂.isPure = Bool.true) (h4 : b₂.isPure = Bool.true) :
    (intMulPair_cong a₁ b₁ a₂ b₂).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intMul_isPure
  have _ := intMulBeta_isPure
  prove_pure

-- ============================================================
-- 3. Universal Commutative Ring Laws for `ℤₜ`
-- ============================================================

private def intProj1Pair :
    ((intProj ∘ (Mor.fst : (intRaw ×ₜ intRaw) ⟶ intRaw))) ≅
      intPair (Mor.fst ∘ (Mor.fst : (intRaw ×ₜ intRaw) ⟶ intRaw))
              (Mor.snd ∘ (Mor.fst : (intRaw ×ₜ intRaw) ⟶ intRaw)) :=
  Proof.compCongR intProj (rawPairEta Mor.fst)

private def intProj2Pair :
    ((intProj ∘ (Mor.snd : (intRaw ×ₜ intRaw) ⟶ intRaw))) ≅
      intPair (Mor.fst ∘ (Mor.snd : (intRaw ×ₜ intRaw) ⟶ intRaw))
              (Mor.snd ∘ (Mor.snd : (intRaw ×ₜ intRaw) ⟶ intRaw)) :=
  Proof.compCongR intProj (rawPairEta Mor.snd)

private def intAddCommUniv : (intAdd ∘ swap) ≅ intAdd := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst
  let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let lhsEq : ((intAdd ∘ swap) ∘ m) ≅ intPair (a₂ +ₙ a₁) (b₂ +ₙ b₁) :=
    Protop.Proof.ass intAdd swap m ⟫
    Proof.compCongR intAdd
      (Proof.swapPair (intProj ∘ x) (intProj ∘ y) ⟫
       Protop.Proof.pairCong intProj2Pair intProj1Pair) ⟫
    intAddPair_cong a₂ b₂ a₁ b₁
  let rhsEq : (intAdd ∘ m) ≅ intPair (a₁ +ₙ a₂) (b₁ +ₙ b₂) :=
    Proof.compCongR intAdd (Protop.Proof.pairCong intProj1Pair intProj2Pair) ⟫
    intAddPair_cong a₁ b₁ a₂ b₂
  let hPair : Valid (intPair (a₂ +ₙ a₁) (b₂ +ₙ b₁) =ₜ intPair (a₁ +ₙ a₂) (b₁ +ₙ b₂)) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong (addComm_cong a₂ a₁) (addComm_cong b₂ b₁)))
  let eqSub : (((intAdd ∘ swap) =ₜ intAdd) ∘ m) ≅
      (intPair (a₂ +ₙ a₁) (b₂ +ₙ b₁) =ₜ intPair (a₁ +ₙ a₂) (b₁ +ₙ b₂)) :=
    eqSubstMap m (intAdd ∘ swap) intAdd ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd2 intEquiv intEquiv ((intAdd ∘ swap) =ₜ intAdd) (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intIdPairCong : (Mor.id ∘ intProj) ≅ intPair Mor.fst Mor.snd :=
  Protop.Proof.leftId intProj ⟫ Protop.Proof.sym (Protop.Proof.rightId intProj) ⟫
  Proof.compCongR intProj (Protop.Proof.sym Proof.pairEta)

private def intProjIdPairCong : intProj ≅ intPair Mor.fst Mor.snd :=
  Protop.Proof.sym (Protop.Proof.rightId intProj) ⟫
  Proof.compCongR intProj (Protop.Proof.sym Proof.pairEta)

private theorem intIdPairCong_isPure : intIdPairCong.isPure = Bool.true := by
  have _ := intProj_isPure; prove_pure

private theorem intProjIdPairCong_isPure : intProjIdPairCong.isPure = Bool.true := by
  have _ := intProj_isPure; prove_pure

private def intAddZeroLUniv :
    (intAdd ∘ Mor.pair (intZeroUniv ∘ Mor.bang ℤₜ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst
  let b : intRaw ⟶ Ob.nat := Mor.snd
  let lhsEq : ((intAdd ∘ Mor.pair (intZeroUniv ∘ Mor.bang ℤₜ) Mor.id) ∘ intProj) ≅
      intPair (natZeroT +ₙ a) (natZeroT +ₙ b) :=
    Protop.Proof.ass intAdd (Mor.pair (intZeroUniv ∘ Mor.bang ℤₜ) Mor.id) intProj ⟫
    Proof.compCongR intAdd
      (Protop.Proof.pairComp (intZeroUniv ∘ Mor.bang ℤₜ) Mor.id intProj ⟫
       Protop.Proof.pairCong (intZeroSubst intProj ⟫ intZeroPair_cong) intIdPairCong) ⟫
    intAddPair_cong natZeroT natZeroT a b
  let rhsEq : (Mor.id ∘ intProj) ≅ intPair a b := intIdPairCong
  let hPair : Valid (intPair (natZeroT +ₙ a) (natZeroT +ₙ b) =ₜ intPair a b) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong (addZeroL_cong a) (addZeroL_cong b)))
  let eqSub : (((intAdd ∘ Mor.pair (intZeroUniv ∘ Mor.bang ℤₜ) Mor.id) =ₜ Mor.id) ∘ intProj) ≅
      (intPair (natZeroT +ₙ a) (natZeroT +ₙ b) =ₜ intPair a b) :=
    eqSubstMap intProj _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intAddNegLUniv :
    (intAdd ∘ Mor.pair intNeg Mor.id) ≅ (intZeroUniv ∘ Mor.bang ℤₜ) := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst
  let b : intRaw ⟶ Ob.nat := Mor.snd
  let lhsEq : ((intAdd ∘ Mor.pair intNeg Mor.id) ∘ intProj) ≅ intPair (b +ₙ a) (a +ₙ b) :=
    Protop.Proof.ass intAdd (Mor.pair intNeg Mor.id) intProj ⟫
    Proof.compCongR intAdd
      (Protop.Proof.pairComp intNeg Mor.id intProj ⟫
       Protop.Proof.pairCong
         (Proof.compCongR intNeg intProjIdPairCong ⟫ intNegPair_cong a b)
         intIdPairCong) ⟫
    intAddPair_cong b a a b
  let rhsEq : ((intZeroUniv ∘ Mor.bang ℤₜ) ∘ intProj) ≅ intPair natZeroT natZeroT :=
    intZeroSubst intProj ⟫ intZeroPair_cong
  let hPair : Valid (intPair (b +ₙ a) (a +ₙ b) =ₜ intPair natZeroT natZeroT) :=
    validOfTt (intPairSound (entailsOfValid (tt (Γ := intRaw)) (eqOfProof (natPoly2 a b
      (.add (.add (.atom 1) (.atom 0)) (.lit 0))
      (.add (.lit 0) (.add (.atom 0) (.atom 1)))))))
  let eqSub : (((intAdd ∘ Mor.pair intNeg Mor.id) =ₜ (intZeroUniv ∘ Mor.bang ℤₜ)) ∘ intProj) ≅
      (intPair (b +ₙ a) (a +ₙ b) =ₜ intPair natZeroT natZeroT) :=
    eqSubstMap intProj _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intMulCommUniv : (intMul ∘ swap) ≅ intMul := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst
  let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let lhsEq : ((intMul ∘ swap) ∘ m) ≅ intPair ((a₂ *ₙ a₁) +ₙ (b₂ *ₙ b₁)) ((a₂ *ₙ b₁) +ₙ (b₂ *ₙ a₁)) :=
    Protop.Proof.ass intMul swap m ⟫
    Proof.compCongR intMul
      (Proof.swapPair (intProj ∘ x) (intProj ∘ y) ⟫
       Protop.Proof.pairCong intProj2Pair intProj1Pair) ⟫
    intMulPair_cong a₂ b₂ a₁ b₁
  let rhsEq : (intMul ∘ m) ≅ intPair ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) :=
    Proof.compCongR intMul (Protop.Proof.pairCong intProj1Pair intProj2Pair) ⟫
    intMulPair_cong a₁ b₁ a₂ b₂
  let hPair : Valid (intPair ((a₂ *ₙ a₁) +ₙ (b₂ *ₙ b₁)) ((a₂ *ₙ b₁) +ₙ (b₂ *ₙ a₁)) =ₜ
      intPair ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂))) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong
      (natPoly4 a₁ b₁ a₂ b₂
        (.add (.mul (.atom 2) (.atom 0)) (.mul (.atom 3) (.atom 1)))
        (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))))
      (natPoly4 a₁ b₁ a₂ b₂
        (.add (.mul (.atom 2) (.atom 1)) (.mul (.atom 3) (.atom 0)))
        (.add (.mul (.atom 0) (.atom 3)) (.mul (.atom 1) (.atom 2))))))
  let eqSub : (((intMul ∘ swap) =ₜ intMul) ∘ m) ≅
      (intPair ((a₂ *ₙ a₁) +ₙ (b₂ *ₙ b₁)) ((a₂ *ₙ b₁) +ₙ (b₂ *ₙ a₁)) =ₜ
       intPair ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂))) :=
    eqSubstMap m (intMul ∘ swap) intMul ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd2 intEquiv intEquiv ((intMul ∘ swap) =ₜ intMul) (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intMulOneLUniv :
    (intMul ∘ Mor.pair (intOneUniv ∘ Mor.bang ℤₜ) Mor.id) ≅ Mor.id := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst
  let b : intRaw ⟶ Ob.nat := Mor.snd
  let one := natNumT (Γ := intRaw) 1
  let z   := natZeroT (Γ := intRaw)
  let lhsEq : ((intMul ∘ Mor.pair (intOneUniv ∘ Mor.bang ℤₜ) Mor.id) ∘ intProj) ≅
      intPair ((one *ₙ a) +ₙ (z *ₙ b)) ((one *ₙ b) +ₙ (z *ₙ a)) :=
    Protop.Proof.ass intMul (Mor.pair (intOneUniv ∘ Mor.bang ℤₜ) Mor.id) intProj ⟫
    Proof.compCongR intMul
      (Protop.Proof.pairComp (intOneUniv ∘ Mor.bang ℤₜ) Mor.id intProj ⟫
       Protop.Proof.pairCong
         (intOneSubst intProj ⟫ intOnePair_cong)
         intIdPairCong) ⟫
    intMulPair_cong one z a b
  let rhsEq : (Mor.id ∘ intProj) ≅ intPair a b := intIdPairCong
  let hPair : Valid (intPair ((one *ₙ a) +ₙ (z *ₙ b)) ((one *ₙ b) +ₙ (z *ₙ a)) =ₜ intPair a b) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong
      (binCong add (mulOneL_cong a) (mulZeroL_cong b) ⟫ addZeroR_cong a)
      (binCong add (mulOneL_cong b) (mulZeroL_cong a) ⟫ addZeroR_cong b)))
  let eqSub : (((intMul ∘ Mor.pair (intOneUniv ∘ Mor.bang ℤₜ) Mor.id) =ₜ Mor.id) ∘ intProj) ≅
      (intPair ((one *ₙ a) +ₙ (z *ₙ b)) ((one *ₙ b) +ₙ (z *ₙ a)) =ₜ intPair a b) :=
    eqSubstMap intProj _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intProj3₁ :
    ((Mor.fst ∘ Mor.fst) ∘ ((intProj ×ₘ intProj) ×ₘ intProj)) ≅
      intPair (Mor.fst ∘ (Mor.fst ∘ (Mor.fst : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ (intRaw ×ₜ intRaw))))
              (Mor.snd ∘ (Mor.fst ∘ (Mor.fst : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ (intRaw ×ₜ intRaw)))) :=
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  Protop.Proof.ass Mor.fst Mor.fst m₃ ⟫
  Proof.compCongR Mor.fst (Proof.fstProdMap (intProj ×ₘ intProj) intProj) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.fst (intProj ×ₘ intProj) Mor.fst) ⟫
  Proof.compCongL (Proof.fstProdMap intProj intProj) Mor.fst ⟫
  Protop.Proof.ass intProj Mor.fst Mor.fst ⟫
  Proof.compCongR intProj (Protop.Proof.sym (Protop.Proof.leftId x) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) x ⟫
    Protop.Proof.pairComp Mor.fst Mor.snd x)

private def intProj3₂ :
    ((Mor.snd ∘ Mor.fst) ∘ ((intProj ×ₘ intProj) ×ₘ intProj)) ≅
      intPair (Mor.fst ∘ (Mor.snd ∘ (Mor.fst : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ (intRaw ×ₜ intRaw))))
              (Mor.snd ∘ (Mor.snd ∘ (Mor.fst : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ (intRaw ×ₜ intRaw)))) :=
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  Protop.Proof.ass Mor.snd Mor.fst m₃ ⟫
  Proof.compCongR Mor.snd (Proof.fstProdMap (intProj ×ₘ intProj) intProj) ⟫
  Protop.Proof.sym (Protop.Proof.ass Mor.snd (intProj ×ₘ intProj) Mor.fst) ⟫
  Proof.compCongL (Proof.sndProdMap intProj intProj) Mor.fst ⟫
  Protop.Proof.ass intProj Mor.snd Mor.fst ⟫
  Proof.compCongR intProj (Protop.Proof.sym (Protop.Proof.leftId y) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) y ⟫
    Protop.Proof.pairComp Mor.fst Mor.snd y)

private def intProj3₃ :
    (Mor.snd ∘ ((intProj ×ₘ intProj) ×ₘ intProj)) ≅
      intPair (Mor.fst ∘ (Mor.snd : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw))
              (Mor.snd ∘ (Mor.snd : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw)) :=
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  Proof.sndProdMap (intProj ×ₘ intProj) intProj ⟫
  Proof.compCongR intProj (Protop.Proof.sym (Protop.Proof.leftId z) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) z ⟫
    Protop.Proof.pairComp Mor.fst Mor.snd z)

private def intAddAssocUniv :
    (intAdd ∘ Mor.pair (intAdd ∘ Mor.fst) Mor.snd) ≅
    (intAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let lhsEq : ((intAdd ∘ Mor.pair (intAdd ∘ Mor.fst) Mor.snd) ∘ m₃) ≅
      intPair ((a₁ +ₙ a₂) +ₙ a₃) ((b₁ +ₙ b₂) +ₙ b₃) :=
    Protop.Proof.ass intAdd _ m₃ ⟫
    Proof.compCongR intAdd
      (Protop.Proof.pairComp (intAdd ∘ Mor.fst) Mor.snd m₃ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass intAdd Mor.fst m₃ ⟫ Proof.compCongR intAdd (Proof.fstProdMap _ _) ⟫
          Protop.Proof.sym (Protop.Proof.ass intAdd (intProj ×ₘ intProj) Mor.fst) ⟫
          Protop.Proof.ass intAdd (intProj ×ₘ intProj) Mor.fst ⟫
          Proof.compCongR intAdd (Protop.Proof.pairComp (intProj ∘ Mor.fst) (intProj ∘ Mor.snd) Mor.fst ⟫
            Protop.Proof.pairCong (Protop.Proof.ass intProj Mor.fst Mor.fst ⟫ Proof.compCongR intProj
              (Protop.Proof.sym (Protop.Proof.leftId x) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) x ⟫
               Protop.Proof.pairComp Mor.fst Mor.snd x))
              (Protop.Proof.ass intProj Mor.snd Mor.fst ⟫ Proof.compCongR intProj
              (Protop.Proof.sym (Protop.Proof.leftId y) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) y ⟫
               Protop.Proof.pairComp Mor.fst Mor.snd y))) ⟫
          intAddPair_cong a₁ b₁ a₂ b₂)
         intProj3₃) ⟫
    intAddPair_cong (a₁ +ₙ a₂) (b₁ +ₙ b₂) a₃ b₃
  let rhsEq : ((intAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      intPair (a₁ +ₙ (a₂ +ₙ a₃)) (b₁ +ₙ (b₂ +ₙ b₃)) :=
    Protop.Proof.ass intAdd _ m₃ ⟫
    Proof.compCongR intAdd
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) m₃ ⟫
       Protop.Proof.pairCong intProj3₁
         (Protop.Proof.ass intAdd _ m₃ ⟫
          Proof.compCongR intAdd (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m₃ ⟫
            Protop.Proof.pairCong intProj3₂ intProj3₃) ⟫
          intAddPair_cong a₂ b₂ a₃ b₃)) ⟫
    intAddPair_cong a₁ b₁ (a₂ +ₙ a₃) (b₂ +ₙ b₃)
  let hPair : Valid (intPair ((a₁ +ₙ a₂) +ₙ a₃) ((b₁ +ₙ b₂) +ₙ b₃) =ₜ
      intPair (a₁ +ₙ (a₂ +ₙ a₃)) (b₁ +ₙ (b₂ +ₙ b₃))) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong (addAssoc_cong a₁ a₂ a₃) (addAssoc_cong b₁ b₂ b₃)))
  let eqSub : (((intAdd ∘ Mor.pair (intAdd ∘ Mor.fst) Mor.snd) =ₜ
      (intAdd ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))) ∘ m₃) ≅
      (intPair ((a₁ +ₙ a₂) +ₙ a₃) ((b₁ +ₙ b₂) +ₙ b₃) =ₜ
       intPair (a₁ +ₙ (a₂ +ₙ a₃)) (b₁ +ₙ (b₂ +ₙ b₃))) :=
    eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd3 intEquiv intEquiv intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intMulAssocUniv :
    (intMul ∘ Mor.pair (intMul ∘ Mor.fst) Mor.snd) ≅
    (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let lhsMul1 := (a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)
  let lhsMul2 := (a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)
  let lhsEq : ((intMul ∘ Mor.pair (intMul ∘ Mor.fst) Mor.snd) ∘ m₃) ≅
      intPair ((lhsMul1 *ₙ a₃) +ₙ (lhsMul2 *ₙ b₃)) ((lhsMul1 *ₙ b₃) +ₙ (lhsMul2 *ₙ a₃)) :=
    Protop.Proof.ass intMul _ m₃ ⟫
    Proof.compCongR intMul
      (Protop.Proof.pairComp (intMul ∘ Mor.fst) Mor.snd m₃ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass intMul Mor.fst m₃ ⟫ Proof.compCongR intMul (Proof.fstProdMap _ _) ⟫
          Protop.Proof.sym (Protop.Proof.ass intMul (intProj ×ₘ intProj) Mor.fst) ⟫
          Protop.Proof.ass intMul (intProj ×ₘ intProj) Mor.fst ⟫
          Proof.compCongR intMul (Protop.Proof.pairComp (intProj ∘ Mor.fst) (intProj ∘ Mor.snd) Mor.fst ⟫
            Protop.Proof.pairCong (Protop.Proof.ass intProj Mor.fst Mor.fst ⟫ Proof.compCongR intProj
              (Protop.Proof.sym (Protop.Proof.leftId x) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) x ⟫
               Protop.Proof.pairComp Mor.fst Mor.snd x))
              (Protop.Proof.ass intProj Mor.snd Mor.fst ⟫ Proof.compCongR intProj
              (Protop.Proof.sym (Protop.Proof.leftId y) ⟫ Proof.compCongL (Protop.Proof.sym Proof.pairEta) y ⟫
               Protop.Proof.pairComp Mor.fst Mor.snd y))) ⟫
          intMulPair_cong a₁ b₁ a₂ b₂)
         intProj3₃) ⟫
    intMulPair_cong lhsMul1 lhsMul2 a₃ b₃
  let rhsMul1 := (a₂ *ₙ a₃) +ₙ (b₂ *ₙ b₃)
  let rhsMul2 := (a₂ *ₙ b₃) +ₙ (b₂ *ₙ a₃)
  let rhsEq : ((intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      intPair ((a₁ *ₙ rhsMul1) +ₙ (b₁ *ₙ rhsMul2)) ((a₁ *ₙ rhsMul2) +ₙ (b₁ *ₙ rhsMul1)) :=
    Protop.Proof.ass intMul _ m₃ ⟫
    Proof.compCongR intMul
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (intMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) m₃ ⟫
       Protop.Proof.pairCong intProj3₁
         (Protop.Proof.ass intMul _ m₃ ⟫
          Proof.compCongR intMul (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m₃ ⟫
            Protop.Proof.pairCong intProj3₂ intProj3₃) ⟫
          intMulPair_cong a₂ b₂ a₃ b₃)) ⟫
    intMulPair_cong a₁ b₁ rhsMul1 rhsMul2
  let lhsPos : ((lhsMul1 *ₙ a₃) +ₙ (lhsMul2 *ₙ b₃)) ≅
      ((((a₁ *ₙ a₂) *ₙ a₃) +ₙ ((b₁ *ₙ b₂) *ₙ a₃)) +ₙ (((a₁ *ₙ b₂) *ₙ b₃) +ₙ ((b₁ *ₙ a₂) *ₙ b₃))) :=
    binCong add (mulDistribR_cong _ _ a₃) (mulDistribR_cong _ _ b₃)
  let rhsPos : ((a₁ *ₙ rhsMul1) +ₙ (b₁ *ₙ rhsMul2)) ≅
      (((a₁ *ₙ (a₂ *ₙ a₃)) +ₙ (a₁ *ₙ (b₂ *ₙ b₃))) +ₙ ((b₁ *ₙ (a₂ *ₙ b₃)) +ₙ (b₁ *ₙ (b₂ *ₙ a₃)))) :=
    binCong add (mulDistribL_cong a₁ _ _) (mulDistribL_cong b₁ _ _)
  let posEq : ((lhsMul1 *ₙ a₃) +ₙ (lhsMul2 *ₙ b₃)) ≅ ((a₁ *ₙ rhsMul1) +ₙ (b₁ *ₙ rhsMul2)) :=
    lhsPos ⟫
    binCong add
      (binCong add (mulAssoc_cong a₁ a₂ a₃) (mulAssoc_cong b₁ b₂ a₃))
      (binCong add (mulAssoc_cong a₁ b₂ b₃) (mulAssoc_cong b₁ a₂ b₃)) ⟫
    natPoly4 (a₁ *ₙ (a₂ *ₙ a₃)) (b₁ *ₙ (b₂ *ₙ a₃)) (a₁ *ₙ (b₂ *ₙ b₃)) (b₁ *ₙ (a₂ *ₙ b₃))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 3) (.atom 1))) ⟫
    Protop.Proof.sym rhsPos
  let lhsNeg : ((lhsMul1 *ₙ b₃) +ₙ (lhsMul2 *ₙ a₃)) ≅
      ((((a₁ *ₙ a₂) *ₙ b₃) +ₙ ((b₁ *ₙ b₂) *ₙ b₃)) +ₙ (((a₁ *ₙ b₂) *ₙ a₃) +ₙ ((b₁ *ₙ a₂) *ₙ a₃))) :=
    binCong add (mulDistribR_cong _ _ b₃) (mulDistribR_cong _ _ a₃)
  let rhsNeg : ((a₁ *ₙ rhsMul2) +ₙ (b₁ *ₙ rhsMul1)) ≅
      (((a₁ *ₙ (a₂ *ₙ b₃)) +ₙ (a₁ *ₙ (b₂ *ₙ a₃))) +ₙ ((b₁ *ₙ (a₂ *ₙ a₃)) +ₙ (b₁ *ₙ (b₂ *ₙ b₃)))) :=
    binCong add (mulDistribL_cong a₁ _ _) (mulDistribL_cong b₁ _ _)
  let negEq : ((lhsMul1 *ₙ b₃) +ₙ (lhsMul2 *ₙ a₃)) ≅ ((a₁ *ₙ rhsMul2) +ₙ (b₁ *ₙ rhsMul1)) :=
    lhsNeg ⟫
    binCong add
      (binCong add (mulAssoc_cong a₁ a₂ b₃) (mulAssoc_cong b₁ b₂ b₃))
      (binCong add (mulAssoc_cong a₁ b₂ a₃) (mulAssoc_cong b₁ a₂ a₃)) ⟫
    natPoly4 (a₁ *ₙ (a₂ *ₙ b₃)) (b₁ *ₙ (b₂ *ₙ b₃)) (a₁ *ₙ (b₂ *ₙ a₃)) (b₁ *ₙ (a₂ *ₙ a₃))
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 3) (.atom 1))) ⟫
    Protop.Proof.sym rhsNeg
  let hPair : Valid (intPair ((lhsMul1 *ₙ a₃) +ₙ (lhsMul2 *ₙ b₃)) ((lhsMul1 *ₙ b₃) +ₙ (lhsMul2 *ₙ a₃)) =ₜ
      intPair ((a₁ *ₙ rhsMul1) +ₙ (b₁ *ₙ rhsMul2)) ((a₁ *ₙ rhsMul2) +ₙ (b₁ *ₙ rhsMul1))) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong posEq negEq))
  let eqSub : (((intMul ∘ Mor.pair (intMul ∘ Mor.fst) Mor.snd) =ₜ
      (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intMul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))) ∘ m₃) ≅
      (intPair ((lhsMul1 *ₙ a₃) +ₙ (lhsMul2 *ₙ b₃)) ((lhsMul1 *ₙ b₃) +ₙ (lhsMul2 *ₙ a₃)) =ₜ
       intPair ((a₁ *ₙ rhsMul1) +ₙ (b₁ *ₙ rhsMul2)) ((a₁ *ₙ rhsMul2) +ₙ (b₁ *ₙ rhsMul1))) :=
    eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd3 intEquiv intEquiv intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private def intMulDistribLUniv :
    (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ≅
    (intAdd ∘ Mor.pair (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                       (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let lhsEq : ((intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      intPair ((a₁ *ₙ (a₂ +ₙ a₃)) +ₙ (b₁ *ₙ (b₂ +ₙ b₃))) ((a₁ *ₙ (b₂ +ₙ b₃)) +ₙ (b₁ *ₙ (a₂ +ₙ a₃))) :=
    Protop.Proof.ass intMul _ m₃ ⟫
    Proof.compCongR intMul
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd) m₃ ⟫
       Protop.Proof.pairCong intProj3₁
         (Protop.Proof.ass intAdd _ m₃ ⟫
          Proof.compCongR intAdd (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m₃ ⟫
            Protop.Proof.pairCong intProj3₂ intProj3₃) ⟫
          intAddPair_cong a₂ b₂ a₃ b₃)) ⟫
    intMulPair_cong a₁ b₁ (a₂ +ₙ a₃) (b₂ +ₙ b₃)
  let r11 := (a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂); let r12 := (a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)
  let r21 := (a₁ *ₙ a₃) +ₙ (b₁ *ₙ b₃); let r22 := (a₁ *ₙ b₃) +ₙ (b₁ *ₙ a₃)
  let rhsEq : ((intAdd ∘ Mor.pair (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                                  (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ m₃) ≅
      intPair (r11 +ₙ r21) (r12 +ₙ r22) :=
    Protop.Proof.ass intAdd _ m₃ ⟫
    Proof.compCongR intAdd
      (Protop.Proof.pairComp _ _ m₃ ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass intMul _ m₃ ⟫
          Proof.compCongR intMul (Protop.Proof.pairComp _ _ m₃ ⟫
            Protop.Proof.pairCong intProj3₁ intProj3₂) ⟫
          intMulPair_cong a₁ b₁ a₂ b₂)
         (Protop.Proof.ass intMul _ m₃ ⟫
          Proof.compCongR intMul (Protop.Proof.pairComp _ _ m₃ ⟫
            Protop.Proof.pairCong intProj3₁ intProj3₃) ⟫
          intMulPair_cong a₁ b₁ a₃ b₃)) ⟫
    intAddPair_cong r11 r12 r21 r22
  let posEq : ((a₁ *ₙ (a₂ +ₙ a₃)) +ₙ (b₁ *ₙ (b₂ +ₙ b₃))) ≅ (r11 +ₙ r21) :=
    binCong add (mulDistribL_cong a₁ a₂ a₃) (mulDistribL_cong b₁ b₂ b₃) ⟫
    natPoly4 (a₁ *ₙ a₂) (a₁ *ₙ a₃) (b₁ *ₙ b₂) (b₁ *ₙ b₃)
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
  let negEq : ((a₁ *ₙ (b₂ +ₙ b₃)) +ₙ (b₁ *ₙ (a₂ +ₙ a₃))) ≅ (r12 +ₙ r22) :=
    binCong add (mulDistribL_cong a₁ b₂ b₃) (mulDistribL_cong b₁ a₂ a₃) ⟫
    natPoly4 (a₁ *ₙ b₂) (a₁ *ₙ b₃) (b₁ *ₙ a₂) (b₁ *ₙ a₃)
      (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))
      (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
  let hPair : Valid (intPair ((a₁ *ₙ (a₂ +ₙ a₃)) +ₙ (b₁ *ₙ (b₂ +ₙ b₃)))
      ((a₁ *ₙ (b₂ +ₙ b₃)) +ₙ (b₁ *ₙ (a₂ +ₙ a₃))) =ₜ intPair (r11 +ₙ r21) (r12 +ₙ r22)) :=
    eqOfProof (Proof.compCongR intProj (Protop.Proof.pairCong posEq negEq))
  let eqSub : (((intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (intAdd ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) =ₜ
      (intAdd ∘ Mor.pair (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                         (intMul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd))) ∘ m₃) ≅
      (intPair ((a₁ *ₙ (a₂ +ₙ a₃)) +ₙ (b₁ *ₙ (b₂ +ₙ b₃)))
         ((a₁ *ₙ (b₂ +ₙ b₃)) +ₙ (b₁ *ₙ (a₂ +ₙ a₃))) =ₜ intPair (r11 +ₙ r21) (r12 +ₙ r22)) :=
    eqSubstMap m₃ _ _ ⟫ eqCongTerm lhsEq rhsEq
  proofOfEq (quotInd3 intEquiv intEquiv intEquiv _ (validCong (Protop.Proof.sym eqSub) hPair)))
  (by dsimp only; exact proofOfEq_extEq _ rfl)

private theorem intAddCommUniv_isPure : intAddCommUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure
  have _ := @intAddPair_cong_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem intAddZeroLUniv_isPure : intAddZeroLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure; have _ := @intZeroPair_cong_isPure
  have _ := intIdPairCong_isPure; have _ := @intAddPair_cong_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem intAddNegLUniv_isPure : intAddNegLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure; have _ := @intZeroPair_cong_isPure
  have _ := intIdPairCong_isPure; have _ := intProjIdPairCong_isPure
  have _ := @intNegPair_cong_isPure; have _ := @intAddPair_cong_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem intMulCommUniv_isPure : intMulCommUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intMul_isPure
  have _ := @intMulPair_cong_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem intMulOneLUniv_isPure : intMulOneLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intMul_isPure
  have _ := intOneUniv_isPure; have _ := @intOneSubst_isPure; have _ := @intOnePair_cong_isPure
  have _ := intIdPairCong_isPure; have _ := @intMulPair_cong_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem intAddAssocUniv_isPure : intAddAssocUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure
  have _ := @intAddPair_cong_isPure; have _ := @quotInd3_isPure
  prove_pure

private theorem intMulAssocUniv_isPure : intMulAssocUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intMul_isPure
  have _ := @intMulPair_cong_isPure; have _ := @quotInd3_isPure
  prove_pure

private theorem intMulDistribLUniv_isPure : intMulDistribLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure; have _ := intMul_isPure
  have _ := @intAddPair_cong_isPure; have _ := @intMulPair_cong_isPure; have _ := @quotInd3_isPure
  prove_pure

-- ============================================================
-- 4. Generic Zero-Axiom `CommRingOps` & `RingPoly` Normalizer
-- ============================================================

structure CommRingOps (R : Ob) : Type where
  zero        : Ob.top ⟶ R
  one         : Ob.top ⟶ R
  neg         : R ⟶ R
  add         : (R ×ₜ R) ⟶ R
  mul         : (R ×ₜ R) ⟶ R
  addComm     : (add ∘ swap) ≅ add
  addAssoc    : (add ∘ Mor.pair (add ∘ Mor.fst) Mor.snd) ≅
                  (add ∘ Mor.pair (Mor.fst ∘ Mor.fst) (add ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))
  addZeroL    : (add ∘ Mor.pair (zero ∘ Mor.bang R) Mor.id) ≅ Mor.id
  addNegL     : (add ∘ Mor.pair neg Mor.id) ≅ (zero ∘ Mor.bang R)
  mulComm     : (mul ∘ swap) ≅ mul
  mulAssoc    : (mul ∘ Mor.pair (mul ∘ Mor.fst) Mor.snd) ≅
                  (mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (mul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd))
  mulOneL     : (mul ∘ Mor.pair (one ∘ Mor.bang R) Mor.id) ≅ Mor.id
  mulDistribL : (mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (add ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ≅
                  (add ∘ Mor.pair (mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                                   (mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd))

def CommRingOps.isPure {R : Ob} (ops : CommRingOps R) : Bool :=
  ops.zero.isPure && ops.one.isPure && ops.neg.isPure && ops.add.isPure && ops.mul.isPure &&
  ops.addComm.isPure && ops.addAssoc.isPure && ops.addZeroL.isPure && ops.addNegL.isPure &&
  ops.mulComm.isPure && ops.mulAssoc.isPure && ops.mulOneL.isPure && ops.mulDistribL.isPure

private theorem bool_and_l' : ∀ {a b : Bool}, (a && b) = Bool.true → a = Bool.true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_r' : ∀ {a b : Bool}, (a && b) = Bool.true → b = Bool.true
  | true, true, _ => rfl
  | false, _, h => Bool.noConfusion h
  | true, false, h => Bool.noConfusion h

private theorem bool_and_i' : ∀ {a b : Bool}, a = Bool.true → b = Bool.true → (a && b) = Bool.true
  | true, true, _, _ => rfl
  | false, _, h, _ => Bool.noConfusion h
  | _, false, _, h => Bool.noConfusion h

theorem CommRingOps.zero_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.zero.isPure = Bool.true :=
  bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h)))))))))))
theorem CommRingOps.one_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.one.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h)))))))))))
theorem CommRingOps.neg_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.neg.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h))))))))))
theorem CommRingOps.add_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.add.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h)))))))))
theorem CommRingOps.mul_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.mul.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h))))))))
theorem CommRingOps.addComm_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.addComm.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h)))))))
theorem CommRingOps.addAssoc_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.addAssoc.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h))))))
theorem CommRingOps.addZeroL_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.addZeroL.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h)))))
theorem CommRingOps.addNegL_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.addNegL.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' (bool_and_l' h))))
theorem CommRingOps.mulComm_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.mulComm.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' (bool_and_l' h)))
theorem CommRingOps.mulAssoc_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.mulAssoc.isPure = Bool.true :=
  bool_and_r' (bool_and_l' (bool_and_l' h))
theorem CommRingOps.mulOneL_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.mulOneL.isPure = Bool.true :=
  bool_and_r' (bool_and_l' h)
theorem CommRingOps.mulDistribL_isPure {R : Ob} {ops : CommRingOps R} (h : ops.isPure = Bool.true) : ops.mulDistribL.isPure = Bool.true :=
  bool_and_r' h

theorem CommRingOps.mk_isPure {R : Ob} {ops : CommRingOps R}
    (h0 : ops.zero.isPure = Bool.true) (h1 : ops.one.isPure = Bool.true)
    (hneg : ops.neg.isPure = Bool.true) (hadd : ops.add.isPure = Bool.true) (hmul : ops.mul.isPure = Bool.true)
    (hac : ops.addComm.isPure = Bool.true) (haa : ops.addAssoc.isPure = Bool.true)
    (haz : ops.addZeroL.isPure = Bool.true) (han : ops.addNegL.isPure = Bool.true)
    (hmc : ops.mulComm.isPure = Bool.true) (hma : ops.mulAssoc.isPure = Bool.true)
    (hmo : ops.mulOneL.isPure = Bool.true) (hmd : ops.mulDistribL.isPure = Bool.true) :
    ops.isPure = Bool.true :=
  bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i'
    (bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i' (bool_and_i' h0 h1) hneg) hadd) hmul)
    hac) haa) haz) han) hmc) hma) hmo) hmd

@[reducible] def rZero {Γ R : Ob} (ops : CommRingOps R) : Γ ⟶ R := ops.zero ∘ Mor.bang Γ
@[reducible] def rOne  {Γ R : Ob} (ops : CommRingOps R) : Γ ⟶ R := ops.one ∘ Mor.bang Γ
@[reducible] def rNeg  {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) : Γ ⟶ R := ops.neg ∘ a
@[reducible] def rAdd  {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) : Γ ⟶ R := ops.add ∘ Mor.pair a b
@[reducible] def rMul  {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) : Γ ⟶ R := ops.mul ∘ Mor.pair a b
@[reducible] def rSub  {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) : Γ ⟶ R := rAdd ops a (rNeg ops b)

def rAddComm_cong {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) :
    rAdd ops a b ≅ rAdd ops b a :=
  Proof.compCongR ops.add (Protop.Proof.sym (Proof.swapPair b a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ops.add swap (Mor.pair b a)) ⟫
  Proof.compCongL ops.addComm (Mor.pair b a)

def rAddAssoc_cong {Γ R : Ob} (ops : CommRingOps R) (a b c : Γ ⟶ R) :
    rAdd ops (rAdd ops a b) c ≅ rAdd ops a (rAdd ops b c) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((ops.add ∘ Mor.pair (ops.add ∘ Mor.fst) Mor.snd) ∘ m) ≅ rAdd ops (rAdd ops a b) c :=
    Protop.Proof.ass ops.add _ m ⟫
    Proof.compCongR ops.add
      (Protop.Proof.pairComp (ops.add ∘ Mor.fst) Mor.snd m ⟫
       Protop.Proof.pairCong (Protop.Proof.ass ops.add Mor.fst m ⟫ Proof.compCongR ops.add (Protop.Proof.pair1 _ _))
         (Protop.Proof.pair2 _ _))
  let p2 : ((ops.add ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ops.add ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m) ≅
      rAdd ops a (rAdd ops b c) :=
    Protop.Proof.ass ops.add _ m ⟫
    Proof.compCongR ops.add
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) _ m ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b)
         (Protop.Proof.ass ops.add _ m ⟫
          Proof.compCongR ops.add (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b)
              (Protop.Proof.pair2 _ _))))
  Protop.Proof.sym p1 ⟫ Proof.compCongL ops.addAssoc m ⟫ p2

def rAddZeroL_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rAdd ops (rZero ops) a ≅ a :=
  Proof.compCongR ops.add
    (Protop.Proof.pairCong
      (Proof.compCongR ops.zero (Protop.Proof.sym (Proof.bangComp a)) ⟫ Protop.Proof.sym (Protop.Proof.ass ops.zero (Mor.bang R) a))
      (Protop.Proof.sym (Protop.Proof.leftId a)) ⟫
     Protop.Proof.sym (Protop.Proof.pairComp (ops.zero ∘ Mor.bang R) Mor.id a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ops.add (Mor.pair (ops.zero ∘ Mor.bang R) Mor.id) a) ⟫
  Proof.compCongL ops.addZeroL a ⟫
  Protop.Proof.leftId a

def rAddZeroR_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rAdd ops a (rZero ops) ≅ a :=
  rAddComm_cong ops a (rZero ops) ⟫ rAddZeroL_cong ops a

def rAddNegL_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rAdd ops (rNeg ops a) a ≅ rZero ops :=
  Proof.compCongR ops.add
    (Protop.Proof.pairCong (Protop.Proof.refl (ops.neg ∘ a)) (Protop.Proof.sym (Protop.Proof.leftId a)) ⟫
     Protop.Proof.sym (Protop.Proof.pairComp ops.neg Mor.id a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ops.add (Mor.pair ops.neg Mor.id) a) ⟫
  Proof.compCongL ops.addNegL a ⟫
  Protop.Proof.ass ops.zero (Mor.bang R) a ⟫
  Proof.compCongR ops.zero (Proof.bangComp a)

def rAddNegR_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rAdd ops a (rNeg ops a) ≅ rZero ops :=
  rAddComm_cong ops a (rNeg ops a) ⟫ rAddNegL_cong ops a

def rMulComm_cong {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) :
    rMul ops a b ≅ rMul ops b a :=
  Proof.compCongR ops.mul (Protop.Proof.sym (Proof.swapPair b a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ops.mul swap (Mor.pair b a)) ⟫
  Proof.compCongL ops.mulComm (Mor.pair b a)

def rMulAssoc_cong {Γ R : Ob} (ops : CommRingOps R) (a b c : Γ ⟶ R) :
    rMul ops (rMul ops a b) c ≅ rMul ops a (rMul ops b c) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((ops.mul ∘ Mor.pair (ops.mul ∘ Mor.fst) Mor.snd) ∘ m) ≅ rMul ops (rMul ops a b) c :=
    Protop.Proof.ass ops.mul _ m ⟫
    Proof.compCongR ops.mul
      (Protop.Proof.pairComp (ops.mul ∘ Mor.fst) Mor.snd m ⟫
       Protop.Proof.pairCong (Protop.Proof.ass ops.mul Mor.fst m ⟫ Proof.compCongR ops.mul (Protop.Proof.pair1 _ _))
         (Protop.Proof.pair2 _ _))
  let p2 : ((ops.mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ops.mul ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m) ≅
      rMul ops a (rMul ops b c) :=
    Protop.Proof.ass ops.mul _ m ⟫
    Proof.compCongR ops.mul
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) _ m ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b)
         (Protop.Proof.ass ops.mul _ m ⟫
          Proof.compCongR ops.mul (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b)
              (Protop.Proof.pair2 _ _))))
  Protop.Proof.sym p1 ⟫ Proof.compCongL ops.mulAssoc m ⟫ p2

def rMulOneL_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rMul ops (rOne ops) a ≅ a :=
  Proof.compCongR ops.mul
    (Protop.Proof.pairCong
      (Proof.compCongR ops.one (Protop.Proof.sym (Proof.bangComp a)) ⟫ Protop.Proof.sym (Protop.Proof.ass ops.one (Mor.bang R) a))
      (Protop.Proof.sym (Protop.Proof.leftId a)) ⟫
     Protop.Proof.sym (Protop.Proof.pairComp (ops.one ∘ Mor.bang R) Mor.id a)) ⟫
  Protop.Proof.sym (Protop.Proof.ass ops.mul (Mor.pair (ops.one ∘ Mor.bang R) Mor.id) a) ⟫
  Proof.compCongL ops.mulOneL a ⟫
  Protop.Proof.leftId a

def rMulOneR_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rMul ops a (rOne ops) ≅ a :=
  rMulComm_cong ops a (rOne ops) ⟫ rMulOneL_cong ops a

def rMulDistribL_cong {Γ R : Ob} (ops : CommRingOps R) (a b c : Γ ⟶ R) :
    rMul ops a (rAdd ops b c) ≅ rAdd ops (rMul ops a b) (rMul ops a c) :=
  let m := Mor.pair (Mor.pair a b) c
  let p1 : ((ops.mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (ops.add ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) ∘ m) ≅
      rMul ops a (rAdd ops b c) :=
    Protop.Proof.ass ops.mul _ m ⟫
    Proof.compCongR ops.mul
      (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) _ m ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b)
         (Protop.Proof.ass ops.add _ m ⟫
          Proof.compCongR ops.add (Protop.Proof.pairComp (Mor.snd ∘ Mor.fst) Mor.snd m ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b)
              (Protop.Proof.pair2 _ _))))
  let p2 : ((ops.add ∘ Mor.pair (ops.mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
                                  (ops.mul ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd)) ∘ m) ≅
      rAdd ops (rMul ops a b) (rMul ops a c) :=
    Protop.Proof.ass ops.add _ m ⟫
    Proof.compCongR ops.add
      (Protop.Proof.pairComp _ _ m ⟫
       Protop.Proof.pairCong
         (Protop.Proof.ass ops.mul _ m ⟫
          Proof.compCongR ops.mul (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) m ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b)
              (Protop.Proof.ass Mor.snd Mor.fst m ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b)))
         (Protop.Proof.ass ops.mul _ m ⟫
          Proof.compCongR ops.mul (Protop.Proof.pairComp (Mor.fst ∘ Mor.fst) Mor.snd m ⟫
            Protop.Proof.pairCong
              (Protop.Proof.ass Mor.fst Mor.fst m ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b)
              (Protop.Proof.pair2 _ _))))
  Protop.Proof.sym p1 ⟫ Proof.compCongL ops.mulDistribL m ⟫ p2

def rMulDistribR_cong {Γ R : Ob} (ops : CommRingOps R) (a b c : Γ ⟶ R) :
    rMul ops (rAdd ops a b) c ≅ rAdd ops (rMul ops a c) (rMul ops b c) :=
  rMulComm_cong ops (rAdd ops a b) c ⟫
  rMulDistribL_cong ops c a b ⟫
  binCong ops.add (rMulComm_cong ops c a) (rMulComm_cong ops c b)

def rNegNeg_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rNeg ops (rNeg ops a) ≅ a :=
  let na := rNeg ops a
  let nna := rNeg ops na
  Protop.Proof.sym (rAddZeroR_cong ops nna) ⟫
  binCong ops.add (Protop.Proof.refl nna) (Protop.Proof.sym (rAddNegL_cong ops a)) ⟫
  Protop.Proof.sym (rAddAssoc_cong ops nna na a) ⟫
  binCong ops.add (rAddNegL_cong ops na) (Protop.Proof.refl a) ⟫
  rAddZeroL_cong ops a

def rNegZero_cong {Γ R : Ob} (ops : CommRingOps R) :
    rNeg ops (rZero (Γ := Γ) ops) ≅ rZero ops :=
  Protop.Proof.sym (rAddZeroR_cong ops (rNeg ops (rZero ops))) ⟫ rAddNegL_cong ops (rZero ops)

def rNegAdd_cong {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) :
    rNeg ops (rAdd ops a b) ≅ rAdd ops (rNeg ops a) (rNeg ops b) :=
  let s := rAdd ops a b
  let ns := rNeg ops s
  let na := rNeg ops a
  let nb := rNeg ops b
  let sumNeg := rAdd ops na nb
  let cancelSum : rAdd ops s sumNeg ≅ rZero ops :=
    rAddAssoc_cong ops a b sumNeg ⟫
    binCong ops.add (Protop.Proof.refl a)
      (Protop.Proof.sym (rAddAssoc_cong ops b na nb) ⟫
       binCong ops.add (rAddComm_cong ops b na) (Protop.Proof.refl nb) ⟫
       rAddAssoc_cong ops na b nb ⟫
       binCong ops.add (Protop.Proof.refl na) (rAddNegR_cong ops b) ⟫
       rAddZeroR_cong ops na) ⟫
    rAddNegR_cong ops a
  Protop.Proof.sym (rAddZeroR_cong ops ns) ⟫
  binCong ops.add (Protop.Proof.refl ns) (Protop.Proof.sym cancelSum) ⟫
  Protop.Proof.sym (rAddAssoc_cong ops ns s sumNeg) ⟫
  binCong ops.add (rAddNegL_cong ops s) (Protop.Proof.refl sumNeg) ⟫
  rAddZeroL_cong ops sumNeg

def rMulZeroL_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rMul ops (rZero ops) a ≅ rZero ops :=
  let za := rMul ops (rZero ops) a
  let nza := rNeg ops za
  let dbl : rAdd ops za za ≅ za :=
    Protop.Proof.sym (rMulDistribR_cong ops (rZero ops) (rZero ops) a) ⟫
    binCong ops.mul (rAddZeroL_cong ops (rZero ops)) (Protop.Proof.refl a)
  Protop.Proof.sym (rAddZeroL_cong ops za) ⟫
  binCong ops.add (Protop.Proof.sym (rAddNegL_cong ops za)) (Protop.Proof.refl za) ⟫
  rAddAssoc_cong ops nza za za ⟫
  binCong ops.add (Protop.Proof.refl nza) dbl ⟫
  rAddNegL_cong ops za

def rMulZeroR_cong {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) :
    rMul ops a (rZero ops) ≅ rZero ops :=
  rMulComm_cong ops a (rZero ops) ⟫ rMulZeroL_cong ops a

def rMulNegL_cong {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) :
    rMul ops (rNeg ops a) b ≅ rNeg ops (rMul ops a b) :=
  let lhs := rMul ops (rNeg ops a) b
  let ab := rMul ops a b
  let nab := rNeg ops ab
  let sumZero : rAdd ops lhs ab ≅ rZero ops :=
    Protop.Proof.sym (rMulDistribR_cong ops (rNeg ops a) a b) ⟫
    binCong ops.mul (rAddNegL_cong ops a) (Protop.Proof.refl b) ⟫
    rMulZeroL_cong ops b
  Protop.Proof.sym (rAddZeroR_cong ops lhs) ⟫
  binCong ops.add (Protop.Proof.refl lhs) (Protop.Proof.sym (rAddNegR_cong ops ab)) ⟫
  Protop.Proof.sym (rAddAssoc_cong ops lhs ab nab) ⟫
  binCong ops.add sumZero (Protop.Proof.refl nab) ⟫
  rAddZeroL_cong ops nab

def rMulNegR_cong {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) :
    rMul ops a (rNeg ops b) ≅ rNeg ops (rMul ops a b) :=
  rMulComm_cong ops a (rNeg ops b) ⟫ rMulNegL_cong ops b a ⟫ Proof.compCongR ops.neg (rMulComm_cong ops b a)

theorem rAddComm_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (rAddComm_cong ops a b).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.addComm_isPure hops
  prove_pure

theorem rAddAssoc_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b c : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (rAddAssoc_cong ops a b c).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.addAssoc_isPure hops
  prove_pure

theorem rAddZeroL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rAddZeroL_cong ops a).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.zero_isPure hops; have _ := ops.addZeroL_isPure hops
  prove_pure

theorem rAddZeroR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rAddZeroR_cong ops a).isPure = Bool.true := by
  have _ := ops.zero_isPure hops
  have _ := @rAddComm_cong_isPure; have _ := @rAddZeroL_cong_isPure
  prove_pure

theorem rAddNegL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rAddNegL_cong ops a).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
  have _ := ops.zero_isPure hops; have _ := ops.addNegL_isPure hops
  prove_pure

theorem rAddNegR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rAddNegR_cong ops a).isPure = Bool.true := by
  have _ := ops.neg_isPure hops
  have _ := @rAddComm_cong_isPure; have _ := @rAddNegL_cong_isPure
  prove_pure

theorem rMulComm_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (rMulComm_cong ops a b).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.mulComm_isPure hops
  prove_pure

theorem rMulAssoc_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b c : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (rMulAssoc_cong ops a b c).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.mulAssoc_isPure hops
  prove_pure

theorem rMulOneL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rMulOneL_cong ops a).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.one_isPure hops; have _ := ops.mulOneL_isPure hops
  prove_pure

theorem rMulOneR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rMulOneR_cong ops a).isPure = Bool.true := by
  have _ := ops.one_isPure hops
  have _ := @rMulComm_cong_isPure; have _ := @rMulOneL_cong_isPure
  prove_pure

theorem rMulDistribL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b c : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (rMulDistribL_cong ops a b c).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.add_isPure hops; have _ := ops.mulDistribL_isPure hops
  prove_pure

theorem rMulDistribR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b c : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (rMulDistribR_cong ops a b c).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.mul_isPure hops
  have _ := @rMulComm_cong_isPure; have _ := @rMulDistribL_cong_isPure
  prove_pure

theorem rNegNeg_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rNegNeg_cong ops a).isPure = Bool.true := by
  have _ := ops.neg_isPure hops; have _ := ops.add_isPure hops
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddNegL_cong_isPure
  have _ := @rAddAssoc_cong_isPure; have _ := @rAddZeroL_cong_isPure
  prove_pure

theorem rNegZero_cong_isPure {Γ R : Ob} {ops : CommRingOps R}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) :
    (rNegZero_cong (Γ := Γ) ops).isPure = Bool.true := by
  have _ := ops.neg_isPure hops; have _ := ops.zero_isPure hops
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddNegL_cong_isPure
  prove_pure

theorem rNegAdd_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (rNegAdd_cong ops a b).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
  have _ := @rAddAssoc_cong_isPure; have _ := @rAddComm_cong_isPure
  have _ := @rAddNegR_cong_isPure; have _ := @rAddNegL_cong_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  prove_pure

theorem rMulZeroL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rMulZeroL_cong ops a).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.neg_isPure hops
  have _ := ops.add_isPure hops; have _ := ops.zero_isPure hops
  have _ := @rMulDistribR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @rAddNegL_cong_isPure; have _ := @rAddAssoc_cong_isPure
  prove_pure

theorem rMulZeroR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (rMulZeroR_cong ops a).isPure = Bool.true := by
  have _ := ops.zero_isPure hops
  have _ := @rMulComm_cong_isPure; have _ := @rMulZeroL_cong_isPure
  prove_pure

theorem rMulNegL_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (rMulNegL_cong ops a b).isPure = Bool.true := by
  have _ := ops.mul_isPure hops; have _ := ops.neg_isPure hops; have _ := ops.add_isPure hops
  have _ := @rMulDistribR_cong_isPure; have _ := @rAddNegL_cong_isPure; have _ := @rMulZeroL_cong_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rAddNegR_cong_isPure
  have _ := @rAddAssoc_cong_isPure; have _ := @rAddZeroL_cong_isPure
  prove_pure

theorem rMulNegR_cong_isPure {Γ R : Ob} {ops : CommRingOps R} {a b : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (rMulNegR_cong ops a b).isPure = Bool.true := by
  have _ := ops.neg_isPure hops
  have _ := @rMulComm_cong_isPure; have _ := @rMulNegL_cong_isPure
  prove_pure

def ringAtomsPure {Γ R : Ob} : List (Γ ⟶ R) → Bool
  | [] => true
  | a :: as => a.isPure && ringAtomsPure as

theorem ringAtomsPure_nil {Γ R : Ob} : ringAtomsPure (Γ := Γ) (R := R) [] = Bool.true := rfl

theorem ringAtomsPure_cons {Γ R : Ob} {a : Γ ⟶ R} {as : List (Γ ⟶ R)}
    (ha : a.isPure = Bool.true) (has : ringAtomsPure as = Bool.true) :
    ringAtomsPure (a :: as) = Bool.true :=
  bool_and_i' ha has

def getRingAtom {Γ R : Ob} (ops : CommRingOps R) : List (Γ ⟶ R) → Nat → (Γ ⟶ R)
  | [], _ => rZero ops
  | a :: _, 0 => a
  | _ :: as, .succ i => getRingAtom ops as i

private theorem morPair_isPure {Γ A B : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (Mor.pair a b).isPure = Bool.true := by prove_pure

theorem getRingAtom_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true)
    (ha : ringAtomsPure atoms = Bool.true) (i : Nat) :
    (getRingAtom ops atoms i).isPure = Bool.true := by
  induction atoms generalizing i with
  | nil => cases i <;> exact Mor.comp_isPure (ops.zero_isPure hops) (Mor.bang_isPure hΓ)
  | cons a as ih =>
    cases i with
    | zero => exact bool_and_l' ha
    | succ j => exact ih (bool_and_r' ha) j

def rNatLit {Γ R : Ob} (ops : CommRingOps R) : Nat → (Γ ⟶ R)
  | 0 => rZero ops
  | .succ n => rAdd ops (rNatLit ops n) (rOne ops)

theorem rNatLit_isPure {Γ R : Ob} {ops : CommRingOps R}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (n : Nat) :
    (rNatLit (Γ := Γ) ops n).isPure = Bool.true := by
  have hz := Mor.comp_isPure (ops.zero_isPure hops) (Mor.bang_isPure hΓ)
  have ho := Mor.comp_isPure (ops.one_isPure hops) (Mor.bang_isPure hΓ)
  have ha := ops.add_isPure hops
  induction n with
  | zero => exact hz
  | succ _ ih => exact Mor.comp_isPure ha (morPair_isPure ih ho)

inductive RingPoly {Γ R : Ob} (atoms : List (Γ ⟶ R)) : Type where
  | atom : Nat → RingPoly atoms
  | zero : RingPoly atoms
  | one  : RingPoly atoms
  | lit  : Nat → RingPoly atoms
  | neg  : RingPoly atoms → RingPoly atoms
  | add  : RingPoly atoms → RingPoly atoms → RingPoly atoms
  | sub  : RingPoly atoms → RingPoly atoms → RingPoly atoms
  | mul  : RingPoly atoms → RingPoly atoms → RingPoly atoms

def RingPoly.eval {Γ R : Ob} (ops : CommRingOps R) {atoms : List (Γ ⟶ R)} :
    RingPoly atoms → (Γ ⟶ R)
  | .atom i => getRingAtom ops atoms i
  | .zero => rZero ops
  | .one => rOne ops
  | .lit n => rNatLit ops n
  | .neg e => rNeg ops (eval ops e)
  | .add e₁ e₂ => rAdd ops (eval ops e₁) (eval ops e₂)
  | .sub e₁ e₂ => rSub ops (eval ops e₁) (eval ops e₂)
  | .mul e₁ e₂ => rMul ops (eval ops e₁) (eval ops e₂)

theorem RingPoly.eval_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true)
    (ha : ringAtomsPure atoms = Bool.true) (e : RingPoly atoms) :
    (e.eval ops).isPure = Bool.true := by
  induction e with
  | atom i => exact getRingAtom_isPure hops hΓ ha i
  | zero => exact Mor.comp_isPure (ops.zero_isPure hops) (Mor.bang_isPure hΓ)
  | one => exact Mor.comp_isPure (ops.one_isPure hops) (Mor.bang_isPure hΓ)
  | lit n => exact rNatLit_isPure hops hΓ n
  | neg _ ih => exact Mor.comp_isPure (ops.neg_isPure hops) ih
  | add _ _ ih1 ih2 => exact Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure ih1 ih2)
  | sub _ _ ih1 ih2 =>
    exact Mor.comp_isPure (ops.add_isPure hops)
      (morPair_isPure ih1 (Mor.comp_isPure (ops.neg_isPure hops) ih2))
  | mul _ _ ih1 ih2 => exact Mor.comp_isPure (ops.mul_isPure hops) (morPair_isPure ih1 ih2)

def rEvalMono {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) : List Nat → (Γ ⟶ R)
  | [] => rOne ops
  | i :: is => rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms is)

def rEvalNF {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) : PolyNF → (Γ ⟶ R)
  | [] => rZero ops
  | m :: ms => rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms ms)

def rEvalPair {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) (pn : PolyNF × PolyNF) :
    Γ ⟶ R :=
  rSub ops (rEvalNF ops atoms pn.1) (rEvalNF ops atoms pn.2)

theorem rEvalMono_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true)
    (ha : ringAtomsPure atoms = Bool.true) (m : List Nat) :
    (rEvalMono ops atoms m).isPure = Bool.true := by
  induction m with
  | nil => exact Mor.comp_isPure (ops.one_isPure hops) (Mor.bang_isPure hΓ)
  | cons i _ ih => exact Mor.comp_isPure (ops.mul_isPure hops) (morPair_isPure (getRingAtom_isPure hops hΓ ha i) ih)

theorem rEvalNF_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true)
    (ha : ringAtomsPure atoms = Bool.true) (p : PolyNF) :
    (rEvalNF ops atoms p).isPure = Bool.true := by
  induction p with
  | nil => exact Mor.comp_isPure (ops.zero_isPure hops) (Mor.bang_isPure hΓ)
  | cons m _ ih => exact Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure (rEvalMono_isPure hops hΓ ha m) ih)

theorem rEvalPair_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true)
    (ha : ringAtomsPure atoms = Bool.true) (pn : PolyNF × PolyNF) :
    (rEvalPair ops atoms pn).isPure = Bool.true := by
  exact Mor.comp_isPure (ops.add_isPure hops)
    (morPair_isPure (rEvalNF_isPure hops hΓ ha pn.1)
      (Mor.comp_isPure (ops.neg_isPure hops) (rEvalNF_isPure hops hΓ ha pn.2)))

private def rBranchMono {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R))
    (i j : Nat) (js : List Nat)
    (pt : Unit → (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)) ≅ rEvalMono ops atoms (i :: j :: js)))
    (pf : Unit → (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)) ≅ rEvalMono ops atoms (j :: insertMono i js))) :
    (b : Bool) → (Nat.ble i j = b) →
    (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)) ≅ rEvalMono ops atoms (insertMono i (j :: js)))
  | true, h => pt () ⟫ proofOfMorEq (congrArg (fun b => rEvalMono ops atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
  | false, h => pf () ⟫ proofOfMorEq (congrArg (fun b => rEvalMono ops atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)

private theorem rBranchMono_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (i j : Nat) (js : List Nat)
    {pt : Unit → (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)) ≅ rEvalMono ops atoms (i :: j :: js))}
    {pf : Unit → (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)) ≅ rEvalMono ops atoms (j :: insertMono i js))}
    (hpt : (pt ()).isPure = Bool.true) (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : Nat.ble i j = b), (rBranchMono ops atoms i j js pt pf b h).isPure = Bool.true
  | true, h =>
    have _ := hpt
    have h1 := rEvalMono_isPure hops hΓ ha (i :: j :: js)
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalMono ops atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
    by dsimp only [rBranchMono]; prove_pure
  | false, h =>
    have _ := hpf
    have h1 := rEvalMono_isPure hops hΓ ha (j :: insertMono i js)
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalMono ops atoms (match b with | true => i :: j :: js | false => j :: insertMono i js)) h.symm)
    by dsimp only [rBranchMono]; prove_pure

def rInsertMonoProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) (i : Nat) :
    (m : List Nat) → (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms m) ≅ rEvalMono ops atoms (insertMono i m))
  | [] => Protop.Proof.refl _
  | j :: js =>
    let a := getRingAtom ops atoms i
    let b := getRingAtom ops atoms j
    let rest := rEvalMono ops atoms js
    rBranchMono ops atoms i j js
      (fun _ => Protop.Proof.refl _)
      (fun _ =>
        Protop.Proof.sym (rMulAssoc_cong ops a b rest) ⟫
        binCong ops.mul (rMulComm_cong ops a b) (Protop.Proof.refl rest) ⟫
        rMulAssoc_cong ops b a rest ⟫
        binCong ops.mul (Protop.Proof.refl b) (rInsertMonoProof ops atoms i js))
      (Nat.ble i j) rfl

theorem rInsertMonoProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (i : Nat) (m : List Nat) : (rInsertMonoProof ops atoms i m).isPure = Bool.true := by
  induction m with
  | nil => exact Protop.Proof.refl_isPure (Mor.comp_isPure (ops.mul_isPure hops)
      (morPair_isPure (getRingAtom_isPure hops hΓ ha i) (rEvalMono_isPure hops hΓ ha [])))
  | cons j js ih =>
    have h1 := rEvalMono_isPure hops hΓ ha (i :: j :: js)
    have hpt : ((fun _ : Unit => Protop.Proof.refl (rMul ops (getRingAtom ops atoms i) (rEvalMono ops atoms (j :: js)))) ()).isPure = Bool.true := by
      dsimp only
      exact Protop.Proof.refl_isPure (Mor.comp_isPure (ops.mul_isPure hops)
        (morPair_isPure (getRingAtom_isPure hops hΓ ha i) (rEvalMono_isPure hops hΓ ha (j :: js))))
    have ha' := getRingAtom_isPure hops hΓ ha i
    have hb' := getRingAtom_isPure hops hΓ ha j
    have hr' := rEvalMono_isPure hops hΓ ha js
    have _ := ops.mul_isPure hops
    have _ := @rMulAssoc_cong_isPure
    have _ := @rMulComm_cong_isPure
    have hpf : ((fun _ : Unit =>
        Protop.Proof.sym (rMulAssoc_cong ops (getRingAtom ops atoms i) (getRingAtom ops atoms j) (rEvalMono ops atoms js)) ⟫
        binCong ops.mul (rMulComm_cong ops (getRingAtom ops atoms i) (getRingAtom ops atoms j)) (Protop.Proof.refl (rEvalMono ops atoms js)) ⟫
        rMulAssoc_cong ops (getRingAtom ops atoms j) (getRingAtom ops atoms i) (rEvalMono ops atoms js) ⟫
        binCong ops.mul (Protop.Proof.refl (getRingAtom ops atoms j)) (rInsertMonoProof ops atoms i js)) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    exact rBranchMono_isPure hops hΓ ha i j js hpt hpf (Nat.ble i j) rfl

def rMergeMonoProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) :
    (m₁ m₂ : List Nat) → (rMul ops (rEvalMono ops atoms m₁) (rEvalMono ops atoms m₂) ≅ rEvalMono ops atoms (mergeMono m₁ m₂))
  | [], m₂ => rMulOneL_cong ops (rEvalMono ops atoms m₂)
  | i :: is, m₂ =>
    rMulAssoc_cong ops (getRingAtom ops atoms i) (rEvalMono ops atoms is) (rEvalMono ops atoms m₂) ⟫
    binCong ops.mul (Protop.Proof.refl (getRingAtom ops atoms i)) (rMergeMonoProof ops atoms is m₂) ⟫
    rInsertMonoProof ops atoms i (mergeMono is m₂)

theorem rMergeMonoProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m₁ m₂ : List Nat) : (rMergeMonoProof ops atoms m₁ m₂).isPure = Bool.true := by
  induction m₁ with
  | nil => exact rMulOneL_cong_isPure hops (rEvalMono_isPure hops hΓ ha m₂)
  | cons i is ih =>
    have _ := getRingAtom_isPure hops hΓ ha i
    have _ := rEvalMono_isPure hops hΓ ha is
    have _ := rEvalMono_isPure hops hΓ ha m₂
    have _ := rInsertMonoProof_isPure hops hΓ ha i (mergeMono is m₂)
    have _ := ops.mul_isPure hops
    have _ := @rMulAssoc_cong_isPure
    prove_pure

private def rBranchNF {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R))
    (m n : List Nat) (ns : PolyNF)
    (pt : Unit → (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)) ≅ rEvalNF ops atoms (m :: n :: ns)))
    (pf : Unit → (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)) ≅ rEvalNF ops atoms (n :: insertNF m ns))) :
    (b : Bool) → (leMono m n = b) →
    (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)) ≅ rEvalNF ops atoms (insertNF m (n :: ns)))
  | true, h => pt () ⟫ proofOfMorEq (congrArg (fun b => rEvalNF ops atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
  | false, h => pf () ⟫ proofOfMorEq (congrArg (fun b => rEvalNF ops atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)

private theorem rBranchNF_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m n : List Nat) (ns : PolyNF)
    {pt : Unit → (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)) ≅ rEvalNF ops atoms (m :: n :: ns))}
    {pf : Unit → (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)) ≅ rEvalNF ops atoms (n :: insertNF m ns))}
    (hpt : (pt ()).isPure = Bool.true) (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : leMono m n = b), (rBranchNF ops atoms m n ns pt pf b h).isPure = Bool.true
  | true, h =>
    have _ := hpt
    have h1 := rEvalNF_isPure hops hΓ ha (m :: n :: ns)
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalNF ops atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
    by dsimp only [rBranchNF]; prove_pure
  | false, h =>
    have _ := hpf
    have h1 := rEvalNF_isPure hops hΓ ha (n :: insertNF m ns)
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalNF ops atoms (match b with | true => m :: n :: ns | false => n :: insertNF m ns)) h.symm)
    by dsimp only [rBranchNF]; prove_pure

def rInsertNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) (m : List Nat) :
    (p : PolyNF) → (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms p) ≅ rEvalNF ops atoms (insertNF m p))
  | [] => Protop.Proof.refl _
  | n :: ns =>
    let em := rEvalMono ops atoms m
    let en := rEvalMono ops atoms n
    let rest := rEvalNF ops atoms ns
    rBranchNF ops atoms m n ns
      (fun _ => Protop.Proof.refl _)
      (fun _ =>
        Protop.Proof.sym (rAddAssoc_cong ops em en rest) ⟫
        binCong ops.add (rAddComm_cong ops em en) (Protop.Proof.refl rest) ⟫
        rAddAssoc_cong ops en em rest ⟫
        binCong ops.add (Protop.Proof.refl en) (rInsertNFProof ops atoms m ns))
      (leMono m n) rfl

theorem rInsertNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m : List Nat) (p : PolyNF) : (rInsertNFProof ops atoms m p).isPure = Bool.true := by
  induction p with
  | nil => exact Protop.Proof.refl_isPure (Mor.comp_isPure (ops.add_isPure hops)
      (morPair_isPure (rEvalMono_isPure hops hΓ ha m) (rEvalNF_isPure hops hΓ ha [])))
  | cons n ns ih =>
    have hpt : ((fun _ : Unit => Protop.Proof.refl (rAdd ops (rEvalMono ops atoms m) (rEvalNF ops atoms (n :: ns)))) ()).isPure = Bool.true := by
      dsimp only
      exact Protop.Proof.refl_isPure (Mor.comp_isPure (ops.add_isPure hops)
        (morPair_isPure (rEvalMono_isPure hops hΓ ha m) (rEvalNF_isPure hops hΓ ha (n :: ns))))
    have _ := rEvalMono_isPure hops hΓ ha m
    have _ := rEvalMono_isPure hops hΓ ha n
    have _ := rEvalNF_isPure hops hΓ ha ns
    have _ := ops.add_isPure hops
    have _ := @rAddAssoc_cong_isPure
    have _ := @rAddComm_cong_isPure
    have hpf : ((fun _ : Unit =>
        Protop.Proof.sym (rAddAssoc_cong ops (rEvalMono ops atoms m) (rEvalMono ops atoms n) (rEvalNF ops atoms ns)) ⟫
        binCong ops.add (rAddComm_cong ops (rEvalMono ops atoms m) (rEvalMono ops atoms n)) (Protop.Proof.refl (rEvalNF ops atoms ns)) ⟫
        rAddAssoc_cong ops (rEvalMono ops atoms n) (rEvalMono ops atoms m) (rEvalNF ops atoms ns) ⟫
        binCong ops.add (Protop.Proof.refl (rEvalMono ops atoms n)) (rInsertNFProof ops atoms m ns)) ()).isPure = Bool.true := by
      dsimp only; prove_pure
    exact rBranchNF_isPure hops hΓ ha m n ns hpt hpf (leMono m n) rfl

def rAddNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) :
    (p q : PolyNF) → (rAdd ops (rEvalNF ops atoms p) (rEvalNF ops atoms q) ≅ rEvalNF ops atoms (addNF p q))
  | [], q => rAddZeroL_cong ops (rEvalNF ops atoms q)
  | m :: ms, q =>
    rAddAssoc_cong ops (rEvalMono ops atoms m) (rEvalNF ops atoms ms) (rEvalNF ops atoms q) ⟫
    binCong ops.add (Protop.Proof.refl (rEvalMono ops atoms m)) (rAddNFProof ops atoms ms q) ⟫
    rInsertNFProof ops atoms m (addNF ms q)

theorem rAddNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (p q : PolyNF) : (rAddNFProof ops atoms p q).isPure = Bool.true := by
  induction p with
  | nil => exact rAddZeroL_cong_isPure hops (rEvalNF_isPure hops hΓ ha q)
  | cons m ms ih =>
    have _ := rEvalMono_isPure hops hΓ ha m
    have _ := rEvalNF_isPure hops hΓ ha ms
    have _ := rEvalNF_isPure hops hΓ ha q
    have _ := rInsertNFProof_isPure hops hΓ ha m (addNF ms q)
    have _ := ops.add_isPure hops
    have _ := @rAddAssoc_cong_isPure
    prove_pure

def rMulMonoNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) (m : List Nat) :
    (p : PolyNF) → (rMul ops (rEvalMono ops atoms m) (rEvalNF ops atoms p) ≅ rEvalNF ops atoms (mulMonoNF m p))
  | [] => rMulZeroR_cong ops (rEvalMono ops atoms m)
  | n :: ns =>
    rMulDistribL_cong ops (rEvalMono ops atoms m) (rEvalMono ops atoms n) (rEvalNF ops atoms ns) ⟫
    binCong ops.add (rMergeMonoProof ops atoms m n) (rMulMonoNFProof ops atoms m ns) ⟫
    rInsertNFProof ops atoms (mergeMono m n) (mulMonoNF m ns)

theorem rMulMonoNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m : List Nat) (p : PolyNF) : (rMulMonoNFProof ops atoms m p).isPure = Bool.true := by
  induction p with
  | nil => exact rMulZeroR_cong_isPure hops (rEvalMono_isPure hops hΓ ha m)
  | cons n ns ih =>
    have _ := rEvalMono_isPure hops hΓ ha m
    have _ := rEvalMono_isPure hops hΓ ha n
    have _ := rEvalNF_isPure hops hΓ ha ns
    have _ := rMergeMonoProof_isPure hops hΓ ha m n
    have _ := rInsertNFProof_isPure hops hΓ ha (mergeMono m n) (mulMonoNF m ns)
    have _ := ops.add_isPure hops
    have _ := @rMulDistribL_cong_isPure
    prove_pure

def rMulNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) :
    (p q : PolyNF) → (rMul ops (rEvalNF ops atoms p) (rEvalNF ops atoms q) ≅ rEvalNF ops atoms (mulNF p q))
  | [], q => rMulZeroL_cong ops (rEvalNF ops atoms q)
  | m :: ms, q =>
    rMulDistribR_cong ops (rEvalMono ops atoms m) (rEvalNF ops atoms ms) (rEvalNF ops atoms q) ⟫
    binCong ops.add (rMulMonoNFProof ops atoms m q) (rMulNFProof ops atoms ms q) ⟫
    rAddNFProof ops atoms (mulMonoNF m q) (mulNF ms q)

theorem rMulNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (p q : PolyNF) : (rMulNFProof ops atoms p q).isPure = Bool.true := by
  induction p with
  | nil => exact rMulZeroL_cong_isPure hops (rEvalNF_isPure hops hΓ ha q)
  | cons m ms ih =>
    have _ := rEvalMono_isPure hops hΓ ha m
    have _ := rEvalNF_isPure hops hΓ ha ms
    have _ := rEvalNF_isPure hops hΓ ha q
    have _ := rMulMonoNFProof_isPure hops hΓ ha m q
    have _ := rAddNFProof_isPure hops hΓ ha (mulMonoNF m q) (mulNF ms q)
    have _ := ops.add_isPure hops
    have _ := @rMulDistribR_cong_isPure
    prove_pure

def rLitNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) :
    (n : Nat) → (rNatLit ops n ≅ rEvalNF ops atoms (litNF n))
  | 0 => Protop.Proof.refl _
  | .succ n =>
    binCong ops.add (rLitNFProof ops atoms n) (Protop.Proof.refl (rOne ops)) ⟫
    rAddComm_cong ops (rEvalNF ops atoms (litNF n)) (rOne ops)

theorem rLitNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (n : Nat) : (rLitNFProof ops atoms n).isPure = Bool.true := by
  induction n with
  | zero => exact Protop.Proof.refl_isPure (Mor.comp_isPure (ops.zero_isPure hops) (Mor.bang_isPure hΓ))
  | succ n ih =>
    have _ := ops.add_isPure hops
    have _ := Mor.comp_isPure (ops.one_isPure hops) (Mor.bang_isPure hΓ)
    have _ := rEvalNF_isPure hops hΓ ha (litNF n)
    have _ := @rAddComm_cong_isPure
    prove_pure

-- Cancel common monomials from two sorted PolyNFs structurally (zero axioms, zero WellFounded.fix)
def monoEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && monoEq as bs

private theorem nat_eq_of_beq : ∀ {a b : Nat}, Nat.beq a b = Bool.true → a = b
  | 0, 0, _ => rfl
  | 0, .succ _, h => Bool.noConfusion h
  | .succ _, 0, h => Bool.noConfusion h
  | .succ _, .succ _, h => congrArg Nat.succ (nat_eq_of_beq h)

private theorem cons_congr {a₁ a₂ : Nat} {l₁ l₂ : List Nat}
    (ha : a₁ = a₂) (hl : l₁ = l₂) : a₁ :: l₁ = a₂ :: l₂ := by
  cases ha; cases hl; rfl

private theorem mono_eq_of_beq : ∀ {m₁ m₂ : List Nat}, monoEq m₁ m₂ = Bool.true → m₁ = m₂
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | _ :: _, _ :: _, h =>
    cons_congr (nat_eq_of_beq (bool_and_l' h)) (mono_eq_of_beq (bool_and_r' h))

def cancelStep (m₁ : List Nat) (ps : PolyNF) (recPs : PolyNF → PolyNF × PolyNF) :
    PolyNF → PolyNF × PolyNF
  | [] => (m₁ :: ps, [])
  | m₂ :: ns =>
    match monoEq m₁ m₂ with
    | true => recPs ns
    | false =>
      match ltMono m₁ m₂ with
      | true =>
        let r := recPs (m₂ :: ns)
        (m₁ :: r.1, r.2)
      | false =>
        let r := cancelStep m₁ ps recPs ns
        (r.1, m₂ :: r.2)

def cancelNF : PolyNF → PolyNF → PolyNF × PolyNF
  | [], ns => ([], ns)
  | m₁ :: ps, ns => cancelStep m₁ ps (cancelNF ps) ns

private def rBranchCancelLt {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R))
    (m₁ m₂ : List Nat) (ps ns : PolyNF)
    (recPs : PolyNF → PolyNF × PolyNF)
    (pt : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2))))
    (pf : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))) :
    (b : Bool) → (ltMono m₁ m₂ = b) →
    (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
     rEvalPair ops atoms (match ltMono m₁ m₂ with
       | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
       | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))
  | true, h => pt () ⟫ proofOfMorEq (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
      | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
  | false, h => pf () ⟫ proofOfMorEq (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
      | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)

private theorem proofTrans_isPure {X Y : Ob} {f g h : X ⟶ Y} {p : f ≅ g} {q : g ≅ h}
    (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) : (p ⟫ q).isPure = Bool.true := by
  prove_pure

private theorem rBranchCancelLt_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m₁ m₂ : List Nat) (ps ns : PolyNF) (recPs : PolyNF → PolyNF × PolyNF)
    {pt : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)))}
    {pf : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))}
    (hpt : (pt ()).isPure = Bool.true) (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : ltMono m₁ m₂ = b), (rBranchCancelLt ops atoms m₁ m₂ ps ns recPs pt pf b h).isPure = Bool.true
  | true, h =>
    have hf := rEvalNF_isPure hops hΓ ha (m₁ :: (recPs (m₂ :: ns)).1)
    have hs := rEvalNF_isPure hops hΓ ha (recPs (m₂ :: ns)).2
    have h1 : (rEvalPair ops atoms (let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2))).isPure = Bool.true :=
      Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure hf (Mor.comp_isPure (ops.neg_isPure hops) hs))
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
      | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
    proofTrans_isPure hpt h2
  | false, h =>
    have hf := rEvalNF_isPure hops hΓ ha (cancelStep m₁ ps recPs ns).1
    have hs := rEvalNF_isPure hops hΓ ha (m₂ :: (cancelStep m₁ ps recPs ns).2)
    have h1 : (rEvalPair ops atoms (let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))).isPure = Bool.true :=
      Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure hf (Mor.comp_isPure (ops.neg_isPure hops) hs))
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
      | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
    proofTrans_isPure hpf h2

private def rBranchCancelEq {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R))
    (m₁ m₂ : List Nat) (ps ns : PolyNF)
    (recPs : PolyNF → PolyNF × PolyNF)
    (pt : (m₁ = m₂) →
          (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
           rEvalPair ops atoms (recPs ns)))
    (pf : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (match ltMono m₁ m₂ with
            | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
            | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))) :
    (b : Bool) → (monoEq m₁ m₂ = b) →
    (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
     rEvalPair ops atoms (match monoEq m₁ m₂ with
       | true => recPs ns
       | false => match ltMono m₁ m₂ with
         | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
         | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))
  | true, h => pt (mono_eq_of_beq h) ⟫ proofOfMorEq (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => recPs ns
      | false => match ltMono m₁ m₂ with
        | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
        | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
  | false, h => pf () ⟫ proofOfMorEq (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => recPs ns
      | false => match ltMono m₁ m₂ with
        | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
        | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)

private theorem rBranchCancelEq_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m₁ m₂ : List Nat) (ps ns : PolyNF) (recPs : PolyNF → PolyNF × PolyNF)
    {pt : (m₁ = m₂) →
          (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
           rEvalPair ops atoms (recPs ns))}
    {pf : Unit → (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅
          rEvalPair ops atoms (match ltMono m₁ m₂ with
            | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
            | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2)))}
    (hpt : ∀ heq : m₁ = m₂, (pt heq).isPure = Bool.true)
    (hpf : (pf ()).isPure = Bool.true) :
    ∀ (b : Bool) (h : monoEq m₁ m₂ = b), (rBranchCancelEq ops atoms m₁ m₂ ps ns recPs pt pf b h).isPure = Bool.true
  | true, h =>
    have h1 := rEvalPair_isPure hops hΓ ha (recPs ns)
    have hpt1 := hpt (mono_eq_of_beq h)
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => recPs ns
      | false => match ltMono m₁ m₂ with
        | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
        | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
    proofTrans_isPure hpt1 h2
  | false, h =>
    have hf1 := rEvalNF_isPure hops hΓ ha (m₁ :: (recPs (m₂ :: ns)).1)
    have hs1 := rEvalNF_isPure hops hΓ ha (recPs (m₂ :: ns)).2
    have hf2 := rEvalNF_isPure hops hΓ ha (cancelStep m₁ ps recPs ns).1
    have hs2 := rEvalNF_isPure hops hΓ ha (m₂ :: (cancelStep m₁ ps recPs ns).2)
    have h1 : (rEvalPair ops atoms (match ltMono m₁ m₂ with
      | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
      | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))).isPure = Bool.true := by
      cases ltMono m₁ m₂
      · exact Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure hf2 (Mor.comp_isPure (ops.neg_isPure hops) hs2))
      · exact Mor.comp_isPure (ops.add_isPure hops) (morPair_isPure hf1 (Mor.comp_isPure (ops.neg_isPure hops) hs1))
    have h2 := proofOfMorEq_isPure h1 (congrArg (fun b => rEvalPair ops atoms (match b with
      | true => recPs ns
      | false => match ltMono m₁ m₂ with
        | true => let r := recPs (m₂ :: ns); (m₁ :: r.1, r.2)
        | false => let r := cancelStep m₁ ps recPs ns; (r.1, m₂ :: r.2))) h.symm)
    proofTrans_isPure hpf h2

private def rCancelHeadEq {Γ R : Ob} (ops : CommRingOps R) (a p q : Γ ⟶ R) :
    rSub ops (rAdd ops a p) (rAdd ops a q) ≅ rSub ops p q :=
  let na := rNeg ops a
  let nq := rNeg ops q
  binCong ops.add (Protop.Proof.refl (rAdd ops a p)) (rNegAdd_cong ops a q) ⟫
  rAddAssoc_cong ops a p (rAdd ops na nq) ⟫
  binCong ops.add (Protop.Proof.refl a)
    (Protop.Proof.sym (rAddAssoc_cong ops p na nq) ⟫
     binCong ops.add (rAddComm_cong ops p na) (Protop.Proof.refl nq) ⟫
     rAddAssoc_cong ops na p nq) ⟫
  Protop.Proof.sym (rAddAssoc_cong ops a na (rAdd ops p nq)) ⟫
  binCong ops.add (rAddNegR_cong ops a) (Protop.Proof.refl (rSub ops p q)) ⟫
  rAddZeroL_cong ops (rSub ops p q)

private theorem rCancelHeadEq_isPure {Γ R : Ob} {ops : CommRingOps R} {a p q : Γ ⟶ R}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true) (hp : p.isPure = Bool.true) (hq : q.isPure = Bool.true) :
    (rCancelHeadEq ops a p q).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
  have _ := @rNegAdd_cong_isPure; have _ := @rAddAssoc_cong_isPure
  have _ := @rAddComm_cong_isPure; have _ := @rAddNegR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  prove_pure

private def rStepConsL {Γ R : Ob} (ops : CommRingOps R) (a p1 p2 n1 n2 : Γ ⟶ R)
    (h : rSub ops p1 n1 ≅ rSub ops p2 n2) :
    rSub ops (rAdd ops a p1) n1 ≅ rSub ops (rAdd ops a p2) n2 :=
  rAddAssoc_cong ops a p1 (rNeg ops n1) ⟫
  binCong ops.add (Protop.Proof.refl a) h ⟫
  Protop.Proof.sym (rAddAssoc_cong ops a p2 (rNeg ops n2))

private def rStepConsR {Γ R : Ob} (ops : CommRingOps R) (p1 p2 b n1 n2 : Γ ⟶ R)
    (h : rSub ops p1 n1 ≅ rSub ops p2 n2) :
    rSub ops p1 (rAdd ops b n1) ≅ rSub ops p2 (rAdd ops b n2) :=
  let nb := rNeg ops b
  binCong ops.add (Protop.Proof.refl p1) (rNegAdd_cong ops b n1) ⟫
  Protop.Proof.sym (rAddAssoc_cong ops p1 nb (rNeg ops n1)) ⟫
  binCong ops.add (rAddComm_cong ops p1 nb) (Protop.Proof.refl (rNeg ops n1)) ⟫
  rAddAssoc_cong ops nb p1 (rNeg ops n1) ⟫
  binCong ops.add (Protop.Proof.refl nb) h ⟫
  Protop.Proof.sym (rAddAssoc_cong ops nb p2 (rNeg ops n2)) ⟫
  binCong ops.add (rAddComm_cong ops nb p2) (Protop.Proof.refl (rNeg ops n2)) ⟫
  rAddAssoc_cong ops p2 nb (rNeg ops n2) ⟫
  binCong ops.add (Protop.Proof.refl p2) (Protop.Proof.sym (rNegAdd_cong ops b n2))

private theorem rStepConsL_isPure {Γ R : Ob} {ops : CommRingOps R} {a p1 p2 n1 n2 : Γ ⟶ R}
    {h : rSub ops p1 n1 ≅ rSub ops p2 n2}
    (hops : ops.isPure = Bool.true) (ha : a.isPure = Bool.true)
    (hp1 : p1.isPure = Bool.true) (hp2 : p2.isPure = Bool.true)
    (hn1 : n1.isPure = Bool.true) (hn2 : n2.isPure = Bool.true)
    (hh : h.isPure = Bool.true) :
    (rStepConsL ops a p1 p2 n1 n2 h).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
  have _ := rAddAssoc_cong_isPure hops ha hp1 (Mor.comp_isPure (ops.neg_isPure hops) hn1)
  have _ := rAddAssoc_cong_isPure hops ha hp2 (Mor.comp_isPure (ops.neg_isPure hops) hn2)
  prove_pure

private theorem rStepConsR_isPure {Γ R : Ob} {ops : CommRingOps R} {p1 p2 b n1 n2 : Γ ⟶ R}
    {h : rSub ops p1 n1 ≅ rSub ops p2 n2}
    (hops : ops.isPure = Bool.true) (hp1 : p1.isPure = Bool.true) (hp2 : p2.isPure = Bool.true)
    (hb : b.isPure = Bool.true) (hn1 : n1.isPure = Bool.true) (hn2 : n2.isPure = Bool.true)
    (hh : h.isPure = Bool.true) :
    (rStepConsR ops p1 p2 b n1 n2 h).isPure = Bool.true := by
  have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
  have _ := @rNegAdd_cong_isPure; have _ := @rAddAssoc_cong_isPure; have _ := @rAddComm_cong_isPure
  prove_pure

private def cancelStepProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R))
    (m₁ : List Nat) (ps : PolyNF)
    (recPs : PolyNF → PolyNF × PolyNF)
    (recProof : ∀ ns, rSub ops (rEvalNF ops atoms ps) (rEvalNF ops atoms ns) ≅ rEvalPair ops atoms (recPs ns)) :
    ∀ ns, rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms ns) ≅ rEvalPair ops atoms (cancelStep m₁ ps recPs ns)
  | [] => Protop.Proof.refl _
  | m₂ :: ns =>
    let pt : (m₁ = m₂) →
        (rSub ops (rEvalNF ops atoms (m₁ :: ps)) (rEvalNF ops atoms (m₂ :: ns)) ≅ rEvalPair ops atoms (recPs ns)) :=
      fun heq =>
        binCong ops.add (Protop.Proof.refl (rEvalNF ops atoms (m₁ :: ps)))
          (Proof.compCongR ops.neg (proofOfMorEq (congrArg (fun m => rEvalNF ops atoms (m :: ns)) heq.symm))) ⟫
        rCancelHeadEq ops (rEvalMono ops atoms m₁) (rEvalNF ops atoms ps) (rEvalNF ops atoms ns) ⟫
        recProof ns
    rBranchCancelEq ops atoms m₁ m₂ ps ns recPs pt
      (fun _ =>
        rBranchCancelLt ops atoms m₁ m₂ ps ns recPs
          (fun _ =>
            rStepConsL ops (rEvalMono ops atoms m₁) (rEvalNF ops atoms ps) _ (rEvalNF ops atoms (m₂ :: ns)) _
              (recProof (m₂ :: ns)))
          (fun _ =>
            rStepConsR ops (rEvalNF ops atoms (m₁ :: ps)) _ (rEvalMono ops atoms m₂) (rEvalNF ops atoms ns) _
              (cancelStepProof ops atoms m₁ ps recPs recProof ns))
          (ltMono m₁ m₂) rfl)
      (monoEq m₁ m₂) rfl

private theorem cancelStepProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (m₁ : List Nat) (ps : PolyNF) (recPs : PolyNF → PolyNF × PolyNF)
    {recProof : ∀ ns, rSub ops (rEvalNF ops atoms ps) (rEvalNF ops atoms ns) ≅ rEvalPair ops atoms (recPs ns)}
    (hrec : ∀ ns, (recProof ns).isPure = Bool.true) :
    ∀ ns, (cancelStepProof ops atoms m₁ ps recPs recProof ns).isPure = Bool.true
  | [] => Protop.Proof.refl_isPure (rEvalPair_isPure hops hΓ ha (m₁ :: ps, []))
  | m₂ :: ns =>
    have ih := cancelStepProof_isPure hops hΓ ha m₁ ps recPs hrec ns
    have _ := ops.add_isPure hops; have _ := ops.neg_isPure hops
    have hm1 := rEvalMono_isPure hops hΓ ha m₁
    have hm2 := rEvalMono_isPure hops hΓ ha m₂
    have hps := rEvalNF_isPure hops hΓ ha ps
    have hns := rEvalNF_isPure hops hΓ ha ns
    have hm1ps := rEvalNF_isPure hops hΓ ha (m₁ :: ps)
    have hm2ns := rEvalNF_isPure hops hΓ ha (m₂ :: ns)
    have hr1 := rEvalNF_isPure hops hΓ ha (recPs (m₂ :: ns)).1
    have hr2 := rEvalNF_isPure hops hΓ ha (recPs (m₂ :: ns)).2
    have hc1 := rEvalNF_isPure hops hΓ ha (cancelStep m₁ ps recPs ns).1
    have hc2 := rEvalNF_isPure hops hΓ ha (cancelStep m₁ ps recPs ns).2
    have hpt : ∀ heq : m₁ = m₂,
        (binCong ops.add (Protop.Proof.refl (rEvalNF ops atoms (m₁ :: ps)))
          (Proof.compCongR ops.neg (proofOfMorEq (congrArg (fun m => rEvalNF ops atoms (m :: ns)) heq.symm))) ⟫
         rCancelHeadEq ops (rEvalMono ops atoms m₁) (rEvalNF ops atoms ps) (rEvalNF ops atoms ns) ⟫
         recProof ns).isPure = Bool.true := fun heq =>
      have hmn := rEvalNF_isPure hops hΓ ha (m₂ :: ns)
      have _ := proofOfMorEq_isPure hmn (congrArg (fun m => rEvalNF ops atoms (m :: ns)) heq.symm)
      have _ := rCancelHeadEq_isPure (ops := ops) hops hm1 hps hns
      have _ := hrec ns
      by prove_pure
    have hplt : ((fun _ : Unit =>
        rStepConsL ops (rEvalMono ops atoms m₁) (rEvalNF ops atoms ps) _ (rEvalNF ops atoms (m₂ :: ns)) _
          (recProof (m₂ :: ns))) ()).isPure = Bool.true := by
      dsimp only
      exact rStepConsL_isPure hops hm1 hps hr1 hm2ns hr2 (hrec (m₂ :: ns))
    have hpge : ((fun _ : Unit =>
        rStepConsR ops (rEvalNF ops atoms (m₁ :: ps)) _ (rEvalMono ops atoms m₂) (rEvalNF ops atoms ns) _
          (cancelStepProof ops atoms m₁ ps recPs recProof ns)) ()).isPure = Bool.true := by
      dsimp only
      exact rStepConsR_isPure hops hm1ps hc1 hm2 hns hc2 ih
    have hpf : ((fun _ : Unit =>
        rBranchCancelLt ops atoms m₁ m₂ ps ns recPs
          (fun _ =>
            rStepConsL ops (rEvalMono ops atoms m₁) (rEvalNF ops atoms ps) _ (rEvalNF ops atoms (m₂ :: ns)) _
              (recProof (m₂ :: ns)))
          (fun _ =>
            rStepConsR ops (rEvalNF ops atoms (m₁ :: ps)) _ (rEvalMono ops atoms m₂) (rEvalNF ops atoms ns) _
              (cancelStepProof ops atoms m₁ ps recPs recProof ns))
          (ltMono m₁ m₂) rfl) ()).isPure = Bool.true := by
      dsimp only
      exact rBranchCancelLt_isPure hops hΓ ha m₁ m₂ ps ns recPs hplt hpge (ltMono m₁ m₂) rfl
    by
      dsimp only [cancelStepProof]
      exact rBranchCancelEq_isPure hops hΓ ha m₁ m₂ ps ns recPs hpt hpf (monoEq m₁ m₂) rfl

def cancelNFProof {Γ R : Ob} (ops : CommRingOps R) (atoms : List (Γ ⟶ R)) :
    (p n : PolyNF) → (rSub ops (rEvalNF ops atoms p) (rEvalNF ops atoms n) ≅ rEvalPair ops atoms (cancelNF p n))
  | [], _ => Protop.Proof.refl _
  | m :: ps, n => cancelStepProof ops atoms m ps (cancelNF ps) (cancelNFProof ops atoms ps) n

theorem cancelNFProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (p n : PolyNF) : (cancelNFProof ops atoms p n).isPure = Bool.true := by
  induction p generalizing n with
  | nil => exact Protop.Proof.refl_isPure (rEvalPair_isPure hops hΓ ha ([], n))
  | cons m ps ih => exact cancelStepProof_isPure hops hΓ ha m ps (cancelNF ps) ih n

def ringNF {Γ R : Ob} {atoms : List (Γ ⟶ R)} : RingPoly atoms → (PolyNF × PolyNF)
  | .atom i => ([[i]], [])
  | .zero => ([], [])
  | .one => ([[]], [])
  | .lit n => (litNF n, [])
  | .neg e => let (p, n) := ringNF e; (n, p)
  | .add e₁ e₂ =>
    let (p₁, n₁) := ringNF e₁; let (p₂, n₂) := ringNF e₂
    cancelNF (addNF p₁ p₂) (addNF n₁ n₂)
  | .sub e₁ e₂ =>
    let (p₁, n₁) := ringNF e₁; let (p₂, n₂) := ringNF e₂
    cancelNF (addNF p₁ n₂) (addNF n₁ p₂)
  | .mul e₁ e₂ =>
    let (p₁, n₁) := ringNF e₁; let (p₂, n₂) := ringNF e₂
    cancelNF (addNF (mulNF p₁ p₂) (mulNF n₁ n₂)) (addNF (mulNF p₁ n₂) (mulNF n₁ p₂))

def ringNormProof {Γ R : Ob} (ops : CommRingOps R) {atoms : List (Γ ⟶ R)} :
    (e : RingPoly atoms) → (e.eval ops ≅ rEvalPair ops atoms (ringNF e))
  | .atom i =>
    let a := getRingAtom ops atoms i
    Protop.Proof.sym (rAddZeroR_cong ops a) ⟫
    binCong ops.add
      (Protop.Proof.sym (rMulOneR_cong ops a ⟫ Protop.Proof.sym (rAddZeroR_cong ops a) |> fun _ =>
        rAddZeroR_cong ops (rMul ops a (rOne ops)) ⟫ rMulOneR_cong ops a))
      (Protop.Proof.sym (rNegZero_cong ops))
  | .zero =>
    Protop.Proof.sym (rAddZeroR_cong ops (rZero ops)) ⟫
    binCong ops.add (Protop.Proof.refl (rZero ops)) (Protop.Proof.sym (rNegZero_cong ops))
  | .one =>
    Protop.Proof.sym (rAddZeroR_cong ops (rOne ops)) ⟫
    binCong ops.add
      (Protop.Proof.sym (rAddZeroR_cong ops (rOne ops)))
      (Protop.Proof.sym (rNegZero_cong ops))
  | .lit n =>
    Protop.Proof.sym (rAddZeroR_cong ops (rNatLit ops n)) ⟫
    binCong ops.add (rLitNFProof ops atoms n) (Protop.Proof.sym (rNegZero_cong ops))
  | .neg e =>
    let p := rEvalNF ops atoms (ringNF e).1
    let n := rEvalNF ops atoms (ringNF e).2
    Proof.compCongR ops.neg (ringNormProof ops e) ⟫
    rNegAdd_cong ops p (rNeg ops n) ⟫
    rAddComm_cong ops (rNeg ops p) (rNeg ops (rNeg ops n)) ⟫
    binCong ops.add (rNegNeg_cong ops n) (Protop.Proof.refl (rNeg ops p))
  | .add e₁ e₂ =>
    let nf₁ := ringNF e₁; let nf₂ := ringNF e₂
    let p₁ := rEvalNF ops atoms nf₁.1; let n₁ := rEvalNF ops atoms nf₁.2
    let p₂ := rEvalNF ops atoms nf₂.1; let n₂ := rEvalNF ops atoms nf₂.2
    binCong ops.add (ringNormProof ops e₁) (ringNormProof ops e₂) ⟫
    rAddAssoc_cong ops p₁ (rNeg ops n₁) (rAdd ops p₂ (rNeg ops n₂)) ⟫
    binCong ops.add (Protop.Proof.refl p₁)
      (Protop.Proof.sym (rAddAssoc_cong ops (rNeg ops n₁) p₂ (rNeg ops n₂)) ⟫
       binCong ops.add (rAddComm_cong ops (rNeg ops n₁) p₂) (Protop.Proof.refl (rNeg ops n₂)) ⟫
       rAddAssoc_cong ops p₂ (rNeg ops n₁) (rNeg ops n₂)) ⟫
    Protop.Proof.sym (rAddAssoc_cong ops p₁ p₂ (rAdd ops (rNeg ops n₁) (rNeg ops n₂))) ⟫
    binCong ops.add (rAddNFProof ops atoms nf₁.1 nf₂.1)
      (Protop.Proof.sym (rNegAdd_cong ops n₁ n₂) ⟫ Proof.compCongR ops.neg (rAddNFProof ops atoms nf₁.2 nf₂.2)) ⟫
    cancelNFProof ops atoms (addNF nf₁.1 nf₂.1) (addNF nf₁.2 nf₂.2)
  | .sub e₁ e₂ =>
    let nf₁ := ringNF e₁; let nf₂ := ringNF e₂
    let p₁ := rEvalNF ops atoms nf₁.1; let n₁ := rEvalNF ops atoms nf₁.2
    let p₂ := rEvalNF ops atoms nf₂.1; let n₂ := rEvalNF ops atoms nf₂.2
    binCong ops.add (ringNormProof ops e₁)
      (Proof.compCongR ops.neg (ringNormProof ops e₂) ⟫
       rNegAdd_cong ops p₂ (rNeg ops n₂) ⟫
       rAddComm_cong ops (rNeg ops p₂) (rNeg ops (rNeg ops n₂)) ⟫
       binCong ops.add (rNegNeg_cong ops n₂) (Protop.Proof.refl (rNeg ops p₂))) ⟫
    rAddAssoc_cong ops p₁ (rNeg ops n₁) (rAdd ops n₂ (rNeg ops p₂)) ⟫
    binCong ops.add (Protop.Proof.refl p₁)
      (Protop.Proof.sym (rAddAssoc_cong ops (rNeg ops n₁) n₂ (rNeg ops p₂)) ⟫
       binCong ops.add (rAddComm_cong ops (rNeg ops n₁) n₂) (Protop.Proof.refl (rNeg ops p₂)) ⟫
       rAddAssoc_cong ops n₂ (rNeg ops n₁) (rNeg ops p₂)) ⟫
    Protop.Proof.sym (rAddAssoc_cong ops p₁ n₂ (rAdd ops (rNeg ops n₁) (rNeg ops p₂))) ⟫
    binCong ops.add (rAddNFProof ops atoms nf₁.1 nf₂.2)
      (Protop.Proof.sym (rNegAdd_cong ops n₁ p₂) ⟫ Proof.compCongR ops.neg (rAddNFProof ops atoms nf₁.2 nf₂.1)) ⟫
    cancelNFProof ops atoms (addNF nf₁.1 nf₂.2) (addNF nf₁.2 nf₂.1)
  | .mul e₁ e₂ =>
    let nf₁ := ringNF e₁; let nf₂ := ringNF e₂
    let p₁ := rEvalNF ops atoms nf₁.1; let n₁ := rEvalNF ops atoms nf₁.2
    let p₂ := rEvalNF ops atoms nf₂.1; let n₂ := rEvalNF ops atoms nf₂.2
    let lhsExp : rMul ops (rSub ops p₁ n₁) (rSub ops p₂ n₂) ≅
        rAdd ops (rAdd ops (rMul ops p₁ p₂) (rMul ops n₁ n₂))
                 (rNeg ops (rAdd ops (rMul ops p₁ n₂) (rMul ops n₁ p₂))) :=
      rMulDistribR_cong ops p₁ (rNeg ops n₁) (rSub ops p₂ n₂) ⟫
      binCong ops.add
        (rMulDistribL_cong ops p₁ p₂ (rNeg ops n₂) ⟫
         binCong ops.add (Protop.Proof.refl _) (rMulNegR_cong ops p₁ n₂))
        (rMulNegL_cong ops n₁ (rSub ops p₂ n₂) ⟫
         Proof.compCongR ops.neg (rMulDistribL_cong ops n₁ p₂ (rNeg ops n₂) ⟫
           binCong ops.add (Protop.Proof.refl _) (rMulNegR_cong ops n₁ n₂)) ⟫
         rNegAdd_cong ops (rMul ops n₁ p₂) (rNeg ops (rMul ops n₁ n₂)) ⟫
         binCong ops.add (Protop.Proof.refl _) (rNegNeg_cong ops (rMul ops n₁ n₂)) ⟫
         rAddComm_cong ops (rNeg ops (rMul ops n₁ p₂)) (rMul ops n₁ n₂)) ⟫
      rAddAssoc_cong ops (rMul ops p₁ p₂) (rNeg ops (rMul ops p₁ n₂)) _ ⟫
      binCong ops.add (Protop.Proof.refl _)
        (Protop.Proof.sym (rAddAssoc_cong ops (rNeg ops (rMul ops p₁ n₂)) (rMul ops n₁ n₂) _) ⟫
         binCong ops.add (rAddComm_cong ops (rNeg ops (rMul ops p₁ n₂)) (rMul ops n₁ n₂)) (Protop.Proof.refl _) ⟫
         rAddAssoc_cong ops (rMul ops n₁ n₂) (rNeg ops (rMul ops p₁ n₂)) _) ⟫
      Protop.Proof.sym (rAddAssoc_cong ops (rMul ops p₁ p₂) (rMul ops n₁ n₂) _) ⟫
      binCong ops.add (Protop.Proof.refl _) (Protop.Proof.sym (rNegAdd_cong ops (rMul ops p₁ n₂) (rMul ops n₁ p₂)))
    let sumEq : rAdd ops (rAdd ops (rMul ops p₁ p₂) (rMul ops n₁ n₂))
                         (rNeg ops (rAdd ops (rMul ops p₁ n₂) (rMul ops n₁ p₂))) ≅
        rSub ops (rEvalNF ops atoms (addNF (mulNF nf₁.1 nf₂.1) (mulNF nf₁.2 nf₂.2)))
                 (rEvalNF ops atoms (addNF (mulNF nf₁.1 nf₂.2) (mulNF nf₁.2 nf₂.1))) :=
      binCong ops.add
        (binCong ops.add (rMulNFProof ops atoms nf₁.1 nf₂.1) (rMulNFProof ops atoms nf₁.2 nf₂.2) ⟫
         rAddNFProof ops atoms (mulNF nf₁.1 nf₂.1) (mulNF nf₁.2 nf₂.2))
        (Proof.compCongR ops.neg
          (binCong ops.add (rMulNFProof ops atoms nf₁.1 nf₂.2) (rMulNFProof ops atoms nf₁.2 nf₂.1) ⟫
           rAddNFProof ops atoms (mulNF nf₁.1 nf₂.2) (mulNF nf₁.2 nf₂.1)))
    binCong ops.mul (ringNormProof ops e₁) (ringNormProof ops e₂) ⟫
    lhsExp ⟫ sumEq ⟫
    cancelNFProof ops atoms (addNF (mulNF nf₁.1 nf₂.1) (mulNF nf₁.2 nf₂.2))
                            (addNF (mulNF nf₁.1 nf₂.2) (mulNF nf₁.2 nf₂.1))

theorem ringNormProof_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (e : RingPoly atoms) : (ringNormProof ops e).isPure = Bool.true := by
  have _ := ops.zero_isPure hops; have _ := ops.one_isPure hops
  have _ := ops.neg_isPure hops; have _ := ops.add_isPure hops; have _ := ops.mul_isPure hops
  have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneR_cong_isPure; have _ := @rNegZero_cong_isPure
  have _ := @rNegAdd_cong_isPure; have _ := @rNegNeg_cong_isPure; have _ := @rAddComm_cong_isPure
  have _ := @rAddAssoc_cong_isPure; have _ := @rMulDistribR_cong_isPure; have _ := @rMulDistribL_cong_isPure
  have _ := @rMulNegL_cong_isPure; have _ := @rMulNegR_cong_isPure
  induction e with
  | atom i =>
    have _ := getRingAtom_isPure hops hΓ ha i
    dsimp only [ringNormProof]; prove_pure
  | zero => dsimp only [ringNormProof]; prove_pure
  | one => dsimp only [ringNormProof]; prove_pure
  | lit n =>
    have _ := rNatLit_isPure hops hΓ n
    have _ := rLitNFProof_isPure hops hΓ ha n
    dsimp only [ringNormProof]; prove_pure
  | neg e ih =>
    have _ := RingPoly.eval_isPure hops hΓ ha e
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e).1
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e).2
    dsimp only [ringNormProof]; prove_pure
  | add e₁ e₂ ih1 ih2 =>
    have _ := RingPoly.eval_isPure hops hΓ ha e₁
    have _ := RingPoly.eval_isPure hops hΓ ha e₂
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).2
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).2
    have _ := rAddNFProof_isPure hops hΓ ha (ringNF e₁).1 (ringNF e₂).1
    have _ := rAddNFProof_isPure hops hΓ ha (ringNF e₁).2 (ringNF e₂).2
    have _ := cancelNFProof_isPure hops hΓ ha (addNF (ringNF e₁).1 (ringNF e₂).1) (addNF (ringNF e₁).2 (ringNF e₂).2)
    dsimp only [ringNormProof]; prove_pure
  | sub e₁ e₂ ih1 ih2 =>
    have _ := RingPoly.eval_isPure hops hΓ ha e₁
    have _ := RingPoly.eval_isPure hops hΓ ha e₂
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).2
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).2
    have _ := rAddNFProof_isPure hops hΓ ha (ringNF e₁).1 (ringNF e₂).2
    have _ := rAddNFProof_isPure hops hΓ ha (ringNF e₁).2 (ringNF e₂).1
    have _ := cancelNFProof_isPure hops hΓ ha (addNF (ringNF e₁).1 (ringNF e₂).2) (addNF (ringNF e₁).2 (ringNF e₂).1)
    dsimp only [ringNormProof]; prove_pure
  | mul e₁ e₂ ih1 ih2 =>
    have _ := RingPoly.eval_isPure hops hΓ ha e₁
    have _ := RingPoly.eval_isPure hops hΓ ha e₂
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₁).2
    have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).1; have _ := rEvalNF_isPure hops hΓ ha (ringNF e₂).2
    have _ := rMulNFProof_isPure hops hΓ ha (ringNF e₁).1 (ringNF e₂).1
    have _ := rMulNFProof_isPure hops hΓ ha (ringNF e₁).2 (ringNF e₂).2
    have _ := rMulNFProof_isPure hops hΓ ha (ringNF e₁).1 (ringNF e₂).2
    have _ := rMulNFProof_isPure hops hΓ ha (ringNF e₁).2 (ringNF e₂).1
    have _ := rAddNFProof_isPure hops hΓ ha (mulNF (ringNF e₁).1 (ringNF e₂).1) (mulNF (ringNF e₁).2 (ringNF e₂).2)
    have _ := rAddNFProof_isPure hops hΓ ha (mulNF (ringNF e₁).1 (ringNF e₂).2) (mulNF (ringNF e₁).2 (ringNF e₂).1)
    have _ := cancelNFProof_isPure hops hΓ ha
      (addNF (mulNF (ringNF e₁).1 (ringNF e₂).1) (mulNF (ringNF e₁).2 (ringNF e₂).2))
      (addNF (mulNF (ringNF e₁).1 (ringNF e₂).2) (mulNF (ringNF e₁).2 (ringNF e₂).1))
    dsimp only [ringNormProof]; prove_pure

private theorem binCong_extEq_of_left {Γ A B C : Ob} (op : (A ×ₜ B) ⟶ C)
    {a₁ a₂ : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂)
    (hC : C.kind.isDiscrete = false) (hA : A.kind.isDiscrete = false) (hha : ha.extEq = false) :
    (binCong op ha hb).extEq = false := by
  dsimp only [binCong, Proof.compCongR]
  refine Protop.Proof.cong_extEq_of_right _ _ hC ?_
  dsimp only [Protop.Proof.pairCong, Proof.pairUnique]
  refine Protop.Proof.fibUnique_extEq_of_left _ _ ?_
  refine Protop.Proof.trans_extEq_of_right _ _ hA ?_
  exact Protop.Proof.trans_extEq_of_left _ _ hA hha

private theorem rAddComm_cong_extEq {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    (a b : Γ ⟶ R) : (rAddComm_cong ops a b).extEq = false := by
  dsimp only [rAddComm_cong]
  refine Protop.Proof.trans_extEq_of_right _ _ hR ?_
  refine Protop.Proof.trans_extEq_of_right _ _ hR ?_
  exact Protop.Proof.cong_extEq_of_left _ _ hR hComm

private theorem rAddZeroR_cong_extEq {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    (a : Γ ⟶ R) : (rAddZeroR_cong ops a).extEq = false := by
  dsimp only [rAddZeroR_cong]
  exact Protop.Proof.trans_extEq_of_left _ _ hR (rAddComm_cong_extEq ops hR hComm a (rZero ops))

private theorem ringNormProof_extEq {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    {atoms : List (Γ ⟶ R)} :
    ∀ (e : RingPoly atoms), (ringNormProof ops e).extEq = false
  | .atom i => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (Protop.Proof.sym_extEq _ hR (rAddZeroR_cong_extEq ops hR hComm _))
  | .zero => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (Protop.Proof.sym_extEq _ hR (rAddZeroR_cong_extEq ops hR hComm _))
  | .one => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (Protop.Proof.sym_extEq _ hR (rAddZeroR_cong_extEq ops hR hComm _))
  | .lit n => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (Protop.Proof.sym_extEq _ hR (rAddZeroR_cong_extEq ops hR hComm _))
  | .neg e => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (Protop.Proof.cong_extEq_of_right _ _ hR (ringNormProof_extEq ops hR hComm e))
  | .add e₁ e₂ => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (binCong_extEq_of_left ops.add _ _ hR hR (ringNormProof_extEq ops hR hComm e₁))
  | .sub e₁ e₂ => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (binCong_extEq_of_left ops.add _ _ hR hR (ringNormProof_extEq ops hR hComm e₁))
  | .mul e₁ e₂ => by
    dsimp only [ringNormProof]
    exact Protop.Proof.trans_extEq_of_left _ _ hR
      (binCong_extEq_of_left ops.mul _ _ hR hR (ringNormProof_extEq ops hR hComm e₁))

def ringPolyEq {Γ R : Ob} (ops : CommRingOps R) {atoms : List (Γ ⟶ R)}
    (e₁ e₂ : RingPoly atoms) (h : ringNF e₁ = ringNF e₂ := by rfl) :
    e₁.eval ops ≅ e₂.eval ops :=
  Protop.Proof.delay fun () =>
    ringNormProof ops e₁ ⟫ proofOfMorEq (congrArg (rEvalPair ops atoms) h) ⟫ Protop.Proof.sym (ringNormProof ops e₂)

def ringPolyEqFalse {Γ R : Ob} (ops : CommRingOps R)
    (hR : R.kind.isDiscrete = false) (hComm : ops.addComm.extEq = false)
    {atoms : List (Γ ⟶ R)}
    (e₁ e₂ : RingPoly atoms) (h : ringNF e₁ = ringNF e₂ := by rfl) :
    e₁.eval ops ≅ e₂.eval ops :=
  Protop.Proof.delayFalse
    (fun () =>
      ringNormProof ops e₁ ⟫ proofOfMorEq (congrArg (rEvalPair ops atoms) h) ⟫ Protop.Proof.sym (ringNormProof ops e₂))
    (by exact Protop.Proof.trans_extEq_of_left _ _ hR (ringNormProof_extEq ops hR hComm e₁))

theorem ringPolyEq_isPure {Γ R : Ob} {ops : CommRingOps R} {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (e₁ e₂ : RingPoly atoms) (h : ringNF e₁ = ringNF e₂) :
    (ringPolyEq ops e₁ e₂ h).isPure = Bool.true := by
  have _ := ringNormProof_isPure hops hΓ ha e₁
  have _ := ringNormProof_isPure hops hΓ ha e₂
  have h1 := rEvalPair_isPure hops hΓ ha (ringNF e₁)
  have _ := proofOfMorEq_isPure h1 (congrArg (rEvalPair ops atoms) h)
  exact Protop.Proof.delay_isPure (by prove_pure)

theorem ringPolyEqFalse_isPure {Γ R : Ob} {ops : CommRingOps R}
    {hR : R.kind.isDiscrete = false} {hComm : ops.addComm.extEq = false}
    {atoms : List (Γ ⟶ R)}
    (hops : ops.isPure = Bool.true) (hΓ : Γ.isPure = Bool.true) (ha : ringAtomsPure atoms = Bool.true)
    (e₁ e₂ : RingPoly atoms) (h : ringNF e₁ = ringNF e₂) :
    (ringPolyEqFalse ops hR hComm e₁ e₂ h).isPure = Bool.true := by
  have _ := ringNormProof_isPure hops hΓ ha e₁
  have _ := ringNormProof_isPure hops hΓ ha e₂
  have h1 := rEvalPair_isPure hops hΓ ha (ringNF e₁)
  have _ := proofOfMorEq_isPure h1 (congrArg (rEvalPair ops atoms) h)
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def ringPoly1 {Γ R : Ob} (ops : CommRingOps R) (a : Γ ⟶ R) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval ops ≅ e₂.eval ops :=
  ringPolyEq ops e₁ e₂ h

def ringPoly2 {Γ R : Ob} (ops : CommRingOps R) (a b : Γ ⟶ R) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval ops ≅ e₂.eval ops :=
  ringPolyEq ops e₁ e₂ h

def ringPoly3 {Γ R : Ob} (ops : CommRingOps R) (a b c : Γ ⟶ R) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval ops ≅ e₂.eval ops :=
  ringPolyEq ops e₁ e₂ h

def ringPoly4 {Γ R : Ob} (ops : CommRingOps R) (a b c d : Γ ⟶ R) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval ops ≅ e₂.eval ops :=
  ringPolyEq ops e₁ e₂ h

def intRingOps : CommRingOps ℤₜ where
  zero        := intZeroUniv
  one         := intOneUniv
  neg         := intNeg
  add         := intAdd
  mul         := intMul
  addComm     := intAddCommUniv
  addAssoc    := intAddAssocUniv
  addZeroL    := intAddZeroLUniv
  addNegL     := intAddNegLUniv
  mulComm     := intMulCommUniv
  mulAssoc    := intMulAssocUniv
  mulOneL     := intMulOneLUniv
  mulDistribL := intMulDistribLUniv

theorem intRingOps_isPure : intRingOps.isPure = Bool.true := by
  unfold CommRingOps.isPure intRingOps
  dsimp only
  repeat apply bool_and_i'
  · exact intZeroUniv_isPure
  · exact intOneUniv_isPure
  · exact intNeg_isPure
  · exact intAdd_isPure
  · exact intMul_isPure
  · exact intAddCommUniv_isPure
  · exact intAddAssocUniv_isPure
  · exact intAddZeroLUniv_isPure
  · exact intAddNegLUniv_isPure
  · exact intMulCommUniv_isPure
  · exact intMulAssocUniv_isPure
  · exact intMulOneLUniv_isPure
  · exact intMulDistribLUniv_isPure

def intPoly1 {Γ : Ob} (a : Γ ⟶ ℤₜ) (e₁ e₂ : RingPoly [a])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval intRingOps ≅ e₂.eval intRingOps :=
  ringPolyEqFalse intRingOps rfl rfl e₁ e₂ h

def intPoly2 {Γ : Ob} (a b : Γ ⟶ ℤₜ) (e₁ e₂ : RingPoly [a, b])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval intRingOps ≅ e₂.eval intRingOps :=
  ringPolyEqFalse intRingOps rfl rfl e₁ e₂ h

def intPoly3 {Γ : Ob} (a b c : Γ ⟶ ℤₜ) (e₁ e₂ : RingPoly [a, b, c])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval intRingOps ≅ e₂.eval intRingOps :=
  ringPolyEqFalse intRingOps rfl rfl e₁ e₂ h

def intPoly4 {Γ : Ob} (a b c d : Γ ⟶ ℤₜ) (e₁ e₂ : RingPoly [a, b, c, d])
    (h : ringNF e₁ = ringNF e₂ := by rfl) : e₁.eval intRingOps ≅ e₂.eval intRingOps :=
  ringPolyEqFalse intRingOps rfl rfl e₁ e₂ h

theorem intPoly1_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} {e₁ e₂ : RingPoly [a]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) :
    (intPoly1 a e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure intRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha ringAtomsPure_nil) e₁ e₂ h

theorem intPoly2_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ} {e₁ e₂ : RingPoly [a, b]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intPoly2 a b e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure intRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb ringAtomsPure_nil)) e₁ e₂ h

theorem intPoly3_isPure {Γ : Ob} {a b c : Γ ⟶ ℤₜ} {e₁ e₂ : RingPoly [a, b, c]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (intPoly3 a b c e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure intRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc ringAtomsPure_nil))) e₁ e₂ h

theorem intPoly4_isPure {Γ : Ob} {a b c d : Γ ⟶ ℤₜ} {e₁ e₂ : RingPoly [a, b, c, d]}
    {h : ringNF e₁ = ringNF e₂} (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hd : d.isPure = Bool.true) :
    (intPoly4 a b c d e₁ e₂ h).isPure = Bool.true :=
  ringPolyEqFalse_isPure intRingOps_isPure (Ob.dom_isPure_of_mor ha)
    (ringAtomsPure_cons ha (ringAtomsPure_cons hb (ringAtomsPure_cons hc (ringAtomsPure_cons hd ringAtomsPure_nil)))) e₁ e₂ h

-- ============================================================
-- 5. Order (`≤ᵢ`, `<ᵢ`), Gaps (`intPosGap`, `intNegGap`), and Absolute Value (`intAbs`)
-- ============================================================

private def intLeRaw : Pred (intRaw ×ₜ intRaw) := Mor.delayOther (fun () =>
  ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) ≤ₙ
  ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)))
  (by dsimp only [natLe, eq]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private def intLtRaw : Pred (intRaw ×ₜ intRaw) := Mor.delayOther (fun () =>
  ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd)) <ₙ
  ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.fst)))
  (by dsimp only [natLt, natLe, eq]; exact Mor.comp_shape_other_flags _ _ (Mor.chi_isPi1_false _) (Mor.chi_isPi2_false _) (Mor.chi_isSuc_false _))

private def intLeRawPair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intLeRaw ∘ Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
  let σ := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  natLeSubst σ _ _ ⟫
  natLeCong
    (binComp add σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
     binCong add
       (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
       (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂))
    (binComp add σ (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
     binCong add
       (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂)
       (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁))

private def intLtRawPair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intLtRaw ∘ Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)) ≅ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
  let σ := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  natLtSubst σ _ _ ⟫
  natLtCong
    (binComp add σ (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
     binCong add
       (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a₁ b₁)
       (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 a₂ b₂))
    (binComp add σ (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
     binCong add
       (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 a₂ b₂)
       (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a₁ b₁))

private def intLeTransfer {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₁' b₁' a₂ b₂ : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((a₁ +ₙ b₁') =ₜ (a₁' +ₙ b₁)))
    (hLe : θ ⊢ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) :
    θ ⊢ₜ ((a₁' +ₙ b₂) ≤ₙ (a₂ +ₙ b₁')) :=
  let pad := a₁' +ₙ b₁'
  let k := a₁' +ₙ b₁
  let hPad : θ ⊢ₜ (((a₁ +ₙ b₂) +ₙ pad) ≤ₙ ((a₂ +ₙ b₁) +ₙ pad)) :=
    natAddLeMono hLe (natLeRefl θ pad)
  let hL : θ ⊢ₜ (((a₁' +ₙ b₂) +ₙ k) =ₜ ((a₁ +ₙ b₂) +ₙ pad)) :=
    eqTrans
      (eqBinCong add (eqReflEntails θ (a₁' +ₙ b₂)) (eqSymm hRel))
      (entailsOfValid θ (eqOfProof (natPoly4 a₁ b₁' a₁' b₂
        (.add (.add (.atom 2) (.atom 3)) (.add (.atom 0) (.atom 1)))
        (.add (.add (.atom 0) (.atom 3)) (.add (.atom 2) (.atom 1))) rfl)))
  let hR : θ ⊢ₜ (((a₂ +ₙ b₁) +ₙ pad) =ₜ ((a₂ +ₙ b₁') +ₙ k)) :=
    entailsOfValid θ (eqOfProof (natPoly4 b₁ a₁' b₁' a₂
      (.add (.add (.atom 3) (.atom 0)) (.add (.atom 1) (.atom 2)))
      (.add (.add (.atom 3) (.atom 2)) (.add (.atom 1) (.atom 0))) rfl))
  natAddLeCancelR (eqTrans (eqBinCong monus hL (eqSymm hR)) hPad)

private def intLtTransfer {Γ : Ob} {θ : Pred Γ} {a₁ b₁ a₁' b₁' a₂ b₂ : Γ ⟶ Ob.nat}
    (hRel : θ ⊢ₜ ((a₁ +ₙ b₁') =ₜ (a₁' +ₙ b₁)))
    (hLt : θ ⊢ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁))) :
    θ ⊢ₜ ((a₁' +ₙ b₂) <ₙ (a₂ +ₙ b₁')) :=
  let pad := a₁' +ₙ b₁'
  let k := a₁' +ₙ b₁
  let hPadLt : θ ⊢ₜ (((a₁ +ₙ b₂) +ₙ pad) <ₙ ((a₂ +ₙ b₁) +ₙ pad)) :=
    natAddLtMonoL hLt (natLeRefl θ pad)
  let hPadLe : θ ⊢ₜ ((natSucT (a₁ +ₙ b₂) +ₙ pad) ≤ₙ ((a₂ +ₙ b₁) +ₙ pad)) :=
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (addSucL_cong (a₁ +ₙ b₂) pad) (Protop.Proof.refl _)))) hPadLt
  let hL : θ ⊢ₜ ((natSucT (a₁' +ₙ b₂) +ₙ k) =ₜ (natSucT (a₁ +ₙ b₂) +ₙ pad)) :=
    eqTrans
      (eqBinCong add (eqReflEntails θ (natSucT (a₁' +ₙ b₂))) (eqSymm hRel))
      (entailsOfValid θ (eqOfProof (natPoly4 a₁ b₁' a₁' b₂
        (.add (.suc (.add (.atom 2) (.atom 3))) (.add (.atom 0) (.atom 1)))
        (.add (.suc (.add (.atom 0) (.atom 3))) (.add (.atom 2) (.atom 1))))))
  let hR : θ ⊢ₜ (((a₂ +ₙ b₁) +ₙ pad) =ₜ ((a₂ +ₙ b₁') +ₙ k)) :=
    entailsOfValid θ (eqOfProof (natPoly4 b₁ a₁' b₁' a₂
      (.add (.add (.atom 3) (.atom 0)) (.add (.atom 1) (.atom 2)))
      (.add (.add (.atom 3) (.atom 2)) (.add (.atom 1) (.atom 0)))))
  let hLeCancel : θ ⊢ₜ ((natSucT (a₁' +ₙ b₂) +ₙ k) ≤ₙ ((a₂ +ₙ b₁') +ₙ k)) :=
    eqTrans (eqBinCong monus hL (eqSymm hR)) hPadLe
  natAddLeCancelR hLeCancel

private def intLeResp₁ :
    (intRel ∘ Mor.fst : Pred ((intRaw ×ₜ intRaw) ×ₜ intRaw)) ⊢ₜ
      ((intLeRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (intLeRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (intRaw ×ₜ intRaw) ×ₜ intRaw
  let θ : Pred ctx := intRel ∘ Mor.fst
  let p₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ p₁; let b₁ := Mor.snd ∘ p₁
  let a₁' := Mor.fst ∘ p₂; let b₁' := Mor.snd ∘ p₂
  let a₂ := Mor.fst ∘ q;  let b₂ := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((a₁ +ₙ b₁') =ₜ (a₁' +ₙ b₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp add Mor.fst (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))
         (binComp add Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.fst) (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) ⊢ₜ ((a₁' +ₙ b₂) ≤ₙ (a₂ +ₙ b₁')) :=
    intLeTransfer (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((a₁' +ₙ b₂) ≤ₙ (a₂ +ₙ b₁'))) ⊢ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeTransfer (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEqNat : θ ⊢ₜ (((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) =ₜ ((a₁' +ₙ b₂) ≤ₙ (a₂ +ₙ b₁'))) :=
    iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (u : ctx ⟶ intRaw) =>
    Proof.compCongR intLeRaw
      (Protop.Proof.pairCong (rawPairEta u) (rawPairEta q)) ⟫
    intLeRawPair_cong (Mor.fst ∘ u) (Mor.snd ∘ u) a₂ b₂
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hEqNat)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def intLeResp₂ :
    (intRel ∘ Mor.snd : Pred (intRaw ×ₜ (intRaw ×ₜ intRaw))) ⊢ₜ
      ((intLeRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (intLeRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := intRaw ×ₜ (intRaw ×ₜ intRaw)
  let θ : Pred ctx := intRel ∘ Mor.snd
  let p  : ctx ⟶ intRaw := Mor.fst
  let q₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.snd
  let a₁ := Mor.fst ∘ p;  let b₁ := Mor.snd ∘ p
  let a₂ := Mor.fst ∘ q₁; let b₂ := Mor.snd ∘ q₁
  let a₂' := Mor.fst ∘ q₂; let b₂' := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((a₂ +ₙ b₂') =ₜ (a₂' +ₙ b₂)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp add Mor.snd (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.snd) (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))
         (binComp add Mor.snd (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.snd) (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))
      (entailsRefl θ)
  let hSubRelAlt : θ ⊢ₜ ((b₂ +ₙ a₂') =ₜ (b₂' +ₙ a₂)) :=
    eqTrans (entailsOfValid θ (eqOfProof (addComm_cong b₂ a₂')))
      (eqTrans (eqSymm hSubRel) (entailsOfValid θ (eqOfProof (addComm_cong a₂ b₂'))))
  let hFwd : (θ ∧ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) ⊢ₜ ((a₁ +ₙ b₂') ≤ₙ (a₂' +ₙ b₁)) :=
    let hFlip : (θ ∧ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) ⊢ₜ ((b₂ +ₙ a₁) ≤ₙ (b₁ +ₙ a₂)) :=
      eqTrans (entailsOfValid _ (eqOfProof (binCong monus (addComm_cong b₂ a₁) (addComm_cong b₁ a₂)))) (andElim2 _ _)
    let hTr : (θ ∧ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) ⊢ₜ ((b₂' +ₙ a₁) ≤ₙ (b₁ +ₙ a₂')) :=
      intLeTransfer (entailsTrans (andElim1 _ _) hSubRelAlt) hFlip
    eqTrans (entailsOfValid _ (eqOfProof (binCong monus (addComm_cong a₁ b₂') (addComm_cong a₂' b₁)))) hTr
  let hBwd : (θ ∧ₜ ((a₁ +ₙ b₂') ≤ₙ (a₂' +ₙ b₁))) ⊢ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    let hFlip : (θ ∧ₜ ((a₁ +ₙ b₂') ≤ₙ (a₂' +ₙ b₁))) ⊢ₜ ((b₂' +ₙ a₁) ≤ₙ (b₁ +ₙ a₂')) :=
      eqTrans (entailsOfValid _ (eqOfProof (binCong monus (addComm_cong b₂' a₁) (addComm_cong b₁ a₂')))) (andElim2 _ _)
    let hTr : (θ ∧ₜ ((a₁ +ₙ b₂') ≤ₙ (a₂' +ₙ b₁))) ⊢ₜ ((b₂ +ₙ a₁) ≤ₙ (b₁ +ₙ a₂)) :=
      intLeTransfer (eqSymm (entailsTrans (andElim1 _ _) hSubRelAlt)) hFlip
    eqTrans (entailsOfValid _ (eqOfProof (binCong monus (addComm_cong a₁ b₂) (addComm_cong a₂ b₁)))) hTr
  let hEqNat : θ ⊢ₜ (((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) =ₜ ((a₁ +ₙ b₂') ≤ₙ (a₂' +ₙ b₁))) :=
    iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (v : ctx ⟶ intRaw) =>
    Proof.compCongR intLeRaw
      (Protop.Proof.pairCong (rawPairEta p) (rawPairEta v)) ⟫
    intLeRawPair_cong a₁ b₁ (Mor.fst ∘ v) (Mor.snd ∘ v)
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hEqNat)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def intLtResp₁ :
    (intRel ∘ Mor.fst : Pred ((intRaw ×ₜ intRaw) ×ₜ intRaw)) ⊢ₜ
      ((intLtRaw ∘ Mor.pair (Mor.fst ∘ Mor.fst) Mor.snd) =ₜ
       (intLtRaw ∘ Mor.pair (Mor.snd ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let ctx := (intRaw ×ₜ intRaw) ×ₜ intRaw
  let θ : Pred ctx := intRel ∘ Mor.fst
  let p₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.fst
  let p₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.fst
  let q  : ctx ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ p₁; let b₁ := Mor.snd ∘ p₁
  let a₁' := Mor.fst ∘ p₂; let b₁' := Mor.snd ∘ p₂
  let a₂ := Mor.fst ∘ q;  let b₂ := Mor.snd ∘ q
  let hSubRel : θ ⊢ₜ ((a₁ +ₙ b₁') =ₜ (a₁' +ₙ b₁)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.fst _ _ ⟫
       eqCongTerm
         (binComp add Mor.fst (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.fst) (Protop.Proof.ass Mor.snd Mor.snd Mor.fst))
         (binComp add Mor.fst (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.fst) (Protop.Proof.ass Mor.snd Mor.fst Mor.fst)))
      (entailsRefl θ)
  let hFwd : (θ ∧ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁))) ⊢ₜ ((a₁' +ₙ b₂) <ₙ (a₂ +ₙ b₁')) :=
    intLtTransfer (entailsTrans (andElim1 _ _) hSubRel) (andElim2 _ _)
  let hBwd : (θ ∧ₜ ((a₁' +ₙ b₂) <ₙ (a₂ +ₙ b₁'))) ⊢ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
    intLtTransfer (eqSymm (entailsTrans (andElim1 _ _) hSubRel)) (andElim2 _ _)
  let hEqNat : θ ⊢ₜ (((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) =ₜ ((a₁' +ₙ b₂) <ₙ (a₂ +ₙ b₁'))) :=
    iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (u : ctx ⟶ intRaw) =>
    Proof.compCongR intLtRaw
      (Protop.Proof.pairCong (rawPairEta u) (rawPairEta q)) ⟫
    intLtRawPair_cong (Mor.fst ∘ u) (Mor.snd ∘ u) a₂ b₂
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq p₁)) (Protop.Proof.sym (compEq p₂)))
    hEqNat)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

private def intLtResp₂ :
    (intRel ∘ Mor.snd : Pred (intRaw ×ₜ (intRaw ×ₜ intRaw))) ⊢ₜ
      ((intLtRaw ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd)) =ₜ
       (intLtRaw ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := intRaw ×ₜ (intRaw ×ₜ intRaw)
  let θ : Pred ctx := intRel ∘ Mor.snd
  let p  : ctx ⟶ intRaw := Mor.fst
  let q₁ : ctx ⟶ intRaw := Mor.fst ∘ Mor.snd
  let q₂ : ctx ⟶ intRaw := Mor.snd ∘ Mor.snd
  let a₁ := Mor.fst ∘ p;  let b₁ := Mor.snd ∘ p
  let a₂ := Mor.fst ∘ q₁; let b₂ := Mor.snd ∘ q₁
  let a₂' := Mor.fst ∘ q₂; let b₂' := Mor.snd ∘ q₂
  let hSubRel : θ ⊢ₜ ((a₂ +ₙ b₂') =ₜ (a₂' +ₙ b₂)) :=
    entailsCong (Protop.Proof.refl θ)
      (eqSubstMap Mor.snd _ _ ⟫
       eqCongTerm
         (binComp add Mor.snd (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.snd) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.fst Mor.snd) (Protop.Proof.ass Mor.snd Mor.snd Mor.snd))
         (binComp add Mor.snd (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.fst) ⟫
          binCong add (Protop.Proof.ass Mor.fst Mor.snd Mor.snd) (Protop.Proof.ass Mor.snd Mor.fst Mor.snd)))
      (entailsRefl θ)
  let hSubRelAlt : θ ⊢ₜ ((b₂ +ₙ a₂') =ₜ (b₂' +ₙ a₂)) :=
    eqTrans (entailsOfValid θ (eqOfProof (addComm_cong b₂ a₂')))
      (eqTrans (eqSymm hSubRel) (entailsOfValid θ (eqOfProof (addComm_cong a₂ b₂'))))
  let hFwd : (θ ∧ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁))) ⊢ₜ ((a₁ +ₙ b₂') <ₙ (a₂' +ₙ b₁)) :=
    let hFlip : (θ ∧ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁))) ⊢ₜ ((b₂ +ₙ a₁) <ₙ (b₁ +ₙ a₂)) :=
      eqTrans (entailsOfValid _ (eqOfProof (binCong monus (Proof.compCongR Mor.suc (addComm_cong b₂ a₁)) (addComm_cong b₁ a₂)))) (andElim2 _ _)
    let hTr : (θ ∧ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁))) ⊢ₜ ((b₂' +ₙ a₁) <ₙ (b₁ +ₙ a₂')) :=
      intLtTransfer (entailsTrans (andElim1 _ _) hSubRelAlt) hFlip
    eqTrans (entailsOfValid _ (eqOfProof (binCong monus (Proof.compCongR Mor.suc (addComm_cong a₁ b₂')) (addComm_cong a₂' b₁)))) hTr
  let hBwd : (θ ∧ₜ ((a₁ +ₙ b₂') <ₙ (a₂' +ₙ b₁))) ⊢ₜ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
    let hFlip : (θ ∧ₜ ((a₁ +ₙ b₂') <ₙ (a₂' +ₙ b₁))) ⊢ₜ ((b₂' +ₙ a₁) <ₙ (b₁ +ₙ a₂')) :=
      eqTrans (entailsOfValid _ (eqOfProof (binCong monus (Proof.compCongR Mor.suc (addComm_cong b₂' a₁)) (addComm_cong b₁ a₂')))) (andElim2 _ _)
    let hTr : (θ ∧ₜ ((a₁ +ₙ b₂') <ₙ (a₂' +ₙ b₁))) ⊢ₜ ((b₂ +ₙ a₁) <ₙ (b₁ +ₙ a₂)) :=
      intLtTransfer (eqSymm (entailsTrans (andElim1 _ _) hSubRelAlt)) hFlip
    eqTrans (entailsOfValid _ (eqOfProof (binCong monus (Proof.compCongR Mor.suc (addComm_cong a₁ b₂)) (addComm_cong a₂ b₁)))) hTr
  let hEqNat : θ ⊢ₜ (((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) =ₜ ((a₁ +ₙ b₂') <ₙ (a₂' +ₙ b₁))) :=
    iffToEqEntails (iffIntro hFwd hBwd)
  let compEq := fun (v : ctx ⟶ intRaw) =>
    Proof.compCongR intLtRaw
      (Protop.Proof.pairCong (rawPairEta p) (rawPairEta v)) ⟫
    intLtRawPair_cong a₁ b₁ (Mor.fst ∘ v) (Mor.snd ∘ v)
  entailsCong (Protop.Proof.refl θ)
    (eqCongTerm (Protop.Proof.sym (compEq q₁)) (Protop.Proof.sym (compEq q₂)))
    hEqNat)
  (by dsimp only; exact entailsCong_extEq_of_h _ _ _ (iffToEqEntails_extEq _))

def intLeOp : (ℤₜ ×ₜ ℤₜ) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 intEquiv intEquiv intLeRaw)
  (existsₜ_shape _)

def intLtOp : (ℤₜ ×ₜ ℤₜ) ⟶ Ob.omega := Mor.delayOther (fun () =>
  quotPred2 intEquiv intEquiv intLtRaw)
  (existsₜ_shape _)

def intLe {Γ : Ob} (a b : Γ ⟶ ℤₜ) : Pred Γ := intLeOp ∘ Mor.pair a b
def intLt {Γ : Ob} (a b : Γ ⟶ ℤₜ) : Pred Γ := intLtOp ∘ Mor.pair a b

scoped infix:50 " ≤ᵢ " => intLe
scoped infix:50 " <ᵢ " => intLt

theorem intLeOp_isPure : intLeOp.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @quotPred2_isPure
  prove_pure

theorem intLtOp_isPure : intLtOp.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @quotPred2_isPure
  prove_pure

theorem intLe_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a ≤ᵢ b).isPure = Bool.true := by
  have _ := intLeOp_isPure
  prove_pure

theorem intLt_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (a <ᵢ b).isPure = Bool.true := by
  have _ := intLtOp_isPure
  prove_pure

def intLeSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℤₜ) :
    ((a ≤ᵢ b) ∘ σ) ≅ ((a ∘ σ) ≤ᵢ (b ∘ σ)) :=
  binComp intLeOp σ a b

def intLtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ ℤₜ) :
    ((a <ᵢ b) ∘ σ) ≅ ((a ∘ σ) <ᵢ (b ∘ σ)) :=
  binComp intLtOp σ a b

def intLeCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℤₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ ≤ᵢ b₁) ≅ (a₂ ≤ᵢ b₂) :=
  binCong intLeOp ha hb

def intLtCong {Γ : Ob} {a₁ a₂ b₁ b₂ : Γ ⟶ ℤₜ} (ha : a₁ ≅ a₂) (hb : b₁ ≅ b₂) :
    (a₁ <ᵢ b₁) ≅ (a₂ <ᵢ b₂) :=
  binCong intLtOp ha hb

private def intLeBeta : (intLeOp ∘ (intProj ×ₘ intProj)) ≅ intLeRaw := Protop.Proof.delayFalse (fun () =>
  quotPred2Beta intEquiv intEquiv intLeRaw intLeResp₁ intLeResp₂)
  (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

private def intLtBeta : (intLtOp ∘ (intProj ×ₘ intProj)) ≅ intLtRaw := Protop.Proof.delayFalse (fun () =>
  quotPred2Beta intEquiv intEquiv intLtRaw intLtResp₁ intLtResp₂)
  (by dsimp only [quotPred2Beta]; exact entailsAntisym_extEq _ _)

def intLePair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intPair a₁ b₁ ≤ᵢ intPair a₂ b₂) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
  let m : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  Proof.compCongR intLeOp (Protop.Proof.sym (Proof.prodMapPair intProj intProj (Mor.pair a₁ b₁) (Mor.pair a₂ b₂))) ⟫
  Protop.Proof.sym (Protop.Proof.ass intLeOp (intProj ×ₘ intProj) m) ⟫
  Proof.compCongL intLeBeta m ⟫
  intLeRawPair_cong a₁ b₁ a₂ b₂

def intLtPair_cong {Γ : Ob} (a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat) :
    (intPair a₁ b₁ <ᵢ intPair a₂ b₂) ≅ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
  let m : Γ ⟶ (intRaw ×ₜ intRaw) := Mor.pair (Mor.pair a₁ b₁) (Mor.pair a₂ b₂)
  Proof.compCongR intLtOp (Protop.Proof.sym (Proof.prodMapPair intProj intProj (Mor.pair a₁ b₁) (Mor.pair a₂ b₂))) ⟫
  Protop.Proof.sym (Protop.Proof.ass intLtOp (intProj ×ₘ intProj) m) ⟫
  Proof.compCongL intLtBeta m ⟫
  intLtRawPair_cong a₁ b₁ a₂ b₂

private theorem intLeBeta_isPure : intLeBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @natAddLeCancelR_isPure
  have _ := @natAddLeMono_isPure
  have _ := @iffIntro_isPure
  have _ := @iffToEqEntails_isPure
  have _ := @quotPred2Beta_isPure
  prove_pure

private theorem intLtBeta_isPure : intLtBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @natAddLeCancelR_isPure
  have _ := @natAddLtMonoL_isPure
  have _ := @iffIntro_isPure
  have _ := @iffToEqEntails_isPure
  have _ := @quotPred2Beta_isPure
  prove_pure

theorem intLePair_cong_isPure {Γ : Ob} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h1 : a₁.isPure = Bool.true) (h2 : b₁.isPure = Bool.true)
    (h3 : a₂.isPure = Bool.true) (h4 : b₂.isPure = Bool.true) :
    (intLePair_cong a₁ b₁ a₂ b₂).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intLeOp_isPure; have _ := intLeBeta_isPure
  prove_pure

theorem intLtPair_cong_isPure {Γ : Ob} {a₁ b₁ a₂ b₂ : Γ ⟶ Ob.nat}
    (h1 : a₁.isPure = Bool.true) (h2 : b₁.isPure = Bool.true)
    (h3 : a₂.isPure = Bool.true) (h4 : b₂.isPure = Bool.true) :
    (intLtPair_cong a₁ b₁ a₂ b₂).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intLtOp_isPure; have _ := intLtBeta_isPure
  prove_pure

private def intPosGapRaw : intRaw ⟶ Ob.nat := Mor.delayOther (fun () => Mor.fst -ₙ Mor.snd)
  (by dsimp only [natMonusT, Protop.monus]; exact Mor.comp_comp_shape_other _ _ _)

private def intPosGapResp :
    intRel ⊢ₜ ((intPosGapRaw ∘ Mor.fst) =ₜ (intPosGapRaw ∘ Mor.snd)) := Protop.Proof.delay fun () =>
  let a₁ := Mor.fst ∘ (Mor.fst (X := intRaw) (Y := intRaw))
  let b₁ := Mor.snd ∘ (Mor.fst (X := intRaw) (Y := intRaw))
  let a₂ := Mor.fst ∘ (Mor.snd (X := intRaw) (Y := intRaw))
  let b₂ := Mor.snd ∘ (Mor.snd (X := intRaw) (Y := intRaw))
  let hRel : intRel ⊢ₜ ((a₁ +ₙ b₂) =ₜ (a₂ +ₙ b₁)) := entailsRefl intRel
  let hMain : intRel ⊢ₜ ((a₁ -ₙ b₁) =ₜ (a₂ -ₙ b₂)) :=
    orElimCtx (entailsOfValid intRel (natLeDecidable b₁ a₁))
      (let C1 := intRel ∧ₜ (b₁ ≤ₙ a₁)
       let hRel1 := entailsTrans (andElim1 _ _) hRel
       let hw1 : C1 ⊢ₜ ((b₁ +ₙ (a₁ -ₙ b₁)) =ₜ a₁) := natLeAddWitness (andElim2 _ _)
       let hSum : C1 ⊢ₜ ((b₁ +ₙ ((a₁ -ₙ b₁) +ₙ b₂)) =ₜ (b₁ +ₙ a₂)) :=
         eqTrans (entailsOfValid C1 (eqOfProof (Protop.Proof.sym (addAssoc_cong b₁ (a₁ -ₙ b₁) b₂))))
           (eqTrans (eqBinCong add hw1 (eqReflEntails C1 b₂))
             (eqTrans hRel1 (addComm C1 a₂ b₁)))
       let hk : C1 ⊢ₜ (((a₁ -ₙ b₁) +ₙ b₂) =ₜ a₂) := addCancelL hSum
       let hb2 : C1 ⊢ₜ (b₂ ≤ₙ a₂) := natLeOfAdd b₂ a₂ (a₁ -ₙ b₁) (eqTrans (addComm C1 b₂ (a₁ -ₙ b₁)) hk)
       let hw2 : C1 ⊢ₜ ((b₂ +ₙ (a₂ -ₙ b₂)) =ₜ a₂) := natLeAddWitness hb2
       addCancelL (eqTrans (eqTrans (addComm C1 b₂ (a₁ -ₙ b₁)) hk) (eqSymm hw2)))
      (let C2 := intRel ∧ₜ (¬ₜ (b₁ ≤ₙ a₁))
       let hRel2 := entailsTrans (andElim1 _ _) hRel
       let ha1Le : C2 ⊢ₜ (a₁ ≤ₙ b₁) := natLeOfLt (natNotLeToLt (andElim2 _ _))
       let hL0 : C2 ⊢ₜ ((a₁ -ₙ b₁) =ₜ natZeroT) := ha1Le
       let hLeSum : C2 ⊢ₜ ((a₂ +ₙ b₁) ≤ₙ (b₂ +ₙ b₁)) :=
         eqTrans (eqBinCong monus (eqSymm hRel2) (entailsOfValid C2 (eqOfProof (addComm_cong b₂ b₁))))
           (natAddLeMono ha1Le (natLeRefl C2 b₂))
       let ha2Le : C2 ⊢ₜ (a₂ ≤ₙ b₂) := natAddLeCancelR hLeSum
       eqTrans hL0 (eqSymm ha2Le))
  let eqL : (intPosGapRaw ∘ Mor.fst) ≅ (a₁ -ₙ b₁) := binComp monus Mor.fst Mor.fst Mor.snd
  let eqR : (intPosGapRaw ∘ Mor.snd) ≅ (a₂ -ₙ b₂) := binComp monus Mor.snd Mor.fst Mor.snd
  entailsCong (Protop.Proof.refl intRel) (eqCongTerm (Protop.Proof.sym eqL) (Protop.Proof.sym eqR)) hMain

def intPosGap : ℤₜ ⟶ Ob.nat := Mor.delayOther (fun () =>
  quotLift intEquiv intPosGapRaw intPosGapResp)
  (quotLift_shape _ _ _)

private theorem intPosGap_shape : intPosGap.shape = .other :=
  Mor.delayOther_shape _ _

def intNegGap : ℤₜ ⟶ Ob.nat := Mor.delayOther (fun () =>
  intPosGap ∘ intNeg)
  (Mor.comp_shape_other _ _ intPosGap_shape)

def intAbs : ℤₜ ⟶ Ob.nat := Mor.delayOther (fun () =>
  add ∘ Mor.pair intPosGap intNegGap)
  (by dsimp only [Protop.add, Mor.uncurry]; exact Mor.comp_comp_shape_other _ _ _)

def intPosGapT {Γ : Ob} (a : Γ ⟶ ℤₜ) : Γ ⟶ Ob.nat := intPosGap ∘ a
def intNegGapT {Γ : Ob} (a : Γ ⟶ ℤₜ) : Γ ⟶ Ob.nat := intNegGap ∘ a
def intAbsT    {Γ : Ob} (a : Γ ⟶ ℤₜ) : Γ ⟶ Ob.nat := intAbs ∘ a

theorem intPosGap_isPure : intPosGap.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @natLeDecidable_isPure
  have _ := @natLeAddWitness_isPure
  have _ := @addCancelL_isPure
  have _ := @natLeOfAdd_isPure
  have _ := @natLeOfLt_isPure
  have _ := @natNotLeToLt_isPure
  have _ := @natAddLeMono_isPure
  have _ := @natAddLeCancelR_isPure
  have _ := @quotLift_isPure
  prove_pure

theorem intNegGap_isPure : intNegGap.isPure = Bool.true := by
  have _ := intPosGap_isPure; have _ := intNeg_isPure
  prove_pure

theorem intAbs_isPure : intAbs.isPure = Bool.true := by
  have _ := intPosGap_isPure; have _ := intNegGap_isPure
  prove_pure

theorem intPosGapT_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intPosGapT a).isPure = Bool.true := by
  have _ := intPosGap_isPure; prove_pure

theorem intNegGapT_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intNegGapT a).isPure = Bool.true := by
  have _ := intNegGap_isPure; prove_pure

theorem intAbsT_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intAbsT a).isPure = Bool.true := by
  have _ := intAbs_isPure; prove_pure

private def intPosGapBeta : (intPosGap ∘ intProj) ≅ intPosGapRaw := Protop.Proof.delay fun () =>
  quotBeta intEquiv intPosGapRaw intPosGapResp

def intPosGapPair_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    intPosGapT (intPair a b) ≅ (a -ₙ b) :=
  Protop.Proof.sym (Protop.Proof.ass intPosGap intProj (Mor.pair a b)) ⟫
  Proof.compCongL intPosGapBeta (Mor.pair a b) ⟫
  binComp monus (Mor.pair a b) Mor.fst Mor.snd ⟫
  binCong monus (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)

def intNegGapPair_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    intNegGapT (intPair a b) ≅ (b -ₙ a) :=
  Protop.Proof.ass intPosGap intNeg (intPair a b) ⟫
  Proof.compCongR intPosGap (intNegPair_cong a b) ⟫
  intPosGapPair_cong b a

def intAbsPair_cong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    intAbsT (intPair a b) ≅ ((a -ₙ b) +ₙ (b -ₙ a)) :=
  Protop.Proof.ass add (Mor.pair intPosGap intNegGap) (intPair a b) ⟫
  Proof.compCongR add (Protop.Proof.pairComp intPosGap intNegGap (intPair a b) ⟫
    Protop.Proof.pairCong (intPosGapPair_cong a b) (intNegGapPair_cong a b))

private theorem intPosGapBeta_isPure : intPosGapBeta.isPure = Bool.true := by
  have _ := intEquiv_isPure
  have _ := @natLeDecidable_isPure
  have _ := @natLeAddWitness_isPure
  have _ := @addCancelL_isPure
  have _ := @natLeOfAdd_isPure
  have _ := @natLeOfLt_isPure
  have _ := @natNotLeToLt_isPure
  have _ := @natAddLeMono_isPure
  have _ := @natAddLeCancelR_isPure
  have _ := @quotBeta_isPure
  prove_pure

theorem intPosGapPair_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intPosGapPair_cong a b).isPure = Bool.true := by
  have _ := intProj_isPure
  have _ := intPosGap_isPure; have _ := intPosGapBeta_isPure
  prove_pure

theorem intNegGapPair_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intNegGapPair_cong a b).isPure = Bool.true := by
  have _ := intPosGap_isPure; have _ := intNeg_isPure
  have _ := @intNegPair_cong_isPure; have _ := @intPosGapPair_cong_isPure
  prove_pure

theorem intAbsPair_cong_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intAbsPair_cong a b).isPure = Bool.true := by
  have _ := intAbs_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure
  have _ := @intPosGapPair_cong_isPure; have _ := @intNegGapPair_cong_isPure
  prove_pure

-- ============================================================
-- 6. Ordered Integral Domain Laws, Embeddings, and Gap/Abs Specs
-- ============================================================

def intAddComm_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) : (a +ᵢ b) ≅ (b +ᵢ a) := rAddComm_cong intRingOps a b
def intAddAssoc_cong {Γ : Ob} (a b c : Γ ⟶ ℤₜ) : ((a +ᵢ b) +ᵢ c) ≅ (a +ᵢ (b +ᵢ c)) := rAddAssoc_cong intRingOps a b c
def intAddZeroL_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (intZeroT +ᵢ a) ≅ a := rAddZeroL_cong intRingOps a
def intAddZeroR_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (a +ᵢ intZeroT) ≅ a := rAddZeroR_cong intRingOps a
def intAddNegL_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (intNegT a +ᵢ a) ≅ intZeroT := rAddNegL_cong intRingOps a
def intAddNegR_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (a +ᵢ intNegT a) ≅ intZeroT := rAddNegR_cong intRingOps a
def intNegNeg_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : intNegT (intNegT a) ≅ a := rNegNeg_cong intRingOps a
def intNegZero_cong {Γ : Ob} : intNegT (intZeroT (Γ := Γ)) ≅ intZeroT := rNegZero_cong intRingOps
def intNegAdd_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) : intNegT (a +ᵢ b) ≅ (intNegT a +ᵢ intNegT b) := rNegAdd_cong intRingOps a b
def intMulComm_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) : (a *ᵢ b) ≅ (b *ᵢ a) := rMulComm_cong intRingOps a b
def intMulAssoc_cong {Γ : Ob} (a b c : Γ ⟶ ℤₜ) : ((a *ᵢ b) *ᵢ c) ≅ (a *ᵢ (b *ᵢ c)) := rMulAssoc_cong intRingOps a b c
def intMulOneL_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (intOneT *ᵢ a) ≅ a := rMulOneL_cong intRingOps a
def intMulOneR_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (a *ᵢ intOneT) ≅ a := rMulOneR_cong intRingOps a
def intMulZeroL_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (intZeroT *ᵢ a) ≅ intZeroT := rMulZeroL_cong intRingOps a
def intMulZeroR_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) : (a *ᵢ intZeroT) ≅ intZeroT := rMulZeroR_cong intRingOps a
def intMulNegL_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) : (intNegT a *ᵢ b) ≅ intNegT (a *ᵢ b) := rMulNegL_cong intRingOps a b
def intMulNegR_cong {Γ : Ob} (a b : Γ ⟶ ℤₜ) : (a *ᵢ intNegT b) ≅ intNegT (a *ᵢ b) := rMulNegR_cong intRingOps a b
def intMulDistribL_cong {Γ : Ob} (a b c : Γ ⟶ ℤₜ) : (a *ᵢ (b +ᵢ c)) ≅ ((a *ᵢ b) +ᵢ (a *ᵢ c)) := rMulDistribL_cong intRingOps a b c
def intMulDistribR_cong {Γ : Ob} (a b c : Γ ⟶ ℤₜ) : ((a +ᵢ b) *ᵢ c) ≅ ((a *ᵢ c) +ᵢ (b *ᵢ c)) := rMulDistribR_cong intRingOps a b c

def predCong {Γ : Ob} {θ φ ψ : Pred Γ} (p : φ ≅ ψ) (h : θ ⊢ₜ φ) : θ ⊢ₜ ψ :=
  entailsCong (Protop.Proof.refl θ) p h

def predEqTransport {Γ : Ob} {θ φ ψ : Pred Γ} (heq : θ ⊢ₜ (φ =ₜ ψ)) (h : θ ⊢ₜ φ) : θ ⊢ₜ ψ :=
  Protop.Proof.sym (eqElim heq) ⟫ h

def predEqCongL {Γ A B : Ob} {θ : Pred Γ} (op : (A ×ₜ B) ⟶ Ob.omega)
    {a₁ a₂ : Γ ⟶ A} (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (b : Γ ⟶ B)
    (h : θ ⊢ₜ (op ∘ Mor.pair a₁ b)) : θ ⊢ₜ (op ∘ Mor.pair a₂ b) :=
  predEqTransport (eqBinCong op ha (eqReflEntails θ b)) h

def predEqCongR {Γ A B : Ob} {θ : Pred Γ} (op : (A ×ₜ B) ⟶ Ob.omega)
    (a : Γ ⟶ A) {b₁ b₂ : Γ ⟶ B} (hb : θ ⊢ₜ (b₁ =ₜ b₂))
    (h : θ ⊢ₜ (op ∘ Mor.pair a b₁)) : θ ⊢ₜ (op ∘ Mor.pair a b₂) :=
  predEqTransport (eqBinCong op (eqReflEntails θ a) hb) h

def iffValidFwd {Γ : Ob} {θ φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) (hφ : θ ⊢ₜ φ) : θ ⊢ₜ ψ :=
  entailsTrans hφ (entailsOfImpValid (andElim1Valid h))

def iffValidBwd {Γ : Ob} {θ φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) (hψ : θ ⊢ₜ ψ) : θ ⊢ₜ φ :=
  entailsTrans hψ (entailsOfImpValid (andElim2Valid h))

theorem predCong_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {p : φ ≅ ψ} {h : θ ⊢ₜ φ}
    (hp : p.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (predCong p h).isPure = Bool.true := by prove_pure

theorem predEqTransport_isPure {Γ : Ob} {θ φ ψ : Pred Γ}
    {heq : θ ⊢ₜ (φ =ₜ ψ)} {h : θ ⊢ₜ φ}
    (h1 : heq.isPure = Bool.true) (h2 : h.isPure = Bool.true) :
    (predEqTransport heq h).isPure = Bool.true := by prove_pure

theorem predEqCongL_isPure {Γ A B : Ob} {θ : Pred Γ} {op : (A ×ₜ B) ⟶ Ob.omega}
    {a₁ a₂ : Γ ⟶ A} {ha : θ ⊢ₜ (a₁ =ₜ a₂)} {b : Γ ⟶ B} {h : θ ⊢ₜ (op ∘ Mor.pair a₁ b)}
    (hop : op.isPure = Bool.true) (hha : ha.isPure = Bool.true)
    (hb : b.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (predEqCongL op ha b h).isPure = Bool.true := by prove_pure

theorem predEqCongR_isPure {Γ A B : Ob} {θ : Pred Γ} {op : (A ×ₜ B) ⟶ Ob.omega}
    {a : Γ ⟶ A} {b₁ b₂ : Γ ⟶ B} {hb : θ ⊢ₜ (b₁ =ₜ b₂)} {h : θ ⊢ₜ (op ∘ Mor.pair a b₁)}
    (hop : op.isPure = Bool.true) (ha : a.isPure = Bool.true)
    (hhb : hb.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (predEqCongR op a hb h).isPure = Bool.true := by prove_pure

theorem iffValidFwd_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : Valid (φ ⇔ₜ ψ)} {hφ : θ ⊢ₜ φ}
    (hh : h.isPure = Bool.true) (hhφ : hφ.isPure = Bool.true) :
    (iffValidFwd h hφ).isPure = Bool.true := by prove_pure

theorem iffValidBwd_isPure {Γ : Ob} {θ φ ψ : Pred Γ} {h : Valid (φ ⇔ₜ ψ)} {hψ : θ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) (hhψ : hψ.isPure = Bool.true) :
    (iffValidBwd h hψ).isPure = Bool.true := by prove_pure

theorem predCong_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (p : φ ≅ ψ) (h : θ ⊢ₜ φ)
    (hh : h.extEq = false) : (predCong p h).extEq = false :=
  entailsCong_extEq_of_h _ _ _ hh

theorem predEqTransport_extEq {Γ : Ob} {θ φ ψ : Pred Γ}
    (heq : θ ⊢ₜ (φ =ₜ ψ)) (h : θ ⊢ₜ φ) :
    (predEqTransport heq h).extEq = false :=
  Protop.Proof.trans_extEq_of_left _ _ rfl (Protop.Proof.sym_extEq _ rfl (proofOfEq_extEq _ rfl))

theorem predEqCongL_extEq {Γ A B : Ob} {θ : Pred Γ} (op : (A ×ₜ B) ⟶ Ob.omega)
    {a₁ a₂ : Γ ⟶ A} (ha : θ ⊢ₜ (a₁ =ₜ a₂)) (b : Γ ⟶ B)
    (h : θ ⊢ₜ (op ∘ Mor.pair a₁ b)) :
    (predEqCongL op ha b h).extEq = false :=
  predEqTransport_extEq _ _

theorem predEqCongR_extEq {Γ A B : Ob} {θ : Pred Γ} (op : (A ×ₜ B) ⟶ Ob.omega)
    (a : Γ ⟶ A) {b₁ b₂ : Γ ⟶ B} (hb : θ ⊢ₜ (b₁ =ₜ b₂))
    (h : θ ⊢ₜ (op ∘ Mor.pair a b₁)) :
    (predEqCongR op a hb h).extEq = false :=
  predEqTransport_extEq _ _

theorem iffValidFwd_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) (hφ : θ ⊢ₜ φ) :
    (iffValidFwd h hφ).extEq = false :=
  entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _)

theorem iffValidBwd_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (h : Valid (φ ⇔ₜ ψ)) (hψ : θ ⊢ₜ ψ) :
    (iffValidBwd h hψ).extEq = false :=
  entailsTrans_extEq_of_h2 _ _ (impElim_extEq _ _)

private def intLeReflUniv : Valid ((Mor.id (X := ℤₜ)) ≤ᵢ Mor.id) := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst; let b : intRaw ⟶ Ob.nat := Mor.snd
  let eqSub : (((Mor.id (X := ℤₜ)) ≤ᵢ Mor.id) ∘ intProj) ≅ ((a +ₙ b) ≤ₙ (a +ₙ b)) :=
    intLeSubst intProj Mor.id Mor.id ⟫
    intLeCong (Protop.Proof.leftId intProj ⟫ intProjIdPairCong) (Protop.Proof.leftId intProj ⟫ intProjIdPairCong) ⟫
    intLePair_cong a b a b
  quotInd intEquiv _ (validCong (Protop.Proof.sym eqSub) (validOfTt (natLeRefl (tt (Γ := intRaw)) (a +ₙ b)))))
  (by dsimp only; exact quotInd_extEq _ _ _)

def intLeRefl {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℤₜ) : θ ⊢ₜ (a ≤ᵢ a) :=
  let eqSub : (((Mor.id (X := ℤₜ)) ≤ᵢ Mor.id) ∘ a) ≅ (a ≤ᵢ a) :=
    intLeSubst a Mor.id Mor.id ⟫ intLeCong (Protop.Proof.leftId a) (Protop.Proof.leftId a)
  entailsOfValid θ (validCong eqSub (validSubst a intLeReflUniv))

private def intLeDecidableUniv :
    Valid ((Mor.fst ≤ᵢ Mor.snd) ∨ₜ (¬ₜ (Mor.fst (X := ℤₜ) (Y := ℤₜ) ≤ᵢ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let eqLe : ((Mor.fst ≤ᵢ Mor.snd) ∘ m) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeSubst m Mor.fst Mor.snd ⟫
    intLeCong (Proof.fstProdMap intProj intProj ⟫ Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd)
      (Proof.sndProdMap intProj intProj ⟫ Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd) ⟫
    intLePair_cong a₁ b₁ a₂ b₂
  let eqSub := orSubst m _ _ ⟫ orCong eqLe (notSubst m _ ⟫ notCong eqLe)
  quotInd2 intEquiv intEquiv _ (validCong (Protop.Proof.sym eqSub) (natLeDecidable (a₁ +ₙ b₂) (a₂ +ₙ b₁))))
  (by dsimp only; exact quotInd2_extEq _ _ _ _)

def intLeDecidable {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a ≤ᵢ b) ∨ₜ (¬ₜ (a ≤ᵢ b))) :=
  let p := Mor.pair a b
  let eqLe : ((Mor.fst ≤ᵢ Mor.snd) ∘ p) ≅ (a ≤ᵢ b) :=
    intLeSubst p Mor.fst Mor.snd ⟫ intLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  validCong (orSubst p _ _ ⟫ orCong eqLe (notSubst p _ ⟫ notCong eqLe)) (validSubst p intLeDecidableUniv)

private def intNotLeToLtUniv :
    (¬ₜ (Mor.fst (X := ℤₜ) (Y := ℤₜ) ≤ᵢ Mor.snd)) ⊢ₜ (Mor.snd <ᵢ Mor.fst) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eqNot : ((¬ₜ (Mor.fst ≤ᵢ Mor.snd)) ∘ m) ≅ (¬ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) :=
    notSubst m _ ⟫ notCong (intLeSubst m Mor.fst Mor.snd ⟫
      intLeCong (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
      intLePair_cong a₁ b₁ a₂ b₂)
  let eqLt : ((Mor.snd <ᵢ Mor.fst) ∘ m) ≅ ((a₂ +ₙ b₁) <ₙ (a₁ +ₙ b₂)) :=
    intLtSubst m Mor.snd Mor.fst ⟫
    intLtCong (Proof.sndProdMap intProj intProj ⟫ hP2) (Proof.fstProdMap intProj intProj ⟫ hP1) ⟫
    intLtPair_cong a₂ b₂ a₁ b₁
  let hRaw : Valid ((¬ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) ⇒ₜ ((a₂ +ₙ b₁) <ₙ (a₁ +ₙ b₂))) :=
    impIntroValid (natNotLeToLt (entailsRefl _))
  let hImp : Valid ((¬ₜ (Mor.fst (X := ℤₜ) (Y := ℤₜ) ≤ᵢ Mor.snd)) ⇒ₜ (Mor.snd <ᵢ Mor.fst)) :=
    quotInd2 intEquiv intEquiv _ (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqNot eqLt)) hRaw)
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

private def intLtToNotLeUniv :
    (Mor.snd (X := ℤₜ) (Y := ℤₜ) <ᵢ Mor.fst) ⊢ₜ (¬ₜ (Mor.fst ≤ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eqNot : ((¬ₜ (Mor.fst ≤ᵢ Mor.snd)) ∘ m) ≅ (¬ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁))) :=
    notSubst m _ ⟫ notCong (intLeSubst m Mor.fst Mor.snd ⟫
      intLeCong (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
      intLePair_cong a₁ b₁ a₂ b₂)
  let eqLt : ((Mor.snd <ᵢ Mor.fst) ∘ m) ≅ ((a₂ +ₙ b₁) <ₙ (a₁ +ₙ b₂)) :=
    intLtSubst m Mor.snd Mor.fst ⟫
    intLtCong (Proof.sndProdMap intProj intProj ⟫ hP2) (Proof.fstProdMap intProj intProj ⟫ hP1) ⟫
    intLtPair_cong a₂ b₂ a₁ b₁
  let hRaw : Valid (((a₂ +ₙ b₁) <ₙ (a₁ +ₙ b₂)) ⇒ₜ (¬ₜ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)))) :=
    impIntroValid (natLtToNotLe (entailsRefl _))
  let hImp : Valid ((Mor.snd (X := ℤₜ) (Y := ℤₜ) <ᵢ Mor.fst) ⇒ₜ (¬ₜ (Mor.fst ≤ᵢ Mor.snd))) :=
    quotInd2 intEquiv intEquiv _ (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqLt eqNot)) hRaw)
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intNotLeToLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (¬ₜ (a ≤ᵢ b))) : θ ⊢ₜ (b <ᵢ a) :=
  let p := Mor.pair a b
  let eqAnt : ((¬ₜ (Mor.fst ≤ᵢ Mor.snd)) ∘ p) ≅ (¬ₜ (a ≤ᵢ b)) :=
    notSubst p _ ⟫ notCong (intLeSubst p Mor.fst Mor.snd ⟫ intLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  let eqCon : ((Mor.snd <ᵢ Mor.fst) ∘ p) ≅ (b <ᵢ a) :=
    intLtSubst p Mor.snd Mor.fst ⟫ intLtCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b)
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst p intNotLeToLtUniv))

def intLtToNotLe {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (b <ᵢ a)) : θ ⊢ₜ (¬ₜ (a ≤ᵢ b)) :=
  let p := Mor.pair a b
  let eqAnt : ((Mor.snd <ᵢ Mor.fst) ∘ p) ≅ (b <ᵢ a) :=
    intLtSubst p Mor.snd Mor.fst ⟫ intLtCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b)
  let eqCon : ((¬ₜ (Mor.fst ≤ᵢ Mor.snd)) ∘ p) ≅ (¬ₜ (a ≤ᵢ b)) :=
    notSubst p _ ⟫ notCong (intLeSubst p Mor.fst Mor.snd ⟫ intLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst p intLtToNotLeUniv))

def intLtDecidable {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a <ᵢ b) ∨ₜ (¬ₜ (a <ᵢ b))) :=
  orElimValid (intLeDecidable b a)
    (orIntro2Ctx (notIntro (notElim (intLtToNotLe (andElim2 _ _)) (andElim1 _ _) ff)))
    (orIntro1Ctx (intNotLeToLt (entailsRefl _)))

def intLeTransUniv :
    (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst)) ∧ₜ
     ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd)) ⊢ₜ
    ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let eq12 : (((Mor.fst ∘ Mor.fst) ≤ᵢ (Mor.snd ∘ Mor.fst)) ∘ m₃) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeSubst m₃ _ _ ⟫ intLeCong intProj3₁ intProj3₂ ⟫ intLePair_cong a₁ b₁ a₂ b₂
  let eq23 : (((Mor.snd ∘ Mor.fst) ≤ᵢ Mor.snd) ∘ m₃) ≅ ((a₂ +ₙ b₃) ≤ₙ (a₃ +ₙ b₂)) :=
    intLeSubst m₃ _ _ ⟫ intLeCong intProj3₂ intProj3₃ ⟫ intLePair_cong a₂ b₂ a₃ b₃
  let eq13 : (((Mor.fst ∘ Mor.fst) ≤ᵢ Mor.snd) ∘ m₃) ≅ ((a₁ +ₙ b₃) ≤ₙ (a₃ +ₙ b₁)) :=
    intLeSubst m₃ _ _ ⟫ intLeCong intProj3₁ intProj3₃ ⟫ intLePair_cong a₁ b₁ a₃ b₃
  let rawPrem := ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) ∧ₜ ((a₂ +ₙ b₃) ≤ₙ (a₃ +ₙ b₂))
  let hSum : rawPrem ⊢ₜ (((a₁ +ₙ b₂) +ₙ (a₂ +ₙ b₃)) ≤ₙ ((a₂ +ₙ b₁) +ₙ (a₃ +ₙ b₂))) :=
    natAddLeMono (andElim1 _ _) (andElim2 _ _)
  let k := a₂ +ₙ b₂
  let hCancel : rawPrem ⊢ₜ (((a₁ +ₙ b₃) +ₙ k) ≤ₙ ((a₃ +ₙ b₁) +ₙ k)) :=
    eqTrans
      (entailsOfValid rawPrem (eqOfProof (binCong monus
        (natPoly4 a₁ b₂ a₂ b₃ (.add (.add (.atom 0) (.atom 3)) (.add (.atom 2) (.atom 1)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))
        (natPoly4 a₂ b₁ a₃ b₂ (.add (.add (.atom 2) (.atom 1)) (.add (.atom 0) (.atom 3)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))))))
      hSum
  let hImp : Valid (((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst)) ∧ₜ
      ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd)) ⇒ₜ
      ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd))) :=
    quotInd3 intEquiv intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong (andSubst m₃ _ _ ⟫ andCong eq12 eq23) eq13))
        (impIntroValid (natAddLeCancelR hCancel)))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intLeTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵢ b)) (h₂ : θ ⊢ₜ (b ≤ᵢ c)) : θ ⊢ₜ (a ≤ᵢ c) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst)) ∧ₜ
      ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd)) ∘ σ) ≅ ((a ≤ᵢ b) ∧ₜ (b ≤ᵢ c)) :=
    andSubst σ _ _ ⟫ andCong (intLeSubst σ _ _ ⟫ intLeCong eq1 eq2) (intLeSubst σ _ _ ⟫ intLeCong eq2 eq3)
  let eqCon : (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ Mor.snd) ∘ σ) ≅ (a ≤ᵢ c) :=
    intLeSubst σ _ _ ⟫ intLeCong eq1 eq3
  entailsTrans (andIntro h₁ h₂) (entailsCong eqPrem eqCon (entailsSubst σ intLeTransUniv))

private def intLeAntisymUniv :
    ((Mor.fst (X := ℤₜ) (Y := ℤₜ) ≤ᵢ Mor.snd) ∧ₜ (Mor.snd ≤ᵢ Mor.fst)) ⊢ₜ (Mor.fst =ₜ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eq1 : ((Mor.fst ≤ᵢ Mor.snd) ∘ m) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeSubst m Mor.fst Mor.snd ⟫
    intLeCong (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
    intLePair_cong a₁ b₁ a₂ b₂
  let eq2 : ((Mor.snd ≤ᵢ Mor.fst) ∘ m) ≅ ((a₂ +ₙ b₁) ≤ₙ (a₁ +ₙ b₂)) :=
    intLeSubst m Mor.snd Mor.fst ⟫
    intLeCong (Proof.sndProdMap intProj intProj ⟫ hP2) (Proof.fstProdMap intProj intProj ⟫ hP1) ⟫
    intLePair_cong a₂ b₂ a₁ b₁
  let eqEq : (((Mor.fst (X := ℤₜ) (Y := ℤₜ)) =ₜ Mor.snd) ∘ m) ≅ (intPair a₁ b₁ =ₜ intPair a₂ b₂) :=
    eqSubstMap m Mor.fst Mor.snd ⟫
    eqCongTerm (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2)
  let hRaw : (((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) ∧ₜ ((a₂ +ₙ b₁) ≤ₙ (a₁ +ₙ b₂))) ⊢ₜ (intPair a₁ b₁ =ₜ intPair a₂ b₂) :=
    intPairSound (natLeAntisym (andElim1 _ _) (andElim2 _ _))
  let hImp : Valid (((Mor.fst (X := ℤₜ) (Y := ℤₜ) ≤ᵢ Mor.snd) ∧ₜ (Mor.snd ≤ᵢ Mor.fst)) ⇒ₜ (Mor.fst =ₜ Mor.snd)) :=
    quotInd2 intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqEq))
        (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intLeAntisym {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵢ b)) (h₂ : θ ⊢ₜ (b ≤ᵢ a)) : θ ⊢ₜ (a =ₜ b) :=
  let p := Mor.pair a b
  let eqPrem : (((Mor.fst ≤ᵢ Mor.snd) ∧ₜ (Mor.snd ≤ᵢ Mor.fst)) ∘ p) ≅ ((a ≤ᵢ b) ∧ₜ (b ≤ᵢ a)) :=
    andSubst p _ _ ⟫
    andCong (intLeSubst p Mor.fst Mor.snd ⟫ intLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
      (intLeSubst p Mor.snd Mor.fst ⟫ intLeCong (Protop.Proof.pair2 a b) (Protop.Proof.pair1 a b))
  let eqCon : ((Mor.fst (X := ℤₜ) (Y := ℤₜ) =ₜ Mor.snd) ∘ p) ≅ (a =ₜ b) :=
    eqSubstMap p Mor.fst Mor.snd ⟫ eqCongTerm (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  entailsTrans (andIntro h₁ h₂) (entailsCong eqPrem eqCon (entailsSubst p intLeAntisymUniv))

private def intLeOfLtUniv :
    (Mor.fst (X := ℤₜ) (Y := ℤₜ) <ᵢ Mor.snd) ⊢ₜ (Mor.fst ≤ᵢ Mor.snd) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eqLt : ((Mor.fst <ᵢ Mor.snd) ∘ m) ≅ ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
    intLtSubst m Mor.fst Mor.snd ⟫
    intLtCong (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
    intLtPair_cong a₁ b₁ a₂ b₂
  let eqLe : ((Mor.fst ≤ᵢ Mor.snd) ∘ m) ≅ ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeSubst m Mor.fst Mor.snd ⟫
    intLeCong (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
    intLePair_cong a₁ b₁ a₂ b₂
  let hImp : Valid ((Mor.fst (X := ℤₜ) (Y := ℤₜ) <ᵢ Mor.snd) ⇒ₜ (Mor.fst ≤ᵢ Mor.snd)) :=
    quotInd2 intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong eqLt eqLe))
        (impIntroValid (natLeOfLt (entailsRefl _))))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intLeOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a <ᵢ b)) : θ ⊢ₜ (a ≤ᵢ b) :=
  let p := Mor.pair a b
  let eq1 : ((Mor.fst <ᵢ Mor.snd) ∘ p) ≅ (a <ᵢ b) :=
    intLtSubst p Mor.fst Mor.snd ⟫ intLtCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  let eq2 : ((Mor.fst ≤ᵢ Mor.snd) ∘ p) ≅ (a ≤ᵢ b) :=
    intLeSubst p Mor.fst Mor.snd ⟫ intLeCong (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b)
  entailsTrans h (entailsCong eq1 eq2 (entailsSubst p intLeOfLtUniv))

def intLtIrrefl {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a <ᵢ a)) : θ ⊢ₜ ff :=
  notElim (intLtToNotLe h) (intLeRefl θ a) ff

def intLeTotality {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a ≤ᵢ b) ∨ₜ (b ≤ᵢ a)) :=
  orElimValid (intLeDecidable a b) (orIntro1Ctx (entailsRefl _))
    (orIntro2Ctx (intLeOfLt (intNotLeToLt (entailsRefl _))))

def intEqDecidable {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a =ₜ b) ∨ₜ (¬ₜ (a =ₜ b))) :=
  orElimValid (intLeDecidable a b)
    (orElimCtx (entailsOfValid _ (intLeDecidable b a))
      (orIntro1Ctx (intLeAntisym (andElim1 _ _) (andElim2 _ _)))
      (orIntro2Ctx (notIntro (notElim (entailsTrans (andElim1 _ _) (andElim2 _ _))
        (predEqCongL intLeOp (andElim2 _ _) a (intLeRefl _ a)) ff))))
    (orIntro2Ctx (notIntro (notElim (andElim1 _ _)
      (predEqCongL intLeOp (eqSymm (andElim2 _ _)) b (intLeRefl _ b)) ff)))

def intLtOfLeOfLt {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵢ b)) (h₂ : θ ⊢ₜ (b <ᵢ c)) : θ ⊢ₜ (a <ᵢ c) :=
  intNotLeToLt (notIntro
    (notElim (entailsTrans (andElim1 _ _) (intLtToNotLe h₂))
      (intLeTrans (andElim2 θ (c ≤ᵢ a)) (entailsTrans (andElim1 _ _) h₁)) ff))

def intLtOfLtOfLe {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a <ᵢ b)) (h₂ : θ ⊢ₜ (b ≤ᵢ c)) : θ ⊢ₜ (a <ᵢ c) :=
  intNotLeToLt (notIntro
    (notElim (entailsTrans (andElim1 _ _) (intLtToNotLe h₁))
      (intLeTrans (entailsTrans (andElim1 _ _) h₂) (andElim2 θ (c ≤ᵢ a))) ff))

def intLtTrans {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a <ᵢ b)) (h₂ : θ ⊢ₜ (b <ᵢ c)) : θ ⊢ₜ (a <ᵢ c) :=
  intLtOfLeOfLt (intLeOfLt h₁) h₂

def intTrichotomy {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a <ᵢ b) ∨ₜ ((a =ₜ b) ∨ₜ (b <ᵢ a))) :=
  orElimValid (intLeDecidable a b)
    (orElimCtx (entailsOfValid _ (intLeDecidable b a))
      (orIntro2Ctx (orIntro1Ctx (intLeAntisym (andElim1 _ _) (andElim2 _ _))))
      (orIntro1Ctx (intNotLeToLt (andElim2 _ _))))
    (orIntro2Ctx (orIntro2Ctx (intNotLeToLt (entailsRefl _))))

private def intZeroLtOneUniv : Valid (intZeroT (Γ := Ob.top) <ᵢ intOneT) := Protop.Proof.delayFalse (fun () =>
  let eqZ := intZeroPair_cong (Γ := Ob.top)
  let eqO := intOnePair_cong (Γ := Ob.top)
  let oneAsSuc : natNumT (Γ := Ob.top) 1 ≅ natSucT natZeroT :=
    Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Ob.top)
  let hRaw : (tt (Γ := Ob.top)) ⊢ₜ ((natZeroT +ₙ natZeroT) <ₙ (natNumT 1 +ₙ natZeroT)) :=
    predCong
      (natLtCong (Protop.Proof.sym (addZeroL_cong natZeroT)) (Protop.Proof.sym (addZeroR_cong (natNumT 1) ⟫ oneAsSuc)))
      (natZeroLtSuc (tt (Γ := Ob.top)) natZeroT)
  validOfTtEntails (entailsCong (Protop.Proof.refl (tt (Γ := Ob.top)))
    (Protop.Proof.sym (intLtCong eqZ eqO ⟫ intLtPair_cong natZeroT natZeroT (natNumT 1) natZeroT))
    hRaw))
  (by
    dsimp only [validOfTtEntails, natZeroLtSuc]
    exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (predCong_extEq _ _ (natEqEraseDelay_extEq _))))

def intZeroLtOne {Γ : Ob} (θ : Pred Γ) : θ ⊢ₜ (intZeroT <ᵢ intOneT) :=
  let eqSub : ((intZeroT (Γ := Ob.top) <ᵢ intOneT) ∘ Mor.bang Γ) ≅ (intZeroT <ᵢ intOneT) :=
    intLtSubst (Mor.bang Γ) intZeroT intOneT ⟫ intLtCong (intZeroSubst (Mor.bang Γ)) (intOneSubst (Mor.bang Γ))
  entailsOfValid θ (validCong eqSub (validSubst (Mor.bang Γ) intZeroLtOneUniv))

theorem intZeroLtOne_extEq {Γ : Ob} (θ : Pred Γ) : (intZeroLtOne θ).extEq = false :=
  entailsOfValid_extEq _ _ (validCong_extEq_of_h _ _ (validSubst_extEq _ _ (Protop.Proof.delayFalse_extEq _ _)))

private def intAddLeLUniv :
    (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst))) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) +ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let eqPrem : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst))) ∘ m₃) ≅
      ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) :=
    intLeSubst m₃ _ _ ⟫ intLeCong intProj3₁ intProj3₂ ⟫ intLePair_cong a₁ b₁ a₂ b₂
  let eqCon : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) +ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) ∘ m₃) ≅
      (((a₁ +ₙ a₃) +ₙ (b₂ +ₙ b₃)) ≤ₙ ((a₂ +ₙ a₃) +ₙ (b₁ +ₙ b₃))) :=
    intLeSubst m₃ _ _ ⟫
    intLeCong (binComp intAdd m₃ _ _ ⟫ binCong intAdd intProj3₁ intProj3₃ ⟫ intAddPair_cong a₁ b₁ a₃ b₃)
      (binComp intAdd m₃ _ _ ⟫ binCong intAdd intProj3₂ intProj3₃ ⟫ intAddPair_cong a₂ b₂ a₃ b₃) ⟫
    intLePair_cong (a₁ +ₙ a₃) (b₁ +ₙ b₃) (a₂ +ₙ a₃) (b₂ +ₙ b₃)
  let hRaw : ((a₁ +ₙ b₂) ≤ₙ (a₂ +ₙ b₁)) ⊢ₜ (((a₁ +ₙ a₃) +ₙ (b₂ +ₙ b₃)) ≤ₙ ((a₂ +ₙ a₃) +ₙ (b₁ +ₙ b₃))) :=
    eqTrans
      (entailsOfValid _ (eqOfProof (binCong monus
        (natPoly4 a₁ b₂ a₃ b₃ (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))))
        (natPoly4 a₂ b₁ a₃ b₃ (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))))))
      (natAddLeMono (entailsRefl _) (natLeRefl _ (a₃ +ₙ b₃)))
  let hImp : Valid (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst)) ⇒ₜ
      (((Mor.fst ∘ Mor.fst) +ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd))) :=
    quotInd3 intEquiv intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong eqPrem eqCon)) (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intAddLeMonoL {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a ≤ᵢ b)) (c : Γ ⟶ ℤₜ) : θ ⊢ₜ ((a +ᵢ c) ≤ᵢ (b +ᵢ c)) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst))) ∘ σ) ≅ (a ≤ᵢ b) :=
    intLeSubst σ _ _ ⟫ intLeCong eq1 eq2
  let eqCon : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) +ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) ∘ σ) ≅
      ((a +ᵢ c) ≤ᵢ (b +ᵢ c)) :=
    intLeSubst σ _ _ ⟫
    intLeCong (binComp intAdd σ _ _ ⟫ binCong intAdd eq1 eq3) (binComp intAdd σ _ _ ⟫ binCong intAdd eq2 eq3)
  entailsTrans h (entailsCong eqPrem eqCon (entailsSubst σ intAddLeLUniv))

def intAddLeMonoR {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℤₜ) {b c : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (b ≤ᵢ c)) : θ ⊢ₜ ((a +ᵢ b) ≤ᵢ (a +ᵢ c)) :=
  predCong (intLeCong (intAddComm_cong b a) (intAddComm_cong c a))
    (intAddLeMonoL h a)

def intAddLeMono {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℤₜ}
    (h₁ : θ ⊢ₜ (a ≤ᵢ b)) (h₂ : θ ⊢ₜ (c ≤ᵢ d)) : θ ⊢ₜ ((a +ᵢ c) ≤ᵢ (b +ᵢ d)) :=
  intLeTrans (intAddLeMonoL h₁ c) (intAddLeMonoR b h₂)

private def intAddLtLUniv :
    (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) <ᵢ (Mor.snd ∘ Mor.fst))) ⊢ₜ
    (((Mor.fst ∘ Mor.fst) +ᵢ Mor.snd) <ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m₃ := (intProj ×ₘ intProj) ×ₘ intProj
  let x : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.fst ∘ Mor.fst
  let y : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd ∘ Mor.fst
  let z : ((intRaw ×ₜ intRaw) ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let a₃ := Mor.fst ∘ z; let b₃ := Mor.snd ∘ z
  let eqPrem : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) <ᵢ (Mor.snd ∘ Mor.fst))) ∘ m₃) ≅
      ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) :=
    intLtSubst m₃ _ _ ⟫ intLtCong intProj3₁ intProj3₂ ⟫ intLtPair_cong a₁ b₁ a₂ b₂
  let eqCon : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) +ᵢ Mor.snd) <ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) ∘ m₃) ≅
      (((a₁ +ₙ a₃) +ₙ (b₂ +ₙ b₃)) <ₙ ((a₂ +ₙ a₃) +ₙ (b₁ +ₙ b₃))) :=
    intLtSubst m₃ _ _ ⟫
    intLtCong (binComp intAdd m₃ _ _ ⟫ binCong intAdd intProj3₁ intProj3₃ ⟫ intAddPair_cong a₁ b₁ a₃ b₃)
      (binComp intAdd m₃ _ _ ⟫ binCong intAdd intProj3₂ intProj3₃ ⟫ intAddPair_cong a₂ b₂ a₃ b₃) ⟫
    intLtPair_cong (a₁ +ₙ a₃) (b₁ +ₙ b₃) (a₂ +ₙ a₃) (b₂ +ₙ b₃)
  let hRaw : ((a₁ +ₙ b₂) <ₙ (a₂ +ₙ b₁)) ⊢ₜ (((a₁ +ₙ a₃) +ₙ (b₂ +ₙ b₃)) <ₙ ((a₂ +ₙ a₃) +ₙ (b₁ +ₙ b₃))) :=
    eqTrans
      (entailsOfValid _ (eqOfProof (binCong monus
        (Proof.compCongR Mor.suc (natPoly4 a₁ b₂ a₃ b₃
          (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))))
        (natPoly4 a₂ b₁ a₃ b₃ (.add (.add (.atom 0) (.atom 2)) (.add (.atom 1) (.atom 3)))
          (.add (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3)))))))
      (natAddLtMonoL (entailsRefl _) (natLeRefl _ (a₃ +ₙ b₃)))
  let hImp : Valid (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) <ᵢ (Mor.snd ∘ Mor.fst)) ⇒ₜ
      (((Mor.fst ∘ Mor.fst) +ᵢ Mor.snd) <ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd))) :=
    quotInd3 intEquiv intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m₃ _ _ ⟫ impCong eqPrem eqCon)) (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intAddLtMonoL {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a <ᵢ b)) (c : Γ ⟶ ℤₜ) : θ ⊢ₜ ((a +ᵢ c) <ᵢ (b +ᵢ c)) :=
  let σ := Mor.pair (Mor.pair a b) c
  let eq1 : ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ a :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair1 a b
  let eq2 : ((Mor.snd ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ∘ σ) ≅ b :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.pair2 a b
  let eq3 : (Mor.snd ∘ σ) ≅ c := Protop.Proof.pair2 (Mor.pair a b) c
  let eqPrem : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) <ᵢ (Mor.snd ∘ Mor.fst))) ∘ σ) ≅ (a <ᵢ b) :=
    intLtSubst σ _ _ ⟫ intLtCong eq1 eq2
  let eqCon : ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) +ᵢ Mor.snd) <ᵢ ((Mor.snd ∘ Mor.fst) +ᵢ Mor.snd)) ∘ σ) ≅
      ((a +ᵢ c) <ᵢ (b +ᵢ c)) :=
    intLtSubst σ _ _ ⟫
    intLtCong (binComp intAdd σ _ _ ⟫ binCong intAdd eq1 eq3) (binComp intAdd σ _ _ ⟫ binCong intAdd eq2 eq3)
  entailsTrans h (entailsCong eqPrem eqCon (entailsSubst σ intAddLtLUniv))

def intAddLtMonoR {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℤₜ) {b c : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (b <ᵢ c)) : θ ⊢ₜ ((a +ᵢ b) <ᵢ (a +ᵢ c)) :=
  predCong (intLtCong (intAddComm_cong b a) (intAddComm_cong c a))
    (intAddLtMonoL h a)

def intAddLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ ((a +ᵢ c) ≤ᵢ (b +ᵢ c))) : θ ⊢ₜ (a ≤ᵢ b) :=
  let hSub := intAddLeMonoL h (intNegT c)
  let pa : ((a +ᵢ c) -ᵢ c) ≅ a :=
    intPoly2 a c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let pb : ((b +ᵢ c) -ᵢ c) ≅ b :=
    intPoly2 b c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  predCong (intLeCong pa pb) hSub

def intAddLeCancelL {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ ((a +ᵢ b) ≤ᵢ (a +ᵢ c))) : θ ⊢ₜ (b ≤ᵢ c) :=
  intAddLeCancelR (predCong (intLeCong (intAddComm_cong a b) (intAddComm_cong a c)) h)

def intAddCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ ((a +ᵢ c) =ₜ (b +ᵢ c))) : θ ⊢ₜ (a =ₜ b) :=
  let pa : a ≅ ((a +ᵢ c) -ᵢ c) :=
    intPoly2 a c (.atom 0) (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) rfl
  let pb : ((b +ᵢ c) -ᵢ c) ≅ b :=
    intPoly2 b c (.sub (.add (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  eqTrans (entailsOfValid θ (eqOfProof pa))
    (eqTrans (eqBinCong intAdd h (eqReflEntails θ (intNegT c)))
      (entailsOfValid θ (eqOfProof pb)))

def intSubNonnegIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a ≤ᵢ b) ⇔ₜ (intZeroT ≤ᵢ (b -ᵢ a))) :=
  let pz : (intZeroT (Γ := Γ)) ≅ (a -ᵢ a) := intPoly1 a .zero (.sub (.atom 0) (.atom 0)) rfl
  let pzz : ((intZeroT (Γ := Γ)) +ᵢ a) ≅ a := intPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl
  let pba : ((b -ᵢ a) +ᵢ a) ≅ b := intPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let hFwd : (a ≤ᵢ b) ⊢ₜ (intZeroT ≤ᵢ (b -ᵢ a)) :=
    predCong (intLeCong (Protop.Proof.sym pz) (Protop.Proof.refl (b -ᵢ a)))
      (intAddLeMonoL (entailsRefl (a ≤ᵢ b)) (intNegT a))
  let hBwd : (intZeroT ≤ᵢ (b -ᵢ a)) ⊢ₜ (a ≤ᵢ b) :=
    predCong (intLeCong pzz pba) (intAddLeMonoL (entailsRefl (intZeroT ≤ᵢ (b -ᵢ a))) a)
  iffIntroValid hFwd hBwd

def intSubPosIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a <ᵢ b) ⇔ₜ (intZeroT <ᵢ (b -ᵢ a))) :=
  let pz : (intZeroT (Γ := Γ)) ≅ (a -ᵢ a) := intPoly1 a .zero (.sub (.atom 0) (.atom 0)) rfl
  let pzz : ((intZeroT (Γ := Γ)) +ᵢ a) ≅ a := intPoly1 a (.add .zero (.atom 0)) (.atom 0) rfl
  let pba : ((b -ᵢ a) +ᵢ a) ≅ b := intPoly2 b a (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl
  let hFwd : (a <ᵢ b) ⊢ₜ (intZeroT <ᵢ (b -ᵢ a)) :=
    predCong (intLtCong (Protop.Proof.sym pz) (Protop.Proof.refl (b -ᵢ a)))
      (intAddLtMonoL (entailsRefl (a <ᵢ b)) (intNegT a))
  let hBwd : (intZeroT <ᵢ (b -ᵢ a)) ⊢ₜ (a <ᵢ b) :=
    predCong (intLtCong pzz pba) (intAddLtMonoL (entailsRefl (intZeroT <ᵢ (b -ᵢ a))) a)
  iffIntroValid hFwd hBwd

def intNegLeIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a ≤ᵢ b) ⇔ₜ (intNegT b ≤ᵢ intNegT a)) :=
  let pf1 : (a +ᵢ (intNegT a -ᵢ b)) ≅ intNegT b :=
    intPoly2 a b (.add (.atom 0) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 1)) rfl
  let pf2 : (b +ᵢ (intNegT a -ᵢ b)) ≅ intNegT a :=
    intPoly2 a b (.add (.atom 1) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 0)) rfl
  let pb1 : (intNegT b +ᵢ (a +ᵢ b)) ≅ a :=
    intPoly2 a b (.add (.neg (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 0) rfl
  let pb2 : (intNegT a +ᵢ (a +ᵢ b)) ≅ b :=
    intPoly2 a b (.add (.neg (.atom 0)) (.add (.atom 0) (.atom 1))) (.atom 1) rfl
  let hFwd : (a ≤ᵢ b) ⊢ₜ (intNegT b ≤ᵢ intNegT a) :=
    predCong (intLeCong pf1 pf2) (intAddLeMonoL (entailsRefl (a ≤ᵢ b)) (intNegT a -ᵢ b))
  let hBwd : (intNegT b ≤ᵢ intNegT a) ⊢ₜ (a ≤ᵢ b) :=
    predCong (intLeCong pb1 pb2) (intAddLeMonoL (entailsRefl (intNegT b ≤ᵢ intNegT a)) (a +ᵢ b))
  iffIntroValid hFwd hBwd

def intNegLtIff {Γ : Ob} (a b : Γ ⟶ ℤₜ) :
    Valid ((a <ᵢ b) ⇔ₜ (intNegT b <ᵢ intNegT a)) :=
  let pf1 : (a +ᵢ (intNegT a -ᵢ b)) ≅ intNegT b :=
    intPoly2 a b (.add (.atom 0) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 1)) rfl
  let pf2 : (b +ᵢ (intNegT a -ᵢ b)) ≅ intNegT a :=
    intPoly2 a b (.add (.atom 1) (.sub (.neg (.atom 0)) (.atom 1))) (.neg (.atom 0)) rfl
  let pb1 : (intNegT b +ᵢ (a +ᵢ b)) ≅ a :=
    intPoly2 a b (.add (.neg (.atom 1)) (.add (.atom 0) (.atom 1))) (.atom 0) rfl
  let pb2 : (intNegT a +ᵢ (a +ᵢ b)) ≅ b :=
    intPoly2 a b (.add (.neg (.atom 0)) (.add (.atom 0) (.atom 1))) (.atom 1) rfl
  let hFwd : (a <ᵢ b) ⊢ₜ (intNegT b <ᵢ intNegT a) :=
    predCong (intLtCong pf1 pf2) (intAddLtMonoL (entailsRefl (a <ᵢ b)) (intNegT a -ᵢ b))
  let hBwd : (intNegT b <ᵢ intNegT a) ⊢ₜ (a <ᵢ b) :=
    predCong (intLtCong pb1 pb2) (intAddLtMonoL (entailsRefl (intNegT b <ᵢ intNegT a)) (a +ᵢ b))
  iffIntroValid hFwd hBwd

private def intMulNonnegUniv :
    ((intZeroT ≤ᵢ (Mor.fst (X := ℤₜ) (Y := ℤₜ))) ∧ₜ (intZeroT ≤ᵢ Mor.snd)) ⊢ₜ
    (intZeroT ≤ᵢ (Mor.fst *ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eqZ := intZeroPair_cong (Γ := intRaw ×ₜ intRaw)
  let eq1 : ((intZeroT ≤ᵢ Mor.fst) ∘ m) ≅ (b₁ ≤ₙ a₁) :=
    intLeSubst m _ _ ⟫ intLeCong (intZeroSubst m ⟫ eqZ) (Proof.fstProdMap intProj intProj ⟫ hP1) ⟫
    intLePair_cong natZeroT natZeroT a₁ b₁ ⟫
    natLeCong (addZeroL_cong b₁) (addZeroR_cong a₁)
  let eq2 : ((intZeroT ≤ᵢ Mor.snd) ∘ m) ≅ (b₂ ≤ₙ a₂) :=
    intLeSubst m _ _ ⟫ intLeCong (intZeroSubst m ⟫ eqZ) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
    intLePair_cong natZeroT natZeroT a₂ b₂ ⟫
    natLeCong (addZeroL_cong b₂) (addZeroR_cong a₂)
  let eqCon : ((intZeroT ≤ᵢ (Mor.fst *ᵢ Mor.snd)) ∘ m) ≅
      (((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) ≤ₙ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    intLeSubst m _ _ ⟫
    intLeCong (intZeroSubst m ⟫ eqZ)
      (binComp intMul m _ _ ⟫ binCong intMul (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
       intMulPair_cong a₁ b₁ a₂ b₂) ⟫
    intLePair_cong natZeroT natZeroT ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) ⟫
    natLeCong (addZeroL_cong _) (addZeroR_cong _)
  let ant := (b₁ ≤ₙ a₁) ∧ₜ (b₂ ≤ₙ a₂)
  let u₁ := a₁ -ₙ b₁; let u₂ := a₂ -ₙ b₂
  let hw₁ : ant ⊢ₜ ((b₁ +ₙ u₁) =ₜ a₁) := natLeAddWitness (andElim1 _ _)
  let hw₂ : ant ⊢ₜ ((b₂ +ₙ u₂) =ₜ a₂) := natLeAddWitness (andElim2 _ _)
  let hNatEq : ant ⊢ₜ ((((b₁ +ₙ u₁) *ₙ b₂) +ₙ (b₁ *ₙ (b₂ +ₙ u₂)) +ₙ (u₁ *ₙ u₂)) =ₜ
      (((b₁ +ₙ u₁) *ₙ (b₂ +ₙ u₂)) +ₙ (b₁ *ₙ b₂))) :=
    entailsOfValid ant (eqOfProof (natPoly4 b₁ u₁ b₂ u₂
      (.add (.add (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.add (.atom 2) (.atom 3)))) (.mul (.atom 1) (.atom 3)))
      (.add (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 2) (.atom 3))) (.mul (.atom 0) (.atom 2)))))
  let hSub : ant ⊢ₜ ((((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) +ₙ (u₁ *ₙ u₂)) =ₜ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    eqTrans (eqBinCong add (eqBinCong add (eqBinCong mul (eqSymm hw₁) (eqReflEntails ant b₂))
        (eqBinCong mul (eqReflEntails ant b₁) (eqSymm hw₂))) (eqReflEntails ant (u₁ *ₙ u₂)))
      (eqTrans hNatEq (eqBinCong add (eqBinCong mul hw₁ hw₂) (eqReflEntails ant (b₁ *ₙ b₂))))
  let hRaw : ant ⊢ₜ (((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) ≤ₙ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    natLeOfAdd _ _ (u₁ *ₙ u₂) hSub
  let hImp : Valid (((intZeroT ≤ᵢ (Mor.fst (X := ℤₜ) (Y := ℤₜ))) ∧ₜ (intZeroT ≤ᵢ Mor.snd)) ⇒ₜ
      (intZeroT ≤ᵢ (Mor.fst *ᵢ Mor.snd))) :=
    quotInd2 intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon))
        (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

private def intMulPosUniv :
    ((intZeroT <ᵢ (Mor.fst (X := ℤₜ) (Y := ℤₜ))) ∧ₜ (intZeroT <ᵢ Mor.snd)) ⊢ₜ
    (intZeroT <ᵢ (Mor.fst *ᵢ Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  let m := intProj ×ₘ intProj
  let x : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.fst; let y : (intRaw ×ₜ intRaw) ⟶ intRaw := Mor.snd
  let a₁ := Mor.fst ∘ x; let b₁ := Mor.snd ∘ x
  let a₂ := Mor.fst ∘ y; let b₂ := Mor.snd ∘ y
  let p₁ := intProj ∘ x; let p₂ := intProj ∘ y
  let hP1 : p₁ ≅ intPair a₁ b₁ := Proof.compCongL intProjIdPairCong x ⟫ intPairComp x Mor.fst Mor.snd
  let hP2 : p₂ ≅ intPair a₂ b₂ := Proof.compCongL intProjIdPairCong y ⟫ intPairComp y Mor.fst Mor.snd
  let eqZ := intZeroPair_cong (Γ := intRaw ×ₜ intRaw)
  let eq1 : ((intZeroT <ᵢ Mor.fst) ∘ m) ≅ (b₁ <ₙ a₁) :=
    intLtSubst m _ _ ⟫ intLtCong (intZeroSubst m ⟫ eqZ) (Proof.fstProdMap intProj intProj ⟫ hP1) ⟫
    intLtPair_cong natZeroT natZeroT a₁ b₁ ⟫
    natLtCong (addZeroL_cong b₁) (addZeroR_cong a₁)
  let eq2 : ((intZeroT <ᵢ Mor.snd) ∘ m) ≅ (b₂ <ₙ a₂) :=
    intLtSubst m _ _ ⟫ intLtCong (intZeroSubst m ⟫ eqZ) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
    intLtPair_cong natZeroT natZeroT a₂ b₂ ⟫
    natLtCong (addZeroL_cong b₂) (addZeroR_cong a₂)
  let eqCon : ((intZeroT <ᵢ (Mor.fst *ᵢ Mor.snd)) ∘ m) ≅
      (((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) <ₙ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    intLtSubst m _ _ ⟫
    intLtCong (intZeroSubst m ⟫ eqZ)
      (binComp intMul m _ _ ⟫ binCong intMul (Proof.fstProdMap intProj intProj ⟫ hP1) (Proof.sndProdMap intProj intProj ⟫ hP2) ⟫
       intMulPair_cong a₁ b₁ a₂ b₂) ⟫
    intLtPair_cong natZeroT natZeroT ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂)) ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) ⟫
    natLtCong (addZeroL_cong _) (addZeroR_cong _)
  let ant := (b₁ <ₙ a₁) ∧ₜ (b₂ <ₙ a₂)
  let u₁ := a₁ -ₙ natSucT b₁; let u₂ := a₂ -ₙ natSucT b₂
  let hw₁ : ant ⊢ₜ ((natSucT b₁ +ₙ u₁) =ₜ a₁) := natLeAddWitness (andElim1 _ _)
  let hw₂ : ant ⊢ₜ ((natSucT b₂ +ₙ u₂) =ₜ a₂) := natLeAddWitness (andElim2 _ _)
  let wit := (u₁ *ₙ u₂) +ₙ (u₁ +ₙ u₂)
  let hNatEq : ant ⊢ₜ ((natSucT (((natSucT b₁ +ₙ u₁) *ₙ b₂) +ₙ (b₁ *ₙ (natSucT b₂ +ₙ u₂))) +ₙ wit) =ₜ
      (((natSucT b₁ +ₙ u₁) *ₙ (natSucT b₂ +ₙ u₂)) +ₙ (b₁ *ₙ b₂))) :=
    entailsOfValid ant (eqOfProof (natPoly4 b₁ u₁ b₂ u₂
      (.add (.suc (.add (.mul (.add (.suc (.atom 0)) (.atom 1)) (.atom 2))
                         (.mul (.atom 0) (.add (.suc (.atom 2)) (.atom 3)))))
            (.add (.mul (.atom 1) (.atom 3)) (.add (.atom 1) (.atom 3))))
      (.add (.mul (.add (.suc (.atom 0)) (.atom 1)) (.add (.suc (.atom 2)) (.atom 3))) (.mul (.atom 0) (.atom 2)))))
  let hSub : ant ⊢ₜ ((natSucT ((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) +ₙ wit) =ₜ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    eqTrans (eqBinCong add (eqCong Mor.suc (eqBinCong add (eqBinCong mul (eqSymm hw₁) (eqReflEntails ant b₂))
        (eqBinCong mul (eqReflEntails ant b₁) (eqSymm hw₂)))) (eqReflEntails ant wit))
      (eqTrans hNatEq (eqBinCong add (eqBinCong mul hw₁ hw₂) (eqReflEntails ant (b₁ *ₙ b₂))))
  let hRaw : ant ⊢ₜ (((a₁ *ₙ b₂) +ₙ (b₁ *ₙ a₂)) <ₙ ((a₁ *ₙ a₂) +ₙ (b₁ *ₙ b₂))) :=
    natLeOfAdd _ _ wit hSub
  let hImp : Valid (((intZeroT <ᵢ (Mor.fst (X := ℤₜ) (Y := ℤₜ))) ∧ₜ (intZeroT <ᵢ Mor.snd)) ⇒ₜ
      (intZeroT <ᵢ (Mor.fst *ᵢ Mor.snd))) :=
    quotInd2 intEquiv intEquiv _
      (validCong (Protop.Proof.sym (impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon))
        (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intMulNonneg {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (ha : θ ⊢ₜ (intZeroT ≤ᵢ a)) (hb : θ ⊢ₜ (intZeroT ≤ᵢ b)) :
    θ ⊢ₜ (intZeroT ≤ᵢ (a *ᵢ b)) :=
  let p := Mor.pair a b
  let eq1 := intLeSubst p intZeroT Mor.fst ⟫ intLeCong (intZeroSubst p) (Protop.Proof.pair1 a b)
  let eq2 := intLeSubst p intZeroT Mor.snd ⟫ intLeCong (intZeroSubst p) (Protop.Proof.pair2 a b)
  let eqCon := intLeSubst p intZeroT (Mor.fst *ᵢ Mor.snd) ⟫
    intLeCong (intZeroSubst p) (binComp intMul p Mor.fst Mor.snd ⟫ binCong intMul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans (andIntro ha hb)
    (entailsCong (andSubst p _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst p intMulNonnegUniv))

def intMulPos {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (ha : θ ⊢ₜ (intZeroT <ᵢ a)) (hb : θ ⊢ₜ (intZeroT <ᵢ b)) :
    θ ⊢ₜ (intZeroT <ᵢ (a *ᵢ b)) :=
  let p := Mor.pair a b
  let eq1 := intLtSubst p intZeroT Mor.fst ⟫ intLtCong (intZeroSubst p) (Protop.Proof.pair1 a b)
  let eq2 := intLtSubst p intZeroT Mor.snd ⟫ intLtCong (intZeroSubst p) (Protop.Proof.pair2 a b)
  let eqCon := intLtSubst p intZeroT (Mor.fst *ᵢ Mor.snd) ⟫
    intLtCong (intZeroSubst p) (binComp intMul p Mor.fst Mor.snd ⟫ binCong intMul (Protop.Proof.pair1 a b) (Protop.Proof.pair2 a b))
  entailsTrans (andIntro ha hb)
    (entailsCong (andSubst p _ _ ⟫ andCong eq1 eq2) eqCon (entailsSubst p intMulPosUniv))

private def zProj3_1 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.fst ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ a :=
  Protop.Proof.ass Mor.fst Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.fst (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair1 a b

private def zProj3_2 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    ((Mor.snd ∘ Mor.fst) ∘ Mor.pair (Mor.pair a b) c) ≅ b :=
  Protop.Proof.ass Mor.snd Mor.fst (Mor.pair (Mor.pair a b) c) ⟫
  Proof.compCongR Mor.snd (Protop.Proof.pair1 (Mor.pair a b) c) ⟫
  Protop.Proof.pair2 a b

private def zProj3_3 {Γ A B C : Ob} (a : Γ ⟶ A) (b : Γ ⟶ B) (c : Γ ⟶ C) :
    (Mor.snd ∘ Mor.pair (Mor.pair a b) c) ≅ c :=
  Protop.Proof.pair2 (Mor.pair a b) c

private def intMulLeMonoRUniv :
    Valid ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst)) ∧ₜ (intZeroT ≤ᵢ Mor.snd)) ⇒ₜ
      (((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ
  let a3 : ctx ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b3 : ctx ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let c3 : ctx ⟶ ℤₜ := Mor.snd
  let hDiff := iffValidFwd (intSubNonnegIff a3 b3) (andElim1 _ _)
  let hProd := intMulNonneg hDiff (andElim2 _ _)
  let pDist : ((b3 -ᵢ a3) *ᵢ c3) ≅ ((b3 *ᵢ c3) -ᵢ (a3 *ᵢ c3)) :=
    intPoly3 a3 b3 c3 (.mul (.sub (.atom 1) (.atom 0)) (.atom 2))
      (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2))) rfl
  let hEq := predCong (intLeCong (Protop.Proof.refl intZeroT) pDist) hProd
  impIntroValid (iffValidBwd (intSubNonnegIff (a3 *ᵢ c3) (b3 *ᵢ c3)) hEq))
  (by dsimp only; exact impIntroValid_extEq _)

def intMulLeMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hab : θ ⊢ₜ (a ≤ᵢ b)) (hc : θ ⊢ₜ (intZeroT ≤ᵢ c)) :
    θ ⊢ₜ ((a *ᵢ c) ≤ᵢ (b *ᵢ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := zProj3_1 a b c; let pb := zProj3_2 a b c; let pc := zProj3_3 a b c
  let eq1 := intLeSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ intLeCong pa pb
  let eq2 := intLeSubst m intZeroT Mor.snd ⟫ intLeCong (intZeroSubst m) pc
  let eqCon :=
    intLeSubst m ((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd) ⟫
    intLeCong
      (binComp intMul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong intMul pa pc)
      (binComp intMul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong intMul pb pc)
  let subEq := impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon
  impElim (entailsOfValid θ (validCong subEq (validSubst m intMulLeMonoRUniv))) (andIntro hab hc)

private def intMulLtMonoRUniv :
    Valid ((((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) <ᵢ (Mor.snd ∘ Mor.fst)) ∧ₜ (intZeroT <ᵢ Mor.snd)) ⇒ₜ
      (((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) <ᵢ ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ
  let a3 : ctx ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b3 : ctx ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let c3 : ctx ⟶ ℤₜ := Mor.snd
  let hDiff := iffValidFwd (intSubPosIff a3 b3) (andElim1 _ _)
  let hProd := intMulPos hDiff (andElim2 _ _)
  let pDist : ((b3 -ᵢ a3) *ᵢ c3) ≅ ((b3 *ᵢ c3) -ᵢ (a3 *ᵢ c3)) :=
    intPoly3 a3 b3 c3 (.mul (.sub (.atom 1) (.atom 0)) (.atom 2))
      (.sub (.mul (.atom 1) (.atom 2)) (.mul (.atom 0) (.atom 2))) rfl
  let hEq := predCong (intLtCong (Protop.Proof.refl intZeroT) pDist) hProd
  impIntroValid (iffValidBwd (intSubPosIff (a3 *ᵢ c3) (b3 *ᵢ c3)) hEq))
  (by dsimp only; exact impIntroValid_extEq _)

def intMulLtMonoR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hab : θ ⊢ₜ (a <ᵢ b)) (hc : θ ⊢ₜ (intZeroT <ᵢ c)) :
    θ ⊢ₜ ((a *ᵢ c) <ᵢ (b *ᵢ c)) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := zProj3_1 a b c; let pb := zProj3_2 a b c; let pc := zProj3_3 a b c
  let eq1 := intLtSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ intLtCong pa pb
  let eq2 := intLtSubst m intZeroT Mor.snd ⟫ intLtCong (intZeroSubst m) pc
  let eqCon :=
    intLtSubst m ((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd) ⟫
    intLtCong
      (binComp intMul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong intMul pa pc)
      (binComp intMul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong intMul pb pc)
  let subEq := impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon
  impElim (entailsOfValid θ (validCong subEq (validSubst m intMulLtMonoRUniv))) (andIntro hab hc)

private def intMulLeCancelRUniv :
    Valid (((intZeroT <ᵢ Mor.snd) ∧ₜ (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) *ᵢ Mor.snd) ≤ᵢ ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) ≤ᵢ (Mor.snd ∘ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ
  let a3 : ctx ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b3 : ctx ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let c3 : ctx ⟶ ℤₜ := Mor.snd
  let θ := (intZeroT <ᵢ c3) ∧ₜ ((a3 *ᵢ c3) ≤ᵢ (b3 *ᵢ c3))
  let hc : θ ⊢ₜ (intZeroT <ᵢ c3) := andElim1 _ _
  let h : θ ⊢ₜ ((a3 *ᵢ c3) ≤ᵢ (b3 *ᵢ c3)) := andElim2 _ _
  let hRes : θ ⊢ₜ (a3 ≤ᵢ b3) :=
    orElimCtx (entailsOfValid θ (intLeDecidable a3 b3)) (andElim2 _ _)
      (let ant := θ ∧ₜ (¬ₜ (a3 ≤ᵢ b3))
       let hbLt : ant ⊢ₜ (b3 <ᵢ a3) := intNotLeToLt (andElim2 _ _)
       let hMulLt : ant ⊢ₜ ((b3 *ᵢ c3) <ᵢ (a3 *ᵢ c3)) := intMulLtMonoR hbLt (entailsTrans (andElim1 _ _) hc)
       ffElimCtx (intLtIrrefl (intLtOfLeOfLt (entailsTrans (andElim1 _ _) h) hMulLt)) (a3 ≤ᵢ b3))
  impIntroValid hRes)
  (by dsimp only; exact impIntroValid_extEq _)

def intMulLeCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hc : θ ⊢ₜ (intZeroT <ᵢ c)) (h : θ ⊢ₜ ((a *ᵢ c) ≤ᵢ (b *ᵢ c))) :
    θ ⊢ₜ (a ≤ᵢ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := zProj3_1 a b c; let pb := zProj3_2 a b c; let pc := zProj3_3 a b c
  let eq1 := intLtSubst m intZeroT Mor.snd ⟫ intLtCong (intZeroSubst m) pc
  let eq2 :=
    intLeSubst m ((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd) ⟫
    intLeCong
      (binComp intMul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong intMul pa pc)
      (binComp intMul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong intMul pb pc)
  let eqCon := intLeSubst m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ intLeCong pa pb
  let subEq := impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon
  impElim (entailsOfValid θ (validCong subEq (validSubst m intMulLeCancelRUniv))) (andIntro hc h)

private def intMulCancelRUniv :
    Valid (((intZeroT <ᵢ Mor.snd) ∧ₜ (((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) *ᵢ Mor.snd) =ₜ ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd))) ⇒ₜ
      ((Mor.fst ∘ Mor.fst : (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ ⟶ ℤₜ) =ₜ (Mor.snd ∘ Mor.fst))) := Protop.Proof.delayFalse (fun () =>
  let ctx := (ℤₜ ×ₜ ℤₜ) ×ₜ ℤₜ
  let a3 : ctx ⟶ ℤₜ := Mor.fst ∘ Mor.fst
  let b3 : ctx ⟶ ℤₜ := Mor.snd ∘ Mor.fst
  let c3 : ctx ⟶ ℤₜ := Mor.snd
  let θ := (intZeroT <ᵢ c3) ∧ₜ ((a3 *ᵢ c3) =ₜ (b3 *ᵢ c3))
  let hc : θ ⊢ₜ (intZeroT <ᵢ c3) := andElim1 _ _
  let h : θ ⊢ₜ ((a3 *ᵢ c3) =ₜ (b3 *ᵢ c3)) := andElim2 _ _
  let h1 : θ ⊢ₜ ((a3 *ᵢ c3) ≤ᵢ (b3 *ᵢ c3)) :=
    predEqCongL intLeOp (eqSymm h) (b3 *ᵢ c3) (intLeRefl θ (b3 *ᵢ c3))
  let h2 : θ ⊢ₜ ((b3 *ᵢ c3) ≤ᵢ (a3 *ᵢ c3)) :=
    predEqCongL intLeOp h (a3 *ᵢ c3) (intLeRefl θ (a3 *ᵢ c3))
  impIntroValid (intLeAntisym (intMulLeCancelR hc h1) (intMulLeCancelR hc h2)))
  (by dsimp only; exact impIntroValid_extEq _)

def intMulCancelR {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hc : θ ⊢ₜ (intZeroT <ᵢ c)) (h : θ ⊢ₜ ((a *ᵢ c) =ₜ (b *ᵢ c))) :
    θ ⊢ₜ (a =ₜ b) :=
  let m := Mor.pair (Mor.pair a b) c
  let pa := zProj3_1 a b c; let pb := zProj3_2 a b c; let pc := zProj3_3 a b c
  let eq1 := intLtSubst m intZeroT Mor.snd ⟫ intLtCong (intZeroSubst m) pc
  let eq2 :=
    eqSubstMap m ((Mor.fst ∘ Mor.fst) *ᵢ Mor.snd) ((Mor.snd ∘ Mor.fst) *ᵢ Mor.snd) ⟫
    eqCongTerm
      (binComp intMul m (Mor.fst ∘ Mor.fst) Mor.snd ⟫ binCong intMul pa pc)
      (binComp intMul m (Mor.snd ∘ Mor.fst) Mor.snd ⟫ binCong intMul pb pc)
  let eqCon := eqSubstMap m (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) ⟫ eqCongTerm pa pb
  let subEq := impSubst m _ _ ⟫ impCong (andSubst m _ _ ⟫ andCong eq1 eq2) eqCon
  impElim (entailsOfValid θ (validCong subEq (validSubst m intMulCancelRUniv))) (andIntro hc h)

def intMulCancelNeZero {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    (hc : θ ⊢ₜ (¬ₜ (c =ₜ intZeroT))) (h : θ ⊢ₜ ((a *ᵢ c) =ₜ (b *ᵢ c))) :
    θ ⊢ₜ (a =ₜ b) :=
  orElimCtx (entailsOfValid θ (intTrichotomy intZeroT c))
    (intMulCancelR (andElim2 _ _) (entailsTrans (andElim1 _ _) h))
    (orElimCtx (andElim2 θ _)
      (ffElimCtx (notElim (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) hc))
        (eqSymm (andElim2 _ _)) ff) (a =ₜ b))
      (let ant := (θ ∧ₜ ((intZeroT =ₜ c) ∨ₜ (c <ᵢ intZeroT))) ∧ₜ (c <ᵢ intZeroT)
       let hNegPos : ant ⊢ₜ (intZeroT <ᵢ intNegT c) :=
         predCong (intLtCong (intNegZero_cong) (Protop.Proof.refl (intNegT c)))
           (iffValidFwd (intNegLtIff c intZeroT) (andElim2 _ _))
       let hMulNeg : ant ⊢ₜ ((a *ᵢ intNegT c) =ₜ (b *ᵢ intNegT c)) :=
         eqTrans (entailsOfValid ant (eqOfProof (intMulNegR_cong a c)))
           (eqTrans (eqCong intNeg (entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) h)))
             (entailsOfValid ant (eqOfProof (Protop.Proof.sym (intMulNegR_cong b c)))))
       intMulCancelR hNegPos hMulNeg))

def intOfNatAdd_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (intOfNat m +ᵢ intOfNat n) ≅ intOfNat (m +ₙ n) :=
  binCong intAdd (intOfNatPair_cong m) (intOfNatPair_cong n) ⟫
  intAddPair_cong m natZeroT n natZeroT ⟫
  Proof.compCongR intProj (Protop.Proof.pairCong (Protop.Proof.refl (m +ₙ n)) (addZeroL_cong natZeroT)) ⟫
  Protop.Proof.sym (intOfNatPair_cong (m +ₙ n))

private def intOfNatMulUniv :
    (intOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵢ intOfNat Mor.snd) ≅
    intOfNat (Mor.fst *ₙ Mor.snd) :=
  Protop.Proof.delayFalse (fun () =>
    let a : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.fst
    let b : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
    binCong intMul (intOfNatPair_cong a) (intOfNatPair_cong b) ⟫
    intMulPair_cong a natZeroT b natZeroT ⟫
    Proof.compCongR intProj (Protop.Proof.pairCong
      (binCong add (Protop.Proof.refl (a *ₙ b)) (mulZeroL_cong natZeroT) ⟫ addZeroR_cong (a *ₙ b))
      (binCong add (mulZeroR_cong a) (mulZeroL_cong b) ⟫ addZeroL_cong natZeroT)) ⟫
    Protop.Proof.sym (intOfNatPair_cong (a *ₙ b)))
    (by
      dsimp only
      exact Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (intMulPair_cong_extEq _ _ _ _)))

private theorem intOfNatMulUniv_isPure : intOfNatMulUniv.isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intMul_isPure; have _ := intProj_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intMulPair_cong_isPure
  prove_pure

def intOfNatMul_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (intOfNat m *ᵢ intOfNat n) ≅ intOfNat (m *ₙ n) :=
  let σ : Γ ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair m n
  let eqL : (intOfNat m *ᵢ intOfNat n) ≅
      ((intOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat)) *ᵢ intOfNat Mor.snd) ∘ σ) :=
    Protop.Proof.sym
      (binComp intMul σ (intOfNat (Mor.fst (X := Ob.nat) (Y := Ob.nat))) (intOfNat Mor.snd) ⟫
       binCong intMul
         (intOfNatSubst σ Mor.fst ⟫ Proof.compCongR intOfNatMor (Protop.Proof.pair1 m n))
         (intOfNatSubst σ Mor.snd ⟫ Proof.compCongR intOfNatMor (Protop.Proof.pair2 m n)))
  let eqR : (intOfNat (Mor.fst *ₙ Mor.snd) ∘ σ) ≅ intOfNat (m *ₙ n) :=
    intOfNatSubst σ (Mor.fst *ₙ Mor.snd) ⟫
    Proof.compCongR intOfNatMor
      (binComp mul σ Mor.fst Mor.snd ⟫ binCong mul (Protop.Proof.pair1 m n) (Protop.Proof.pair2 m n))
  eqL ⟫ Proof.compCongL intOfNatMulUniv σ ⟫ eqR

def intOfNatLeIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((intOfNat m ≤ᵢ intOfNat n) ⇔ₜ (m ≤ₙ n)) :=
  let eq := intLeCong (intOfNatPair_cong m) (intOfNatPair_cong n) ⟫
    intLePair_cong m natZeroT n natZeroT ⟫
    natLeCong (addZeroR_cong m) (addZeroR_cong n)
  iffIntroValid (entailsCong (Protop.Proof.refl _) eq (entailsRefl _))
    (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq) (entailsRefl _))

def intOfNatLtIff {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    Valid ((intOfNat m <ᵢ intOfNat n) ⇔ₜ (m <ₙ n)) :=
  let eq := intLtCong (intOfNatPair_cong m) (intOfNatPair_cong n) ⟫
    intLtPair_cong m natZeroT n natZeroT ⟫
    natLtCong (addZeroR_cong m) (addZeroR_cong n)
  iffIntroValid (entailsCong (Protop.Proof.refl _) eq (entailsRefl _))
    (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eq) (entailsRefl _))

def intOfNatInj {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (intOfNat m =ₜ intOfNat n)) : θ ⊢ₜ (m =ₜ n) :=
  let hPair : θ ⊢ₜ (intPair m natZeroT =ₜ intPair n natZeroT) :=
    eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (intOfNatPair_cong m))))
      (eqTrans h (entailsOfValid θ (eqOfProof (intOfNatPair_cong n))))
  let hSum := intRelOfPairEq hPair
  eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym (addZeroR_cong m))))
    (eqTrans hSum (entailsOfValid θ (eqOfProof (addZeroR_cong n))))

def intOfNatNonneg {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (intZeroT ≤ᵢ intOfNat n) :=
  predCong (intLeCong (Protop.Proof.sym (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ))) (Protop.Proof.refl _))
    (iffValidBwd (intOfNatLeIff natZeroT n) (natZeroLe θ n))

private def intOfNatPosOfPosUniv :
    (natZeroT (Γ := Ob.nat) <ₙ Mor.id) ⊢ₜ (intZeroT <ᵢ intOfNat Mor.id) := Protop.Proof.delayFalse (fun () =>
  predCong (intLtCong (Protop.Proof.sym (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Ob.nat))) (Protop.Proof.refl _))
    (iffValidBwd (intOfNatLtIff natZeroT (Mor.id (X := Ob.nat))) (entailsRefl (natZeroT (Γ := Ob.nat) <ₙ Mor.id))))
  (by exact predCong_extEq _ _ (iffValidBwd_extEq _ _))

def intOfNatPosOfPos {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natZeroT <ₙ n)) : θ ⊢ₜ (intZeroT <ᵢ intOfNat n) :=
  let eqAnt : ((natZeroT (Γ := Ob.nat) <ₙ Mor.id) ∘ n) ≅ (natZeroT <ₙ n) :=
    natLtSubst n natZeroT (Mor.id (X := Ob.nat)) ⟫ natLtCong (natZeroSubst n) (Protop.Proof.leftId n)
  let eqCon : ((intZeroT (Γ := Ob.nat) <ᵢ intOfNat (Mor.id (X := Ob.nat))) ∘ n) ≅ (intZeroT <ᵢ intOfNat n) :=
    intLtSubst n intZeroT (intOfNat Mor.id) ⟫
    intLtCong (intZeroSubst n) (intOfNatSubst n (Mor.id (X := Ob.nat)) ⟫ Proof.compCongR intOfNatMor (Protop.Proof.leftId n))
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst n intOfNatPosOfPosUniv))

private def intPosGapDecompUniv :
    Valid ((Mor.id (X := ℤₜ)) =ₜ (intOfNat intPosGap -ᵢ intOfNat intNegGap)) := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst; let b : intRaw ⟶ Ob.nat := Mor.snd
  let eqSub : (((Mor.id (X := ℤₜ)) =ₜ (intOfNat intPosGap -ᵢ intOfNat intNegGap)) ∘ intProj) ≅
      (intPair a b =ₜ (intOfNat (a -ₙ b) -ᵢ intOfNat (b -ₙ a))) :=
    eqSubstMap intProj _ _ ⟫
    eqCongTerm (Protop.Proof.leftId intProj ⟫ intProjIdPairCong)
      (binComp intAdd intProj _ _ ⟫
       binCong intAdd
         (intOfNatSubst intProj intPosGap ⟫
          Proof.compCongR intOfNatMor (Proof.compCongR intPosGap intProjIdPairCong ⟫ intPosGapPair_cong a b))
         (Protop.Proof.ass intNeg (intOfNatMor ∘ intNegGap) intProj ⟫
          Proof.compCongR intNeg (intOfNatSubst intProj intNegGap ⟫
            Proof.compCongR intOfNatMor (Proof.compCongR intNegGap intProjIdPairCong ⟫ intNegGapPair_cong a b))))
  let hNat : Valid (intPair a b =ₜ (intOfNat (a -ₙ b) -ᵢ intOfNat (b -ₙ a))) :=
    let rhsEq : (intOfNat (a -ₙ b) -ᵢ intOfNat (b -ₙ a)) ≅ intPair (a -ₙ b) (b -ₙ a) :=
      binCong intAdd (intOfNatPair_cong (a -ₙ b))
        (Proof.compCongR intNeg (intOfNatPair_cong (b -ₙ a)) ⟫ intNegPair_cong (b -ₙ a) natZeroT) ⟫
      intAddPair_cong (a -ₙ b) natZeroT natZeroT (b -ₙ a) ⟫
      Proof.compCongR intProj (Protop.Proof.pairCong (addZeroR_cong (a -ₙ b)) (addZeroL_cong (b -ₙ a)))
    let hPairEq : Valid (intPair a b =ₜ intPair (a -ₙ b) (b -ₙ a)) :=
      orElimValid (natLeDecidable b a)
        (let C1 := b ≤ₙ a
         let hNegZ : C1 ⊢ₜ ((b -ₙ a) =ₜ natZeroT) := entailsRefl C1
         let hw : C1 ⊢ₜ ((b +ₙ (a -ₙ b)) =ₜ a) := natLeAddWitness (entailsRefl C1)
         intPairSound (eqTrans (eqBinCong add (eqReflEntails C1 a) hNegZ)
           (eqTrans (entailsOfValid C1 (eqOfProof (addZeroR_cong a)))
             (eqTrans (eqSymm hw) (entailsOfValid C1 (eqOfProof (addComm_cong b (a -ₙ b))))))))
        (let C2 := ¬ₜ (b ≤ₙ a)
         let haLtB : C2 ⊢ₜ (a <ₙ b) := natNotLeToLt (entailsRefl C2)
         let haLeB : C2 ⊢ₜ (a ≤ₙ b) := natLeOfLt haLtB
         let hPosZ : C2 ⊢ₜ ((a -ₙ b) =ₜ natZeroT) := haLeB
         let hw : C2 ⊢ₜ ((a +ₙ (b -ₙ a)) =ₜ b) := natLeAddWitness haLeB
         intPairSound (eqTrans hw (eqTrans (entailsOfValid C2 (eqOfProof (Protop.Proof.sym (addZeroL_cong b))))
           (eqBinCong add (eqSymm hPosZ) (eqReflEntails C2 b)))))
    validCong (eqCongTerm (Protop.Proof.refl _) (Protop.Proof.sym rhsEq)) hPairEq
  quotInd intEquiv _ (validCong (Protop.Proof.sym eqSub) hNat))
  (by dsimp only; exact quotInd_extEq _ _ _)

private def intNonnegToNatUniv :
    (intZeroT ≤ᵢ Mor.id) ⊢ₜ ((intOfNat intPosGap =ₜ (Mor.id (X := ℤₜ))) ∧ₜ (intNegGap =ₜ natZeroT)) := Protop.Proof.delayFalse (fun () =>
  let a : intRaw ⟶ Ob.nat := Mor.fst; let b : intRaw ⟶ Ob.nat := Mor.snd
  let eqAnt : ((intZeroT ≤ᵢ Mor.id) ∘ intProj) ≅ (b ≤ₙ a) :=
    intLeSubst intProj intZeroT Mor.id ⟫
    intLeCong (intZeroSubst intProj ⟫ intZeroPair_cong) (Protop.Proof.leftId intProj ⟫ intProjIdPairCong) ⟫
    intLePair_cong natZeroT natZeroT a b ⟫
    natLeCong (addZeroL_cong b) (addZeroR_cong a)
  let eqCon : (((intOfNat intPosGap =ₜ Mor.id) ∧ₜ (intNegGap =ₜ natZeroT)) ∘ intProj) ≅
      ((intOfNat (a -ₙ b) =ₜ intPair a b) ∧ₜ ((b -ₙ a) =ₜ natZeroT)) :=
    andSubst intProj _ _ ⟫
    andCong
      (eqSubstMap intProj _ _ ⟫ eqCongTerm
        (intOfNatSubst intProj intPosGap ⟫ Proof.compCongR intOfNatMor (Proof.compCongR intPosGap intProjIdPairCong ⟫ intPosGapPair_cong a b))
        (Protop.Proof.leftId intProj ⟫ intProjIdPairCong))
      (eqSubstMap intProj _ _ ⟫ eqCongTerm (Proof.compCongR intNegGap intProjIdPairCong ⟫ intNegGapPair_cong a b) (natZeroSubst intProj))
  let hRaw : (b ≤ₙ a) ⊢ₜ ((intOfNat (a -ₙ b) =ₜ intPair a b) ∧ₜ ((b -ₙ a) =ₜ natZeroT)) :=
    let hNeg : (b ≤ₙ a) ⊢ₜ ((b -ₙ a) =ₜ natZeroT) := entailsRefl (b ≤ₙ a)
    let hw : (b ≤ₙ a) ⊢ₜ ((b +ₙ (a -ₙ b)) =ₜ a) := natLeAddWitness (entailsRefl (b ≤ₙ a))
    let hPos : (b ≤ₙ a) ⊢ₜ (intOfNat (a -ₙ b) =ₜ intPair a b) :=
      eqTrans (entailsOfValid _ (eqOfProof (intOfNatPair_cong (a -ₙ b))))
        (intPairSound (eqTrans (entailsOfValid _ (eqOfProof (addComm_cong (a -ₙ b) b)))
          (eqTrans hw (eqSymm (addZeroR _ a)))))
    andIntro hPos hNeg
  let hImp : Valid ((intZeroT ≤ᵢ Mor.id) ⇒ₜ ((intOfNat intPosGap =ₜ (Mor.id (X := ℤₜ))) ∧ₜ (intNegGap =ₜ natZeroT))) :=
    quotInd intEquiv _ (validCong (Protop.Proof.sym (impSubst intProj _ _ ⟫ impCong eqAnt eqCon)) (impIntroValid hRaw))
  entailsOfImpValid hImp)
  (by dsimp only; exact entailsOfImpValid_extEq _)

def intNonnegToNat {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (intZeroT ≤ᵢ a)) :
    θ ⊢ₜ ((intOfNat (intPosGapT a) =ₜ a) ∧ₜ (intNegGapT a =ₜ natZeroT)) :=
  let eqAnt : ((intZeroT ≤ᵢ Mor.id) ∘ a) ≅ (intZeroT ≤ᵢ a) :=
    intLeSubst a intZeroT Mor.id ⟫ intLeCong (intZeroSubst a) (Protop.Proof.leftId a)
  let eqCon : (((intOfNat intPosGap =ₜ (Mor.id (X := ℤₜ))) ∧ₜ (intNegGap =ₜ natZeroT)) ∘ a) ≅
      ((intOfNat (intPosGapT a) =ₜ a) ∧ₜ (intNegGapT a =ₜ natZeroT)) :=
    andSubst a _ _ ⟫
    andCong (eqSubstMap a _ _ ⟫ eqCongTerm (intOfNatSubst a intPosGap) (Protop.Proof.leftId a))
      (eqSubstMap a _ _ ⟫ eqCongTerm (Protop.Proof.refl _) (natZeroSubst a))
  entailsTrans h (entailsCong eqAnt eqCon (entailsSubst a intNonnegToNatUniv))

def intNonposToNegGap {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a ≤ᵢ intZeroT)) :
    θ ⊢ₜ ((intOfNat (intNegGapT a) =ₜ intNegT a) ∧ₜ (intPosGapT a =ₜ natZeroT)) :=
  let hNegPos : θ ⊢ₜ (intZeroT ≤ᵢ intNegT a) :=
    predCong (intLeCong intNegZero_cong (Protop.Proof.refl _))
      (iffValidFwd (intNegLeIff a intZeroT) h)
  let hSub := intNonnegToNat hNegPos
  let eqNegGap : intNegGapT a ≅ intPosGapT (intNegT a) := Protop.Proof.ass intPosGap intNeg a
  let eqPos : intNegGapT (intNegT a) ≅ intPosGapT a :=
    Protop.Proof.ass intPosGap intNeg (intNegT a) ⟫
    Proof.compCongR intPosGap (intNegNeg_cong a)
  andIntro
    (eqTrans (entailsOfValid θ (eqOfProof (Proof.compCongR intOfNatMor eqNegGap))) (andElim1Ctx hSub))
    (eqTrans (entailsOfValid θ (eqOfProof (Protop.Proof.sym eqPos))) (andElim2Ctx hSub))

def intPosGapPosOfPos {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (intZeroT <ᵢ a)) : θ ⊢ₜ (natZeroT <ₙ intPosGapT a) :=
  let hNN := intNonnegToNat (intLeOfLt h)
  let hIntPos := predEqCongR intLtOp intZeroT (eqSymm (andElim1Ctx hNN)) h
  iffValidFwd (intOfNatLtIff natZeroT (intPosGapT a))
    (predCong (intLtCong (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang Γ)) (Protop.Proof.refl _)) hIntPos)

def intNegGapPosOfNeg {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (h : θ ⊢ₜ (a <ᵢ intZeroT)) : θ ⊢ₜ (natZeroT <ₙ intNegGapT a) :=
  let hNegPos : θ ⊢ₜ (intZeroT <ᵢ intNegT a) :=
    predCong (intLtCong intNegZero_cong (Protop.Proof.refl _))
      (iffValidFwd (intNegLtIff a intZeroT) h)
  predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass intPosGap intNeg a)))
    (intPosGapPosOfPos hNegPos)

def intPosGapDecomp {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℤₜ) :
    θ ⊢ₜ (a =ₜ (intOfNat (intPosGapT a) -ᵢ intOfNat (intNegGapT a))) :=
  let eqSub : (((Mor.id (X := ℤₜ)) =ₜ (intOfNat intPosGap -ᵢ intOfNat intNegGap)) ∘ a) ≅
      (a =ₜ (intOfNat (intPosGapT a) -ᵢ intOfNat (intNegGapT a))) :=
    eqSubstMap a _ _ ⟫
    eqCongTerm (Protop.Proof.leftId a)
      (binComp intAdd a _ _ ⟫
       binCong intAdd (intOfNatSubst a intPosGap)
         (Protop.Proof.ass intNeg (intOfNatMor ∘ intNegGap) a ⟫
          Proof.compCongR intNeg (intOfNatSubst a intNegGap)))
  entailsOfValid θ (validCong eqSub (validSubst a intPosGapDecompUniv))

def intAbsSpec {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℤₜ) :
    θ ⊢ₜ (((intZeroT ≤ᵢ a) ⇒ₜ (intOfNat (intAbsT a) =ₜ a)) ∧ₜ
          ((a ≤ᵢ intZeroT) ⇒ₜ (intOfNat (intAbsT a) =ₜ intNegT a))) :=
  let hAbsDef : intAbsT a ≅ (intPosGapT a +ₙ intNegGapT a) :=
    binComp add a intPosGap intNegGap
  let h1 : (θ ∧ₜ (intZeroT ≤ᵢ a)) ⊢ₜ (intOfNat (intAbsT a) =ₜ a) :=
    let hSub := intNonnegToNat (andElim2 θ (intZeroT ≤ᵢ a))
    eqTrans (entailsOfValid _ (eqOfProof (Proof.compCongR intOfNatMor hAbsDef)))
      (eqTrans (eqCong intOfNatMor (eqTrans (eqBinCong add (eqReflEntails _ _) (andElim2Ctx hSub)) (addZeroR _ _)))
        (andElim1Ctx hSub))
  let h2 : (θ ∧ₜ (a ≤ᵢ intZeroT)) ⊢ₜ (intOfNat (intAbsT a) =ₜ intNegT a) :=
    let hSub := intNonposToNegGap (andElim2 θ (a ≤ᵢ intZeroT))
    eqTrans (entailsOfValid _ (eqOfProof (Proof.compCongR intOfNatMor hAbsDef)))
      (eqTrans (eqCong intOfNatMor (eqTrans (eqBinCong add (andElim2Ctx hSub) (eqReflEntails _ _))
        (entailsOfValid _ (eqOfProof (addZeroL_cong _)))))
        (andElim1Ctx hSub))
  andIntro (impIntro h1) (impIntro h2)

def intAbsNeg_cong {Γ : Ob} (a : Γ ⟶ ℤₜ) :
    intAbsT (intNegT a) ≅ intAbsT a :=
  let h1 : intPosGapT (intNegT a) ≅ intNegGapT a :=
    Protop.Proof.sym (Protop.Proof.ass intPosGap intNeg a)
  let h2 : intNegGapT (intNegT a) ≅ intPosGapT a :=
    Protop.Proof.ass intPosGap intNeg (intNegT a) ⟫
    Proof.compCongR intPosGap (intNegNeg_cong a)
  binComp add (intNegT a) intPosGap intNegGap ⟫
  binCong add h1 h2 ⟫
  addComm_cong (intNegGapT a) (intPosGapT a) ⟫
  Protop.Proof.sym (binComp add a intPosGap intNegGap)

def intAbsBound {Γ : Ob} (θ : Pred Γ) (a : Γ ⟶ ℤₜ) :
    θ ⊢ₜ ((a ≤ᵢ intOfNat (intAbsT a)) ∧ₜ (intNegT a ≤ᵢ intOfNat (intAbsT a))) :=
  let hSpec := intAbsSpec θ a
  let hGe : θ ⊢ₜ (a ≤ᵢ intOfNat (intAbsT a)) :=
    orElimCtx (entailsOfValid θ (intLeTotality intZeroT a))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
       predEqCongR intLeOp a (eqSymm hEq) (intLeRefl _ a))
      (let hNonneg : (θ ∧ₜ (a ≤ᵢ intZeroT)) ⊢ₜ (intZeroT ≤ᵢ intOfNat (intAbsT a)) :=
         intOfNatNonneg _ (intAbsT a)
       intLeTrans (andElim2 _ _) hNonneg)
  let hSpecNeg := intAbsSpec θ (intNegT a)
  let hNegGe : θ ⊢ₜ (intNegT a ≤ᵢ intOfNat (intAbsT a)) :=
    orElimCtx (entailsOfValid θ (intLeTotality intZeroT (intNegT a)))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpecNeg)) (andElim2 _ _)
       let hAbsEq : (θ ∧ₜ (intZeroT ≤ᵢ intNegT a)) ⊢ₜ (intOfNat (intAbsT a) =ₜ intNegT a) :=
         eqTrans (entailsOfValid _ (eqOfProof (Proof.compCongR intOfNatMor (Protop.Proof.sym (intAbsNeg_cong a))))) hEq
       predEqCongR intLeOp (intNegT a) (eqSymm hAbsEq) (intLeRefl _ (intNegT a)))
      (let hNonneg : (θ ∧ₜ (intNegT a ≤ᵢ intZeroT)) ⊢ₜ (intZeroT ≤ᵢ intOfNat (intAbsT a)) :=
         intOfNatNonneg _ (intAbsT a)
       intLeTrans (andElim2 _ _) hNonneg)
  andIntro hGe hNegGe

def intAbsTriangle {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ ℤₜ) :
    θ ⊢ₜ (intAbsT (a +ᵢ b) ≤ₙ (intAbsT a +ₙ intAbsT b)) :=
  let ha := andElim1Ctx (intAbsBound θ a)
  let hb := andElim1Ctx (intAbsBound θ b)
  let hna := andElim2Ctx (intAbsBound θ a)
  let hnb := andElim2Ctx (intAbsBound θ b)
  let hSumPos : θ ⊢ₜ ((a +ᵢ b) ≤ᵢ intOfNat (intAbsT a +ₙ intAbsT b)) :=
    predCong (intLeCong (Protop.Proof.refl _) (intOfNatAdd_cong (intAbsT a) (intAbsT b)))
      (intAddLeMono ha hb)
  let hSumNeg : θ ⊢ₜ (intNegT (a +ᵢ b) ≤ᵢ intOfNat (intAbsT a +ₙ intAbsT b)) :=
    predCong (intLeCong (Protop.Proof.sym (intNegAdd_cong a b)) (intOfNatAdd_cong (intAbsT a) (intAbsT b)))
      (intAddLeMono hna hnb)
  let hInt : θ ⊢ₜ (intOfNat (intAbsT (a +ᵢ b)) ≤ᵢ intOfNat (intAbsT a +ₙ intAbsT b)) :=
    let hSpec := intAbsSpec θ (a +ᵢ b)
    orElimCtx (entailsOfValid θ (intLeTotality intZeroT (a +ᵢ b)))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim1Ctx hSpec)) (andElim2 _ _)
       predEqCongL intLeOp (eqSymm hEq) (intOfNat (intAbsT a +ₙ intAbsT b))
         (entailsTrans (andElim1 _ _) hSumPos))
      (let hEq := impElim (entailsTrans (andElim1 _ _) (andElim2Ctx hSpec)) (andElim2 _ _)
       predEqCongL intLeOp (eqSymm hEq) (intOfNat (intAbsT a +ₙ intAbsT b))
         (entailsTrans (andElim1 _ _) hSumNeg))
  iffValidFwd (intOfNatLeIff (intAbsT (a +ᵢ b)) (intAbsT a +ₙ intAbsT b)) hInt

-- Purity theorems for Section 6
private theorem intLeReflUniv_isPure : intLeReflUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure
  have _ := @natLeRefl_isPure; have _ := @quotInd_isPure
  prove_pure

theorem intLeRefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (intLeRefl θ a).isPure = Bool.true := by
  have _ := intLeReflUniv_isPure; have _ := intLeOp_isPure
  prove_pure

private theorem intLeDecidableUniv_isPure : intLeDecidableUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure
  have _ := @natLeDecidable_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem intLeDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intLeDecidable a b).isPure = Bool.true := by
  have _ := intLeDecidableUniv_isPure; have _ := intLeOp_isPure
  prove_pure

private theorem intNotLeToLtUniv_isPure : intNotLeToLtUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure; have _ := @intLtPair_cong_isPure
  have _ := @natNotLeToLt_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem intLtToNotLeUniv_isPure : intLtToNotLeUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure; have _ := @intLtPair_cong_isPure
  have _ := @natLtToNotLe_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem intNotLeToLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (¬ₜ (a ≤ᵢ b))} (hh : h.isPure = Bool.true) :
    (intNotLeToLt h).isPure = Bool.true := by
  have _ := intNotLeToLtUniv_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intLtToNotLe_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (b <ᵢ a)} (hh : h.isPure = Bool.true) :
    (intLtToNotLe h).isPure = Bool.true := by
  have _ := intLtToNotLeUniv_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intLtDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intLtDecidable a b).isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intNotLeToLt_isPure; have _ := @intLtToNotLe_isPure
  have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

private theorem intLeTransUniv_isPure : intLeTransUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure
  have _ := @intLePair_cong_isPure; have _ := @natAddLeMono_isPure; have _ := @natAddLeCancelR_isPure
  have _ := @quotInd3_isPure
  prove_pure

theorem intLeTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵢ b)} {h₂ : θ ⊢ₜ (b ≤ᵢ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intLeTrans h₁ h₂).isPure = Bool.true := by
  have _ := intLeTransUniv_isPure; have _ := intLeOp_isPure
  prove_pure

private theorem intLeAntisymUniv_isPure : intLeAntisymUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure
  have _ := @natLeAntisym_isPure; have _ := @intPairSound_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem intLeAntisym_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵢ b)} {h₂ : θ ⊢ₜ (b ≤ᵢ a)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intLeAntisym h₁ h₂).isPure = Bool.true := by
  have _ := intLeAntisymUniv_isPure; have _ := intLeOp_isPure
  prove_pure

private theorem intLeOfLtUniv_isPure : intLeOfLtUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure; have _ := @intLtPair_cong_isPure
  have _ := @natLeOfLt_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem intLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a <ᵢ b)} (hh : h.isPure = Bool.true) :
    (intLeOfLt h).isPure = Bool.true := by
  have _ := intLeOfLtUniv_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intLtIrrefl_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a <ᵢ a)} (hh : h.isPure = Bool.true) :
    (intLtIrrefl h).isPure = Bool.true := by
  have _ := @intLtToNotLe_isPure; have _ := @intLeRefl_isPure
  prove_pure

theorem intLeTotality_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intLeTotality a b).isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intNotLeToLt_isPure; have _ := @intLeOfLt_isPure
  have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intEqDecidable_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intEqDecidable a b).isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intLeAntisym_isPure; have _ := @intLeRefl_isPure
  have _ := @predEqCongL_isPure; have _ := intLeOp_isPure
  prove_pure

theorem intLtOfLeOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵢ b)} {h₂ : θ ⊢ₜ (b <ᵢ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intLtOfLeOfLt h₁ h₂).isPure = Bool.true := by
  have _ := @intNotLeToLt_isPure; have _ := @intLtToNotLe_isPure; have _ := @intLeTrans_isPure
  have _ := intLeOp_isPure
  prove_pure

theorem intLtOfLtOfLe_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a <ᵢ b)} {h₂ : θ ⊢ₜ (b ≤ᵢ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intLtOfLtOfLe h₁ h₂).isPure = Bool.true := by
  have _ := @intNotLeToLt_isPure; have _ := @intLtToNotLe_isPure; have _ := @intLeTrans_isPure
  have _ := intLeOp_isPure
  prove_pure

theorem intLtTrans_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a <ᵢ b)} {h₂ : θ ⊢ₜ (b <ᵢ c)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intLtTrans h₁ h₂).isPure = Bool.true := by
  have _ := @intLeOfLt_isPure; have _ := @intLtOfLeOfLt_isPure
  prove_pure

theorem intTrichotomy_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intTrichotomy a b).isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intLeAntisym_isPure; have _ := @intNotLeToLt_isPure
  have _ := intLeOp_isPure; have _ := intLtOp_isPure
  prove_pure

private theorem intZeroLtOneUniv_isPure : intZeroLtOneUniv.isPure = Bool.true := by
  have _ := @intZeroPair_cong_isPure; have _ := @intOnePair_cong_isPure
  have _ := @intLtPair_cong_isPure; have _ := @natZeroLtSuc_isPure; have _ := @predCong_isPure
  have _ := @validOfTtEntails_isPure
  have _ := intLtOp_isPure; have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure
  prove_pure

theorem intZeroLtOne_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (intZeroLtOne (Γ := Γ) (tt (Γ := Γ))).isPure = Bool.true := by
  have _ := intZeroLtOneUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @intOneSubst_isPure
  have _ := intLtOp_isPure; have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure
  prove_pure

theorem intZeroLtOne_gen_isPure {Γ : Ob} {θ : Pred Γ} (hθ : θ.isPure = Bool.true) :
    (intZeroLtOne θ).isPure = Bool.true := by
  have _ := intZeroLtOneUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @intOneSubst_isPure
  have _ := intLtOp_isPure; have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure
  prove_pure

private theorem intAddLeLUniv_isPure : intAddLeLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure; have _ := intLeOp_isPure
  have _ := @intAddPair_cong_isPure; have _ := @intLePair_cong_isPure
  have _ := @natAddLeMono_isPure; have _ := @natLeRefl_isPure; have _ := @quotInd3_isPure
  prove_pure

theorem intAddLeMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a ≤ᵢ b)} (c : Γ ⟶ ℤₜ) (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (intAddLeMonoL h c).isPure = Bool.true := by
  have _ := intAddLeLUniv_isPure; have _ := intAdd_isPure; have _ := intLeOp_isPure
  prove_pure

theorem intAddLeMonoR_isPure {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℤₜ) {b c : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (b ≤ᵢ c)} (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intAddLeMonoR a h).isPure = Bool.true := by
  have _ := @intAddLeMonoL_isPure; have _ := intRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := intAdd_isPure; have _ := intLeOp_isPure
  prove_pure

theorem intAddLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℤₜ}
    {h₁ : θ ⊢ₜ (a ≤ᵢ b)} {h₂ : θ ⊢ₜ (c ≤ᵢ d)}
    (hh₁ : h₁.isPure = Bool.true) (hh₂ : h₂.isPure = Bool.true) :
    (intAddLeMono h₁ h₂).isPure = Bool.true := by
  have _ := @intLeTrans_isPure; have _ := @intAddLeMonoL_isPure; have _ := @intAddLeMonoR_isPure
  prove_pure

private theorem intAddLtLUniv_isPure : intAddLtLUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intAdd_isPure; have _ := intLtOp_isPure
  have _ := @intAddPair_cong_isPure; have _ := @intLtPair_cong_isPure
  have _ := @natAddLtMonoL_isPure; have _ := @natLeRefl_isPure; have _ := @quotInd3_isPure
  prove_pure

theorem intAddLtMonoL_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a <ᵢ b)} (c : Γ ⟶ ℤₜ) (hh : h.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (intAddLtMonoL h c).isPure = Bool.true := by
  have _ := intAddLtLUniv_isPure; have _ := intAdd_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intAddLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} (a : Γ ⟶ ℤₜ) {b c : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (b <ᵢ c)} (ha : a.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intAddLtMonoR a h).isPure = Bool.true := by
  have _ := @intAddLtMonoL_isPure; have _ := intRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := intAdd_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intAddLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ ((a +ᵢ c) ≤ᵢ (b +ᵢ c))} (hh : h.isPure = Bool.true) :
    (intAddLeCancelR h).isPure = Bool.true := by
  have _ := @intAddLeMonoL_isPure; have _ := intRingOps_isPure; have _ := intNeg_isPure
  have _ := @predCong_isPure; have _ := intLeOp_isPure; have _ := intAdd_isPure
  prove_pure

theorem intAddLeCancelL_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ ((a +ᵢ b) ≤ᵢ (a +ᵢ c))} (hh : h.isPure = Bool.true) :
    (intAddLeCancelL h).isPure = Bool.true := by
  have _ := @intAddLeCancelR_isPure; have _ := intRingOps_isPure; have _ := @rAddComm_cong_isPure
  have _ := @predCong_isPure; have _ := intLeOp_isPure; have _ := intAdd_isPure
  prove_pure

theorem intAddCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ ((a +ᵢ c) =ₜ (b +ᵢ c))} (hh : h.isPure = Bool.true) :
    (intAddCancelR h).isPure = Bool.true := by
  have _ := intRingOps_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  prove_pure

theorem intSubNonnegIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intSubNonnegIff a b).isPure = Bool.true := by
  have _ := @intAddLeMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intZeroUniv_isPure; have _ := intNeg_isPure
  have _ := intAdd_isPure; have _ := intLeOp_isPure
  prove_pure

theorem intSubPosIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intSubPosIff a b).isPure = Bool.true := by
  have _ := @intAddLtMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intZeroUniv_isPure; have _ := intNeg_isPure
  have _ := intAdd_isPure; have _ := intLtOp_isPure
  prove_pure

theorem intNegLeIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intNegLeIff a b).isPure = Bool.true := by
  have _ := @intAddLeMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intNeg_isPure; have _ := intAdd_isPure; have _ := intLeOp_isPure
  prove_pure

theorem intNegLtIff_isPure {Γ : Ob} {a b : Γ ⟶ ℤₜ}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intNegLtIff a b).isPure = Bool.true := by
  have _ := @intAddLtMonoL_isPure; have _ := @iffIntroValid_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intNeg_isPure; have _ := intAdd_isPure; have _ := intLtOp_isPure
  prove_pure

private theorem intMulNonnegUniv_isPure : intMulNonnegUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intMul_isPure; have _ := intLeOp_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure; have _ := @intZeroPair_cong_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLePair_cong_isPure; have _ := @intMulPair_cong_isPure
  have _ := @natLeAddWitness_isPure; have _ := @natLeOfAdd_isPure; have _ := @quotInd2_isPure
  prove_pure

private theorem intMulPosUniv_isPure : intMulPosUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intMul_isPure; have _ := intLtOp_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure; have _ := @intZeroPair_cong_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intLtPair_cong_isPure; have _ := @intMulPair_cong_isPure
  have _ := @natLeAddWitness_isPure; have _ := @natLeOfAdd_isPure; have _ := @quotInd2_isPure
  prove_pure

theorem intMulNonneg_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {ha : θ ⊢ₜ (intZeroT ≤ᵢ a)} {hb : θ ⊢ₜ (intZeroT ≤ᵢ b)}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (intMulNonneg ha hb).isPure = Bool.true := by
  have _ := intMulNonnegUniv_isPure; have _ := intMul_isPure; have _ := intLeOp_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure
  prove_pure

theorem intMulPos_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    {ha : θ ⊢ₜ (intZeroT <ᵢ a)} {hb : θ ⊢ₜ (intZeroT <ᵢ b)}
    (hha : ha.isPure = Bool.true) (hhb : hb.isPure = Bool.true) :
    (intMulPos ha hb).isPure = Bool.true := by
  have _ := intMulPosUniv_isPure; have _ := intMul_isPure; have _ := intLtOp_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure
  prove_pure

private theorem zProj3_1_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (zProj3_1 a b c).isPure = Bool.true := by prove_pure

private theorem zProj3_2_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (zProj3_2 a b c).isPure = Bool.true := by prove_pure

private theorem zProj3_3_isPure {Γ A B C : Ob} {a : Γ ⟶ A} {b : Γ ⟶ B} {c : Γ ⟶ C}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) (hc : c.isPure = Bool.true) :
    (zProj3_3 a b c).isPure = Bool.true := by prove_pure

private theorem intMulLeMonoRUniv_isPure : intMulLeMonoRUniv.isPure = Bool.true := by
  have _ := @intSubNonnegIff_isPure; have _ := @intMulNonneg_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intLeOp_isPure; have _ := intMul_isPure
  have _ := intAdd_isPure; have _ := intNeg_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem intMulLeMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hab : θ ⊢ₜ (a ≤ᵢ b)} {hc : θ ⊢ₜ (intZeroT ≤ᵢ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (intMulLeMonoR hab hc).isPure = Bool.true := by
  have _ := intMulLeMonoRUniv_isPure
  have _ := @zProj3_1_isPure; have _ := @zProj3_2_isPure; have _ := @zProj3_3_isPure
  have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @andSubst_isPure; have _ := @andCong_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure
  prove_pure

private theorem intMulLtMonoRUniv_isPure : intMulLtMonoRUniv.isPure = Bool.true := by
  have _ := @intSubPosIff_isPure; have _ := @intMulPos_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := intRingOps_isPure; have _ := intLtOp_isPure; have _ := intMul_isPure
  have _ := intAdd_isPure; have _ := intNeg_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem intMulLtMonoR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hab : θ ⊢ₜ (a <ᵢ b)} {hc : θ ⊢ₜ (intZeroT <ᵢ c)}
    (h1 : hab.isPure = Bool.true) (h2 : hc.isPure = Bool.true) :
    (intMulLtMonoR hab hc).isPure = Bool.true := by
  have _ := intMulLtMonoRUniv_isPure
  have _ := @zProj3_1_isPure; have _ := @zProj3_2_isPure; have _ := @zProj3_3_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @andSubst_isPure; have _ := @andCong_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure
  prove_pure

private theorem intMulLeCancelRUniv_isPure : intMulLeCancelRUniv.isPure = Bool.true := by
  have _ := @intLeDecidable_isPure; have _ := @intNotLeToLt_isPure
  have _ := @intMulLtMonoR_isPure; have _ := @intLtIrrefl_isPure; have _ := @intLtOfLeOfLt_isPure
  have _ := intLtOp_isPure; have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem intMulLeCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hc : θ ⊢ₜ (intZeroT <ᵢ c)} {h : θ ⊢ₜ ((a *ᵢ c) ≤ᵢ (b *ᵢ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intMulLeCancelR hc h).isPure = Bool.true := by
  have _ := intMulLeCancelRUniv_isPure
  have _ := @zProj3_1_isPure; have _ := @zProj3_2_isPure; have _ := @zProj3_3_isPure
  have _ := intLtOp_isPure; have _ := intLeOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @andSubst_isPure; have _ := @andCong_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure
  prove_pure

private theorem intMulCancelRUniv_isPure : intMulCancelRUniv.isPure = Bool.true := by
  have _ := @intLeAntisym_isPure; have _ := @intMulLeCancelR_isPure; have _ := @intLeRefl_isPure
  have _ := @predEqCongL_isPure; have _ := intLeOp_isPure; have _ := intLtOp_isPure
  have _ := intMul_isPure; have _ := intZeroUniv_isPure
  prove_pure

theorem intMulCancelR_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hc : θ ⊢ₜ (intZeroT <ᵢ c)} {h : θ ⊢ₜ ((a *ᵢ c) =ₜ (b *ᵢ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intMulCancelR hc h).isPure = Bool.true := by
  have _ := intMulCancelRUniv_isPure
  have _ := @zProj3_1_isPure; have _ := @zProj3_2_isPure; have _ := @zProj3_3_isPure
  have _ := intLtOp_isPure; have _ := intMul_isPure; have _ := intZeroUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @andSubst_isPure; have _ := @andCong_isPure
  have _ := @impSubst_isPure; have _ := @impCong_isPure
  prove_pure

theorem intMulCancelNeZero_isPure {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℤₜ}
    {hc : θ ⊢ₜ (¬ₜ (c =ₜ intZeroT))} {h : θ ⊢ₜ ((a *ᵢ c) =ₜ (b *ᵢ c))}
    (hhc : hc.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (intMulCancelNeZero hc h).isPure = Bool.true := by
  have _ := @intTrichotomy_isPure; have _ := @intMulCancelR_isPure; have _ := @intNegLtIff_isPure
  have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := intRingOps_isPure; have _ := @rNegZero_cong_isPure; have _ := @rMulNegR_cong_isPure
  have _ := intZeroUniv_isPure; have _ := intLtOp_isPure; have _ := intNeg_isPure
  prove_pure

theorem intOfNatAdd_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatAdd_cong m n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intAdd_isPure; have _ := intProj_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intAddPair_cong_isPure
  prove_pure

theorem intOfNatMul_cong_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatMul_cong m n).isPure = Bool.true := by
  have _ := intOfNatMulUniv_isPure
  have _ := intOfNatMor_isPure; have _ := intMul_isPure
  prove_pure

theorem intOfNatLeIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatLeIff m n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intLeOp_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intLePair_cong_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem intOfNatLtIff_isPure {Γ : Ob} {m n : Γ ⟶ Ob.nat}
    (hm : m.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatLtIff m n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intLtOp_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intLtPair_cong_isPure; have _ := @iffIntroValid_isPure
  prove_pure

theorem intOfNatInj_isPure {Γ : Ob} {θ : Pred Γ} {m n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (intOfNat m =ₜ intOfNat n)} (hh : h.isPure = Bool.true) :
    (intOfNatInj h).isPure = Bool.true := by
  have _ := @intOfNatPair_cong_isPure; have _ := @intRelOfPairEq_isPure
  prove_pure

theorem intOfNatNonneg_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (intOfNatNonneg θ n).isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intLeOp_isPure; have _ := intZeroUniv_isPure
  have _ := @natZeroLe_isPure; have _ := @intOfNatLeIff_isPure
  have _ := @predCong_isPure; have _ := @iffValidBwd_isPure
  prove_pure

private theorem intOfNatPosOfPosUniv_isPure : intOfNatPosOfPosUniv.isPure = Bool.true := by
  have _ := intOfNatMor_isPure; have _ := intLtOp_isPure; have _ := intZeroUniv_isPure
  have _ := @intOfNatLtIff_isPure; have _ := @predCong_isPure; have _ := @iffValidBwd_isPure
  prove_pure

theorem intOfNatPosOfPos_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natZeroT <ₙ n)} (hh : h.isPure = Bool.true) :
    (intOfNatPosOfPos h).isPure = Bool.true := by
  have _ := intOfNatPosOfPosUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := @natZeroSubst_isPure
  have _ := intOfNatMor_isPure; have _ := intLtOp_isPure; have _ := intZeroUniv_isPure
  prove_pure

private theorem intPosGapDecompUniv_isPure : intPosGapDecompUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intPosGapPair_cong_isPure; have _ := @intNegGapPair_cong_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intNegPair_cong_isPure; have _ := @intAddPair_cong_isPure
  have _ := @natLeDecidable_isPure; have _ := @natLeAddWitness_isPure
  have _ := @natNotLeToLt_isPure; have _ := @natLeOfLt_isPure
  have _ := @intPairSound_isPure; have _ := @quotInd_isPure
  prove_pure

private theorem intNonnegToNatUniv_isPure : intNonnegToNatUniv.isPure = Bool.true := by
  have _ := intEquiv_isPure; have _ := intProj_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intLeOp_isPure
  have _ := intZeroUniv_isPure; have _ := @intZeroSubst_isPure; have _ := @intZeroPair_cong_isPure
  have _ := intProjIdPairCong_isPure; have _ := @intPosGapPair_cong_isPure; have _ := @intNegGapPair_cong_isPure
  have _ := @intOfNatPair_cong_isPure; have _ := @intLePair_cong_isPure
  have _ := @natLeAddWitness_isPure; have _ := @intPairSound_isPure; have _ := @quotInd_isPure
  prove_pure

theorem intNonnegToNat_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (intZeroT ≤ᵢ a)} (hh : h.isPure = Bool.true) :
    (intNonnegToNat h).isPure = Bool.true := by
  have _ := intNonnegToNatUniv_isPure; have _ := intLeOp_isPure; have _ := intZeroUniv_isPure
  have _ := @intZeroSubst_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure
  prove_pure

theorem intNonposToNegGap_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a ≤ᵢ intZeroT)} (hh : h.isPure = Bool.true) :
    (intNonposToNegGap h).isPure = Bool.true := by
  have _ := @intNonnegToNat_isPure; have _ := @intNegLeIff_isPure
  have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := intRingOps_isPure; have _ := @rNegZero_cong_isPure; have _ := @rNegNeg_cong_isPure
  have _ := intPosGap_isPure; have _ := intNeg_isPure; have _ := intLeOp_isPure; have _ := intZeroUniv_isPure
  have _ := intOfNatMor_isPure
  prove_pure

theorem intPosGapPosOfPos_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (intZeroT <ᵢ a)} (hh : h.isPure = Bool.true) :
    (intPosGapPosOfPos h).isPure = Bool.true := by
  have _ := @intLeOfLt_isPure; have _ := @intNonnegToNat_isPure; have _ := @intOfNatLtIff_isPure
  have _ := @predEqCongR_isPure; have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := intLtOp_isPure; have _ := intOfNatMor_isPure; have _ := intZeroUniv_isPure; have _ := intPosGap_isPure
  prove_pure

theorem intNegGapPosOfNeg_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    {h : θ ⊢ₜ (a <ᵢ intZeroT)} (hh : h.isPure = Bool.true) :
    (intNegGapPosOfNeg h).isPure = Bool.true := by
  have _ := @intPosGapPosOfPos_isPure; have _ := @intNegLtIff_isPure
  have _ := @predCong_isPure; have _ := @iffValidFwd_isPure
  have _ := intRingOps_isPure; have _ := @rNegZero_cong_isPure
  have _ := intLtOp_isPure; have _ := intNeg_isPure; have _ := intZeroUniv_isPure; have _ := intPosGap_isPure
  prove_pure

theorem intPosGapDecomp_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (intPosGapDecomp θ a).isPure = Bool.true := by
  have _ := intPosGapDecompUniv_isPure; have _ := intOfNatMor_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  prove_pure

theorem intAbsSpec_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (intAbsSpec θ a).isPure = Bool.true := by
  have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure
  have _ := intOfNatMor_isPure; have _ := intAbs_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure
  prove_pure

theorem intAbsNeg_cong_isPure {Γ : Ob} {a : Γ ⟶ ℤₜ} (ha : a.isPure = Bool.true) :
    (intAbsNeg_cong a).isPure = Bool.true := by
  have _ := intAbs_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intNeg_isPure
  have _ := intRingOps_isPure; have _ := @rNegNeg_cong_isPure
  prove_pure

theorem intAbsBound_isPure {Γ : Ob} {θ : Pred Γ} {a : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) :
    (intAbsBound θ a).isPure = Bool.true := by
  have _ := @intAbsSpec_isPure; have _ := @intLeTotality_isPure; have _ := @intLeRefl_isPure
  have _ := @intLeTrans_isPure; have _ := @intOfNatNonneg_isPure; have _ := @intAbsNeg_cong_isPure
  have _ := @predEqCongR_isPure
  have _ := intAbs_isPure; have _ := intOfNatMor_isPure; have _ := intLeOp_isPure
  have _ := intZeroUniv_isPure; have _ := intNeg_isPure
  prove_pure

theorem intAbsTriangle_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (intAbsTriangle θ a b).isPure = Bool.true := by
  have _ := @intAbsBound_isPure; have _ := @intAddLeMono_isPure; have _ := @intOfNatAdd_cong_isPure
  have _ := @intAbsSpec_isPure; have _ := @intLeTotality_isPure; have _ := @intOfNatLeIff_isPure
  have _ := @predCong_isPure; have _ := @predEqCongL_isPure; have _ := @iffValidFwd_isPure
  have _ := intRingOps_isPure; have _ := @rNegAdd_cong_isPure
  have _ := intAbs_isPure; have _ := intOfNatMor_isPure; have _ := intAdd_isPure
  have _ := intNeg_isPure; have _ := intLeOp_isPure; have _ := intZeroUniv_isPure
  prove_pure

end Protop.Analysis
