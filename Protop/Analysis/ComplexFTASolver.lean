/-
  Protop/Analysis/ComplexFTASolver.lean

  Pure, zero-axiom constructive certified complex polynomial solver over canonicalized
  Gaussian integers `IntComplex := ℤₜ ×ₜ ℤₜ` and dyadic Gaussian rationals
  `RatComplex := ℚₜ ×ₜ ℚₜ`.

  All arithmetic operations compile directly to O(1) native CEK `Nat` primitives with
  integer canonicalization (`intNormT`), avoiding denominator blow-up in unreduced `ℚₜ`.
  `homPolyEval_spec` proves exact agreement between homogeneous integer evaluation
  `homPolyEval` and `ComplexFTA.polyEval` over `ℂ`, yielding an end-to-end pure
  soundness certificate `complexFTASolveRat_sound`.

  Note on completeness: `complexFTASolveDyadic` / `complexFTASolveRat` / `complexFTASolveWithStatus`
  run fixed-precision 4-direction local descent, which is sound whenever `cert = 1` / `status = 1`,
  but can stagnate (e.g. at origin symmetry points such as `z^4 + 1`). For an unconditionally
  complete solver (`∃ budget, cert = 1`), see `Protop.Analysis.ComplexFTAFairSolver`.

  All definitions and proofs are strictly pure (`isPure = true`) and introduce zero
  Lean axioms. Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.ComplexFTA

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop Protop.Internal

theorem entails_ant_isPure {Γ : Ob} {θ ψ : Pred Γ} {h : θ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : θ.isPure = Bool.true :=
  Ob.fib_f_isPure (Proof.dom_isPure hh)

theorem entails_cons_isPure {Γ : Ob} {θ ψ : Pred Γ} {h : θ ⊢ₜ ψ}
    (hh : h.isPure = Bool.true) : ψ.isPure = Bool.true :=
  Mor.comp_lhs_isPure (Proof.lhs_isPure hh)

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

theorem entailsRefl_extEq {Γ : Ob} (φ : Pred Γ) :
    (entailsRefl φ).extEq = false := by
  dsimp only [entailsRefl]
  exact Protop.Proof.trans_extEq_of_left _ _ rfl rfl

theorem natIndClosed_extEq {P : Pred Ob.nat}
    (h0 : Valid (P ∘ Mor.zero)) (hS : P ⊢ₜ (P ∘ Mor.suc)) :
    (natIndClosed h0 hS).extEq = false := by
  dsimp only [natIndClosed]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (entailsRefl_extEq P)))))

-- ============================================================
-- 1. Polymorphic Short-Circuiting Conditional & Nat Boolean `<`
-- ============================================================

/-- Short-circuiting polymorphic conditional: evaluates `t` when `c ≠ 0` and `e` when `c = 0`. -/
def condObj {Γ X : Ob} (c : Γ ⟶ Ob.nat) (t e : Γ ⟶ X) : Γ ⟶ X :=
  Mor.eval ∘ Mor.pair
    (natCaseT (natCondT c natZeroT (natNumT 1))
      (Mor.curry (e ∘ Mor.fst))
      (Mor.curry (t ∘ Mor.fst)))
    (Mor.bang Γ)

theorem condObj_isPure {Γ X : Ob} {c : Γ ⟶ Ob.nat} {t e : Γ ⟶ X}
    (hc : c.isPure = Bool.true) (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (condObj c t e).isPure = Bool.true := by
  have hx := Ob.cod_isPure_of_mor ht
  have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure)
  have _ := condNat_isPure
  prove_pure

/-- `condObj` at zero selects the `e` branch. -/
def condObjZero_cong {Γ X : Ob} (t e : Γ ⟶ X) :
    condObj natZeroT t e ≅ e :=
  let eCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (e ∘ Mor.fst)
  let tCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (t ∘ Mor.fst)
  let eqSel : natCaseT (natCondT (natZeroT (Γ := Γ)) natZeroT (natNumT 1)) eCur tCur ≅ eCur :=
    natCaseCong (condNatZero_cong (natZeroT (Γ := Γ)) (natNumT 1))
      (Protop.Proof.refl eCur) (Protop.Proof.refl tCur) ⟫
    natCaseZero_cong eCur tCur
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (eqSel ⟫ Protop.Proof.sym (Protop.Proof.rightId eCur)) (Protop.Proof.refl (Mor.bang Γ))) ⟫
  Protop.Proof.betaExp (e ∘ Mor.fst (X := Γ) (Y := Ob.top)) (Mor.id (X := Γ)) (Mor.bang Γ) ⟫
  Protop.Proof.ass e Mor.fst (Mor.pair (Mor.id (X := Γ)) (Mor.bang Γ)) ⟫
  Proof.compCongR e (Protop.Proof.pair1 (Mor.id (X := Γ)) (Mor.bang Γ)) ⟫
  Protop.Proof.rightId e

/-- `condObj` at any successor selects the `t` branch. -/
def condObjSuc_cong {Γ X : Ob} (k : Γ ⟶ Ob.nat) (t e : Γ ⟶ X) :
    condObj (natSucT k) t e ≅ t :=
  let eCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (e ∘ Mor.fst)
  let tCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (t ∘ Mor.fst)
  let eqOne : natNumT (Γ := Γ) 1 ≅ natSucT (natZeroT (Γ := Γ)) :=
    Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)
  let eqSel : natCaseT (natCondT (natSucT k) natZeroT (natNumT 1)) eCur tCur ≅ tCur :=
    natCaseCong (condNatSuc_cong k (natZeroT (Γ := Γ)) (natNumT 1) ⟫ eqOne)
      (Protop.Proof.refl eCur) (Protop.Proof.refl tCur) ⟫
    natCaseSuc_cong (natZeroT (Γ := Γ)) eCur tCur
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong (eqSel ⟫ Protop.Proof.sym (Protop.Proof.rightId tCur)) (Protop.Proof.refl (Mor.bang Γ))) ⟫
  Protop.Proof.betaExp (t ∘ Mor.fst (X := Γ) (Y := Ob.top)) (Mor.id (X := Γ)) (Mor.bang Γ) ⟫
  Protop.Proof.ass t Mor.fst (Mor.pair (Mor.id (X := Γ)) (Mor.bang Γ)) ⟫
  Proof.compCongR t (Protop.Proof.pair1 (Mor.id (X := Γ)) (Mor.bang Γ)) ⟫
  Protop.Proof.rightId t

theorem condObjBeta_isPure :
    (∀ {Γ X : Ob} {t e : Γ ⟶ X}, t.isPure = Bool.true → e.isPure = Bool.true →
      (condObjZero_cong t e).isPure = Bool.true) ∧
    (∀ {Γ X : Ob} {k : Γ ⟶ Ob.nat} {t e : Γ ⟶ X},
      k.isPure = Bool.true → t.isPure = Bool.true → e.isPure = Bool.true →
      (condObjSuc_cong k t e).isPure = Bool.true) := by
  refine ⟨?_, ?_⟩
  · intro Γ X t e ht he
    have hx := Ob.cod_isPure_of_mor ht
    have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure)
    have _ := condNat_isPure
    have _ := @natCaseCong_isPure (X := X ^ₜ Ob.top)
    have _ := @natCaseZero_cong_isPure (X := X ^ₜ Ob.top)
    have _ := @condNatZero_cong_isPure
    prove_pure
  · intro Γ X k t e hk ht he
    have hx := Ob.cod_isPure_of_mor ht
    have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure)
    have _ := condNat_isPure
    have _ := @natCaseCong_isPure (X := X ^ₜ Ob.top)
    have _ := @natCaseSuc_cong_isPure (X := X ^ₜ Ob.top)
    have _ := @condNatSuc_cong_isPure
    prove_pure

/-- Boolean `<` on `Ob.nat`: returns `1` if `a < b` and `0` otherwise. -/
def natLtBoolT {Γ : Ob} (a b : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natCondT (b -ₙ a) natZeroT (natNumT 1)

theorem natLtBoolT_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtBoolT a b).isPure = Bool.true := by
  have _ := condNat_isPure; prove_pure

def natLtBoolSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (a b : Γ ⟶ Ob.nat) :
    (natLtBoolT a b ∘ σ) ≅ natLtBoolT (a ∘ σ) (b ∘ σ) :=
  Protop.Proof.ass condNat (Mor.pair (b -ₙ a) (Mor.pair natZeroT (natNumT 1))) σ ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp (b -ₙ a) (Mor.pair natZeroT (natNumT 1)) σ ⟫
     Protop.Proof.pairCong (binComp monus σ b a)
       (Protop.Proof.pairComp natZeroT (natNumT 1) σ ⟫
        Protop.Proof.pairCong (natZeroSubst σ) (natNumSubst 1 σ)))

theorem natLtBoolSubst_isPure {Δ Γ : Ob} {σ : Δ ⟶ Γ} {a b : Γ ⟶ Ob.nat}
    (hσ : σ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtBoolSubst σ a b).isPure = Bool.true := by
  have _ := condNat_isPure; prove_pure

/-- Soundness of `natLtBoolT`: `natLtBoolT a b = 1` implies `a <ₙ b`. -/
def natLtOfLtBoolEqOne {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (natLtBoolT a b =ₜ natNumT 1)) : θ ⊢ₜ (a <ₙ b) :=
  orElimCtx (entailsOfValid θ (natLeDecidable b a))
    (let ant := θ ∧ₜ (b ≤ₙ a)
     let hLe : ant ⊢ₜ ((b -ₙ a) =ₜ natZeroT) := andElim2 _ _
     let hZero : ant ⊢ₜ (natLtBoolT a b =ₜ natZeroT) :=
       eqTrans (eqCong condNat (eqPairIntro hLe (eqReflEntails ant (Mor.pair natZeroT (natNumT 1)))))
         (entailsOfValid ant (eqOfProof (condNatZero_cong natZeroT (natNumT 1))))
     let hEq10 : ant ⊢ₜ (natSucT natZeroT =ₜ natZeroT) :=
       eqTrans (entailsOfValid ant (eqOfProof (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ)))))
         (eqTrans (eqSymm (entailsTrans (andElim1 _ _) h)) hZero)
     ffElimCtx (sucNeZero hEq10) (a <ₙ b))
    (natNotLeToLt (andElim2 _ _))

theorem natLtOfLtBoolEqOne_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (natLtBoolT a b =ₜ natNumT 1)} (hh : h.isPure = Bool.true) :
    (natLtOfLtBoolEqOne h).isPure = Bool.true := by
  have hθ := entails_ant_isPure hh
  have _ := condNat_isPure
  have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure
  have _ := @condNatZero_cong_isPure; have _ := @sucNeZero_isPure
  have _ := @orElimCtx_isPure; have _ := @ffElimCtx_isPure
  prove_pure

-- ============================================================
-- 2. Canonicalized `ℤₜ`, `IntComplex := ℤₜ ×ₜ ℤₜ`, & `RatComplex := ℚₜ ×ₜ ℚₜ`
-- ============================================================

/-- Canonical integer representative `intPair (posGap x) (negGap x)` keeping one component 0. -/
def intNormMor : ℤₜ ⟶ ℤₜ :=
  intPair intPosGap intNegGap

def intNormT {Γ : Ob} (x : Γ ⟶ ℤₜ) : Γ ⟶ ℤₜ :=
  intNormMor ∘ x

theorem intNormMor_isPure : intNormMor.isPure = Bool.true := by
  have _ := intProj_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure
  prove_pure

theorem intNormT_isPure {Γ : Ob} {x : Γ ⟶ ℤₜ} (hx : x.isPure = Bool.true) :
    (intNormT x).isPure = Bool.true := by
  have _ := intNormMor_isPure; prove_pure

/-- Normalization preserves equality in `ℤₜ`. -/
def intNormEq {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℤₜ) : θ ⊢ₜ (intNormT x =ₜ x) :=
  let p := intPosGapT x; let q := intNegGapT x
  let eqSub : intNormT x ≅ intPair p q := intPairComp x intPosGap intNegGap
  let eqPairs : (intOfNat p -ᵢ intOfNat q) ≅ intPair p q :=
    binCong intAdd (intOfNatPair_cong p) (Proof.compCongR intNeg (intOfNatPair_cong q) ⟫ intNegPair_cong q natZeroT) ⟫
    intAddPair_cong p natZeroT natZeroT q ⟫
    Proof.compCongR intProj (Protop.Proof.pairCong (addZeroR_cong p) (addZeroL_cong q))
  eqTrans (entailsOfValid θ (eqOfProof (eqSub ⟫ Protop.Proof.sym eqPairs))) (eqSymm (intPosGapDecomp θ x))

theorem intNormEq_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (intNormEq (θ := θ) x).isPure = Bool.true := by
  have _ := hθ; have _ := hx
  have _ := @intPosGapDecomp_isPure; have _ := @intOfNatPair_cong_isPure
  have _ := @intNegPair_cong_isPure; have _ := @intAddPair_cong_isPure
  have _ := @addZeroR_cong_isPure; have _ := @addZeroL_cong_isPure
  have _ := intAdd_isPure; have _ := intNeg_isPure; have _ := intOfNatMor_isPure
  have _ := intNormMor_isPure; have _ := intProj_isPure; have _ := intPosGap_isPure; have _ := intNegGap_isPure
  prove_pure

/-- `(intOfNat (intAbsT x))² = x²` in `ℤₜ`. -/
def intAbsSqEq {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℤₜ) :
    θ ⊢ₜ ((intOfNat (intAbsT x) *ᵢ intOfNat (intAbsT x)) =ₜ (x *ᵢ x)) :=
  orElimCtx (entailsOfValid θ (intLeTotality intZeroT x))
    (let θ1 := θ ∧ₜ (intZeroT ≤ᵢ x)
     let hEq := impElim (andElim1Ctx (intAbsSpec θ1 x)) (andElim2 _ _)
     eqBinCong intMul hEq hEq)
    (let θ2 := θ ∧ₜ (x ≤ᵢ intZeroT)
     let hEq := impElim (andElim2Ctx (intAbsSpec θ2 x)) (andElim2 _ _)
     eqTrans (eqBinCong intMul hEq hEq)
       (entailsOfValid θ2 (eqOfProof (intPoly1 x (.mul (.neg (.atom 0)) (.neg (.atom 0))) (.mul (.atom 0) (.atom 0)) rfl))))

theorem intAbsSqEq_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (intAbsSqEq (θ := θ) x).isPure = Bool.true := by
  have _ := @intLeTotality_isPure; have _ := @intAbsSpec_isPure
  have _ := intRingOps_isPure; have _ := @intPoly1_isPure
  have _ := intAbs_isPure; have _ := intOfNatMor_isPure; have _ := intMul_isPure
  have _ := intNeg_isPure; have _ := intZeroUniv_isPure; have _ := intLeOp_isPure
  prove_pure

/-- Gaussian rational object `ℚₜ ×ₜ ℚₜ`. -/
abbrev RatComplex : Ob := ℚₜ ×ₜ ℚₜ

theorem ratComplexOb_isPure : RatComplex.isPure = Bool.true := by
  have _ := ratOb_isPure; prove_pure

def ratCRe {Γ : Ob} (z : Γ ⟶ RatComplex) : Γ ⟶ ℚₜ := Mor.fst ∘ z
def ratCIm {Γ : Ob} (z : Γ ⟶ RatComplex) : Γ ⟶ ℚₜ := Mor.snd ∘ z
def ratCMk {Γ : Ob} (x y : Γ ⟶ ℚₜ) : Γ ⟶ RatComplex := Mor.pair x y

def complexOfRatCMor : RatComplex ⟶ ℂ :=
  realCOfRatMor ×ₘ realCOfRatMor

theorem complexOfRatCMor_isPure : complexOfRatCMor.isPure = Bool.true := by
  have _ := ratOb_isPure; have _ := realCOb_isPure; have _ := realCOfRatMor_isPure
  prove_pure

def complexOfRatC {Γ : Ob} (z : Γ ⟶ RatComplex) : Γ ⟶ ℂ :=
  complexOfRatCMor ∘ z

theorem complexOfRatC_isPure {Γ : Ob} {z : Γ ⟶ RatComplex} (hz : z.isPure = Bool.true) :
    (complexOfRatC z).isPure = Bool.true := by
  have _ := complexOfRatCMor_isPure; prove_pure

def complexOfRatCSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (z : Γ ⟶ RatComplex) :
    (complexOfRatC z ∘ σ) ≅ complexOfRatC (z ∘ σ) :=
  Protop.Proof.ass complexOfRatCMor z σ

def complexOfRatCCong {Γ : Ob} {z₁ z₂ : Γ ⟶ RatComplex} (hz : z₁ ≅ z₂) :
    complexOfRatC z₁ ≅ complexOfRatC z₂ :=
  Proof.compCongR complexOfRatCMor hz

def complexReOfRatC {Γ : Ob} (z : Γ ⟶ RatComplex) :
    complexRe (complexOfRatC z) ≅ realCOfRat (ratCRe z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexOfRatCMor z) ⟫
  Proof.compCongL (Proof.fstProdMap realCOfRatMor realCOfRatMor) z ⟫
  Protop.Proof.ass realCOfRatMor Mor.fst z

def complexImOfRatC {Γ : Ob} (z : Γ ⟶ RatComplex) :
    complexIm (complexOfRatC z) ≅ realCOfRat (ratCIm z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexOfRatCMor z) ⟫
  Proof.compCongL (Proof.sndProdMap realCOfRatMor realCOfRatMor) z ⟫
  Protop.Proof.ass realCOfRatMor Mor.snd z

/-- Gaussian integer object `ℤₜ ×ₜ ℤₜ` and polynomial coefficient sequences. -/
abbrev IntComplex : Ob := ℤₜ ×ₜ ℤₜ
abbrev IntComplexSeq : Ob := IntComplex ^ₜ Ob.nat

theorem intComplexOb_isPure : IntComplex.isPure = Bool.true ∧ IntComplexSeq.isPure = Bool.true := by
  have _ := intOb_isPure; exact ⟨by prove_pure, by prove_pure⟩

def intCRe {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ ℤₜ := Mor.fst ∘ w
def intCIm {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ ℤₜ := Mor.snd ∘ w
def intCMk {Γ : Ob} (x y : Γ ⟶ ℤₜ) : Γ ⟶ IntComplex := Mor.pair x y

def intCNormMor : IntComplex ⟶ IntComplex :=
  intNormMor ×ₘ intNormMor

def intCNormT {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCNormMor ∘ w

def intCAdd : (IntComplex ×ₜ IntComplex) ⟶ IntComplex :=
  intCNormMor ∘ Mor.pair (intCRe Mor.fst +ᵢ intCRe Mor.snd) (intCIm Mor.fst +ᵢ intCIm Mor.snd)

def intCAddT {Γ : Ob} (u v : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCAdd ∘ Mor.pair u v

def intCNeg : IntComplex ⟶ IntComplex :=
  Mor.pair (intNeg ∘ Mor.fst) (intNeg ∘ Mor.snd)

def intCNegT {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCNeg ∘ w

def intCSubT {Γ : Ob} (u v : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCAddT u (intCNegT v)

def intCMul : (IntComplex ×ₜ IntComplex) ⟶ IntComplex :=
  intCNormMor ∘
    Mor.pair ((intCRe Mor.fst *ᵢ intCRe Mor.snd) -ᵢ (intCIm Mor.fst *ᵢ intCIm Mor.snd))
             ((intCRe Mor.fst *ᵢ intCIm Mor.snd) +ᵢ (intCIm Mor.fst *ᵢ intCRe Mor.snd))

def intCMulT {Γ : Ob} (u v : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCMul ∘ Mor.pair u v

def intCScaleNat : (Ob.nat ×ₜ IntComplex) ⟶ IntComplex :=
  intCNormMor ∘ Mor.pair (intOfNat Mor.fst *ᵢ intCRe Mor.snd) (intOfNat Mor.fst *ᵢ intCIm Mor.snd)

def intCScaleNatT {Γ : Ob} (n : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) : Γ ⟶ IntComplex :=
  intCScaleNat ∘ Mor.pair n w

def intCZeroT {Γ : Ob} : Γ ⟶ IntComplex := intCMk intZeroT intZeroT
def intCOneT  {Γ : Ob} : Γ ⟶ IntComplex := intCMk intOneT intZeroT
def intCIT    {Γ : Ob} : Γ ⟶ IntComplex := intCMk intZeroT intOneT

/-- Exact L1 integer norm `|Re w| + |Im w|` (cheap native `Nat`). -/
def intCL1T {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ Ob.nat :=
  intAbsT (intCRe w) +ₙ intAbsT (intCIm w)

theorem intCOps_isPure :
    intCNormMor.isPure = Bool.true ∧ intCAdd.isPure = Bool.true ∧
    intCNeg.isPure = Bool.true ∧ intCMul.isPure = Bool.true ∧
    intCScaleNat.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := intNormMor_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := intMul_isPure; have _ := intOfNatMor_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

theorem intCTerms_isPure :
    (∀ {Γ : Ob} {w : Γ ⟶ IntComplex}, w.isPure = Bool.true →
      (intCRe w).isPure = Bool.true ∧ (intCIm w).isPure = Bool.true ∧
      (intCNormT w).isPure = Bool.true ∧ (intCNegT w).isPure = Bool.true ∧
      (intCL1T w).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {u v : Γ ⟶ IntComplex}, u.isPure = Bool.true → v.isPure = Bool.true →
      (intCAddT u v).isPure = Bool.true ∧ (intCSubT u v).isPure = Bool.true ∧
      (intCMulT u v).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {n : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex},
      n.isPure = Bool.true → w.isPure = Bool.true → (intCScaleNatT n w).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true →
      (intCZeroT (Γ := Γ)).isPure = Bool.true ∧ (intCOneT (Γ := Γ)).isPure = Bool.true ∧
      (intCIT (Γ := Γ)).isPure = Bool.true) := by
  have ⟨hN, hA, hNg, hM, hS⟩ := intCOps_isPure
  have _ := intAbs_isPure; have _ := intZeroUniv_isPure; have _ := intOneUniv_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ w hw; exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩
  · intro Γ u v hu hv; exact ⟨by prove_pure, by prove_pure, by prove_pure⟩
  · intro Γ n w hn hw; prove_pure
  · intro Γ hΓ; exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

-- Sequence combinators on `IntComplexSeq`
def icAt {Γ : Ob} (c : Γ ⟶ IntComplexSeq) (i : Γ ⟶ Ob.nat) : Γ ⟶ IntComplex :=
  Mor.eval ∘ Mor.pair c i

def icShiftMor : IntComplexSeq ⟶ IntComplexSeq :=
  Mor.curry (icAt Mor.fst (natSucT Mor.snd))

def icShift {Γ : Ob} (c : Γ ⟶ IntComplexSeq) : Γ ⟶ IntComplexSeq :=
  icShiftMor ∘ c

def icZeroMor : Ob.top ⟶ IntComplexSeq :=
  Mor.curry (intCZeroT (Γ := Ob.top ×ₜ Ob.nat))

def icZeroT {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icZeroMor ∘ Mor.bang Γ

def icConsMor : (IntComplex ×ₜ IntComplexSeq) ⟶ IntComplexSeq :=
  Mor.curry (natCaseT Mor.snd (Mor.fst ∘ Mor.fst) (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)))

def icCons {Γ : Ob} (a : Γ ⟶ IntComplex) (c : Γ ⟶ IntComplexSeq) : Γ ⟶ IntComplexSeq :=
  icConsMor ∘ Mor.pair a c

theorem icSeq_isPure :
    icShiftMor.isPure = Bool.true ∧ icZeroMor.isPure = Bool.true ∧ icConsMor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := natCaseMor_isPure hIC; have _ := predRaw_isPure
  have _ := intZeroUniv_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

def icAtSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c : Γ ⟶ IntComplexSeq) (i : Γ ⟶ Ob.nat) :
    (icAt c i ∘ σ) ≅ icAt (c ∘ σ) (i ∘ σ) :=
  Protop.Proof.ass Mor.eval (Mor.pair c i) σ ⟫ Proof.compCongR Mor.eval (Protop.Proof.pairComp c i σ)

def icAtCong {Γ : Ob} {c₁ c₂ : Γ ⟶ IntComplexSeq} {i₁ i₂ : Γ ⟶ Ob.nat}
    (hc : c₁ ≅ c₂) (hi : i₁ ≅ i₂) : icAt c₁ i₁ ≅ icAt c₂ i₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong hc hi)

def icShiftSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (c : Γ ⟶ IntComplexSeq) :
    (icShift c ∘ σ) ≅ icShift (c ∘ σ) :=
  Protop.Proof.ass icShiftMor c σ

def icShiftCong {Γ : Ob} {c₁ c₂ : Γ ⟶ IntComplexSeq} (hc : c₁ ≅ c₂) :
    icShift c₁ ≅ icShift c₂ :=
  Proof.compCongR icShiftMor hc

def icAtShift {Γ : Ob} (c : Γ ⟶ IntComplexSeq) (i : Γ ⟶ Ob.nat) :
    icAt (icShift c) i ≅ icAt c (natSucT i) :=
  let body := icAt (Mor.fst (X := IntComplexSeq) (Y := Ob.nat)) (natSucT Mor.snd)
  Protop.Proof.betaExp body c i ⟫
  icAtSubst (Mor.pair c i) Mor.fst (natSucT Mor.snd) ⟫
  icAtCong (Protop.Proof.pair1 c i)
    (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair c i) ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 c i))

def icAtZero {Γ : Ob} (i : Γ ⟶ Ob.nat) : icAt (icZeroT (Γ := Γ)) i ≅ intCZeroT :=
  Protop.Proof.betaExp (intCZeroT (Γ := Ob.top ×ₜ Ob.nat)) (Mor.bang Γ) i ⟫
  Protop.Proof.pairComp intZeroT intZeroT (Mor.pair (Mor.bang Γ) i) ⟫
  Protop.Proof.pairCong
    (Protop.Proof.ass intZeroUniv (Mor.bang _) _ ⟫ Proof.compCongR intZeroUniv (Proof.bangComp _))
    (Protop.Proof.ass intZeroUniv (Mor.bang _) _ ⟫ Proof.compCongR intZeroUniv (Proof.bangComp _))

def icAtConsZero {Γ : Ob} (a : Γ ⟶ IntComplex) (c : Γ ⟶ IntComplexSeq) :
    icAt (icCons a c) natZeroT ≅ a :=
  let σ := Mor.pair (Mor.pair a c) (natZeroT (Γ := Γ))
  let body := natCaseT (Mor.snd (X := IntComplex ×ₜ IntComplexSeq) (Y := Ob.nat)) (Mor.fst ∘ Mor.fst) (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd))
  Protop.Proof.betaExp body (Mor.pair a c) natZeroT ⟫
  natCaseSubst σ Mor.snd (Mor.fst ∘ Mor.fst) (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)) ⟫
  natCaseCong (Protop.Proof.pair2 (Mor.pair a c) natZeroT)
    (Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 _ natZeroT) ⟫ Protop.Proof.pair1 a c)
    (Protop.Proof.refl _) ⟫
  natCaseZero_cong a _

def icAtConsSuc {Γ : Ob} (a : Γ ⟶ IntComplex) (c : Γ ⟶ IntComplexSeq) (i : Γ ⟶ Ob.nat) :
    icAt (icCons a c) (natSucT i) ≅ icAt c i :=
  let σ := Mor.pair (Mor.pair a c) (natSucT i)
  let body := natCaseT (Mor.snd (X := IntComplex ×ₜ IntComplexSeq) (Y := Ob.nat)) (Mor.fst ∘ Mor.fst) (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd))
  let eqTail : (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd) ∘ σ) ≅ icAt c i :=
    icAtSubst σ (Mor.snd ∘ Mor.fst) (natPredT Mor.snd) ⟫
    icAtCong
      (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 _ (natSucT i)) ⟫ Protop.Proof.pair2 a c)
      (Protop.Proof.ass predRaw Mor.snd σ ⟫ Proof.compCongR predRaw (Protop.Proof.pair2 (Mor.pair a c) (natSucT i)) ⟫ predSuc_cong i)
  Protop.Proof.betaExp body (Mor.pair a c) (natSucT i) ⟫
  natCaseSubst σ Mor.snd (Mor.fst ∘ Mor.fst) (icAt (Mor.snd ∘ Mor.fst) (natPredT Mor.snd)) ⟫
  natCaseCong (Protop.Proof.pair2 (Mor.pair a c) (natSucT i)) (Protop.Proof.refl _) eqTail ⟫
  natCaseSuc_cong i _ (icAt c i)

theorem icSeqLaws_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {c : Γ ⟶ IntComplexSeq} {i : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (icAtSubst σ c i).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c₁ c₂ : Γ ⟶ IntComplexSeq} {i₁ i₂ : Γ ⟶ Ob.nat} {hc : c₁ ≅ c₂} {hi : i₁ ≅ i₂},
      hc.isPure = Bool.true → hi.isPure = Bool.true → (icAtCong hc hi).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ IntComplexSeq} {i : Γ ⟶ Ob.nat},
      c.isPure = Bool.true → i.isPure = Bool.true → (icAtShift c i).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ IntComplex} {c : Γ ⟶ IntComplexSeq},
      a.isPure = Bool.true → c.isPure = Bool.true → (icAtConsZero a c).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ IntComplex} {c : Γ ⟶ IntComplexSeq} {i : Γ ⟶ Ob.nat},
      a.isPure = Bool.true → c.isPure = Bool.true → i.isPure = Bool.true → (icAtConsSuc a c i).isPure = Bool.true) := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have ⟨_, _, hCons⟩ := icSeq_isPure; have _ := hCons
  have _ := natCaseMor_isPure hIC; have _ := predRaw_isPure
  have _ := @natCaseSubst_isPure; have _ := @natCaseCong_isPure
  have _ := @natCaseZero_cong_isPure; have _ := @natCaseSuc_cong_isPure
  have _ := @predSuc_cong_isPure
  exact ⟨fun h1 h2 h3 => by prove_pure, fun h1 h2 => by prove_pure,
    fun h1 h2 => by prove_pure, fun h1 h2 => by prove_pure, fun h1 h2 h3 => by prove_pure⟩

-- ============================================================
-- 3. Dyadic Scaling & Embeddings `IntComplex → RatComplex → ℂ`
-- ============================================================

/-- Convert canonical Gaussian integer `w` at dyadic scale `2^prec` to `RatComplex`:
    `ratCOfDyadic prec w := (w.re * 2^{-prec}, w.im * 2^{-prec})`. -/
def ratCOfDyadic {Γ : Ob} (prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) : Γ ⟶ RatComplex :=
  ratCMk (ratOfInt (intCRe w) *ᵣ ratPow2InvT prec)
         (ratOfInt (intCIm w) *ᵣ ratPow2InvT prec)

theorem ratCOfDyadic_isPure {Γ : Ob} {prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (ratCOfDyadic prec w).isPure = Bool.true := by
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  prove_pure

def ratCOfDyadicSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    (ratCOfDyadic prec w ∘ σ) ≅ ratCOfDyadic (prec ∘ σ) (w ∘ σ) :=
  Protop.Proof.pairComp _ _ σ ⟫
  Protop.Proof.pairCong
    (binComp ratMul σ _ _ ⟫ binCong ratMul (ratOfIntSubst σ _ ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.ass Mor.fst w σ)) (ratPow2InvSubst σ prec))
    (binComp ratMul σ _ _ ⟫ binCong ratMul (ratOfIntSubst σ _ ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.ass Mor.snd w σ)) (ratPow2InvSubst σ prec))

def ratCOfDyadicCong {Γ : Ob} {p₁ p₂ : Γ ⟶ Ob.nat} {w₁ w₂ : Γ ⟶ IntComplex}
    (hp : p₁ ≅ p₂) (hw : w₁ ≅ w₂) :
    ratCOfDyadic p₁ w₁ ≅ ratCOfDyadic p₂ w₂ :=
  Protop.Proof.pairCong
    (binCong ratMul (Proof.compCongR ratOfIntMor (Proof.compCongR Mor.fst hw)) (ratPow2InvCong hp))
    (binCong ratMul (Proof.compCongR ratOfIntMor (Proof.compCongR Mor.snd hw)) (ratPow2InvCong hp))

def complexOfIntCMor : IntComplex ⟶ ℂ :=
  (realCOfRatMor ∘ ratOfIntMor) ×ₘ (realCOfRatMor ∘ ratOfIntMor)

theorem complexOfIntCMor_isPure : complexOfIntCMor.isPure = Bool.true := by
  have _ := realCOfRatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := intOb_isPure; have _ := realCOb_isPure
  prove_pure

def complexOfIntC {Γ : Ob} (w : Γ ⟶ IntComplex) : Γ ⟶ ℂ :=
  complexOfIntCMor ∘ w

theorem complexOfIntC_isPure {Γ : Ob} {w : Γ ⟶ IntComplex} (hw : w.isPure = Bool.true) :
    (complexOfIntC w).isPure = Bool.true := by
  have _ := complexOfIntCMor_isPure; prove_pure

def complexOfIntCSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (w : Γ ⟶ IntComplex) :
    (complexOfIntC w ∘ σ) ≅ complexOfIntC (w ∘ σ) :=
  Protop.Proof.ass complexOfIntCMor w σ

def complexOfIntCCong {Γ : Ob} {w₁ w₂ : Γ ⟶ IntComplex} (hw : w₁ ≅ w₂) :
    complexOfIntC w₁ ≅ complexOfIntC w₂ :=
  Proof.compCongR complexOfIntCMor hw

def complexReOfIntC {Γ : Ob} (w : Γ ⟶ IntComplex) :
    complexRe (complexOfIntC w) ≅ realCOfRat (ratOfInt (intCRe w)) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexOfIntCMor w) ⟫
  Proof.compCongL (Proof.fstProdMap _ _) w ⟫
  Protop.Proof.ass (realCOfRatMor ∘ ratOfIntMor) Mor.fst w ⟫
  Protop.Proof.ass realCOfRatMor ratOfIntMor (intCRe w)

def complexImOfIntC {Γ : Ob} (w : Γ ⟶ IntComplex) :
    complexIm (complexOfIntC w) ≅ realCOfRat (ratOfInt (intCIm w)) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.snd complexOfIntCMor w) ⟫
  Proof.compCongL (Proof.sndProdMap _ _) w ⟫
  Protop.Proof.ass (realCOfRatMor ∘ ratOfIntMor) Mor.snd w ⟫
  Protop.Proof.ass realCOfRatMor ratOfIntMor (intCIm w)

def realCOfRatZero_cong {Γ : Ob} :
    realCOfRat (ratZeroT (Γ := Γ)) ≅ realCZeroT :=
  Protop.Proof.sym realCZero_eq_ofRat

def realCZeroLeOfNat {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (realCZeroT ≤c realCOfNat n) :=
  predCong (realCLeCong realCOfNatZero_cong (Protop.Proof.refl _))
    (iffValidBwd (realCOfNatLeIff natZeroT n) (natZeroLe θ n))

theorem realCZeroLeOfNat_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (realCZeroLeOfNat θ n).isPure = Bool.true := by
  have _ := hθ; have _ := hn
  have _ := realCOfNatMor_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  have ⟨hZ0, _⟩ := realCOfNatZeroOne_cong_isPure (Ob.dom_isPure_of_mor hθ); have _ := hZ0
  have _ := @realCOfNatLeIff_isPure; have _ := @natZeroLe_isPure; have _ := @iffValidBwd_isPure
  have _ := @predCong_isPure; have _ := @realCLeCong_isPure
  prove_pure

def complexOfNatMul_cong {Γ : Ob} (m n : Γ ⟶ Ob.nat) :
    (complexOfNat m *ℂ complexOfNat n) ≅ complexOfNat (m *ₙ n) :=
  let pRe : complexRe (complexOfNat m *ℂ complexOfNat n) ≅ realCOfNat (m *ₙ n) :=
    complexReMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal _) (complexReOfReal _) ⟫ realCOfNatMul_cong m n)
      (Proof.compCongR realCNeg (binCong realCMul (complexImOfReal _) (complexImOfReal _) ⟫
        realCPoly1 (realCZeroT (Γ := Γ)) (.mul .zero .zero) .zero rfl)) ⟫
    realCPoly1 (realCOfNat (m *ₙ n)) (.sub (.atom 0) .zero) (.atom 0) rfl
  let pIm : complexIm (complexOfNat m *ℂ complexOfNat n) ≅ realCZeroT :=
    complexImMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal _) (complexImOfReal _) ⟫ realCPoly1 (realCOfNat m) (.mul (.atom 0) .zero) .zero rfl)
      (binCong realCMul (complexImOfReal _) (complexReOfReal _) ⟫ realCPoly1 (realCOfNat n) (.mul .zero (.atom 0)) .zero rfl) ⟫
    realCPoly1 (realCZeroT (Γ := Γ)) (.add .zero .zero) .zero rfl
  complexProofOfReIm
    (pRe ⟫ Protop.Proof.sym (complexReOfReal (realCOfNat (m *ₙ n))))
    (pIm ⟫ Protop.Proof.sym (complexImOfReal (realCOfNat (m *ₙ n))))

def complexOfNatOne_cong {Γ : Ob} : complexOfNat (natNumT (Γ := Γ) 1) ≅ complexOneT :=
  complexProofOfReIm
    (complexReOfReal _ ⟫ realCOfNatOne_cong ⟫ Protop.Proof.sym complexReOne)
    (complexImOfReal _ ⟫ Protop.Proof.sym complexImOne)

private def complexOfIntCNormEq {Γ : Ob} {θ : Pred Γ} (w : Γ ⟶ IntComplex) :
    θ ⊢ₜ (complexOfIntC (intCNormT w) =ₜ complexOfIntC w) :=
  let hRe := eqTrans
    (entailsOfValid θ (eqOfProof (complexReOfIntC (intCNormT w) ⟫
      Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor
        (Protop.Proof.sym (Protop.Proof.ass Mor.fst intCNormMor w) ⟫ Proof.compCongL (Proof.fstProdMap intNormMor intNormMor) w ⟫
          Protop.Proof.ass intNormMor Mor.fst w)))))
    (eqTrans (eqCong realCOfRatMor (eqCong ratOfIntMor (intNormEq (intCRe w))))
      (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexReOfIntC w)))))
  let hIm := eqTrans
    (entailsOfValid θ (eqOfProof (complexImOfIntC (intCNormT w) ⟫
      Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor
        (Protop.Proof.sym (Protop.Proof.ass Mor.snd intCNormMor w) ⟫ Proof.compCongL (Proof.sndProdMap intNormMor intNormMor) w ⟫
          Protop.Proof.ass intNormMor Mor.snd w)))))
    (eqTrans (eqCong realCOfRatMor (eqCong ratOfIntMor (intNormEq (intCIm w))))
      (entailsOfValid θ (eqOfProof (Protop.Proof.sym (complexImOfIntC w)))))
  complexEqIntro hRe hIm

private def complexOfIntCAddEq {Γ : Ob} (θ : Pred Γ) (u v : Γ ⟶ IntComplex) :
    θ ⊢ₜ ((complexOfIntC u +ℂ complexOfIntC v) =ₜ complexOfIntC (intCAddT u v)) :=
  let p := Mor.pair u v
  let eqU : (intCRe Mor.fst ∘ p) ≅ intCRe u := Protop.Proof.ass Mor.fst Mor.fst p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u v)
  let eqV : (intCRe Mor.snd ∘ p) ≅ intCRe v := Protop.Proof.ass Mor.fst Mor.snd p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u v)
  let eqUi : (intCIm Mor.fst ∘ p) ≅ intCIm u := Protop.Proof.ass Mor.snd Mor.fst p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u v)
  let eqVi : (intCIm Mor.snd ∘ p) ≅ intCIm v := Protop.Proof.ass Mor.snd Mor.snd p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u v)
  let raw := intCMk (intCRe u +ᵢ intCRe v) (intCIm u +ᵢ intCIm v)
  let eqAdd : intCAddT u v ≅ intCNormT raw :=
    Protop.Proof.ass intCNormMor _ p ⟫
    Proof.compCongR intCNormMor (Protop.Proof.pairComp _ _ p ⟫ Protop.Proof.pairCong
      (binComp intAdd p (intCRe Mor.fst) (intCRe Mor.snd) ⟫ binCong intAdd eqU eqV)
      (binComp intAdd p (intCIm Mor.fst) (intCIm Mor.snd) ⟫ binCong intAdd eqUi eqVi))
  let pRe : complexRe (complexOfIntC u +ℂ complexOfIntC v) ≅ realCOfRat (ratOfInt (intCRe u +ᵢ intCRe v)) :=
    complexReAdd _ _ ⟫
    binCong realCAdd (complexReOfIntC u) (complexReOfIntC v) ⟫
    realCOfRatAdd_cong _ _ ⟫
    Proof.compCongR realCOfRatMor (ratOfIntAdd_cong _ _)
  let pIm : complexIm (complexOfIntC u +ℂ complexOfIntC v) ≅ realCOfRat (ratOfInt (intCIm u +ᵢ intCIm v)) :=
    complexImAdd _ _ ⟫
    binCong realCAdd (complexImOfIntC u) (complexImOfIntC v) ⟫
    realCOfRatAdd_cong _ _ ⟫
    Proof.compCongR realCOfRatMor (ratOfIntAdd_cong _ _)
  let pRaw : (complexOfIntC u +ℂ complexOfIntC v) ≅ complexOfIntC raw :=
    complexProofOfReIm
      (pRe ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair1 _ _))) ⟫
        Protop.Proof.sym (complexReOfIntC raw))
      (pIm ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair2 _ _))) ⟫
        Protop.Proof.sym (complexImOfIntC raw))
  eqTrans (entailsOfValid θ (eqOfProof pRaw))
    (eqSymm (eqTrans (entailsOfValid θ (eqOfProof (complexOfIntCCong eqAdd))) (complexOfIntCNormEq raw)))

private def complexOfIntCMulEq {Γ : Ob} (θ : Pred Γ) (u v : Γ ⟶ IntComplex) :
    θ ⊢ₜ ((complexOfIntC u *ℂ complexOfIntC v) =ₜ complexOfIntC (intCMulT u v)) :=
  let a := intCRe u; let b := intCIm u; let c := intCRe v; let d := intCIm v
  let p := Mor.pair u v
  let eqU : (intCRe Mor.fst ∘ p) ≅ a := Protop.Proof.ass Mor.fst Mor.fst p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 u v)
  let eqV : (intCRe Mor.snd ∘ p) ≅ c := Protop.Proof.ass Mor.fst Mor.snd p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 u v)
  let eqUi : (intCIm Mor.fst ∘ p) ≅ b := Protop.Proof.ass Mor.snd Mor.fst p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 u v)
  let eqVi : (intCIm Mor.snd ∘ p) ≅ d := Protop.Proof.ass Mor.snd Mor.snd p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 u v)
  let raw := intCMk ((a *ᵢ c) -ᵢ (b *ᵢ d)) ((a *ᵢ d) +ᵢ (b *ᵢ c))
  let eqMul : intCMulT u v ≅ intCNormT raw :=
    Protop.Proof.ass intCNormMor _ p ⟫
    Proof.compCongR intCNormMor (Protop.Proof.pairComp _ _ p ⟫ Protop.Proof.pairCong
      (binComp intAdd p _ _ ⟫ binCong intAdd (binComp intMul p _ _ ⟫ binCong intMul eqU eqV)
        (Protop.Proof.ass intNeg _ p ⟫ Proof.compCongR intNeg (binComp intMul p _ _ ⟫ binCong intMul eqUi eqVi)))
      (binComp intAdd p _ _ ⟫ binCong intAdd (binComp intMul p _ _ ⟫ binCong intMul eqU eqVi)
        (binComp intMul p _ _ ⟫ binCong intMul eqUi eqV)))
  let pRe : complexRe (complexOfIntC u *ℂ complexOfIntC v) ≅ realCOfRat (ratOfInt ((a *ᵢ c) -ᵢ (b *ᵢ d))) :=
    complexReMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfIntC u) (complexReOfIntC v) ⟫ realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong a c))
      (Proof.compCongR realCNeg (binCong realCMul (complexImOfIntC u) (complexImOfIntC v) ⟫ realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong b d)) ⟫
        realCOfRatNeg_cong _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.sym (ratOfIntNeg_cong (b *ᵢ d)))) ⟫
    realCOfRatAdd_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntAdd_cong _ _)
  let pIm : complexIm (complexOfIntC u *ℂ complexOfIntC v) ≅ realCOfRat (ratOfInt ((a *ᵢ d) +ᵢ (b *ᵢ c))) :=
    complexImMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfIntC u) (complexImOfIntC v) ⟫ realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong a d))
      (binCong realCMul (complexImOfIntC u) (complexReOfIntC v) ⟫ realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong b c)) ⟫
    realCOfRatAdd_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntAdd_cong _ _)
  let pRaw : (complexOfIntC u *ℂ complexOfIntC v) ≅ complexOfIntC raw :=
    complexProofOfReIm
      (pRe ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair1 _ _))) ⟫
        Protop.Proof.sym (complexReOfIntC raw))
      (pIm ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair2 _ _))) ⟫
        Protop.Proof.sym (complexImOfIntC raw))
  eqTrans (entailsOfValid θ (eqOfProof pRaw))
    (eqSymm (eqTrans (entailsOfValid θ (eqOfProof (complexOfIntCCong eqMul))) (complexOfIntCNormEq raw)))

private def complexOfIntCScaleNatEq {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    θ ⊢ₜ ((complexOfNat n *ℂ complexOfIntC w) =ₜ complexOfIntC (intCScaleNatT n w)) :=
  let s := intOfNat n
  let p := Mor.pair n w
  let eqS : (intOfNat Mor.fst ∘ p) ≅ s := intOfNatSubst p Mor.fst ⟫ Proof.compCongR intOfNatMor (Protop.Proof.pair1 n w)
  let eqWr : (intCRe Mor.snd ∘ p) ≅ intCRe w := Protop.Proof.ass Mor.fst Mor.snd p ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 n w)
  let eqWi : (intCIm Mor.snd ∘ p) ≅ intCIm w := Protop.Proof.ass Mor.snd Mor.snd p ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 n w)
  let raw := intCMk (s *ᵢ intCRe w) (s *ᵢ intCIm w)
  let eqSc : intCScaleNatT n w ≅ intCNormT raw :=
    Protop.Proof.ass intCNormMor _ p ⟫
    Proof.compCongR intCNormMor (Protop.Proof.pairComp _ _ p ⟫ Protop.Proof.pairCong
      (binComp intMul p _ _ ⟫ binCong intMul eqS eqWr) (binComp intMul p _ _ ⟫ binCong intMul eqS eqWi))
  let ns : realCOfNat n ≅ realCOfRat (ratOfInt s) :=
    Protop.Proof.ass realCOfRatMor ratOfNatMor n ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.ass ratOfIntMor intOfNatMor n)
  let pRe : complexRe (complexOfNat n *ℂ complexOfIntC w) ≅ realCOfRat (ratOfInt (s *ᵢ intCRe w)) :=
    complexReMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal (realCOfNat n) ⟫ ns) (complexReOfIntC w) ⟫
        realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong s (intCRe w)))
      (Proof.compCongR realCNeg
        (binCong realCMul (complexImOfReal (realCOfNat n)) (Protop.Proof.refl _) ⟫
         realCPoly1 (complexIm (complexOfIntC w)) (.mul .zero (.atom 0)) .zero rfl)) ⟫
    realCPoly1 (realCOfRat (ratOfInt (s *ᵢ intCRe w))) (.sub (.atom 0) .zero) (.atom 0) rfl
  let pIm : complexIm (complexOfNat n *ℂ complexOfIntC w) ≅ realCOfRat (ratOfInt (s *ᵢ intCIm w)) :=
    complexImMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal (realCOfNat n) ⟫ ns) (complexImOfIntC w) ⟫
        realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong s (intCIm w)))
      (binCong realCMul (complexImOfReal (realCOfNat n)) (Protop.Proof.refl _) ⟫
        realCPoly1 (complexRe (complexOfIntC w)) (.mul .zero (.atom 0)) .zero rfl) ⟫
    rAddZeroR_cong realCRingOps _
  let pRaw : (complexOfNat n *ℂ complexOfIntC w) ≅ complexOfIntC raw :=
    complexProofOfReIm
      (pRe ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair1 _ _))) ⟫
        Protop.Proof.sym (complexReOfIntC raw))
      (pIm ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.sym (Protop.Proof.pair2 _ _))) ⟫
        Protop.Proof.sym (complexImOfIntC raw))
  eqTrans (entailsOfValid θ (eqOfProof pRaw))
    (eqSymm (eqTrans (entailsOfValid θ (eqOfProof (complexOfIntCCong eqSc))) (complexOfIntCNormEq raw)))

/-- Exact dyadic cancellation: `(2^prec) * (w / 2^prec) = w` over `ℂ`. -/
def complexOfRatC_dyadic_scale {Γ : Ob} (prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    (complexOfNat (natPow2T prec) *ℂ complexOfRatC (ratCOfDyadic prec w)) ≅ complexOfIntC w :=
  let S := natPow2T prec
  let invS := ratPow2InvT prec
  let rS := ratOfNat S
  let x := ratOfInt (intCRe w)
  let y := ratOfInt (intCIm w)
  let hScale (q : Γ ⟶ ℚₜ) : (rS *ᵣ (q *ᵣ invS)) ≅ q :=
    ratPoly3 rS q invS (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.atom 1) (.mul (.atom 2) (.atom 0))) rfl ⟫
    binCong ratMul (Protop.Proof.refl q) (ratPow2InvMulPow2_cong prec) ⟫
    ratMulOneR_cong q
  let pRe : complexRe (complexOfNat S *ℂ complexOfRatC (ratCOfDyadic prec w)) ≅ complexRe (complexOfIntC w) :=
    complexReMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal (realCOfNat S) ⟫ Protop.Proof.ass realCOfRatMor ratOfNatMor S)
        (complexReOfRatC _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair1 _ _)) ⟫
       realCOfRatMul_cong rS (x *ᵣ invS) ⟫ Proof.compCongR realCOfRatMor (hScale x))
      (Proof.compCongR realCNeg
        (binCong realCMul (complexImOfReal (realCOfNat S)) (Protop.Proof.refl _) ⟫
         realCPoly1 (complexIm (complexOfRatC (ratCOfDyadic prec w))) (.mul .zero (.atom 0)) .zero rfl)) ⟫
    realCPoly1 (realCOfRat x) (.sub (.atom 0) .zero) (.atom 0) rfl ⟫
    Protop.Proof.sym (complexReOfIntC w)
  let pIm : complexIm (complexOfNat S *ℂ complexOfRatC (ratCOfDyadic prec w)) ≅ complexIm (complexOfIntC w) :=
    complexImMul _ _ ⟫
    binCong realCAdd
      (binCong realCMul (complexReOfReal (realCOfNat S) ⟫ Protop.Proof.ass realCOfRatMor ratOfNatMor S)
        (complexImOfRatC _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 _ _)) ⟫
       realCOfRatMul_cong rS (y *ᵣ invS) ⟫ Proof.compCongR realCOfRatMor (hScale y))
      (binCong realCMul (complexImOfReal (realCOfNat S)) (Protop.Proof.refl _) ⟫
       realCPoly1 (complexRe (complexOfRatC (ratCOfDyadic prec w))) (.mul .zero (.atom 0)) .zero rfl) ⟫
    rAddZeroR_cong realCRingOps _ ⟫
    Protop.Proof.sym (complexImOfIntC w)
  complexProofOfReIm pRe pIm

theorem complexHomHelpers_isPure :
    (∀ {Γ : Ob} {m n : Γ ⟶ Ob.nat}, m.isPure = Bool.true → n.isPure = Bool.true →
      (complexOfNatMul_cong m n).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true →
      (realCOfRatZero_cong (Γ := Γ)).isPure = Bool.true ∧
      (complexOfNatOne_cong (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {u v : Γ ⟶ IntComplex}, θ.isPure = Bool.true →
      u.isPure = Bool.true → v.isPure = Bool.true →
      (complexOfIntCAddEq θ u v).isPure = Bool.true ∧ (complexOfIntCMulEq θ u v).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}, θ.isPure = Bool.true →
      n.isPure = Bool.true → w.isPure = Bool.true → (complexOfIntCScaleNatEq θ n w).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex},
      prec.isPure = Bool.true → w.isPure = Bool.true →
      (complexOfRatC_dyadic_scale prec w).isPure = Bool.true) := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := complexOfIntCMor_isPure; have _ := complexOfRatCMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := ratOfNatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := intOfNatMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := intZeroUniv_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := intAdd_isPure; have _ := intNeg_isPure; have _ := intMul_isPure
  have _ := intNormMor_isPure; have ⟨hCN, hCA, _, hCM, hCS⟩ := intCOps_isPure
  have ⟨hOR, _, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨_, hCompA, hCompM, _⟩ := complexOps_isPure
  have _ := realCRingOps_isPure; have _ := ratRingOps_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatNeg_cong_isPure
  have _ := @realCOfNatMul_cong_isPure; have _ := @ratOfNatMul_cong_isPure
  have _ := @ratOfIntMul_cong_isPure; have _ := @ratOfIntAdd_cong_isPure
  have _ := @ratOfIntNeg_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure
  have _ := @ratPoly2_isPure; have _ := @ratPoly3_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realCPoly1_isPure; have _ := @intNormEq_isPure
  have ⟨_, _, _, _, _, _, _⟩ := complexEqHelpers_isPure
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Γ m n hm hn
    have ⟨_, hO, _⟩ := complexConsts_isPure (Ob.dom_isPure_of_mor hm)
    have ⟨hZ0, hO0⟩ := realCOfNatZeroOne_cong_isPure (Ob.dom_isPure_of_mor hm)
    have _ := hZ0; have _ := hO0
    dsimp only [complexOfNatMul_cong]; prove_pure
  · intro Γ hΓ
    have ⟨_, hO, _⟩ := complexConsts_isPure hΓ
    have ⟨hZ0, hO0⟩ := realCOfNatZeroOne_cong_isPure hΓ
    have _ := hZ0; have _ := hO0
    exact ⟨by dsimp only [realCOfRatZero_cong]; prove_pure, by dsimp only [complexOfNatOne_cong]; prove_pure⟩
  · intro Γ θ u v hθ hu hv
    have _ := complexOfIntCNormEq (θ := θ) (intCMk (intCRe u +ᵢ intCRe v) (intCIm u +ᵢ intCIm v))
    have _ := complexOfIntCNormEq (θ := θ)
      (intCMk ((intCRe u *ᵢ intCRe v) -ᵢ (intCIm u *ᵢ intCIm v)) ((intCRe u *ᵢ intCIm v) +ᵢ (intCIm u *ᵢ intCRe v)))
    exact ⟨by dsimp only [complexOfIntCAddEq]; prove_pure, by dsimp only [complexOfIntCMulEq]; prove_pure⟩
  · intro Γ θ n w hθ hn hw
    have _ := complexOfIntCNormEq (θ := θ) (intCMk (intOfNat n *ᵢ intCRe w) (intOfNat n *ᵢ intCIm w))
    dsimp only [complexOfIntCScaleNatEq]; prove_pure
  · intro Γ prec w hp hw; dsimp only [complexOfRatC_dyadic_scale]; prove_pure

/-- Embed `IntComplexSeq` into `ComplexSeq`. -/
def complexSeqOfIntCMor : IntComplexSeq ⟶ ComplexSeq :=
  Mor.curry (complexOfIntC (icAt Mor.fst Mor.snd))

theorem complexSeqOfIntCMor_isPure : complexSeqOfIntCMor.isPure = Bool.true := by
  have ⟨_, hICS⟩ := intComplexOb_isPure
  have _ := complexSeqOb_isPure; have _ := complexOfIntCMor_isPure
  prove_pure

def complexSeqOfIntC {Γ : Ob} (c : Γ ⟶ IntComplexSeq) : Γ ⟶ ComplexSeq :=
  complexSeqOfIntCMor ∘ c

theorem complexSeqOfIntC_isPure {Γ : Ob} {c : Γ ⟶ IntComplexSeq} (hc : c.isPure = Bool.true) :
    (complexSeqOfIntC c).isPure = Bool.true := by
  have _ := complexSeqOfIntCMor_isPure; prove_pure

def complexSeqOfIntCAt_cong {Γ : Ob} (c : Γ ⟶ IntComplexSeq) (i : Γ ⟶ Ob.nat) :
    cAt (complexSeqOfIntC c) i ≅ complexOfIntC (icAt c i) :=
  let body := complexOfIntC (icAt (Mor.fst (X := IntComplexSeq) (Y := Ob.nat)) Mor.snd)
  Protop.Proof.betaExp body c i ⟫
  complexOfIntCSubst (Mor.pair c i) (icAt Mor.fst Mor.snd) ⟫
  complexOfIntCCong (icAtSubst (Mor.pair c i) Mor.fst Mor.snd ⟫
    icAtCong (Protop.Proof.pair1 c i) (Protop.Proof.pair2 c i))

def complexSeqOfIntCShift_cong {Γ : Ob} (c : Γ ⟶ IntComplexSeq) :
    complexSeqOfIntC (icShift c) ≅ cShift (complexSeqOfIntC c) :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (complexSeqOfIntC (icShift c) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cShift (complexSeqOfIntC c) ∘ Mor.fst) Mor.snd)) :=
    let pL := complexSeqOfIntCAt_cong (icShift (c ∘ Mor.fst)) Mor.snd ⟫
      complexOfIntCCong (icAtShift (c ∘ Mor.fst) Mor.snd) ⟫
      Protop.Proof.sym (complexSeqOfIntCAt_cong (c ∘ Mor.fst) (natSucT Mor.snd))
    let pR := cAtCong (cShiftSubst Mor.fst (complexSeqOfIntC c) ⟫
        cShiftCong (Protop.Proof.ass complexSeqOfIntCMor c Mor.fst)) (Protop.Proof.refl Mor.snd) ⟫
      cAtShift (complexSeqOfIntC (c ∘ Mor.fst)) Mor.snd
    let eqL := cAtCong (Protop.Proof.ass complexSeqOfIntCMor (icShift c) Mor.fst ⟫
        Proof.compCongR complexSeqOfIntCMor (icShiftSubst Mor.fst c)) (Protop.Proof.refl Mor.snd) ⟫
      pL ⟫ Protop.Proof.sym pR
    eqOfProof eqL
  funExt hPt

def complexSeqOfIntCZero_cong {Γ : Ob} :
    complexSeqOfIntC (icZeroT (Γ := Γ)) ≅ cZeroT :=
  let hPt : Valid ((Mor.eval ∘ Mor.pair (complexSeqOfIntC (icZeroT (Γ := Γ)) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cZeroT (Γ := Γ) ∘ Mor.fst) Mor.snd)) :=
    let pC0 : complexOfIntC (intCZeroT (Γ := Γ ×ₜ Ob.nat)) ≅ complexZeroT :=
      complexProofOfReIm
        (complexReOfIntC intCZeroT ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.pair1 _ _) ⟫
            Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang _))) ⟫
          realCOfRatZero_cong ⟫ Protop.Proof.sym complexReZero)
        (complexImOfIntC intCZeroT ⟫ Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.pair2 _ _) ⟫
            Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang _))) ⟫
          realCOfRatZero_cong ⟫ Protop.Proof.sym complexImZero)
    let pL := cAtCong (Protop.Proof.ass complexSeqOfIntCMor icZeroT Mor.fst ⟫
        Proof.compCongR complexSeqOfIntCMor (Protop.Proof.ass icZeroMor (Mor.bang Γ) Mor.fst ⟫
          Proof.compCongR icZeroMor (Proof.bangComp Mor.fst))) (Protop.Proof.refl Mor.snd) ⟫
      complexSeqOfIntCAt_cong icZeroT Mor.snd ⟫ complexOfIntCCong (icAtZero Mor.snd) ⟫ pC0
    let pR := cAtCong (cZeroSubst Mor.fst) (Protop.Proof.refl Mor.snd) ⟫ cAtZero Mor.snd
    eqOfProof (pL ⟫ Protop.Proof.sym pR)
  funExt hPt

def complexSeqOfIntCCons_cong {Γ : Ob} (a : Γ ⟶ IntComplex) (c : Γ ⟶ IntComplexSeq) :
    complexSeqOfIntC (icCons a c) ≅ cCons (complexOfIntC a) (complexSeqOfIntC c) :=
  let bodyL := complexSeqOfIntC (icCons (a ∘ Mor.fst) (c ∘ Mor.fst))
  let bodyR := cCons (complexOfIntC (a ∘ Mor.fst)) (complexSeqOfIntC (c ∘ Mor.fst))
  let i : (Γ ×ₜ Ob.nat) ⟶ Ob.nat := Mor.snd
  let hStep : (tt (Γ := Γ ×ₜ Ob.nat)) ⊢ₜ (cAt bodyL i =ₜ cAt bodyR i) :=
    orElimCtx (entailsOfValid (tt (Γ := Γ ×ₜ Ob.nat)) (natLeDecidable i natZeroT))
      (let θ0 := tt (Γ := Γ ×ₜ Ob.nat) ∧ₜ (i ≤ₙ natZeroT)
       let hI0 : θ0 ⊢ₜ (i =ₜ natZeroT) := natLeAntisym (andElim2 _ _) (natZeroLe θ0 i)
       let pL0 := complexSeqOfIntCAt_cong _ natZeroT ⟫ complexOfIntCCong (icAtConsZero (a ∘ Mor.fst) (c ∘ Mor.fst))
       let pR0 := cAtConsZero (complexOfIntC (a ∘ Mor.fst)) (complexSeqOfIntC (c ∘ Mor.fst))
       let hL := eqTrans (eqCong Mor.eval (eqPairIntro (eqReflEntails θ0 bodyL) hI0))
         (entailsOfValid θ0 (eqOfProof pL0))
       let hR := eqTrans (eqCong Mor.eval (eqPairIntro (eqReflEntails θ0 bodyR) hI0))
         (entailsOfValid θ0 (eqOfProof pR0))
       eqTrans hL (eqSymm hR))
      (let θS := tt (Γ := Γ ×ₜ Ob.nat) ∧ₜ (¬ₜ (i ≤ₙ natZeroT))
       let hPos : θS ⊢ₜ (natZeroT <ₙ i) := natNotLeToLt (andElim2 _ _)
       let hSuc : θS ⊢ₜ (natSucT (natPredT i) =ₜ i) := natPosToSucPred hPos
       let pLS := complexSeqOfIntCAt_cong _ (natSucT (natPredT i)) ⟫
         complexOfIntCCong (icAtConsSuc (a ∘ Mor.fst) (c ∘ Mor.fst) (natPredT i)) ⟫
         Protop.Proof.sym (complexSeqOfIntCAt_cong (c ∘ Mor.fst) (natPredT i))
       let pRS := cAtConsSuc (complexOfIntC (a ∘ Mor.fst)) (complexSeqOfIntC (c ∘ Mor.fst)) (natPredT i)
       let hL := eqTrans (eqCong Mor.eval (eqPairIntro (eqReflEntails θS bodyL) (eqSymm hSuc)))
         (entailsOfValid θS (eqOfProof pLS))
       let hR := eqTrans (eqCong Mor.eval (eqPairIntro (eqReflEntails θS bodyR) (eqSymm hSuc)))
         (entailsOfValid θS (eqOfProof pRS))
       eqTrans hL (eqSymm hR))
  let eqLSub : (complexSeqOfIntC (icCons a c) ∘ Mor.fst (Y := Ob.nat)) ≅ bodyL :=
    Protop.Proof.ass complexSeqOfIntCMor (icCons a c) Mor.fst ⟫
    Proof.compCongR complexSeqOfIntCMor (binComp icConsMor Mor.fst a c)
  let eqRSub : (cCons (complexOfIntC a) (complexSeqOfIntC c) ∘ Mor.fst (Y := Ob.nat)) ≅ bodyR :=
    cConsSubst Mor.fst _ _ ⟫ cConsCong (complexOfIntCSubst Mor.fst a) (Protop.Proof.ass complexSeqOfIntCMor c Mor.fst)
  let hPt : Valid ((Mor.eval ∘ Mor.pair (complexSeqOfIntC (icCons a c) ∘ Mor.fst) Mor.snd) =ₜ
      (Mor.eval ∘ Mor.pair (cCons (complexOfIntC a) (complexSeqOfIntC c) ∘ Mor.fst) Mor.snd)) :=
    validOfTtEntails (eqTrans (entailsOfValid tt (eqOfProof (cAtCong eqLSub (Protop.Proof.refl i))))
      (eqTrans hStep (entailsOfValid tt (eqOfProof (Protop.Proof.sym (cAtCong eqRSub (Protop.Proof.refl i)))))))
  funExt hPt

theorem complexSeqOfIntCLaws_isPure :
    (∀ {Γ : Ob} {c : Γ ⟶ IntComplexSeq} {i : Γ ⟶ Ob.nat},
      c.isPure = Bool.true → i.isPure = Bool.true → (complexSeqOfIntCAt_cong c i).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {c : Γ ⟶ IntComplexSeq},
      c.isPure = Bool.true → (complexSeqOfIntCShift_cong c).isPure = Bool.true) ∧
    (∀ {Γ : Ob}, Γ.isPure = Bool.true → (complexSeqOfIntCZero_cong (Γ := Γ)).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {a : Γ ⟶ IntComplex} {c : Γ ⟶ IntComplexSeq},
      a.isPure = Bool.true → c.isPure = Bool.true → (complexSeqOfIntCCons_cong a c).isPure = Bool.true) := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have ⟨_, _, _⟩ := icSeq_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfIntCMor_isPure
  have _ := cShiftMor_isPure; have _ := cZeroMor_isPure; have _ := cConsMor_isPure
  have _ := @funExt_isPure; have _ := @cAtShift_isPure; have _ := @cAtZero_isPure
  have ⟨hCZ, hCS⟩ := cAtConsBeta_isPure; have _ := @hCZ; have _ := @hCS
  have ⟨hAS, hAC⟩ := cAtLaws_isPure; have _ := @hAS; have _ := @hAC
  have ⟨_, _, hIS, hIZ, hISu⟩ := icSeqLaws_isPure; have _ := @hIS; have _ := @hIZ; have _ := @hISu
  have _ := @natLeDecidable_isPure; have _ := @natLeAntisym_isPure; have _ := @natZeroLe_isPure
  have _ := @natNotLeToLt_isPure; have _ := @natPosToSucPred_isPure; have _ := predRaw_isPure
  have _ := realCOfRatMor_isPure; have _ := ratOfIntMor_isPure; have _ := intZeroUniv_isPure; have _ := ratZeroUniv_isPure
  have ⟨_, hRZ, _⟩ := @complexHomHelpers_isPure
  have ⟨_, _, _, _, _, _, _⟩ := complexEqHelpers_isPure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ c i hc hi; prove_pure
  · intro Γ c hc; dsimp only [complexSeqOfIntCShift_cong]; prove_pure
  · intro Γ hΓ
    have ⟨hZ, _, _⟩ := complexConsts_isPure hΓ; have ⟨hRZero, _⟩ := hRZ hΓ
    dsimp only [complexSeqOfIntCZero_cong]; prove_pure
  · intro Γ a c ha hc
    dsimp only [complexSeqOfIntCCons_cong]; prove_pure

-- ============================================================
-- 4. Homogeneous Exact Horner Evaluation `homPolyEval` & Bridge Spec
-- ============================================================

abbrev HomEvalArgs : Ob := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat)
abbrev HomEvalOut  : Ob := IntComplex ×ₜ Ob.nat

def homPolyEvalCombine : (HomEvalOut ×ₜ HomEvalArgs) ⟶ HomEvalOut :=
  let rRec := Mor.fst (X := HomEvalOut) (Y := HomEvalArgs)
  let args := Mor.snd (X := HomEvalOut) (Y := HomEvalArgs)
  let c := Mor.fst ∘ args
  let w := Mor.fst ∘ (Mor.snd ∘ args)
  let S := Mor.snd ∘ (Mor.snd ∘ args)
  let val := Mor.fst ∘ rRec
  let spow := Mor.snd ∘ rRec
  let nextSpow := S *ₙ spow
  Mor.pair (intCAddT (intCScaleNatT nextSpow (icAt c natZeroT)) (intCMulT w val)) nextSpow

private theorem homPolyEvalCombine_isPure : homPolyEvalCombine.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := intOb_isPure
  have ⟨_, _, _⟩ := icSeq_isPure
  have ⟨_, hCA, _, hCM, hCS⟩ := intCOps_isPure
  dsimp only [homPolyEvalCombine]; prove_pure

def homPolyEvalStepBody :
    ((HomEvalOut ^ₜ HomEvalArgs) ×ₜ HomEvalArgs) ⟶ HomEvalOut :=
  let p : ((HomEvalOut ^ₜ HomEvalArgs) ×ₜ HomEvalArgs) ⟶ (HomEvalOut ^ₜ HomEvalArgs) := Mor.fst
  let args : ((HomEvalOut ^ₜ HomEvalArgs) ×ₜ HomEvalArgs) ⟶ HomEvalArgs := Mor.snd
  let c := Mor.fst ∘ args
  let w := Mor.fst ∘ (Mor.snd ∘ args)
  let S := Mor.snd ∘ (Mor.snd ∘ args)
  homPolyEvalCombine ∘ Mor.pair (Mor.eval ∘ Mor.pair p (Mor.pair (icShift c) (Mor.pair w S))) args

def homPolyEvalCurried : Ob.nat ⟶ (HomEvalOut ^ₜ HomEvalArgs) :=
  let zBody : (Ob.top ×ₜ HomEvalArgs) ⟶ HomEvalOut :=
    Mor.pair (icAt (Mor.fst ∘ Mor.snd) natZeroT) (natNumT 1)
  Mor.natRec (Mor.curry zBody) (Mor.curry homPolyEvalStepBody)

private theorem homPolyEvalCurried_isPure :
    homPolyEvalStepBody.isPure = Bool.true ∧ homPolyEvalCurried.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := intOb_isPure
  have ⟨_, _, _⟩ := icSeq_isPure
  have _ := homPolyEvalCombine_isPure
  have hB : homPolyEvalStepBody.isPure = Bool.true := by dsimp only [homPolyEvalStepBody]; prove_pure
  exact ⟨hB, by prove_pure⟩

def homPolyEvalMor : (Ob.nat ×ₜ HomEvalArgs) ⟶ HomEvalOut := Mor.delay fun () =>
  Mor.uncurry homPolyEvalCurried

theorem homPolyEvalMor_isPure : homPolyEvalMor.isPure = Bool.true := by
  have ⟨_, hC⟩ := homPolyEvalCurried_isPure
  dsimp only [homPolyEvalMor]; exact Mor.delay_isPure (by prove_pure)

def homPolyEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (w : Γ ⟶ IntComplex) (S : Γ ⟶ Ob.nat) :
    Γ ⟶ HomEvalOut :=
  homPolyEvalMor ∘ Mor.pair d (Mor.pair c (Mor.pair w S))

theorem homPolyEval_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq}
    {w : Γ ⟶ IntComplex} {S : Γ ⟶ Ob.nat}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hw : w.isPure = Bool.true) (hS : S.isPure = Bool.true) :
    (homPolyEval d c w S).isPure = Bool.true := by
  have _ := homPolyEvalMor_isPure; prove_pure

def homPolyEvalSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w : Γ ⟶ IntComplex) (S : Γ ⟶ Ob.nat) :
    (homPolyEval d c w S ∘ σ) ≅ homPolyEval (d ∘ σ) (c ∘ σ) (w ∘ σ) (S ∘ σ) :=
  Protop.Proof.ass homPolyEvalMor (Mor.pair d (Mor.pair c (Mor.pair w S))) σ ⟫
  Proof.compCongR homPolyEvalMor
    (Protop.Proof.pairComp d (Mor.pair c (Mor.pair w S)) σ ⟫
     Protop.Proof.pairCong (Protop.Proof.refl _)
       (Protop.Proof.pairComp c (Mor.pair w S) σ ⟫
        Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.pairComp w S σ)))

def homPolyEvalCong {Γ : Ob} {d₁ d₂ : Γ ⟶ Ob.nat} {c₁ c₂ : Γ ⟶ IntComplexSeq}
    {w₁ w₂ : Γ ⟶ IntComplex} {S₁ S₂ : Γ ⟶ Ob.nat}
    (hd : d₁ ≅ d₂) (hc : c₁ ≅ c₂) (hw : w₁ ≅ w₂) (hS : S₁ ≅ S₂) :
    homPolyEval d₁ c₁ w₁ S₁ ≅ homPolyEval d₂ c₂ w₂ S₂ :=
  Proof.compCongR homPolyEvalMor (Protop.Proof.pairCong hd (Protop.Proof.pairCong hc (Protop.Proof.pairCong hw hS)))

private def homPolyEvalEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (w : Γ ⟶ IntComplex) (S : Γ ⟶ Ob.nat) :
    homPolyEval d c w S ≅ (Mor.eval ∘ Mor.pair (homPolyEvalCurried ∘ d) (Mor.pair c (Mor.pair w S))) :=
  Protop.Proof.ass Mor.eval (Mor.pair (homPolyEvalCurried ∘ Mor.fst) Mor.snd) (Mor.pair d (Mor.pair c (Mor.pair w S))) ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp (homPolyEvalCurried ∘ Mor.fst) Mor.snd (Mor.pair d (Mor.pair c (Mor.pair w S))) ⟫
     Protop.Proof.pairCong
       (Protop.Proof.ass homPolyEvalCurried Mor.fst _ ⟫ Proof.compCongR homPolyEvalCurried (Protop.Proof.pair1 _ _))
       (Protop.Proof.pair2 _ _))

private def homPolyEvalZero {Γ : Ob} (c : Γ ⟶ IntComplexSeq) (w : Γ ⟶ IntComplex) (S : Γ ⟶ Ob.nat) :
    homPolyEval natZeroT c w S ≅ Mor.pair (icAt c natZeroT) (natNumT 1) :=
  let zBody : (Ob.top ×ₜ HomEvalArgs) ⟶ HomEvalOut :=
    Mor.pair (icAt (Mor.fst ∘ Mor.snd) natZeroT) (natNumT 1)
  let σ := Mor.pair (Mor.bang Γ) (Mor.pair c (Mor.pair w S))
  homPolyEvalEval natZeroT c w S ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass homPolyEvalCurried Mor.zero (Mor.bang Γ)) ⟫
       Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry homPolyEvalStepBody)) (Mor.bang Γ))
      (Protop.Proof.refl _)) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) (Mor.pair c (Mor.pair w S)) ⟫
  Protop.Proof.pairComp _ _ σ ⟫
  Protop.Proof.pairCong
    (icAtSubst σ (Mor.fst ∘ Mor.snd) natZeroT ⟫
     icAtCong (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 c (Mor.pair w S))
       (natZeroSubst σ))
    (natNumSubst 1 σ)

private def homPolyEvalSuc {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (w : Γ ⟶ IntComplex) (S : Γ ⟶ Ob.nat) :
    homPolyEval (natSucT d) c w S ≅
      let rRec := homPolyEval d (icShift c) w S
      let nextSpow := S *ₙ (Mor.snd ∘ rRec)
      Mor.pair (intCAddT (intCScaleNatT nextSpow (icAt c natZeroT)) (intCMulT w (Mor.fst ∘ rRec))) nextSpow :=
  let zBody : (Ob.top ×ₜ HomEvalArgs) ⟶ HomEvalOut :=
    Mor.pair (icAt (Mor.fst ∘ Mor.snd) natZeroT) (natNumT 1)
  let σ := Mor.pair (homPolyEvalCurried ∘ d) (Mor.pair c (Mor.pair w S))
  let eqC : ((Mor.fst (X := IntComplexSeq) (Y := IntComplex ×ₜ Ob.nat) ∘ Mor.snd) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 c (Mor.pair w S)
  let eqWS : ((Mor.snd (X := IntComplexSeq) (Y := IntComplex ×ₜ Ob.nat) ∘ Mor.snd) ∘ σ) ≅ Mor.pair w S :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair2 c (Mor.pair w S)
  let eqW : ((Mor.fst (X := IntComplex) (Y := Ob.nat) ∘ (Mor.snd ∘ Mor.snd)) ∘ σ) ≅ w :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst eqWS ⟫ Protop.Proof.pair1 w S
  let eqS : ((Mor.snd (X := IntComplex) (Y := Ob.nat) ∘ (Mor.snd ∘ Mor.snd)) ∘ σ) ≅ S :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd eqWS ⟫ Protop.Proof.pair2 w S
  let eqRec : ((Mor.eval ∘ Mor.pair Mor.fst (Mor.pair (icShift (Mor.fst ∘ Mor.snd))
        (Mor.pair (Mor.fst ∘ (Mor.snd ∘ Mor.snd)) (Mor.snd ∘ (Mor.snd ∘ Mor.snd))))) ∘ σ) ≅
      homPolyEval d (icShift c) w S :=
    Protop.Proof.ass Mor.eval _ σ ⟫
    Proof.compCongR Mor.eval
      (Protop.Proof.pairComp Mor.fst _ σ ⟫
       Protop.Proof.pairCong (Protop.Proof.pair1 _ _)
         (Protop.Proof.pairComp (icShift _) _ σ ⟫
          Protop.Proof.pairCong (icShiftSubst σ (Mor.fst ∘ Mor.snd) ⟫ icShiftCong eqC)
            (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqW eqS))) ⟫
    Protop.Proof.sym (homPolyEvalEval d (icShift c) w S)
  let eqArgs : (Mor.snd (X := HomEvalOut ^ₜ HomEvalArgs) (Y := HomEvalArgs) ∘ σ) ≅ Mor.pair c (Mor.pair w S) :=
    Protop.Proof.pair2 _ _
  let τ : Γ ⟶ (HomEvalOut ×ₜ HomEvalArgs) := Mor.pair (homPolyEval d (icShift c) w S) (Mor.pair c (Mor.pair w S))
  let eqTau : (Mor.pair _ Mor.snd ∘ σ) ≅ τ :=
    Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqRec eqArgs
  let eqTRec : (Mor.fst (X := HomEvalOut) (Y := HomEvalArgs) ∘ τ) ≅ homPolyEval d (icShift c) w S :=
    Protop.Proof.pair1 _ _
  let eqTArgs : (Mor.snd (X := HomEvalOut) (Y := HomEvalArgs) ∘ τ) ≅ Mor.pair c (Mor.pair w S) :=
    Protop.Proof.pair2 _ _
  let eqTC : ((Mor.fst ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs)) ∘ τ) ≅ c :=
    Protop.Proof.ass Mor.fst Mor.snd τ ⟫ Proof.compCongR Mor.fst eqTArgs ⟫ Protop.Proof.pair1 c (Mor.pair w S)
  let eqTWS : ((Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs)) ∘ τ) ≅ Mor.pair w S :=
    Protop.Proof.ass Mor.snd Mor.snd τ ⟫ Proof.compCongR Mor.snd eqTArgs ⟫ Protop.Proof.pair2 c (Mor.pair w S)
  let eqTW : ((Mor.fst ∘ (Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs))) ∘ τ) ≅ w :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) τ ⟫ Proof.compCongR Mor.fst eqTWS ⟫ Protop.Proof.pair1 w S
  let eqTS : ((Mor.snd ∘ (Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs))) ∘ τ) ≅ S :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) τ ⟫ Proof.compCongR Mor.snd eqTWS ⟫ Protop.Proof.pair2 w S
  let eqNextSpow : (((Mor.snd ∘ (Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs))) *ₙ (Mor.snd ∘ Mor.fst)) ∘ τ) ≅
      (S *ₙ (Mor.snd ∘ homPolyEval d (icShift c) w S)) :=
    binComp mul τ _ _ ⟫ binCong mul eqTS (Protop.Proof.ass Mor.snd Mor.fst τ ⟫ Proof.compCongR Mor.snd eqTRec)
  let eqC0 : (icAt (Mor.fst ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs)) natZeroT ∘ τ) ≅ icAt c natZeroT :=
    icAtSubst τ (Mor.fst ∘ Mor.snd) natZeroT ⟫ icAtCong eqTC (natZeroSubst τ)
  let eqLeft : (intCScaleNatT _ (icAt (Mor.fst ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs)) natZeroT) ∘ τ) ≅
      intCScaleNatT (S *ₙ (Mor.snd ∘ homPolyEval d (icShift c) w S)) (icAt c natZeroT) :=
    binComp intCScaleNat τ _ _ ⟫ binCong intCScaleNat eqNextSpow eqC0
  let eqRight : (intCMulT (Mor.fst ∘ (Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := HomEvalArgs))) (Mor.fst ∘ Mor.fst) ∘ τ) ≅
      intCMulT w (Mor.fst ∘ homPolyEval d (icShift c) w S) :=
    binComp intCMul τ _ _ ⟫ binCong intCMul eqTW (Protop.Proof.ass Mor.fst Mor.fst τ ⟫ Proof.compCongR Mor.fst eqTRec)
  let eqFst : (intCAddT _ _ ∘ τ) ≅
      intCAddT (intCScaleNatT (S *ₙ (Mor.snd ∘ homPolyEval d (icShift c) w S)) (icAt c natZeroT))
        (intCMulT w (Mor.fst ∘ homPolyEval d (icShift c) w S)) :=
    binComp intCAdd τ _ _ ⟫ binCong intCAdd eqLeft eqRight
  homPolyEvalEval (natSucT d) c w S ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (Protop.Proof.sym (Protop.Proof.ass homPolyEvalCurried Mor.suc d) ⟫
       Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry homPolyEvalStepBody)) d ⟫
       Protop.Proof.ass (Mor.curry homPolyEvalStepBody) homPolyEvalCurried d)
      (Protop.Proof.refl _)) ⟫
  Protop.Proof.betaExp homPolyEvalStepBody (homPolyEvalCurried ∘ d) (Mor.pair c (Mor.pair w S)) ⟫
  Protop.Proof.ass homPolyEvalCombine _ σ ⟫
  Proof.compCongR homPolyEvalCombine eqTau ⟫
  Protop.Proof.pairComp _ _ τ ⟫
  Protop.Proof.pairCong eqFst eqNextSpow

private def homPolyEval_specUniv :
    Valid (forallₜ (X := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat))
      (let d := Mor.fst (X := Ob.nat) (Y := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat))
       let p := Mor.snd (X := Ob.nat) (Y := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat))
       let c := Mor.fst ∘ p; let w := Mor.fst ∘ (Mor.snd ∘ p); let prec := Mor.snd ∘ (Mor.snd ∘ p)
       let res := homPolyEval d c w (natPow2T prec)
       (natZeroT <ₙ Mor.snd ∘ res) ∧ₜ
       (complexOfIntC (Mor.fst ∘ res) =ₜ
         (complexOfNat (Mor.snd ∘ res) *ℂ polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))))) :=
  Protop.Proof.delayFalse (fun () =>
    let Param := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat)
    let d0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.fst
    let c0 : (Ob.nat ×ₜ Param) ⟶ IntComplexSeq := Mor.fst ∘ Mor.snd
    let w0 : (Ob.nat ×ₜ Param) ⟶ IntComplex := Mor.fst ∘ (Mor.snd ∘ Mor.snd)
    let prec0 : (Ob.nat ×ₜ Param) ⟶ Ob.nat := Mor.snd ∘ (Mor.snd ∘ Mor.snd)
    let res0 := homPolyEval d0 c0 w0 (natPow2T prec0)
    let z0 := complexOfRatC (ratCOfDyadic prec0 w0)
    let body : Pred (Ob.nat ×ₜ Param) :=
      (natZeroT <ₙ Mor.snd ∘ res0) ∧ₜ
      (complexOfIntC (Mor.fst ∘ res0) =ₜ (complexOfNat (Mor.snd ∘ res0) *ℂ polyEval d0 (complexSeqOfIntC c0) z0))
    let φ : Pred Ob.nat := forallₜ (X := Param) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := Param)
      let p : (Ob.top ×ₜ Param) ⟶ Param := Mor.snd
      let c' := Mor.fst (X := IntComplexSeq) ∘ p
      let w' := Mor.fst (X := IntComplex) ∘ (Mor.snd ∘ p)
      let prec' := Mor.snd (X := IntComplex) ∘ (Mor.snd ∘ p)
      let S' := natPow2T prec'
      let z' := complexOfRatC (ratCOfDyadic prec' w')
      let hdM : (d0 ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫ Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫
        Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hcM : (c0 ∘ m) ≅ c' := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let hWP : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ p) :=
        Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let hwM : (w0 ∘ m) ≅ w' := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst hWP
      let hpM : (prec0 ∘ m) ≅ prec' := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd hWP
      let eqRes : (res0 ∘ m) ≅ Mor.pair (icAt c' natZeroT) (natNumT 1) :=
        homPolyEvalSubst m _ _ _ _ ⟫ homPolyEvalCong hdM hcM hwM (Protop.Proof.ass pow2 prec0 m ⟫ Proof.compCongR pow2 hpM) ⟫
        homPolyEvalZero c' w' S'
      let eqP1 : ((natZeroT <ₙ Mor.snd ∘ res0) ∘ m) ≅ (natZeroT <ₙ natNumT 1) :=
        natLtSubst m _ _ ⟫ natLtCong (natZeroSubst m) (Protop.Proof.ass Mor.snd res0 m ⟫ Proof.compCongR Mor.snd eqRes ⟫ Protop.Proof.pair2 _ _)
      let eqZ : (z0 ∘ m) ≅ z' :=
        complexOfRatCSubst m _ ⟫ complexOfRatCCong (ratCOfDyadicSubst m prec0 w0 ⟫ ratCOfDyadicCong hpM hwM)
      let eqPoly : ((polyEval d0 (complexSeqOfIntC c0) z0) ∘ m) ≅ complexOfIntC (icAt c' natZeroT) :=
        polyEvalSubst m _ _ _ ⟫
        polyEvalCong hdM (Protop.Proof.ass complexSeqOfIntCMor c0 m ⟫ Proof.compCongR complexSeqOfIntCMor hcM) eqZ ⟫
        polyEvalZero (complexSeqOfIntC c') z' ⟫
        complexSeqOfIntCAt_cong c' natZeroT
      let eqL : (complexOfIntC (Mor.fst ∘ res0) ∘ m) ≅ complexOfIntC (icAt c' natZeroT) :=
        complexOfIntCSubst m _ ⟫ complexOfIntCCong (Protop.Proof.ass Mor.fst res0 m ⟫ Proof.compCongR Mor.fst eqRes ⟫ Protop.Proof.pair1 _ _)
      let eqR : ((complexOfNat (Mor.snd ∘ res0) *ℂ polyEval d0 (complexSeqOfIntC c0) z0) ∘ m) ≅
          (complexOneT *ℂ complexOfIntC (icAt c' natZeroT)) :=
        binComp complexMul m _ _ ⟫
        binCong complexMul
          (Protop.Proof.ass complexOfRealMor _ m ⟫ Proof.compCongR complexOfRealMor (realCOfNatSubst m _ ⟫
            Proof.compCongR realCOfNatMor (Protop.Proof.ass Mor.snd res0 m ⟫ Proof.compCongR Mor.snd eqRes ⟫ Protop.Proof.pair2 _ _)) ⟫
            complexOfNatOne_cong)
          eqPoly
      let h1 : Valid (natZeroT (Γ := Ob.top ×ₜ Param) <ₙ natNumT 1) :=
        validOfTtEntails (predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))
          (natZeroLtSuc tt natZeroT))
      let h2 : Valid (complexOfIntC (icAt c' natZeroT) =ₜ (complexOneT *ℂ complexOfIntC (icAt c' natZeroT))) :=
        eqOfProof (complexPoly1 (complexOfIntC (icAt c' natZeroT)) (.atom 0) (.mul .one (.atom 0)) rfl)
      let eqBodyM : (body ∘ m) ≅ ((natZeroT <ₙ natNumT 1) ∧ₜ (complexOfIntC (icAt c' natZeroT) =ₜ (complexOneT *ℂ complexOfIntC (icAt c' natZeroT)))) :=
        andSubst m _ _ ⟫ andCong eqP1 (eqSubstMap m _ _ ⟫ eqCongTerm eqL eqR)
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym eqBodyM) (andIntroValid h1 h2)))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := Param)
      let d := d0; let c := c0; let w := w0; let prec := prec0
      let S := natPow2T prec; let z := z0
      let σIH := Mor.pair d (Mor.pair (icShift c) (Mor.pair w prec))
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d body) (entailsSubst Mor.fst (entailsRefl φ)))
        (Mor.pair (icShift c) (Mor.pair w prec))
      let hcS : (c0 ∘ σIH) ≅ icShift c :=
        Protop.Proof.ass Mor.fst Mor.snd σIH ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair1 (icShift c) _
      let hWPS : ((Mor.snd ∘ Mor.snd) ∘ σIH) ≅ Mor.pair w prec :=
        Protop.Proof.ass Mor.snd Mor.snd σIH ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d _) ⟫ Protop.Proof.pair2 (icShift c) _
      let hwS : (w0 ∘ σIH) ≅ w := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.fst hWPS ⟫ Protop.Proof.pair1 w prec
      let hpS : (prec0 ∘ σIH) ≅ prec := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σIH ⟫ Proof.compCongR Mor.snd hWPS ⟫ Protop.Proof.pair2 w prec
      let eqZ_IH : (z0 ∘ σIH) ≅ z :=
        complexOfRatCSubst σIH _ ⟫ complexOfRatCCong (ratCOfDyadicSubst σIH prec0 w0 ⟫ ratCOfDyadicCong hpS hwS)
      let recS := homPolyEval d (icShift c) w S
      let eqResIH : (res0 ∘ σIH) ≅ recS :=
        homPolyEvalSubst σIH _ _ _ _ ⟫ homPolyEvalCong (Protop.Proof.pair1 d _) hcS hwS (Protop.Proof.ass pow2 prec0 σIH ⟫ Proof.compCongR pow2 hpS)
      let eqIHSub :=
        Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id _) ⟫
        Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id _ ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId _)) ⟫
        andSubst σIH _ _ ⟫ andCong
          (natLtSubst σIH _ _ ⟫ natLtCong (natZeroSubst σIH) (Protop.Proof.ass Mor.snd res0 σIH ⟫ Proof.compCongR Mor.snd eqResIH))
          (eqSubstMap σIH _ _ ⟫ eqCongTerm
            (complexOfIntCSubst σIH _ ⟫ complexOfIntCCong (Protop.Proof.ass Mor.fst res0 σIH ⟫ Proof.compCongR Mor.fst eqResIH))
            (binComp complexMul σIH _ _ ⟫ binCong complexMul
              (Protop.Proof.ass complexOfRealMor _ σIH ⟫ Proof.compCongR complexOfRealMor (realCOfNatSubst σIH _ ⟫
                Proof.compCongR realCOfNatMor (Protop.Proof.ass Mor.snd res0 σIH ⟫ Proof.compCongR Mor.snd eqResIH)))
              (polyEvalSubst σIH _ _ _ ⟫ polyEvalCong (Protop.Proof.pair1 d _)
                (Protop.Proof.ass complexSeqOfIntCMor c0 σIH ⟫ Proof.compCongR complexSeqOfIntCMor hcS) eqZ_IH)))
      let hIH := entailsCong (Protop.Proof.refl _) eqIHSub hElim
      let hIH1 := andElim1Ctx hIH
      let hIH2 := andElim2Ctx hIH
      let spow := Mor.snd ∘ recS
      let val := Mor.fst ∘ recS
      let nextSpow := S *ₙ spow
      let hSpowPos : (φ ∘ Mor.fst) ⊢ₜ (natZeroT <ₙ nextSpow) :=
        natMulPosOfPos (pow2Pos (φ ∘ Mor.fst) prec) hIH1
      let P' := polyEval d (complexSeqOfIntC (icShift c)) z
      let PS := complexOfNat S; let SP := complexOfNat spow; let NSP := complexOfNat nextSpow
      let C0 := complexOfIntC (icAt c natZeroT); let W := complexOfIntC w
      let eqProd : (NSP *ℂ polyEval (natSucT d) (complexSeqOfIntC c) z) ≅
          ((NSP *ℂ C0) +ℂ ((PS *ℂ z) *ℂ (SP *ℂ P'))) :=
        let eqR := polyEvalCong (Protop.Proof.refl (natSucT d)) (Protop.Proof.refl _) (Protop.Proof.refl z) ⟫
          polyEvalSuc d (complexSeqOfIntC c) z ⟫
          binCong complexAdd (complexSeqOfIntCAt_cong c natZeroT)
            (binCong complexMul (Protop.Proof.refl z)
              (polyEvalCong (Protop.Proof.refl d) (Protop.Proof.sym (complexSeqOfIntCShift_cong c)) (Protop.Proof.refl z)))
        let step1 : (NSP *ℂ (C0 +ℂ (z *ℂ P'))) ≅ ((NSP *ℂ C0) +ℂ (NSP *ℂ (z *ℂ P'))) :=
          complexPoly4 NSP C0 z P'
            (.mul (.atom 0) (.add (.atom 1) (.mul (.atom 2) (.atom 3))))
            (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.mul (.atom 2) (.atom 3)))) rfl
        let step2 : ((PS *ℂ SP) *ℂ (z *ℂ P')) ≅ ((PS *ℂ z) *ℂ (SP *ℂ P')) :=
          complexPoly4 PS SP z P'
            (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 2) (.atom 3)))
            (.mul (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 3))) rfl
        binCong complexMul (Protop.Proof.refl NSP) eqR ⟫ step1 ⟫
        binCong complexAdd (Protop.Proof.refl (NSP *ℂ C0))
          (binCong complexMul (Protop.Proof.sym (complexOfNatMul_cong S spow)) (Protop.Proof.refl (z *ℂ P')) ⟫ step2)
      let hAlgL : (φ ∘ Mor.fst) ⊢ₜ (complexOfIntC (intCAddT (intCScaleNatT nextSpow (icAt c natZeroT)) (intCMulT w val)) =ₜ
          ((NSP *ℂ C0) +ℂ (W *ℂ complexOfIntC val))) :=
        eqSymm (eqTrans
          (eqBinCong complexAdd (complexOfIntCScaleNatEq _ nextSpow (icAt c natZeroT)) (complexOfIntCMulEq _ w val))
          (complexOfIntCAddEq _ _ _))
      let hAlgMid : (φ ∘ Mor.fst) ⊢ₜ (((NSP *ℂ C0) +ℂ (W *ℂ complexOfIntC val)) =ₜ ((NSP *ℂ C0) +ℂ ((PS *ℂ z) *ℂ (SP *ℂ P')))) :=
        eqBinCong complexAdd (eqReflEntails _ _)
          (eqBinCong complexMul (entailsOfValid _ (eqOfProof (Protop.Proof.sym (complexOfRatC_dyadic_scale prec w)))) hIH2)
      let hEqStep : (φ ∘ Mor.fst) ⊢ₜ
          (complexOfIntC (intCAddT (intCScaleNatT nextSpow (icAt c natZeroT)) (intCMulT w val)) =ₜ
           (NSP *ℂ polyEval (natSucT d) (complexSeqOfIntC c) z)) :=
        eqTrans (eqTrans hAlgL hAlgMid) (entailsOfValid _ (eqOfProof (Protop.Proof.sym eqProd)))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hcM : (c0 ∘ m) ≅ c := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let hWPM : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ Mor.snd) :=
        Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId Mor.snd)
      let hwM : (w0 ∘ m) ≅ w := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst hWPM
      let hpM : (prec0 ∘ m) ≅ prec := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd hWPM
      let eqZ_M : (z0 ∘ m) ≅ z :=
        complexOfRatCSubst m _ ⟫ complexOfRatCCong (ratCOfDyadicSubst m prec0 w0 ⟫ ratCOfDyadicCong hpM hwM)
      let eqResM := homPolyEvalSubst m _ _ _ _ ⟫
        homPolyEvalCong hdM hcM hwM (Protop.Proof.ass pow2 prec0 m ⟫ Proof.compCongR pow2 hpM) ⟫
        homPolyEvalSuc d c w S
      let eqP1M := natLtSubst m _ _ ⟫
        natLtCong (natZeroSubst m) (Protop.Proof.ass Mor.snd res0 m ⟫ Proof.compCongR Mor.snd eqResM ⟫ Protop.Proof.pair2 _ _)
      let eqP2M := eqSubstMap m _ _ ⟫ eqCongTerm
        (complexOfIntCSubst m _ ⟫ complexOfIntCCong (Protop.Proof.ass Mor.fst res0 m ⟫ Proof.compCongR Mor.fst eqResM ⟫ Protop.Proof.pair1 _ _))
        (binComp complexMul m _ _ ⟫ binCong complexMul
          (Protop.Proof.ass complexOfRealMor _ m ⟫ Proof.compCongR complexOfRealMor (realCOfNatSubst m _ ⟫
            Proof.compCongR realCOfNatMor (Protop.Proof.ass Mor.snd res0 m ⟫ Proof.compCongR Mor.snd eqResM ⟫ Protop.Proof.pair2 _ _)))
          (polyEvalSubst m _ _ _ ⟫ polyEvalCong hdM (Protop.Proof.ass complexSeqOfIntCMor c0 m ⟫ Proof.compCongR complexSeqOfIntCMor hcM) eqZ_M))
      let eqBodyM := andSubst m _ _ ⟫ andCong eqP1M eqP2M
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) (andIntro hSpowPos hEqStep)))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem homPolyEval_specUniv_isPure : homPolyEval_specUniv.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure
  have ⟨_, hC⟩ := homPolyEvalCurried_isPure; have _ := hC; have _ := homPolyEvalMor_isPure
  have _ := homPolyEvalCombine_isPure
  have _ := polyEvalMor_isPure; have _ := cShiftMor_isPure
  have ⟨hSh, _, _⟩ := icSeq_isPure; have _ := hSh
  have ⟨hAS, hAC, hASh, _, _⟩ := icSeqLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @hASh
  have _ := complexOfIntCMor_isPure; have _ := complexOfRatCMor_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := ratOfIntMor_isPure; have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have ⟨_, hCA, hCM, _⟩ := complexOps_isPure; have _ := @complexPoly1_isPure; have _ := @complexPoly4_isPure
  have _ := complexRingOps_isPure; have _ := @complexPowLaws_isPure; have _ := @pow2Pos_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @natMulPosOfPos_isPure; have _ := @natIndClosed_isPure
  have ⟨hC1, hC2, hC3, hC4, hC5⟩ := @complexHomHelpers_isPure
  have _ := @hC1; have _ := @hC2; have _ := @hC3; have _ := @hC4; have _ := @hC5
  have ⟨hSAt, hSSh, _, _⟩ := @complexSeqOfIntCLaws_isPure; have _ := @hSAt; have _ := @hSSh
  have ⟨_, _, hPZ, hPSuc⟩ := polyEvalLaws_isPure; have _ := @hPZ; have _ := @hPSuc
  have ⟨_, _⟩ := cAtLaws_isPure
  have ⟨_, _, _, _, _⟩ := intCOps_isPure
  have _ := complexConstEmbed_isPure.1
  dsimp only [homPolyEval_specUniv]; exact Protop.Proof.delayFalse_isPure (by prove_pure)

/-- Exact correspondence between `homPolyEval` and `ComplexFTA.polyEval` at dyadic precision `prec`. -/
def homPolyEval_spec {Γ : Ob} (θ : Pred Γ) (d prec : Γ ⟶ Ob.nat)
    (c : Γ ⟶ IntComplexSeq) (w : Γ ⟶ IntComplex) :
    let S := natPow2T prec
    let res := homPolyEval d c w S
    let z := complexOfRatC (ratCOfDyadic prec w)
    θ ⊢ₜ ((natZeroT <ₙ Mor.snd ∘ res) ∧ₜ
          (complexOfIntC (Mor.fst ∘ res) =ₜ (complexOfNat (Mor.snd ∘ res) *ℂ polyEval d (complexSeqOfIntC c) z))) :=
  let S := natPow2T prec
  let res := homPolyEval d c w S
  let arg := Mor.pair c (Mor.pair w prec)
  let σ := Mor.pair d arg
  let d0 : (Ob.nat ×ₜ (IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat))) ⟶ Ob.nat := Mor.fst
  let p := Mor.snd (X := Ob.nat) (Y := IntComplexSeq ×ₜ (IntComplex ×ₜ Ob.nat))
  let c0 := Mor.fst ∘ p; let w0 := Mor.fst ∘ (Mor.snd ∘ p); let prec0 := Mor.snd ∘ (Mor.snd ∘ p)
  let hd : (d0 ∘ σ) ≅ d := Protop.Proof.pair1 d arg
  let hc : (c0 ∘ σ) ≅ c := Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d arg) ⟫ Protop.Proof.pair1 c _
  let hWP : ((Mor.snd ∘ Mor.snd) ∘ σ) ≅ Mor.pair w prec :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d arg) ⟫ Protop.Proof.pair2 c _
  let hw : (w0 ∘ σ) ≅ w := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst hWP ⟫ Protop.Proof.pair1 w prec
  let hp : (prec0 ∘ σ) ≅ prec := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd hWP ⟫ Protop.Proof.pair2 w prec
  let eqZ : (complexOfRatC (ratCOfDyadic prec0 w0) ∘ σ) ≅ complexOfRatC (ratCOfDyadic prec w) :=
    complexOfRatCSubst σ _ ⟫ complexOfRatCCong (ratCOfDyadicSubst σ prec0 w0 ⟫ ratCOfDyadicCong hp hw)
  let eqRes : (homPolyEval d0 c0 w0 (natPow2T prec0) ∘ σ) ≅ res :=
    homPolyEvalSubst σ _ _ _ _ ⟫ homPolyEvalCong hd hc hw (Protop.Proof.ass pow2 prec0 σ ⟫ Proof.compCongR pow2 hp)
  let eqSub :=
    Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id arg) ⟫
    Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id arg ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId arg)) ⟫
    andSubst σ _ _ ⟫ andCong
      (natLtSubst σ _ _ ⟫ natLtCong (natZeroSubst σ) (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqRes))
      (eqSubstMap σ _ _ ⟫ eqCongTerm
        (complexOfIntCSubst σ _ ⟫ complexOfIntCCong (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst eqRes))
        (binComp complexMul σ _ _ ⟫ binCong complexMul
          (Protop.Proof.ass complexOfRealMor _ σ ⟫ Proof.compCongR complexOfRealMor (realCOfNatSubst σ _ ⟫
            Proof.compCongR realCOfNatMor (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqRes)))
          (polyEvalSubst σ _ _ _ ⟫ polyEvalCong hd (Protop.Proof.ass complexSeqOfIntCMor c0 σ ⟫ Proof.compCongR complexSeqOfIntCMor hc) eqZ)))
  let hElim := forallElim (entailsCong (Protop.Proof.refl θ) (forallSubst d _) (entailsOfValid θ (validSubst d homPolyEval_specUniv))) arg
  entailsCong (Protop.Proof.refl θ) eqSub hElim

theorem homPolyEval_spec_isPure {Γ : Ob} {θ : Pred Γ} {d prec : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {w : Γ ⟶ IntComplex}
    (hθ : θ.isPure = Bool.true) (hd : d.isPure = Bool.true) (hp : prec.isPure = Bool.true)
    (hc : c.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (homPolyEval_spec θ d prec c w).isPure = Bool.true := by
  have _ := hθ; have _ := hd; have _ := hp; have _ := hc; have _ := hw
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := homPolyEval_specUniv_isPure; have _ := homPolyEvalMor_isPure; have _ := polyEvalMor_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfIntCMor_isPure; have _ := complexOfRatCMor_isPure
  have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure
  have _ := ratMul_isPure; have _ := pow2_isPure; have ⟨_, _, hM, _⟩ := complexOps_isPure
  have _ := complexConstEmbed_isPure.1
  dsimp only [homPolyEval_spec]; prove_pure

-- ============================================================
-- 5. Linear `L1` Residual Certificate `homIsSmall` & Soundness
-- ============================================================

/-- Certified residual threshold check: returns `1` iff `(|Re val| + |Im val|) * eDen < eNum * spow`. -/
def homIsSmall {Γ : Ob} (val : Γ ⟶ IntComplex) (spow eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natLtBoolT (intCL1T val *ₙ eDen) (eNum *ₙ spow)

theorem homIsSmall_isPure {Γ : Ob} {val : Γ ⟶ IntComplex} {spow eNum eDen : Γ ⟶ Ob.nat}
    (hv : val.isPure = Bool.true) (hs : spow.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hd : eDen.isPure = Bool.true) :
    (homIsSmall val spow eNum eDen).isPure = Bool.true := by
  have _ := (intCTerms_isPure.1 hv).2.2.2.2
  exact natLtBoolT_isPure (by prove_pure) (by prove_pure)

/-- Euclidean modulus of an embedded `IntComplex` is bounded by its integer L1 norm. -/
def complexAbs_ofIntC_le_L1 {Γ : Ob} (θ : Pred Γ) (val : Γ ⟶ IntComplex) :
    θ ⊢ₜ (complexAbs (complexOfIntC val) ≤c realCOfNat (intCL1T val)) :=
  let vx := intCRe val; let vy := intCIm val
  let ax := realCOfNat (intAbsT vx); let ay := realCOfNat (intAbsT vy)
  let sqEq (a : Γ ⟶ ℤₜ) :
      θ ⊢ₜ ((realCOfNat (intAbsT a) *c realCOfNat (intAbsT a)) =ₜ (realCOfRat (ratOfInt a) *c realCOfRat (ratOfInt a))) :=
    let h1 := eqCong realCOfRatMor (eqCong ratOfIntMor (intAbsSqEq (θ := θ) a))
    let eqL : (realCOfNat (intAbsT a) *c realCOfNat (intAbsT a)) ≅
        realCOfRat (ratOfInt (intOfNat (intAbsT a) *ᵢ intOfNat (intAbsT a))) :=
      binCong realCMul (Protop.Proof.ass realCOfRatMor ratOfNatMor _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.ass ratOfIntMor intOfNatMor _))
        (Protop.Proof.ass realCOfRatMor ratOfNatMor _ ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.ass ratOfIntMor intOfNatMor _)) ⟫
      realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong _ _)
    let eqR : (realCOfRat (ratOfInt a) *c realCOfRat (ratOfInt a)) ≅ realCOfRat (ratOfInt (a *ᵢ a)) :=
      realCOfRatMul_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntMul_cong a a)
    eqTrans (entailsOfValid θ (eqOfProof eqL)) (eqTrans h1 (entailsOfValid θ (eqOfProof (Protop.Proof.sym eqR))))
  let hAbsSq : θ ⊢ₜ ((complexAbs (complexOfIntC val) *c complexAbs (complexOfIntC val)) =ₜ
      ((ax *c ax) +c (ay *c ay))) :=
    let pNS := complexNormSqDef_cong (complexOfIntC val) ⟫
      binCong realCAdd (binCong realCMul (complexReOfIntC val) (complexReOfIntC val))
        (binCong realCMul (complexImOfIntC val) (complexImOfIntC val))
    eqTrans (complexAbsSq (complexOfIntC val))
      (eqTrans (entailsOfValid θ (eqOfProof pNS)) (eqSymm (eqBinCong realCAdd (sqEq vx) (sqEq vy))))
  let hCrossNN : θ ⊢ₜ (realCZeroT ≤c ((ax *c ay) +c (ax *c ay))) :=
    let hM := realCMulNonneg (realCZeroLeOfNat θ (intAbsT vx)) (realCZeroLeOfNat θ (intAbsT vy))
    predCong (realCLeCong (realCPoly1 ax (.add .zero .zero) .zero rfl) (Protop.Proof.refl _))
      (realCAddLeMono hM hM)
  let pSqrL : ((ax *c ax +c ay *c ay) +c realCZeroT) ≅ (ax *c ax +c ay *c ay) :=
    rAddZeroR_cong realCRingOps _
  let pSqrR : ((ax *c ax +c ay *c ay) +c ((ax *c ay) +c (ax *c ay))) ≅ ((ax +c ay) *c (ax +c ay)) :=
    realCPoly2 ax ay
      (.add (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))))
      (.mul (.add (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1))) rfl
  let hSqLe := predCong (realCLeCong pSqrL pSqrR)
    (realCAddLeMono (realCLeRefl θ (ax *c ax +c ay *c ay)) hCrossNN)
  let eqSum : (ax +c ay) ≅ realCOfNat (intCL1T val) :=
    binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor _) (Protop.Proof.ass realCOfRatMor ratOfNatMor _) ⟫
    realCOfRatAdd_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfNatAdd_cong _ _) ⟫
    Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (intCL1T val))
  let hSqLeAbs := predCong (realCLeCong (Protop.Proof.refl _) (binCong realCMul eqSum eqSum))
    (predEqCongL realCLeOp (eqSymm hAbsSq) ((ax +c ay) *c (ax +c ay)) hSqLe)
  realCLeOfSqLe (complexAbsNonneg θ (complexOfIntC val)) (realCZeroLeOfNat θ (intCL1T val)) hSqLeAbs

theorem complexAbs_ofIntC_le_L1_isPure {Γ : Ob} {θ : Pred Γ} {val : Γ ⟶ IntComplex}
    (hθ : θ.isPure = Bool.true) (hv : val.isPure = Bool.true) :
    (complexAbs_ofIntC_le_L1 θ val).isPure = Bool.true := by
  have _ := hθ; have _ := hv
  have _ := intAbs_isPure; have _ := intOfNatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := ratOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := complexAbsMor_isPure; have _ := complexNormSqMor_isPure; have _ := complexOfIntCMor_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @intAbsSqEq_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @ratOfIntMul_cong_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @complexNormSqDef_cong_isPure; have _ := @complexAbsSq_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCZeroLeOfNat_isPure
  have ⟨_, _, _, _, _, _, hMNN, _, _, _, _, _, _, hCSqLe⟩ := realCOrderTransfers_isPure
  have _ := @hMNN; have _ := @hCSqLe
  have _ := @realCAddLeMono_isPure
  dsimp only [complexAbs_ofIntC_le_L1]; prove_pure

/-- Soundness of `homIsSmall`: if `homIsSmall val spow eNum eDen = 1`, `eDen > 0`, `spow > 0`,
    and `val = spow * P` over `ℂ`, then `complexAbs P < eNum / eDen`. -/
def homIsSmall_sound {Γ : Ob} {θ : Pred Γ} (val : Γ ⟶ IntComplex) (spow eNum eDen : Γ ⟶ Ob.nat)
    (P : Γ ⟶ ℂ)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hSpow : θ ⊢ₜ (natZeroT <ₙ spow))
    (hSmall : θ ⊢ₜ (homIsSmall val spow eNum eDen =ₜ natNumT 1))
    (hPoly : θ ⊢ₜ (complexOfIntC val =ₜ (complexOfNat spow *ℂ P))) :
    θ ⊢ₜ (complexAbs P <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let εRat := ratPair (intOfNat eNum) (natPredT eDen)
  let ε := realCOfRat εRat
  let hSucDen : θ ⊢ₜ (natSucT (natPredT eDen) =ₜ eDen) := natPosToSucPred hDen
  let hCrossDen : θ ⊢ₜ (((intOfNat eNum *ᵢ intOfNat eDen) *ᵢ ratDen (natZeroT (Γ := Γ))) =ₜ
      (intOfNat eNum *ᵢ ratDen (dProd (natPredT eDen) natZeroT))) :=
    let hDenEq : θ ⊢ₜ (ratDen (dProd (natPredT eDen) natZeroT) =ₜ intOfNat eDen) :=
      eqTrans (entailsOfValid θ (eqOfProof (ratDen_dProd_cong (natPredT eDen) natZeroT ⟫
          binCong intMul (Protop.Proof.refl _) ratDenZero_cong ⟫ intMulOneR_cong _)))
        (eqCong intOfNatMor hSucDen)
    eqTrans
      (entailsOfValid θ (eqOfProof (binCong intMul (Protop.Proof.refl _) ratDenZero_cong ⟫ intMulOneR_cong _)))
      (eqSymm (eqBinCong intMul (eqReflEntails θ (intOfNat eNum)) hDenEq))
  let hRatEpsDen : θ ⊢ₜ ((εRat *ᵣ ratOfNat eDen) =ₜ ratOfNat eNum) :=
    predCong (Protop.Proof.sym (eqCongTerm (binCong ratMul (Protop.Proof.refl εRat) (ratOfNatPair_cong eDen) ⟫
        ratMulPair_cong (intOfNat eNum) (natPredT eDen) (intOfNat eDen) natZeroT)
      (ratOfNatPair_cong eNum)))
      (ratPairSound hCrossDen)
  let hRealEpsDen : θ ⊢ₜ ((ε *c realCOfNat eDen) =ₜ realCOfNat eNum) :=
    eqTrans (entailsOfValid θ (eqOfProof (binCong realCMul (Protop.Proof.refl ε) (Protop.Proof.ass realCOfRatMor ratOfNatMor eDen) ⟫
        realCOfRatMul_cong εRat (ratOfNat eDen))))
      (eqTrans (eqCong realCOfRatMor hRatEpsDen) (entailsOfValid θ (eqOfProof (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor eNum)))))
  let hNatLt : θ ⊢ₜ ((intCL1T val *ₙ eDen) <ₙ (eNum *ₙ spow)) := natLtOfLtBoolEqOne hSmall
  let hRealLt : θ ⊢ₜ ((realCOfNat (intCL1T val) *c realCOfNat eDen) <c (realCOfNat eNum *c realCOfNat spow)) :=
    predCong (realCLtCong (Protop.Proof.sym (realCOfNatMul_cong (intCL1T val) eDen)) (Protop.Proof.sym (realCOfNatMul_cong eNum spow)))
      (iffValidBwd (realCOfNatLtIff (intCL1T val *ₙ eDen) (eNum *ₙ spow)) hNatLt)
  let hAbsValEq : θ ⊢ₜ (complexAbs (complexOfIntC val) =ₜ (realCOfNat spow *c complexAbs P)) :=
    eqTrans (eqCong complexAbsMor hPoly)
      (eqTrans (complexAbsMul θ (complexOfNat spow) P)
        (eqBinCong realCMul (complexAbsOfRealNonneg (realCZeroLeOfNat θ spow)) (eqReflEntails θ (complexAbs P))))
  let hAbsLeL1 : θ ⊢ₜ ((realCOfNat spow *c complexAbs P) ≤c realCOfNat (intCL1T val)) :=
    predEqCongL realCLeOp hAbsValEq (realCOfNat (intCL1T val)) (complexAbs_ofIntC_le_L1 θ val)
  let hScaledLe : θ ⊢ₜ (((realCOfNat spow *c complexAbs P) *c realCOfNat eDen) ≤c (realCOfNat (intCL1T val) *c realCOfNat eDen)) :=
    realCMulLeMonoR hAbsLeL1 (realCZeroLeOfNat θ eDen)
  let hScaledLt : θ ⊢ₜ (((realCOfNat spow *c complexAbs P) *c realCOfNat eDen) <c (realCOfNat eNum *c realCOfNat spow)) :=
    realCLtOfLeOfLt hScaledLe hRealLt
  let kNat := spow *ₙ eDen
  let K := realCOfNat kNat
  let pLHS : (K *c complexAbs P) ≅ ((realCOfNat spow *c complexAbs P) *c realCOfNat eDen) :=
    binCong realCMul (Protop.Proof.sym (realCOfNatMul_cong spow eDen)) (Protop.Proof.refl _) ⟫
    realCPoly3 (realCOfNat spow) (realCOfNat eDen) (complexAbs P)
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl
  let hRHS : θ ⊢ₜ ((K *c ε) =ₜ (realCOfNat eNum *c realCOfNat spow)) :=
    eqTrans
      (eqBinCong realCMul (entailsOfValid θ (eqOfProof (Protop.Proof.sym (realCOfNatMul_cong spow eDen)))) (eqReflEntails θ ε))
      (eqTrans
        (entailsOfValid θ (eqOfProof (realCPoly3 (realCOfNat spow) (realCOfNat eDen) ε
          (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 2) (.atom 1)) (.atom 0)) rfl)))
        (eqBinCong realCMul hRealEpsDen (eqReflEntails θ (realCOfNat spow))))
  let hKLt : θ ⊢ₜ ((K *c complexAbs P) <c (K *c ε)) :=
    predEqCongR realCLtOp (K *c complexAbs P) (eqSymm hRHS)
      (predCong (realCLtCong (Protop.Proof.sym pLHS) (Protop.Proof.refl _)) hScaledLt)
  let qK := ratOfNat kNat
  let qInv := ratInvTotalT qK
  let rInv := realCOfRat qInv
  let hKPosNat : θ ⊢ₜ (natZeroT <ₙ kNat) := natMulPosOfPos hSpow hDen
  let hQPos : θ ⊢ₜ (ratZeroT <ᵣ qK) := ratOfNatPosOfPos hKPosNat
  let hQInvPos : θ ⊢ₜ (ratZeroT <ᵣ qInv) := ratInvPos hQPos
  let hRInvPos : θ ⊢ₜ (realCZeroT <c rInv) :=
    predCong (realCLtCong realCOfRatZero_cong (Protop.Proof.refl _)) (iffValidBwd (realCOfRatLtIff ratZeroT qInv) hQInvPos)
  let hQNeZero : θ ⊢ₜ (¬ₜ (qK =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) hQPos)))
  let hQMulInv : θ ⊢ₜ ((qK *ᵣ qInv) =ₜ ratOneT) := ratMulInvR hQNeZero
  let hRMulInv : θ ⊢ₜ ((rInv *c K) =ₜ realCOneT) :=
    let eqMul : (rInv *c K) ≅ realCOfRat (qK *ᵣ qInv) :=
      binCong realCMul (Protop.Proof.refl rInv) (Protop.Proof.ass realCOfRatMor ratOfNatMor kNat) ⟫
      realCOfRatMul_cong qInv qK ⟫ Proof.compCongR realCOfRatMor (ratMulComm_cong qInv qK)
    eqTrans (entailsOfValid θ (eqOfProof eqMul))
      (eqTrans (eqCong realCOfRatMor hQMulInv) (entailsOfValid θ (eqOfProof (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOneUniv (Mor.bang Γ))))))
  let hInvLt := realCMulLtMonoL hRInvPos hKLt
  let pCancel (x : Γ ⟶ ℝ_C) : (rInv *c (K *c x)) ≅ ((rInv *c K) *c x) :=
    realCPoly3 rInv K x (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl
  let hInvAssoc := predCong (realCLtCong (pCancel (complexAbs P)) (pCancel ε)) hInvLt
  let hOneLt := predEqCongR realCLtOp (realCOneT *c complexAbs P)
    (eqBinCong realCMul hRMulInv (eqReflEntails θ ε))
    (predEqCongL realCLtOp (eqBinCong realCMul hRMulInv (eqReflEntails θ (complexAbs P))) ((rInv *c K) *c ε) hInvAssoc)
  predCong (realCLtCong (rMulOneL_cong realCRingOps (complexAbs P)) (rMulOneL_cong realCRingOps ε)) hOneLt

theorem homIsSmall_sound_isPure {Γ : Ob} {θ : Pred Γ} {val : Γ ⟶ IntComplex}
    {spow eNum eDen : Γ ⟶ Ob.nat} {P : Γ ⟶ ℂ}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)} {hSpow : θ ⊢ₜ (natZeroT <ₙ spow)}
    {hSmall : θ ⊢ₜ (homIsSmall val spow eNum eDen =ₜ natNumT 1)}
    {hPoly : θ ⊢ₜ (complexOfIntC val =ₜ (complexOfNat spow *ℂ P))}
    (hd : hDen.isPure = Bool.true) (hs : hSpow.isPure = Bool.true)
    (hm : hSmall.isPure = Bool.true) (hp : hPoly.isPure = Bool.true) :
    (homIsSmall_sound val spow eNum eDen P hDen hSpow hSmall hPoly).isPure = Bool.true := by
  have hθ := entails_ant_isPure hd
  have _ := hθ
  have _ := ratComplexOb_isPure; have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure
  have _ := ratOfNatMor_isPure; have _ := ratOfIntMor_isPure; have _ := ratInvTotal_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := complexAbsMor_isPure; have _ := complexOfIntCMor_isPure
  have _ := realCMul_isPure; have _ := realCOneUniv_isPure; have _ := ratOneUniv_isPure
  have _ := ratZeroUniv_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := ratLtOp_isPure; have _ := ratMul_isPure; have _ := intMul_isPure
  have _ := realCRingOps_isPure; have _ := ratRingOps_isPure
  have _ := @realCPoly3_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @rMulComm_cong_isPure (R := ℚₜ)
  have _ := @natPosToSucPred_isPure; have _ := @ratDen_dProd_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := @ratOfNatPair_cong_isPure; have _ := @ratMulPair_cong_isPure; have _ := @ratPairSound_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @realCOfNatMul_cong_isPure
  have _ := @natLtOfLtBoolEqOne_isPure; have _ := @realCOfNatLtIff_isPure
  have _ := @complexAbsMul_isPure; have _ := @complexAbsOfRealNonneg_isPure
  have _ := @complexAbs_ofIntC_le_L1_isPure; have _ := @natMulPosOfPos_isPure
  have _ := @ratOfNatPosOfPos_isPure; have _ := @ratInvPos_isPure; have _ := @ratMulInvR_isPure
  have _ := @ratLtIrrefl_isPure; have _ := @realCOfRatLtIff_isPure
  have ⟨_, _, _, _, _, _, _, hMLtM, hMLeM, _, _, _, _, _⟩ := realCOrderTransfers_isPure
  have _ := @hMLtM; have _ := @hMLeM
  have _ := @realCLtOfLeOfLt_isPure
  have hΓ := Ob.dom_isPure_of_mor hθ
  have ⟨_, hRZ, _⟩ := complexHomHelpers_isPure; have ⟨hRZero, _⟩ := hRZ hΓ; have _ := hRZero
  have _ := (complexConsts_isPure hΓ).1
  have _ := intRingOps_isPure; have _ := complexConstEmbed_isPure.1
  have _ := @realCZeroLeOfNat_isPure
  dsimp only [homIsSmall_sound]; prove_pure

-- ============================================================
-- 6. Adaptive Dyadic Local-Descent Solver `complexFTASolveRat`
-- ============================================================

-- Discrete unquotiented Nat-pair representation for fast native CEK search.
-- Outputs are converted back to `IntComplex` and certified via `homPolyEval_spec`.
abbrev RawZ     : Ob := Ob.nat ×ₜ Ob.nat
abbrev RawIC    : Ob := RawZ ×ₜ RawZ
abbrev RawICSeq : Ob := RawIC ^ₜ Ob.nat

abbrev RawHomArgs : Ob := RawICSeq ×ₜ (RawIC ×ₜ Ob.nat)
abbrev RawHomOut  : Ob := RawIC ×ₜ Ob.nat

def rawZNormMor : RawZ ⟶ RawZ :=
  Mor.pair (Mor.fst -ₙ Mor.snd) (Mor.snd -ₙ Mor.fst)

def rawZAddMor : (RawZ ×ₜ RawZ) ⟶ RawZ :=
  rawZNormMor ∘ Mor.pair ((Mor.fst ∘ Mor.fst) +ₙ (Mor.fst ∘ Mor.snd))
                         ((Mor.snd ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.snd))

def rawZNegMor : RawZ ⟶ RawZ :=
  Mor.pair Mor.snd Mor.fst

def rawZMulMor : (RawZ ×ₜ RawZ) ⟶ RawZ :=
  let a1 := Mor.fst ∘ (Mor.fst (X := RawZ) (Y := RawZ))
  let b1 := Mor.snd ∘ (Mor.fst (X := RawZ) (Y := RawZ))
  let a2 := Mor.fst ∘ (Mor.snd (X := RawZ) (Y := RawZ))
  let b2 := Mor.snd ∘ (Mor.snd (X := RawZ) (Y := RawZ))
  rawZNormMor ∘ Mor.pair ((a1 *ₙ a2) +ₙ (b1 *ₙ b2)) ((a1 *ₙ b2) +ₙ (b1 *ₙ a2))

def rawZScaleNatMor : (Ob.nat ×ₜ RawZ) ⟶ RawZ :=
  Mor.pair (Mor.fst *ₙ (Mor.fst ∘ Mor.snd)) (Mor.fst *ₙ (Mor.snd ∘ Mor.snd))

def rawICAddMor : (RawIC ×ₜ RawIC) ⟶ RawIC :=
  Mor.pair (rawZAddMor ∘ Mor.pair (Mor.fst ∘ Mor.fst) (Mor.fst ∘ Mor.snd))
           (rawZAddMor ∘ Mor.pair (Mor.snd ∘ Mor.fst) (Mor.snd ∘ Mor.snd))

def rawICAddT {Γ : Ob} (u v : Γ ⟶ RawIC) : Γ ⟶ RawIC :=
  rawICAddMor ∘ Mor.pair u v

def rawICMulMor : (RawIC ×ₜ RawIC) ⟶ RawIC :=
  let x1 := Mor.fst ∘ (Mor.fst (X := RawIC) (Y := RawIC))
  let y1 := Mor.snd ∘ (Mor.fst (X := RawIC) (Y := RawIC))
  let x2 := Mor.fst ∘ (Mor.snd (X := RawIC) (Y := RawIC))
  let y2 := Mor.snd ∘ (Mor.snd (X := RawIC) (Y := RawIC))
  Mor.pair
    (rawZAddMor ∘ Mor.pair (rawZMulMor ∘ Mor.pair x1 x2) (rawZNegMor ∘ (rawZMulMor ∘ Mor.pair y1 y2)))
    (rawZAddMor ∘ Mor.pair (rawZMulMor ∘ Mor.pair x1 y2) (rawZMulMor ∘ Mor.pair y1 x2))

def rawICScaleNatMor : (Ob.nat ×ₜ RawIC) ⟶ RawIC :=
  Mor.pair (rawZScaleNatMor ∘ Mor.pair Mor.fst (Mor.fst ∘ Mor.snd))
           (rawZScaleNatMor ∘ Mor.pair Mor.fst (Mor.snd ∘ Mor.snd))

def rawICL1Mor : RawIC ⟶ Ob.nat :=
  ((Mor.fst ∘ Mor.fst) +ₙ (Mor.snd ∘ Mor.fst)) +ₙ ((Mor.fst ∘ Mor.snd) +ₙ (Mor.snd ∘ Mor.snd))

def rawICOfIntCMor : IntComplex ⟶ RawIC :=
  Mor.pair (Mor.pair (intPosGap ∘ Mor.fst) (intNegGap ∘ Mor.fst))
           (Mor.pair (intPosGap ∘ Mor.snd) (intNegGap ∘ Mor.snd))

def intCOfRawICMor : RawIC ⟶ IntComplex :=
  Mor.pair (intPair (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst))
           (intPair (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd))

def rawICSeqOfIntCSeqMor : IntComplexSeq ⟶ RawICSeq :=
  Mor.curry (rawICOfIntCMor ∘ icAt Mor.fst Mor.snd)

def rawCShiftMor : RawICSeq ⟶ RawICSeq :=
  Mor.curry (Mor.eval ∘ Mor.pair Mor.fst (natSucT Mor.snd))

theorem rawICPrimitives_isPure :
    rawZNormMor.isPure = Bool.true ∧ rawZAddMor.isPure = Bool.true ∧
    rawZNegMor.isPure = Bool.true ∧ rawZMulMor.isPure = Bool.true ∧
    rawZScaleNatMor.isPure = Bool.true ∧ rawICAddMor.isPure = Bool.true ∧
    rawICMulMor.isPure = Bool.true ∧ rawICScaleNatMor.isPure = Bool.true ∧
    rawICL1Mor.isPure = Bool.true ∧ rawICOfIntCMor.isPure = Bool.true ∧
    intCOfRawICMor.isPure = Bool.true ∧ rawICSeqOfIntCSeqMor.isPure = Bool.true ∧
    rawCShiftMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intProj_isPure
  refine ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure,
    by prove_pure, by prove_pure, by prove_pure, by prove_pure, by prove_pure,
    by prove_pure, by prove_pure, by prove_pure⟩

def rawHomCombine : (RawHomOut ×ₜ RawHomArgs) ⟶ RawHomOut :=
  let rRec := Mor.fst (X := RawHomOut) (Y := RawHomArgs)
  let args := Mor.snd (X := RawHomOut) (Y := RawHomArgs)
  let c := Mor.fst ∘ args
  let w := Mor.fst ∘ (Mor.snd ∘ args)
  let S := Mor.snd ∘ (Mor.snd ∘ args)
  let val := Mor.fst ∘ rRec
  let spow := Mor.snd ∘ rRec
  let nextSpow := S *ₙ spow
  let c0 := Mor.eval ∘ Mor.pair c natZeroT
  Mor.pair
    (rawICAddMor ∘ Mor.pair (rawICScaleNatMor ∘ Mor.pair nextSpow c0) (rawICMulMor ∘ Mor.pair w val))
    nextSpow

def rawHomStep : ((RawHomOut ^ₜ RawHomArgs) ×ₜ RawHomArgs) ⟶ RawHomOut :=
  let p := Mor.fst (X := RawHomOut ^ₜ RawHomArgs) (Y := RawHomArgs)
  let args := Mor.snd (X := RawHomOut ^ₜ RawHomArgs) (Y := RawHomArgs)
  let c := Mor.fst ∘ args
  let w := Mor.fst ∘ (Mor.snd ∘ args)
  let S := Mor.snd ∘ (Mor.snd ∘ args)
  rawHomCombine ∘ Mor.pair (Mor.eval ∘ Mor.pair p (Mor.pair (rawCShiftMor ∘ c) (Mor.pair w S))) args

def rawHomEvalCurried : Ob.nat ⟶ (RawHomOut ^ₜ RawHomArgs) :=
  let zBody : (Ob.top ×ₜ RawHomArgs) ⟶ RawHomOut :=
    Mor.pair (Mor.eval ∘ Mor.pair (Mor.fst ∘ Mor.snd) natZeroT) (natNumT 1)
  Mor.natRec (Mor.curry zBody) (Mor.curry rawHomStep)

def rawHomEvalMor : (Ob.nat ×ₜ RawHomArgs) ⟶ RawHomOut :=
  Mor.uncurry rawHomEvalCurried

def rawHomEval {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ RawICSeq) (w : Γ ⟶ RawIC) (S : Γ ⟶ Ob.nat) :
    Γ ⟶ RawHomOut :=
  rawHomEvalMor ∘ Mor.pair d (Mor.pair c (Mor.pair w S))

def rawHomIsSmall {Γ : Ob} (val : Γ ⟶ RawIC) (spow eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  natLtBoolT ((rawICL1Mor ∘ val) *ₙ eDen) (eNum *ₙ spow)

theorem rawHomEval_ops_isPure :
    rawHomCombine.isPure = Bool.true ∧ rawHomStep.isPure = Bool.true ∧
    rawHomEvalCurried.isPure = Bool.true ∧ rawHomEvalMor.isPure = Bool.true := by
  have ⟨_, _, _, _, _, hA, hM, hS, _, _, _, _, hSh⟩ := rawICPrimitives_isPure
  have h1 : rawHomCombine.isPure = Bool.true := by dsimp only [rawHomCombine]; prove_pure
  have h2 : rawHomStep.isPure = Bool.true := by dsimp only [rawHomStep]; prove_pure
  have h3 : rawHomEvalCurried.isPure = Bool.true := by dsimp only [rawHomEvalCurried]; prove_pure
  exact ⟨h1, h2, h3, by dsimp only [rawHomEvalMor]; prove_pure⟩

private abbrev SolverEnv   : Ob := (Ob.nat ×ₜ IntComplexSeq) ×ₜ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))
private abbrev SolverState : Ob := IntComplex ×ₜ Ob.nat

abbrev RawSolverEnv   : Ob := (Ob.nat ×ₜ RawICSeq) ×ₜ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))
abbrev RawSolverState : Ob := RawIC ×ₜ Ob.nat
abbrev RawSolverBest  : Ob := RawIC ×ₜ (Ob.nat ×ₜ Ob.nat)
abbrev RawSolverCtx   : Ob := (RawSolverEnv ×ₜ RawSolverState) ×ₜ RawSolverBest

/-- Shared single-candidate evaluation & selection stage in `RawSolverCtx`. -/
def rawTryCandStep (mkCand : RawSolverState ⟶ RawIC) : RawSolverCtx ⟶ RawSolverCtx :=
  let stageA : RawSolverCtx ⟶ (RawSolverCtx ×ₜ RawIC) :=
    Mor.pair (Mor.id (X := RawSolverCtx)) (mkCand ∘ (Mor.snd ∘ Mor.fst))
  let stageB : (RawSolverCtx ×ₜ RawIC) ⟶ (RawSolverCtx ×ₜ (RawIC ×ₜ Ob.nat)) :=
    let curCtx := Mor.fst (X := RawSolverCtx) (Y := RawIC)
    let wCand  := Mor.snd (X := RawSolverCtx) (Y := RawIC)
    let env'   := Mor.fst ∘ (Mor.fst ∘ curCtx)
    let d'     := Mor.fst ∘ (Mor.fst ∘ env')
    let c'     := Mor.snd ∘ (Mor.fst ∘ env')
    let S'     := Mor.fst ∘ (Mor.snd ∘ env')
    let sNew   := rawICL1Mor ∘ (Mor.fst ∘ rawHomEval d' c' wCand S')
    Mor.pair curCtx (Mor.pair wCand sNew)
  let stageC : (RawSolverCtx ×ₜ (RawIC ×ₜ Ob.nat)) ⟶ RawSolverCtx :=
    let curCtx  := Mor.fst (X := RawSolverCtx) (Y := RawIC ×ₜ Ob.nat)
    let cand    := Mor.snd (X := RawSolverCtx) (Y := RawIC ×ₜ Ob.nat)
    let curBest := Mor.snd (X := RawSolverEnv ×ₜ RawSolverState) (Y := RawSolverBest) ∘ curCtx
    let bScore  := Mor.fst ∘ (Mor.snd ∘ curBest)
    let wNew    := Mor.fst ∘ cand
    let sNew    := Mor.snd ∘ cand
    let nextBest := condObj (natLtBoolT sNew bScore)
      (Mor.pair wNew (Mor.pair sNew (natNumT 1))) curBest
    Mor.pair (Mor.fst ∘ curCtx) nextBest
  stageC ∘ (stageB ∘ stageA)

theorem rawTryCandStep_isPure {mkCand : RawSolverState ⟶ RawIC}
    (hm : mkCand.isPure = Bool.true) :
    (rawTryCandStep mkCand).isPure = Bool.true := by
  have ⟨_, _, _, _, _, _, _, _, hL1, _, _, _, _⟩ := rawICPrimitives_isPure
  have ⟨_, _, _, hHE⟩ := rawHomEval_ops_isPure
  have _ := condNat_isPure; have _ := hm
  have hS : RawSolverCtx.isPure = Bool.true := by prove_pure
  have _ := hS
  have _ := natCaseMor_isPure (Ob.exp_isPure (by prove_pure : RawSolverBest.isPure = Bool.true) Ob.top_isPure)
  dsimp only [rawTryCandStep, rawHomEval]; prove_pure

def rawCandRight : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair Mor.snd natZeroT) (Mor.pair natZeroT natZeroT))

def rawCandLeft : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair natZeroT Mor.snd) (Mor.pair natZeroT natZeroT))

def rawCandUp : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair natZeroT natZeroT) (Mor.pair Mor.snd natZeroT))

def rawCandDown : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair natZeroT natZeroT) (Mor.pair natZeroT Mor.snd))

theorem rawCandDirs_isPure :
    rawCandRight.isPure = Bool.true ∧ rawCandLeft.isPure = Bool.true ∧
    rawCandUp.isPure = Bool.true ∧ rawCandDown.isPure = Bool.true := by
  have ⟨_, _, _, _, _, hA, _, _, _, _, _, _, _⟩ := rawICPrimitives_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

def rawFinishSearchMor : RawSolverCtx ⟶ RawSolverState :=
  let stF      := Mor.snd ∘ (Mor.fst (X := RawSolverEnv ×ₜ RawSolverState) (Y := RawSolverBest))
  let bestF    := Mor.snd (X := RawSolverEnv ×ₜ RawSolverState) (Y := RawSolverBest)
  let wF       := Mor.fst ∘ stF
  let stepF    := Mor.snd ∘ stF
  let bestW    := Mor.fst ∘ bestF
  let improved := Mor.snd ∘ (Mor.snd ∘ bestF)
  let half     := natDivT stepF (natNumT 2)
  let stepNext := natCondT half (natNumT 1) half
  condObj improved (Mor.pair bestW stepF) (Mor.pair wF stepNext)

theorem rawFinishSearchMor_isPure : rawFinishSearchMor.isPure = Bool.true := by
  have _ := condNat_isPure; have _ := natDiv_isPure
  have hS : RawSolverState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hS Ob.top_isPure)
  dsimp only [rawFinishSearchMor]; prove_pure

private def rawDescentStepMor : (RawSolverEnv ×ₜ RawSolverState) ⟶ RawSolverState := Mor.delay fun () =>
  let env  := Mor.fst (X := RawSolverEnv) (Y := RawSolverState)
  let st   := Mor.snd (X := RawSolverEnv) (Y := RawSolverState)
  let d    := Mor.fst ∘ (Mor.fst ∘ env)
  let c    := Mor.snd ∘ (Mor.fst ∘ env)
  let S    := Mor.fst ∘ (Mor.snd ∘ env)
  let ev0  := rawHomEval d c (Mor.fst ∘ st) S
  let p    := Mor.fst (X := RawSolverEnv ×ₜ RawSolverState) (Y := RawHomOut)
  let ev   := Mor.snd (X := RawSolverEnv ×ₜ RawSolverState) (Y := RawHomOut)
  let env' := Mor.fst ∘ p
  let st'  := Mor.snd ∘ p
  let eNum := Mor.fst ∘ (Mor.snd ∘ (Mor.snd ∘ env'))
  let eDen := Mor.snd ∘ (Mor.snd ∘ (Mor.snd ∘ env'))
  let ok0  := rawHomIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
  let init : ((RawSolverEnv ×ₜ RawSolverState) ×ₜ RawHomOut) ⟶ RawSolverCtx :=
    let s0 := rawICL1Mor ∘ (Mor.fst ∘ ev)
    let w0 := Mor.fst ∘ st'
    Mor.pair p (Mor.pair w0 (Mor.pair s0 natZeroT))
  let search : ((RawSolverEnv ×ₜ RawSolverState) ×ₜ RawHomOut) ⟶ RawSolverState :=
    rawFinishSearchMor ∘
      (rawTryCandStep rawCandDown ∘ (rawTryCandStep rawCandUp ∘ (rawTryCandStep rawCandLeft ∘ (rawTryCandStep rawCandRight ∘ init))))
  let stepAfterEval : ((RawSolverEnv ×ₜ RawSolverState) ×ₜ RawHomOut) ⟶ RawSolverState :=
    condObj ok0 st' search
  stepAfterEval ∘ Mor.pair (Mor.id (X := RawSolverEnv ×ₜ RawSolverState)) ev0

private theorem rawDescentStepMor_isPure : rawDescentStepMor.isPure = Bool.true := by
  have ⟨_, _, _, _, _, _, _, _, hL1, _, _, _, _⟩ := rawICPrimitives_isPure
  have ⟨_, _, _, hHE⟩ := rawHomEval_ops_isPure
  have _ := condNat_isPure
  have ⟨hR, hL, hU, hD⟩ := rawCandDirs_isPure
  have _ := rawTryCandStep_isPure hR; have _ := rawTryCandStep_isPure hL
  have _ := rawTryCandStep_isPure hU; have _ := rawTryCandStep_isPure hD
  have _ := rawFinishSearchMor_isPure
  have hS : RawSolverState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hS Ob.top_isPure)
  dsimp only [rawDescentStepMor, rawHomEval, rawHomIsSmall]
  exact Mor.delay_isPure (by prove_pure)

/-- One adaptive dyadic local-descent step: early-stops when `homIsSmall = 1`,
    otherwise checks the 4 cardinal neighbors of `(w, step)` and halves `step` if none strictly improves L1 residual. -/
def homPolyDescentStepMor : (SolverEnv ×ₜ SolverState) ⟶ SolverState := Mor.delay fun () =>
  let env  := Mor.fst (X := SolverEnv) (Y := SolverState)
  let st   := Mor.snd (X := SolverEnv) (Y := SolverState)
  let rawEnv : (SolverEnv ×ₜ SolverState) ⟶ RawSolverEnv :=
    Mor.pair (Mor.pair (Mor.fst ∘ (Mor.fst ∘ env)) (rawICSeqOfIntCSeqMor ∘ (Mor.snd ∘ (Mor.fst ∘ env)))) (Mor.snd ∘ env)
  let rawSt : (SolverEnv ×ₜ SolverState) ⟶ RawSolverState :=
    Mor.pair (rawICOfIntCMor ∘ (Mor.fst ∘ st)) (Mor.snd ∘ st)
  let out := rawDescentStepMor ∘ Mor.pair rawEnv rawSt
  Mor.pair (intCOfRawICMor ∘ (Mor.fst ∘ out)) (Mor.snd ∘ out)

theorem homPolyDescentStepMor_isPure : homPolyDescentStepMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have ⟨_, _, _, _, _, _, _, _, _, hToRaw, hFromRaw, hSeqToRaw, _⟩ := rawICPrimitives_isPure
  have _ := rawDescentStepMor_isPure
  dsimp only [homPolyDescentStepMor]
  exact Mor.delay_isPure (by prove_pure)

private def rawDescentLoopCurried : Ob.nat ⟶ (RawSolverState ^ₜ (RawSolverState ×ₜ RawSolverEnv)) :=
  let zBody : (Ob.top ×ₜ (RawSolverState ×ₜ RawSolverEnv)) ⟶ RawSolverState := Mor.fst ∘ Mor.snd
  let sBody : ((RawSolverState ^ₜ (RawSolverState ×ₜ RawSolverEnv)) ×ₜ (RawSolverState ×ₜ RawSolverEnv)) ⟶ RawSolverState :=
    let curSt := Mor.eval ∘ Mor.pair Mor.fst Mor.snd
    let env := Mor.snd ∘ Mor.snd
    rawDescentStepMor ∘ Mor.pair env curSt
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem rawDescentLoopCurried_isPure : rawDescentLoopCurried.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := rawDescentStepMor_isPure
  prove_pure

/-- Execute `fuel` adaptive 4-direction local-descent steps in `IntComplex` starting from
    `(w0, step0)` at fixed dyadic scale `2^prec`.
    Note: sound when certified (`complexFTASolveCert = 1`), but not complete (can stagnate
    at symmetry saddles such as `z^4 + 1` from `(0, 0)`); see `Protop.Analysis.ComplexFTAFairSolver`. -/
def complexFTASolveDyadic {Γ : Ob} (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w0 : Γ ⟶ IntComplex) (step0 eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ IntComplex :=
  let rawEnv := Mor.pair (Mor.pair d (rawICSeqOfIntCSeqMor ∘ c)) (Mor.pair (natPow2T prec) (Mor.pair eNum eDen))
  let rawSt0 := Mor.pair (rawICOfIntCMor ∘ w0) step0
  intCOfRawICMor ∘ (Mor.fst ∘ (Mor.eval ∘ Mor.pair (rawDescentLoopCurried ∘ fuel) (Mor.pair rawSt0 rawEnv)))

theorem complexFTASolveDyadic_isPure {Γ : Ob} {fuel prec d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex} {step0 eNum eDen : Γ ⟶ Ob.nat}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true) :
    (complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen).isPure = Bool.true := by
  have _ := rawDescentLoopCurried_isPure; have _ := pow2_isPure
  have ⟨_, _, _, _, _, _, _, _, _, hToRaw, hFromRaw, hSeqToRaw, _⟩ := rawICPrimitives_isPure
  prove_pure

/-- Fixed-precision 4-direction local-descent root output in `RatComplex`.
    Sound when `complexFTASolveCert = 1`, not complete; see `Protop.Analysis.ComplexFTAFairSolver`. -/
def complexFTASolveRat {Γ : Ob} (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w0 : Γ ⟶ IntComplex) (step0 eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ RatComplex :=
  ratCOfDyadic prec (complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen)

theorem complexFTASolveRat_isPure {Γ : Ob} {fuel prec d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex} {step0 eNum eDen : Γ ⟶ Ob.nat}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true) :
    (complexFTASolveRat fuel prec d c w0 step0 eNum eDen).isPure = Bool.true :=
  ratCOfDyadic_isPure h2 (complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8)

def homEvalIsSmallMor : (HomEvalOut ×ₜ (Ob.nat ×ₜ Ob.nat)) ⟶ Ob.nat :=
  homIsSmall (Mor.fst ∘ Mor.fst) (Mor.snd ∘ Mor.fst) (Mor.fst ∘ Mor.snd) (Mor.snd ∘ Mor.snd)

theorem homEvalIsSmallMor_isPure : homEvalIsSmallMor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure
  dsimp only [homEvalIsSmallMor, homIsSmall]; prove_pure

def homEvalIsSmallMor_eq {Γ : Ob} (ev : Γ ⟶ HomEvalOut) (eNum eDen : Γ ⟶ Ob.nat) :
    (homEvalIsSmallMor ∘ Mor.pair ev (Mor.pair eNum eDen)) ≅
      homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen :=
  let σ := Mor.pair ev (Mor.pair eNum eDen)
  let eqEv : (Mor.fst (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat) ∘ σ) ≅ ev := Protop.Proof.pair1 _ _
  let eqED : (Mor.snd (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat) ∘ σ) ≅ Mor.pair eNum eDen := Protop.Proof.pair2 _ _
  let eqNum : ((Mor.fst ∘ Mor.snd (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat)) ∘ σ) ≅ eNum :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst eqED ⟫ Protop.Proof.pair1 eNum eDen
  let eqDen : ((Mor.snd ∘ Mor.snd (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat)) ∘ σ) ≅ eDen :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd eqED ⟫ Protop.Proof.pair2 eNum eDen
  let eqVal : ((Mor.fst ∘ Mor.fst (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat)) ∘ σ) ≅ (Mor.fst ∘ ev) :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst eqEv
  let eqSpow : ((Mor.snd ∘ Mor.fst (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat)) ∘ σ) ≅ (Mor.snd ∘ ev) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd eqEv
  let eqL1 : (intCL1T (Mor.fst ∘ (Mor.fst (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat))) ∘ σ) ≅
      intCL1T (Mor.fst ∘ ev) :=
    binComp add σ _ _ ⟫ binCong add
      (Protop.Proof.ass intAbs _ σ ⟫ Proof.compCongR intAbs (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst eqVal))
      (Protop.Proof.ass intAbs _ σ ⟫ Proof.compCongR intAbs (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqVal))
  let eqLHS : ((intCL1T (Mor.fst ∘ (Mor.fst (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat))) *ₙ (Mor.snd ∘ Mor.snd)) ∘ σ) ≅
      (intCL1T (Mor.fst ∘ ev) *ₙ eDen) :=
    binComp mul σ _ _ ⟫ binCong mul eqL1 eqDen
  let eqRHS : (((Mor.fst ∘ Mor.snd (X := HomEvalOut) (Y := Ob.nat ×ₜ Ob.nat)) *ₙ (Mor.snd ∘ Mor.fst)) ∘ σ) ≅
      (eNum *ₙ (Mor.snd ∘ ev)) :=
    binComp mul σ _ _ ⟫ binCong mul eqNum eqSpow
  natLtBoolSubst σ _ _ ⟫
  Proof.compCongR condNat (Protop.Proof.pairCong (binCong monus eqRHS eqLHS) (Protop.Proof.refl _))

theorem homEvalIsSmallMor_eq_isPure {Γ : Ob} {ev : Γ ⟶ HomEvalOut} {eNum eDen : Γ ⟶ Ob.nat}
    (hev : ev.isPure = Bool.true) (hn : eNum.isPure = Bool.true) (hd : eDen.isPure = Bool.true) :
    (homEvalIsSmallMor_eq ev eNum eDen).isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure
  have _ := homEvalIsSmallMor_isPure
  have _ := @natLtBoolSubst_isPure
  dsimp only [homEvalIsSmallMor_eq, homEvalIsSmallMor, homIsSmall]; prove_pure

/-- Residual certificate (`1` iff solver output satisfies certified `L1` error `< eNum / eDen`).
    Sound when `1`; fixed-precision 4-direction descent can return `0` even for solvable polynomials
    (e.g., `z^4 + 1` from origin). Use `Protop.Analysis.ComplexFTAFairSolver` for completeness. -/
def complexFTASolveCert {Γ : Ob} (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w0 : Γ ⟶ IntComplex) (step0 eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
  let ev := homPolyEval d c w (natPow2T prec)
  homEvalIsSmallMor ∘ Mor.pair ev (Mor.pair eNum eDen)

theorem complexFTASolveCert_isPure {Γ : Ob} {fuel prec d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex} {step0 eNum eDen : Γ ⟶ Ob.nat}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true) :
    (complexFTASolveCert fuel prec d c w0 step0 eNum eDen).isPure = Bool.true := by
  have hw := complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := pow2_isPure; have _ := homEvalIsSmallMor_isPure
  have _ := homPolyEval_isPure h3 h4 hw (by prove_pure : (natPow2T prec).isPure = Bool.true)
  dsimp only [complexFTASolveCert]; prove_pure

/-- End-to-end pure soundness certificate: whenever `complexFTASolveCert = 1` and `0 < eDen`,
    `complexAbs (polyEval d (complexSeqOfIntC c) (complexOfRatC (complexFTASolveRat ...))) < eNum / eDen`. -/
def complexFTASolveRat_sound {Γ : Ob} {θ : Pred Γ}
    (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (w0 : Γ ⟶ IntComplex)
    (step0 eNum eDen : Γ ⟶ Ob.nat)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hCert : θ ⊢ₜ (complexFTASolveCert fuel prec d c w0 step0 eNum eDen =ₜ natNumT 1)) :
    θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c)
            (complexOfRatC (complexFTASolveRat fuel prec d c w0 step0 eNum eDen)))
          <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
  let ev := homPolyEval d c w (natPow2T prec)
  let hSpec := homPolyEval_spec θ d prec c w
  let hSmall : θ ⊢ₜ (homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen =ₜ natNumT 1) :=
    predCong (eqCongTerm (homEvalIsSmallMor_eq ev eNum eDen) (Protop.Proof.refl _)) hCert
  homIsSmall_sound (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
    (polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))
    hDen (andElim1Ctx hSpec) hSmall (andElim2Ctx hSpec)

theorem complexFTASolveRat_sound_isPure {Γ : Ob} {θ : Pred Γ}
    {fuel prec d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex}
    {step0 eNum eDen : Γ ⟶ Ob.nat}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    {hCert : θ ⊢ₜ (complexFTASolveCert fuel prec d c w0 step0 eNum eDen =ₜ natNumT 1)}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true)
    (hd : hDen.isPure = Bool.true) (hc : hCert.isPure = Bool.true) :
    (complexFTASolveRat_sound fuel prec d c w0 step0 eNum eDen hDen hCert).isPure = Bool.true := by
  have hθ := entails_ant_isPure hd
  have hw := complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := homPolyEval_spec_isPure hθ h3 h2 h4 hw
  have _ := @homIsSmall_sound_isPure; have _ := @homEvalIsSmallMor_eq_isPure
  have _ := pow2_isPure; have _ := polyEvalMor_isPure; have _ := homPolyEvalMor_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfRatCMor_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure
  have ⟨hIC, _⟩ := intComplexOb_isPure
  dsimp only [complexFTASolveRat_sound]
  exact homIsSmall_sound_isPure hd (by prove_pure) (by prove_pure) (by prove_pure)

private abbrev WithStatusEnv : Ob :=
  (Ob.nat ×ₜ IntComplexSeq) ×ₜ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))

private def withStatusPostMor : (WithStatusEnv ×ₜ IntComplex) ⟶ (RatComplex ×ₜ Ob.nat) :=
  let env  := Mor.fst (X := WithStatusEnv) (Y := IntComplex)
  let w    := Mor.snd (X := WithStatusEnv) (Y := IntComplex)
  let d    := Mor.fst ∘ (Mor.fst ∘ env)
  let c    := Mor.snd ∘ (Mor.fst ∘ env)
  let prec := Mor.fst ∘ (Mor.snd ∘ env)
  let eNum := Mor.fst ∘ (Mor.snd ∘ (Mor.snd ∘ env))
  let eDen := Mor.snd ∘ (Mor.snd ∘ (Mor.snd ∘ env))
  let ev   := homPolyEval d c w (natPow2T prec)
  let ok   := homEvalIsSmallMor ∘ Mor.pair ev (Mor.pair eNum eDen)
  Mor.pair (ratCOfDyadic prec w) ok

private theorem withStatusPostMor_isPure : withStatusPostMor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := homPolyEvalMor_isPure; have _ := pow2_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := homEvalIsSmallMor_isPure
  dsimp only [withStatusPostMor]; prove_pure

/-- Single-pass bundled root and residual certificate `(root, status)` where `status = 1` iff certified.
    Like `complexFTASolveRat`, fixed-precision 4-direction descent can return `status = 0` on symmetry saddles
    (such as `z^4 + 1` from origin); see `Protop.Analysis.ComplexFTAFairSolver` for completeness. -/
def complexFTASolveWithStatus {Γ : Ob} (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w0 : Γ ⟶ IntComplex) (step0 eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ (RatComplex ×ₜ Ob.nat) :=
  let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
  let env := Mor.pair (Mor.pair d c) (Mor.pair prec (Mor.pair eNum eDen))
  withStatusPostMor ∘ Mor.pair env w

theorem complexFTASolveWithStatus_isPure {Γ : Ob} {fuel prec d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex} {step0 eNum eDen : Γ ⟶ Ob.nat}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true) :
    (complexFTASolveWithStatus fuel prec d c w0 step0 eNum eDen).isPure = Bool.true := by
  have _ := complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := withStatusPostMor_isPure
  dsimp only [complexFTASolveWithStatus]; prove_pure

private def complexFTASolveWithStatus_eqs {Γ : Ob}
    (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (w0 : Γ ⟶ IntComplex) (step0 eNum eDen : Γ ⟶ Ob.nat) :
    let res := complexFTASolveWithStatus fuel prec d c w0 step0 eNum eDen
    let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
    let ev := homPolyEval d c w (natPow2T prec)
    (Mor.fst ∘ res ≅ ratCOfDyadic prec w) ×
    (Mor.snd ∘ res ≅ homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen) :=
  let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
  let env := Mor.pair (Mor.pair d c) (Mor.pair prec (Mor.pair eNum eDen))
  let σ := Mor.pair env w
  let eqEnv : (Mor.fst (X := WithStatusEnv) (Y := IntComplex) ∘ σ) ≅ env := Protop.Proof.pair1 _ _
  let eqW : (Mor.snd (X := WithStatusEnv) (Y := IntComplex) ∘ σ) ≅ w := Protop.Proof.pair2 _ _
  let eqDC : ((Mor.fst ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex)) ∘ σ) ≅ Mor.pair d c :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst eqEnv ⟫ Protop.Proof.pair1 _ _
  let eqD : ((Mor.fst ∘ (Mor.fst ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex))) ∘ σ) ≅ d :=
    Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.fst eqDC ⟫ Protop.Proof.pair1 _ _
  let eqC : ((Mor.snd ∘ (Mor.fst ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex))) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.snd eqDC ⟫ Protop.Proof.pair2 _ _
  let eqPNumDen : ((Mor.snd ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex)) ∘ σ) ≅
      Mor.pair prec (Mor.pair eNum eDen) :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd eqEnv ⟫ Protop.Proof.pair2 _ _
  let eqPrec : ((Mor.fst ∘ (Mor.snd ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex))) ∘ σ) ≅ prec :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.fst eqPNumDen ⟫ Protop.Proof.pair1 _ _
  let eqED : ((Mor.snd ∘ (Mor.snd ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex))) ∘ σ) ≅
      Mor.pair eNum eDen :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.snd eqPNumDen ⟫ Protop.Proof.pair2 _ _
  let eqNum : ((Mor.fst ∘ (Mor.snd ∘ (Mor.snd ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex)))) ∘ σ) ≅ eNum :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ (Mor.snd ∘ Mor.fst)) σ ⟫ Proof.compCongR Mor.fst eqED ⟫ Protop.Proof.pair1 _ _
  let eqDen : ((Mor.snd ∘ (Mor.snd ∘ (Mor.snd ∘ Mor.fst (X := WithStatusEnv) (Y := IntComplex)))) ∘ σ) ≅ eDen :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ (Mor.snd ∘ Mor.fst)) σ ⟫ Proof.compCongR Mor.snd eqED ⟫ Protop.Proof.pair2 _ _
  let eqEv : (homPolyEval _ _ _ (natPow2T _) ∘ σ) ≅ homPolyEval d c w (natPow2T prec) :=
    homPolyEvalSubst σ _ _ _ _ ⟫ homPolyEvalCong eqD eqC eqW (Protop.Proof.ass pow2 _ σ ⟫ Proof.compCongR pow2 eqPrec)
  let eqFst : (Mor.fst ∘ (withStatusPostMor ∘ σ)) ≅ ratCOfDyadic prec w :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst withStatusPostMor σ) ⟫
    Proof.compCongL (Protop.Proof.pair1 _ _) σ ⟫
    ratCOfDyadicSubst σ _ _ ⟫ ratCOfDyadicCong eqPrec eqW
  let eqSnd : (Mor.snd ∘ (withStatusPostMor ∘ σ)) ≅
      homIsSmall (Mor.fst ∘ homPolyEval d c w (natPow2T prec))
                 (Mor.snd ∘ homPolyEval d c w (natPow2T prec)) eNum eDen :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd withStatusPostMor σ) ⟫
    Proof.compCongL (Protop.Proof.pair2 _ _) σ ⟫
    Protop.Proof.ass homEvalIsSmallMor _ σ ⟫
    Proof.compCongR homEvalIsSmallMor
      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqEv
        (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqNum eqDen)) ⟫
    homEvalIsSmallMor_eq (homPolyEval d c w (natPow2T prec)) eNum eDen
  (eqFst, eqSnd)

private theorem complexFTASolveWithStatus_eqs_isPure {Γ : Ob}
    {fuel prec d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex}
    {step0 eNum eDen : Γ ⟶ Ob.nat}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true) :
    (complexFTASolveWithStatus_eqs fuel prec d c w0 step0 eNum eDen).1.isPure = Bool.true ∧
    (complexFTASolveWithStatus_eqs fuel prec d c w0 step0 eNum eDen).2.isPure = Bool.true := by
  have hw := complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := withStatusPostMor_isPure
  have _ := homPolyEvalMor_isPure; have _ := pow2_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := homEvalIsSmallMor_isPure; have _ := @homEvalIsSmallMor_eq_isPure
  have _ := @ratOfIntSubst_isPure; have _ := @ratPow2InvSubst_isPure; have _ := @ratPow2InvCong_isPure
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  dsimp only [complexFTASolveWithStatus_eqs, complexFTASolveWithStatus]
  exact ⟨by prove_pure, by prove_pure⟩

/-- Soundness certificate for `complexFTASolveWithStatus`: whenever `status = 1` and `0 < eDen`,
    `complexAbs (polyEval d (complexSeqOfIntC c) (complexOfRatC (Mor.fst ∘ res))) < eNum / eDen`. -/
def complexFTASolveWithStatus_sound {Γ : Ob} {θ : Pred Γ}
    (fuel prec d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (w0 : Γ ⟶ IntComplex)
    (step0 eNum eDen : Γ ⟶ Ob.nat)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hStat : θ ⊢ₜ (Mor.snd ∘ complexFTASolveWithStatus fuel prec d c w0 step0 eNum eDen =ₜ natNumT 1)) :
    θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c)
            (complexOfRatC (Mor.fst ∘ complexFTASolveWithStatus fuel prec d c w0 step0 eNum eDen)))
          <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let w := complexFTASolveDyadic fuel prec d c w0 step0 eNum eDen
  let ev := homPolyEval d c w (natPow2T prec)
  let eqs := complexFTASolveWithStatus_eqs fuel prec d c w0 step0 eNum eDen
  let hSpec := homPolyEval_spec θ d prec c w
  let hSmall : θ ⊢ₜ (homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen =ₜ natNumT 1) :=
    predCong (eqCongTerm eqs.2 (Protop.Proof.refl _)) hStat
  let hRoot := homIsSmall_sound (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
    (polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))
    hDen (andElim1Ctx hSpec) hSmall (andElim2Ctx hSpec)
  predCong (realCLtCong (complexAbsCong (polyEvalCong (Protop.Proof.refl d) (Protop.Proof.refl _)
    (complexOfRatCCong (Protop.Proof.sym eqs.1)))) (Protop.Proof.refl _)) hRoot

theorem complexFTASolveWithStatus_sound_isPure {Γ : Ob} {θ : Pred Γ}
    {fuel prec d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {w0 : Γ ⟶ IntComplex}
    {step0 eNum eDen : Γ ⟶ Ob.nat}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    {hStat : θ ⊢ₜ (Mor.snd ∘ complexFTASolveWithStatus fuel prec d c w0 step0 eNum eDen =ₜ natNumT 1)}
    (h1 : fuel.isPure = Bool.true) (h2 : prec.isPure = Bool.true) (h3 : d.isPure = Bool.true)
    (h4 : c.isPure = Bool.true) (h5 : w0.isPure = Bool.true) (h6 : step0.isPure = Bool.true)
    (h7 : eNum.isPure = Bool.true) (h8 : eDen.isPure = Bool.true)
    (hd : hDen.isPure = Bool.true) (hs : hStat.isPure = Bool.true) :
    (complexFTASolveWithStatus_sound fuel prec d c w0 step0 eNum eDen hDen hStat).isPure = Bool.true := by
  have hθ := entails_ant_isPure hd
  have _ := hθ
  have hw := complexFTASolveDyadic_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := complexFTASolveWithStatus_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have ⟨hEq1, hEq2⟩ := complexFTASolveWithStatus_eqs_isPure h1 h2 h3 h4 h5 h6 h7 h8
  have _ := hEq1; have _ := hEq2
  have _ := homPolyEval_spec_isPure hθ h3 h2 h4 hw
  have _ := @homIsSmall_sound_isPure
  have _ := homPolyEvalMor_isPure; have _ := pow2_isPure; have _ := polyEvalMor_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfRatCMor_isPure; have _ := complexAbsMor_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure; have _ := realCOfRatMor_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure; have _ := realCLtOp_isPure
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure; have _ := complexOb_isPure
  dsimp only [complexFTASolveWithStatus_sound]
  exact predCong_isPure (by prove_pure) (homIsSmall_sound_isPure hd (by prove_pure) (by prove_pure) (by prove_pure))

end Protop.Analysis
