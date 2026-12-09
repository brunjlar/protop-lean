/-
  Protop/Analysis/ComplexFTAFairSolver.lean

  Complete, sound, pure, zero-axiom constructive dyadic FTA solver over
  `IntComplex := ℤₜ ×ₜ ℤₜ` and `RatComplex := ℚₜ ×ₜ ℚₜ`.

  Architecture:
  1. Pure bijective enumerations:
     - Szudzik pairing `szudzikPairMor : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat` and
       `natSqrtT`-based inverse `szudzikUnpairMor`, proved inverse (`szudzikUnpair_pair`).
     - Signed integer zigzag `intToNatMor : ℤₜ ⟶ Ob.nat` and `natToIntMor : Ob.nat ⟶ ℤₜ`,
       proved inverse (`natToInt_intToNat`).
     - Fair dyadic Gaussian-grid enumeration `encodeDyadicMor` / `enumDyadicMor`
       over `(prec, (gx, gy)) : Ob.nat ×ₜ IntComplex`, proved inverse
       (`enumDyadic_encodeDyadic`).
  2. Two-phase hybrid solver (`complexFTASolveFair*`):
     - Phase 1 (fast heuristic): up to `min budget 32` steps per seed of 8-direction local
       descent at dyadic scale `prec = 8` (`S = 256`) across three symmetry-breaking
       seeds `(128, 64)`, `(128, 128)`, and `(0, 0)`, short-circuiting as soon as
       a seed certifies (`rawHomIsSmall = 1`).
     - Phase 2 (complete fallback): fair Szudzik enumeration `fairEnumLoop` over all
       precisions and grid coordinates using exact `homPolyEval` + `homEvalIsSmallMor`,
       skipped lazily via `condObj` when Phase 1 certifies.
  3. Pure soundness (`complexFTASolveFair_sound`, `complexFTASolveFairWithStatus_sound`).
  4. Pure eventual completeness (`complexFTASolveFair_complete`,
     `complexFTASolveFairWithStatus_complete`).

  All definitions and proofs are strictly pure (`isPure = true`) and introduce zero
  Lean axioms. Never imports `Protop.AC` or `Protop.Analysis.RealsAC`.
-/
import Protop.Analysis.ComplexFTASolver

set_option relaxedAutoImplicit false

namespace Protop.Analysis

open Protop Protop.Internal

-- ============================================================
-- 0. Small Pure Arithmetic & Conditional Combinator Helpers
-- ============================================================

private def natAddSubCancelL {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    ((a +ₙ b) -ₙ a) ≅ b :=
  binCong monus (addComm_cong a b) (Protop.Proof.sym (addZeroL_cong a)) ⟫
  monusAddRight_cong b natZeroT a ⟫
  monusZeroR_cong b

private theorem natAddSubCancelL_isPure {Γ : Ob} {a b : Γ ⟶ Ob.nat}
    (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natAddSubCancelL a b).isPure = Bool.true := by
  have _ := ha; have _ := hb
  dsimp only [natAddSubCancelL]; prove_pure

private def natSubPosOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) :
    θ ⊢ₜ ((b -ₙ a) =ₜ natSucT (b -ₙ natSucT a)) :=
  let u := b -ₙ natSucT a
  let hW := natLeAddWitness h
  let hEqB : θ ⊢ₜ ((a +ₙ natSucT u) =ₜ b) :=
    eqTrans (entailsOfValid θ (eqOfProof (natPoly2 a u (.add (.atom 0) (.suc (.atom 1))) (.add (.suc (.atom 0)) (.atom 1))))) hW
  eqTrans (eqBinCong monus (eqSymm hEqB) (eqReflEntails θ a))
    (entailsOfValid θ (eqOfProof (natAddSubCancelL a (natSucT u))))

private theorem natSubPosOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (natSubPosOfLt h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh
  have _ := @natLeAddWitness_isPure; have _ := @natPoly2_isPure; have _ := @natAddSubCancelL_isPure
  dsimp only [natSubPosOfLt]; prove_pure

private def natLtBoolOfLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) :
    θ ⊢ₜ (natLtBoolT a b =ₜ natNumT 1) :=
  let u := b -ₙ natSucT a
  let hSub := natSubPosOfLt h
  eqTrans (eqCong condNat (eqPairIntro hSub (eqReflEntails θ (Mor.pair natZeroT (natNumT 1)))))
    (entailsOfValid θ (eqOfProof (condNatSuc_cong u natZeroT (natNumT 1))))

private theorem natLtBoolOfLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (natLtBoolOfLt h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh
  have _ := condNat_isPure; have _ := @natSubPosOfLt_isPure; have _ := @condNatSuc_cong_isPure
  dsimp only [natLtBoolOfLt]; prove_pure

private def monusSucCong {Γ : Ob} (a b : Γ ⟶ Ob.nat) :
    (natSucT a -ₙ natSucT b) ≅ (a -ₙ b) :=
  binCong monus (natPoly1 a (.suc (.atom 0)) (.add (.atom 0) (.num 1)))
                (natPoly1 b (.suc (.atom 0)) (.add (.atom 0) (.num 1))) ⟫
  monusAddRight_cong a b (natNumT 1)

private def natSucLeMono {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a ≤ₙ b)) : θ ⊢ₜ (natSucT a ≤ₙ natSucT b) :=
  eqTrans (entailsOfValid θ (eqOfProof (monusSucCong a b))) h

private theorem natSucLeMono_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a ≤ₙ b)} (hh : h.isPure = Bool.true) :
    (natSucLeMono h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh; have _ := @natPoly1_isPure
  dsimp only [natSucLeMono, monusSucCong]; prove_pure

private def curryCompConst {Δ Γ X Y : Ob} (σ : Δ ⟶ Γ) (e : Γ ⟶ Y) :
    (Mor.curry (e ∘ Mor.fst (X := Γ) (Y := X)) ∘ σ) ≅ Mor.curry ((e ∘ σ) ∘ Mor.fst) :=
  Proof.curryComp (e ∘ Mor.fst) σ ⟫
  Proof.curryCong
    (Protop.Proof.ass e Mor.fst (σ ×ₘ Mor.id) ⟫
     Proof.compCongR e (Proof.fstProdMap σ Mor.id) ⟫
     Protop.Proof.sym (Protop.Proof.ass e σ Mor.fst))

private theorem curryCompConst_isPure {Δ Γ X Y : Ob} {σ : Δ ⟶ Γ} {e : Γ ⟶ Y}
    (hσ : σ.isPure = Bool.true) (he : e.isPure = Bool.true) (hx : X.isPure = Bool.true) :
    (curryCompConst (X := X) σ e).isPure = Bool.true := by
  have _ := hσ; have _ := he; have _ := hx
  have _ := Ob.dom_isPure_of_mor hσ; have _ := Ob.cod_isPure_of_mor he
  have _ := @Proof.curryComp_isPure; have _ := @Proof.curryCong_isPure
  have _ := @Proof.fstProdMap_isPure
  dsimp only [curryCompConst, prodMap]; prove_pure

private def condObjSubst {Δ Γ X : Ob} (σ : Δ ⟶ Γ) (c : Γ ⟶ Ob.nat) (t e : Γ ⟶ X) :
    (condObj c t e ∘ σ) ≅ condObj (c ∘ σ) (t ∘ σ) (e ∘ σ) :=
  let eqSel : (natCondT c natZeroT (natNumT 1) ∘ σ) ≅ natCondT (c ∘ σ) natZeroT (natNumT 1) :=
    Protop.Proof.ass condNat _ σ ⟫
    Proof.compCongR condNat
      (Protop.Proof.pairComp c _ σ ⟫
       Protop.Proof.pairCong (Protop.Proof.refl (c ∘ σ))
         (Protop.Proof.pairComp natZeroT (natNumT 1) σ ⟫ Protop.Proof.pairCong (natZeroSubst σ) (natNumSubst 1 σ)))
  Protop.Proof.ass Mor.eval _ σ ⟫
  Proof.compCongR Mor.eval
    (Protop.Proof.pairComp _ (Mor.bang Γ) σ ⟫
     Protop.Proof.pairCong
       (natCaseSubst σ _ _ _ ⟫
        natCaseCong eqSel (curryCompConst (X := Ob.top) σ e) (curryCompConst (X := Ob.top) σ t))
       (Proof.bangComp σ))

private theorem condObjSubst_isPure {Δ Γ X : Ob} {σ : Δ ⟶ Γ}
    {c : Γ ⟶ Ob.nat} {t e : Γ ⟶ X}
    (hσ : σ.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (ht : t.isPure = Bool.true) (he : e.isPure = Bool.true) :
    (condObjSubst σ c t e).isPure = Bool.true := by
  have _ := hσ; have _ := hc; have _ := ht; have _ := he
  have hx := Ob.cod_isPure_of_mor ht
  have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure)
  have _ := condNat_isPure
  have _ := @natCaseSubst_isPure (X := X ^ₜ Ob.top)
  have _ := @natCaseCong_isPure (X := X ^ₜ Ob.top)
  have _ := @curryCompConst_isPure
  dsimp only [condObjSubst]; prove_pure

private def condObjCong {Γ X : Ob} {c₁ c₂ : Γ ⟶ Ob.nat} {t₁ t₂ e₁ e₂ : Γ ⟶ X}
    (hc : c₁ ≅ c₂) (ht : t₁ ≅ t₂) (he : e₁ ≅ e₂) :
    condObj c₁ t₁ e₁ ≅ condObj c₂ t₂ e₂ :=
  let eqSel := Proof.compCongR condNat (Protop.Proof.pairCong hc (Protop.Proof.refl _))
  Proof.compCongR Mor.eval
    (Protop.Proof.pairCong
      (natCaseCong eqSel
        (Proof.curryCong (Proof.compCongL he Mor.fst))
        (Proof.curryCong (Proof.compCongL ht Mor.fst)))
      (Protop.Proof.refl (Mor.bang Γ)))

private theorem condObjCong_isPure {Γ X : Ob} {c₁ c₂ : Γ ⟶ Ob.nat} {t₁ t₂ e₁ e₂ : Γ ⟶ X}
    {hc : c₁ ≅ c₂} {ht : t₁ ≅ t₂} {he : e₁ ≅ e₂}
    (h1 : hc.isPure = Bool.true) (h2 : ht.isPure = Bool.true) (h3 : he.isPure = Bool.true) :
    (condObjCong hc ht he).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := h3
  have hx := Ob.cod_isPure_of_mor (Proof.lhs_isPure h2)
  have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure)
  have _ := condNat_isPure
  have _ := @natCaseCong_isPure (X := X ^ₜ Ob.top)
  have _ := @Proof.curryCong_isPure
  dsimp only [condObjCong]; prove_pure

private def condObjEqCong {Γ X : Ob} {θ : Pred Γ} {c₁ c₂ : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (c₁ =ₜ c₂)) (t e : Γ ⟶ X) :
    θ ⊢ₜ (condObj c₁ t e =ₜ condObj c₂ t e) :=
  let eCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (e ∘ Mor.fst)
  let tCur : Γ ⟶ (X ^ₜ Ob.top) := Mor.curry (t ∘ Mor.fst)
  let sel1 := natCondT c₁ natZeroT (natNumT 1)
  let sel2 := natCondT c₂ natZeroT (natNumT 1)
  let hSel : θ ⊢ₜ (sel1 =ₜ sel2) :=
    eqCong condNat (eqPairIntro hc (eqReflEntails θ (Mor.pair natZeroT (natNumT 1))))
  let hCase : θ ⊢ₜ (natCaseT sel1 eCur tCur =ₜ natCaseT sel2 eCur tCur) :=
    eqCong (natCaseMor (X ^ₜ Ob.top)) (eqPairIntro hSel (eqReflEntails θ (Mor.pair eCur tCur)))
  eqCong Mor.eval (eqPairIntro hCase (eqReflEntails θ (Mor.bang Γ)))

private def condObjZeroCtx {Γ X : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (c =ₜ natZeroT)) (t e : Γ ⟶ X) :
    θ ⊢ₜ (condObj c t e =ₜ e) :=
  eqTrans (condObjEqCong hc t e) (entailsOfValid θ (eqOfProof (condObjZero_cong t e)))

private def condObjSucCtx {Γ X : Ob} {θ : Pred Γ} {c k : Γ ⟶ Ob.nat}
    (hc : θ ⊢ₜ (c =ₜ natSucT k)) (t e : Γ ⟶ X) :
    θ ⊢ₜ (condObj c t e =ₜ t) :=
  eqTrans (condObjEqCong hc t e) (entailsOfValid θ (eqOfProof (condObjSuc_cong k t e)))

private theorem condObjCtx_isPure :
    (∀ {Γ X : Ob} {θ : Pred Γ} {c : Γ ⟶ Ob.nat} {hc : θ ⊢ₜ (c =ₜ natZeroT)} {t e : Γ ⟶ X},
      hc.isPure = Bool.true → t.isPure = Bool.true → e.isPure = Bool.true →
      (condObjZeroCtx hc t e).isPure = Bool.true) ∧
    (∀ {Γ X : Ob} {θ : Pred Γ} {c k : Γ ⟶ Ob.nat} {hc : θ ⊢ₜ (c =ₜ natSucT k)} {t e : Γ ⟶ X},
      hc.isPure = Bool.true → k.isPure = Bool.true → t.isPure = Bool.true → e.isPure = Bool.true →
      (condObjSucCtx hc t e).isPure = Bool.true) := by
  have ⟨hCB0, hCB1⟩ := condObjBeta_isPure; have _ := @hCB0; have _ := @hCB1
  refine ⟨fun hhc ht he => ?_, fun hhc hk ht he => ?_⟩
  · have hx := Ob.cod_isPure_of_mor ht
    have _ := Ob.dom_isPure_of_mor ht
    have _ := entails_ant_isPure hhc
    have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure); have _ := condNat_isPure
    dsimp only [condObjZeroCtx, condObjEqCong]; prove_pure
  · have hx := Ob.cod_isPure_of_mor ht
    have _ := Ob.dom_isPure_of_mor ht
    have _ := entails_ant_isPure hhc
    have _ := natCaseMor_isPure (Ob.exp_isPure hx Ob.top_isPure); have _ := condNat_isPure
    dsimp only [condObjSucCtx, condObjEqCong]; prove_pure

private def pairEtaProj {Γ X Y : Ob} (p : Γ ⟶ (X ×ₜ Y)) :
    Mor.pair (Mor.fst ∘ p) (Mor.snd ∘ p) ≅ p :=
  Protop.Proof.sym (Protop.Proof.pairComp Mor.fst Mor.snd p) ⟫
  Proof.compCongL Proof.pairEta p ⟫
  Protop.Proof.leftId p

private theorem pairEtaProj_isPure {Γ X Y : Ob} {p : Γ ⟶ (X ×ₜ Y)} (hp : p.isPure = Bool.true) :
    (pairEtaProj p).isPure = Bool.true := by
  have _ := hp
  have _ := Ob.dom_isPure_of_mor hp
  have hProd := Ob.cod_isPure_of_mor hp
  have _ := @Proof.pairEta_isPure
  dsimp only [pairEtaProj]; prove_pure

-- ============================================================
-- 1. Pure Szudzik Pairing, Signed Zigzag & Dyadic Enumeration
-- ============================================================

/-- Szudzik pairing: `if x < y then y*y + x else x*x + x + y`. -/
def szudzikPairMor : (Ob.nat ×ₜ Ob.nat) ⟶ Ob.nat := Mor.delay fun () =>
  let x := Mor.fst (X := Ob.nat) (Y := Ob.nat)
  let y := Mor.snd (X := Ob.nat) (Y := Ob.nat)
  natCondT (y -ₙ x) (((x *ₙ x) +ₙ x) +ₙ y) ((y *ₙ y) +ₙ x)

def szudzikPairT {Γ : Ob} (x y : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  szudzikPairMor ∘ Mor.pair x y

theorem szudzikPairMor_isPure : szudzikPairMor.isPure = Bool.true := by
  have _ := condNat_isPure
  dsimp only [szudzikPairMor]; exact Mor.delay_isPure (by prove_pure)

theorem szudzikPairT_isPure {Γ : Ob} {x y : Γ ⟶ Ob.nat}
    (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (szudzikPairT x y).isPure = Bool.true := by
  have _ := szudzikPairMor_isPure; prove_pure

private def szudzikPairSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (x y : Γ ⟶ Ob.nat) :
    (szudzikPairT x y ∘ σ) ≅ szudzikPairT (x ∘ σ) (y ∘ σ) :=
  Protop.Proof.ass szudzikPairMor (Mor.pair x y) σ ⟫
  Proof.compCongR szudzikPairMor (Protop.Proof.pairComp x y σ)

/-- Exact inverse to Szudzik pairing using VM-accelerated `natSqrtT`. -/
def szudzikUnpairMor : Ob.nat ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.delay fun () =>
  let s := natSqrtT (Mor.id (X := Ob.nat))
  let r := Mor.id (X := Ob.nat) -ₙ (s *ₙ s)
  let x := natCondT (s -ₙ r) s r
  let y := natCondT (s -ₙ r) (r -ₙ s) s
  Mor.pair x y

def szudzikUnpairT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ (Ob.nat ×ₜ Ob.nat) :=
  szudzikUnpairMor ∘ n

theorem szudzikUnpairMor_isPure : szudzikUnpairMor.isPure = Bool.true := by
  have _ := isqrt_isPure; have _ := condNat_isPure
  dsimp only [szudzikUnpairMor]; exact Mor.delay_isPure (by prove_pure)

theorem szudzikUnpairT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (szudzikUnpairT n).isPure = Bool.true := by
  have _ := szudzikUnpairMor_isPure; prove_pure

private def szudzikUnpairSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) :
    (szudzikUnpairT n ∘ σ) ≅ szudzikUnpairT (n ∘ σ) :=
  Protop.Proof.ass szudzikUnpairMor n σ

private def szudzikUnpairCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} (h : n₁ ≅ n₂) :
    szudzikUnpairT n₁ ≅ szudzikUnpairT n₂ :=
  Proof.compCongR szudzikUnpairMor h

private theorem szudzikSubstCong_isPure :
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {x y : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → x.isPure = Bool.true → y.isPure = Bool.true →
      (szudzikPairSubst σ x y).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat},
      σ.isPure = Bool.true → n.isPure = Bool.true →
      (szudzikUnpairSubst σ n).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {h : n₁ ≅ n₂},
      h.isPure = Bool.true → (szudzikUnpairCong h).isPure = Bool.true) := by
  have _ := szudzikPairMor_isPure; have _ := szudzikUnpairMor_isPure
  exact ⟨fun _ _ _ => by prove_pure, fun _ _ => by prove_pure, fun _ => by prove_pure⟩

/-- Uniqueness of integer square-root bracket: `k² ≤ n < (k+1)² → natSqrtT n = k`. -/
private def natSqrtUnique {Γ : Ob} {θ : Pred Γ} {n k : Γ ⟶ Ob.nat}
    (hLo : θ ⊢ₜ ((k *ₙ k) ≤ₙ n)) (hHi : θ ⊢ₜ (n <ₙ (natSucT k *ₙ natSucT k))) :
    θ ⊢ₜ (natSqrtT n =ₜ k) :=
  natEqEraseDelay fun () =>
    let s := natSqrtT n
    let hSpec := isqrtSpec θ n
    let hsLo := andElim1Ctx hSpec
    let hsHi := andElim2Ctx hSpec
    orElimCtx (entailsOfValid θ (natLeDecidable s k))
      (orElimCtx (entailsOfValid (θ ∧ₜ (s ≤ₙ k)) (natLeDecidable k s))
        (natLeAntisym (entailsTrans (andElim1 _ _) (andElim2 _ _)) (andElim2 _ _))
        (let ant := (θ ∧ₜ (s ≤ₙ k)) ∧ₜ (¬ₜ (k ≤ₙ s))
         let lift {φ : Pred Γ} (h : θ ⊢ₜ φ) : ant ⊢ₜ φ :=
           entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _) h)
         let hsLtK : ant ⊢ₜ (s <ₙ k) := natNotLeToLt (andElim2 _ _)
         let hSqLe : ant ⊢ₜ ((natSucT s *ₙ natSucT s) ≤ₙ (k *ₙ k)) :=
           natMulLeMono hsLtK hsLtK
         let hCont : ant ⊢ₜ (n <ₙ n) :=
           natLtOfLtOfLe (lift hsHi) (natLeTrans hSqLe (lift hLo))
         ffElimCtx (natLtIrrefl hCont) (s =ₜ k)))
      (let ant := θ ∧ₜ (¬ₜ (s ≤ₙ k))
       let lift {φ : Pred Γ} (h : θ ⊢ₜ φ) : ant ⊢ₜ φ := entailsTrans (andElim1 _ _) h
       let hkLtS : ant ⊢ₜ (k <ₙ s) := natNotLeToLt (andElim2 _ _)
       let hSqLe : ant ⊢ₜ ((natSucT k *ₙ natSucT k) ≤ₙ (s *ₙ s)) :=
         natMulLeMono hkLtS hkLtS
       let hCont : ant ⊢ₜ (n <ₙ n) :=
         natLtOfLtOfLe (lift hHi) (natLeTrans hSqLe (lift hsLo))
       ffElimCtx (natLtIrrefl hCont) (s =ₜ k))

private theorem natSqrtUnique_isPure {Γ : Ob} {θ : Pred Γ} {n k : Γ ⟶ Ob.nat}
    {hLo : θ ⊢ₜ ((k *ₙ k) ≤ₙ n)} {hHi : θ ⊢ₜ (n <ₙ (natSucT k *ₙ natSucT k))}
    (h1 : hLo.isPure = Bool.true) (h2 : hHi.isPure = Bool.true) :
    (natSqrtUnique hLo hHi).isPure = Bool.true := by
  have _ := entails_ant_isPure h1
  have _ := @isqrtSpec_isPure; have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure
  have _ := @natMulLeMono_isPure; have _ := @natLtOfLtOfLe_isPure; have _ := @natLeTrans_isPure
  have _ := @natLtIrrefl_isPure; have _ := @natLeAntisym_isPure; have _ := @natEqEraseDelay_isPure
  prove_pure

private def szudzikPairEval {Γ : Ob} (x y : Γ ⟶ Ob.nat) :
    szudzikPairT x y ≅ natCondT (y -ₙ x) (((x *ₙ x) +ₙ x) +ₙ y) ((y *ₙ y) +ₙ x) :=
  let σ := Mor.pair x y
  Protop.Proof.ass condNat _ σ ⟫
  Proof.compCongR condNat
    (Protop.Proof.pairComp (Mor.snd -ₙ Mor.fst) _ σ ⟫
     Protop.Proof.pairCong (binComp monus σ Mor.snd Mor.fst ⟫ binCong monus (Protop.Proof.pair2 x y) (Protop.Proof.pair1 x y))
       (Protop.Proof.pairComp _ _ σ ⟫
        Protop.Proof.pairCong
          (binComp add σ _ Mor.snd ⟫ binCong add (binComp add σ _ Mor.fst ⟫ binCong add (binComp mul σ Mor.fst Mor.fst ⟫ binCong mul (Protop.Proof.pair1 x y) (Protop.Proof.pair1 x y)) (Protop.Proof.pair1 x y)) (Protop.Proof.pair2 x y))
          (binComp add σ _ Mor.fst ⟫ binCong add (binComp mul σ Mor.snd Mor.snd ⟫ binCong mul (Protop.Proof.pair2 x y) (Protop.Proof.pair2 x y)) (Protop.Proof.pair1 x y))))

private def szudzikUnpairEval {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    let s := natSqrtT n
    let r := n -ₙ (s *ₙ s)
    szudzikUnpairT n ≅ Mor.pair (natCondT (s -ₙ r) s r) (natCondT (s -ₙ r) (r -ₙ s) s) :=
  let eqS : (natSqrtT (Mor.id (X := Ob.nat)) ∘ n) ≅ natSqrtT n :=
    Protop.Proof.ass isqrt Mor.id n ⟫ Proof.compCongR isqrt (Protop.Proof.leftId n)
  let eqR : ((Mor.id (X := Ob.nat) -ₙ (natSqrtT Mor.id *ₙ natSqrtT Mor.id)) ∘ n) ≅ (n -ₙ (natSqrtT n *ₙ natSqrtT n)) :=
    binComp monus n Mor.id _ ⟫ binCong monus (Protop.Proof.leftId n) (binComp mul n _ _ ⟫ binCong mul eqS eqS)
  Protop.Proof.pairComp _ _ n ⟫
  Protop.Proof.pairCong
    (Protop.Proof.ass condNat _ n ⟫ Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ n ⟫ Protop.Proof.pairCong (binComp monus n _ _ ⟫ binCong monus eqS eqR)
        (Protop.Proof.pairComp _ _ n ⟫ Protop.Proof.pairCong eqS eqR)))
    (Protop.Proof.ass condNat _ n ⟫ Proof.compCongR condNat
      (Protop.Proof.pairComp _ _ n ⟫ Protop.Proof.pairCong (binComp monus n _ _ ⟫ binCong monus eqS eqR)
        (Protop.Proof.pairComp _ _ n ⟫ Protop.Proof.pairCong (binComp monus n _ _ ⟫ binCong monus eqR eqS) eqS)))

private theorem szudzikEval_isPure :
    (∀ {Γ : Ob} {x y : Γ ⟶ Ob.nat}, x.isPure = Bool.true → y.isPure = Bool.true →
      (szudzikPairEval x y).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {n : Γ ⟶ Ob.nat}, n.isPure = Bool.true →
      (szudzikUnpairEval n).isPure = Bool.true) := by
  have _ := szudzikPairMor_isPure; have _ := szudzikUnpairMor_isPure
  have _ := condNat_isPure; have _ := isqrt_isPure
  exact ⟨fun _ _ => by dsimp only [szudzikPairEval, szudzikPairT, szudzikPairMor]; prove_pure,
         fun _ => by dsimp only [szudzikUnpairEval, szudzikUnpairT, szudzikUnpairMor]; prove_pure⟩

private def szudzikUnpairPairUniv :
    Valid (szudzikUnpairT (szudzikPairT (Mor.fst (X := Ob.nat) (Y := Ob.nat)) Mor.snd) =ₜ Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let x := Mor.fst (X := Ob.nat) (Y := Ob.nat)
    let y := Mor.snd (X := Ob.nat) (Y := Ob.nat)
    let θ := tt (Γ := Ob.nat ×ₜ Ob.nat)
    let n := szudzikPairT x y
    let s := natSqrtT n
    let r := n -ₙ (s *ₙ s)
    let hIdEq : (Mor.pair x y) ≅ Mor.id := Proof.pairEta
    let branchGe : (θ ∧ₜ (y ≤ₙ x)) ⊢ₜ (szudzikUnpairT n =ₜ Mor.id) :=
      let θ1 := θ ∧ₜ (y ≤ₙ x)
      let hyLeX : θ1 ⊢ₜ (y ≤ₙ x) := andElim2 _ _
      let hNEval : θ1 ⊢ₜ (n =ₜ (((x *ₙ x) +ₙ x) +ₙ y)) :=
        eqTrans (entailsOfValid θ1 (eqOfProof (szudzikPairEval x y)))
          (eqTrans (eqCong condNat (eqPairIntro hyLeX (eqReflEntails θ1 _)))
            (entailsOfValid θ1 (eqOfProof (condNatZero_cong (((x *ₙ x) +ₙ x) +ₙ y) ((y *ₙ y) +ₙ x)))))
      let hLo : θ1 ⊢ₜ ((x *ₙ x) ≤ₙ n) :=
        let hW : θ1 ⊢ₜ (((x *ₙ x) +ₙ (x +ₙ y)) =ₜ n) :=
          eqTrans (entailsOfValid θ1 (eqOfProof (natPoly2 x y
            (.add (.mul (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 1)))
            (.add (.add (.mul (.atom 0) (.atom 0)) (.atom 0)) (.atom 1))))) (eqSymm hNEval)
        natLeOfAdd (x *ₙ x) n (x +ₙ y) hW
      let hLe1 : θ1 ⊢ₜ ((((x *ₙ x) +ₙ x) +ₙ y) ≤ₙ (((x *ₙ x) +ₙ x) +ₙ x)) :=
        natAddLeMono (natLeRefl θ1 ((x *ₙ x) +ₙ x)) hyLeX
      let hHiSuc : θ1 ⊢ₜ (n <ₙ (natSucT x *ₙ natSucT x)) :=
        let eqSuc : (natSucT ((x *ₙ x +ₙ x) +ₙ x)) ≅ (natSucT x *ₙ natSucT x) :=
          natPoly1 x (.suc (.add (.add (.mul (.atom 0) (.atom 0)) (.atom 0)) (.atom 0)))
            (.mul (.suc (.atom 0)) (.suc (.atom 0)))
        eqTrans (eqBinCong monus (eqCong Mor.suc hNEval) (entailsOfValid θ1 (eqOfProof (Protop.Proof.sym eqSuc))))
          (natSucLeMono hLe1)
      let hsEqX : θ1 ⊢ₜ (s =ₜ x) := natSqrtUnique hLo hHiSuc
      let hrEq : θ1 ⊢ₜ (r =ₜ (x +ₙ y)) :=
        eqTrans (eqBinCong monus hNEval (eqBinCong mul hsEqX hsEqX))
          (eqTrans (entailsOfValid θ1 (eqOfProof (binCong monus
            (natPoly2 x y (.add (.add (.mul (.atom 0) (.atom 0)) (.atom 0)) (.atom 1))
              (.add (.mul (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 1))))
            (Protop.Proof.refl (x *ₙ x)))))
            (entailsOfValid θ1 (eqOfProof (natAddSubCancelL (x *ₙ x) (x +ₙ y)))))
      let hxLeR : θ1 ⊢ₜ ((s -ₙ r) =ₜ natZeroT) :=
        eqTrans (eqBinCong monus hsEqX hrEq)
          (natLeOfAdd x (x +ₙ y) y (eqReflEntails θ1 (x +ₙ y)))
      let hxComp :=
        eqTrans (eqCong condNat (eqPairIntro hxLeR (eqPairIntro hsEqX (eqReflEntails θ1 r))))
          (entailsOfValid θ1 (eqOfProof (condNatZero_cong x r)))
      let hyComp :=
        eqTrans (eqCong condNat (eqPairIntro hxLeR (eqReflEntails θ1 (Mor.pair (r -ₙ s) s))))
          (eqTrans (entailsOfValid θ1 (eqOfProof (condNatZero_cong (r -ₙ s) s)))
            (eqTrans (eqBinCong monus hrEq hsEqX)
              (entailsOfValid θ1 (eqOfProof (natAddSubCancelL x y)))))
      eqTrans (entailsOfValid θ1 (eqOfProof (szudzikUnpairEval n)))
        (eqTrans (eqPairIntro hxComp hyComp) (entailsOfValid θ1 (eqOfProof hIdEq)))
    let branchLt : (θ ∧ₜ (¬ₜ (y ≤ₙ x))) ⊢ₜ (szudzikUnpairT n =ₜ Mor.id) :=
      let θ2 := θ ∧ₜ (¬ₜ (y ≤ₙ x))
      let hxLtY : θ2 ⊢ₜ (x <ₙ y) := natNotLeToLt (andElim2 _ _)
      let u := y -ₙ natSucT x
      let hSubPos : θ2 ⊢ₜ ((y -ₙ x) =ₜ natSucT u) := natSubPosOfLt hxLtY
      let hNEval : θ2 ⊢ₜ (n =ₜ ((y *ₙ y) +ₙ x)) :=
        eqTrans (entailsOfValid θ2 (eqOfProof (szudzikPairEval x y)))
          (eqTrans (eqCong condNat (eqPairIntro hSubPos (eqReflEntails θ2 _)))
            (entailsOfValid θ2 (eqOfProof (condNatSuc_cong u (((x *ₙ x) +ₙ x) +ₙ y) ((y *ₙ y) +ₙ x)))))
      let hLo : θ2 ⊢ₜ ((y *ₙ y) ≤ₙ n) :=
        natLeOfAdd (y *ₙ y) n x (eqSymm hNEval)
      let hHi : θ2 ⊢ₜ (n <ₙ (natSucT y *ₙ natSucT y)) :=
        let hXY : θ2 ⊢ₜ (natSucT x ≤ₙ (y +ₙ y)) :=
          natLeTrans hxLtY (natLeOfAdd y (y +ₙ y) y (eqReflEntails θ2 (y +ₙ y)))
        let hSum : θ2 ⊢ₜ (((y *ₙ y) +ₙ natSucT x) ≤ₙ ((y *ₙ y) +ₙ (y +ₙ y))) :=
          natAddLeMono (natLeRefl θ2 (y *ₙ y)) hXY
        let hLeStep : θ2 ⊢ₜ (natSucT ((y *ₙ y) +ₙ x) ≤ₙ (natSucT y *ₙ natSucT y)) :=
          natLeTrans
            (eqTrans (entailsOfValid θ2 (eqOfProof (binCong monus
              (natPoly2 x y (.suc (.add (.mul (.atom 1) (.atom 1)) (.atom 0)))
                (.add (.mul (.atom 1) (.atom 1)) (.suc (.atom 0))))
              (Protop.Proof.refl ((y *ₙ y) +ₙ (y +ₙ y)))))) hSum)
            (eqTrans (entailsOfValid θ2 (eqOfProof (binCong monus (Protop.Proof.refl _)
              (natPoly1 y (.mul (.suc (.atom 0)) (.suc (.atom 0)))
                (.suc (.add (.mul (.atom 0) (.atom 0)) (.add (.atom 0) (.atom 0))))))))
              (natLeSelfSuc θ2 ((y *ₙ y) +ₙ (y +ₙ y))))
        eqTrans (eqBinCong monus (eqCong Mor.suc hNEval) (eqReflEntails θ2 (natSucT y *ₙ natSucT y))) hLeStep
      let hsEqY : θ2 ⊢ₜ (s =ₜ y) := natSqrtUnique hLo hHi
      let hrEq : θ2 ⊢ₜ (r =ₜ x) :=
        eqTrans (eqBinCong monus hNEval (eqBinCong mul hsEqY hsEqY))
          (entailsOfValid θ2 (eqOfProof (natAddSubCancelL (y *ₙ y) x)))
      let hrLtS : θ2 ⊢ₜ (r <ₙ s) :=
        eqTrans (eqBinCong monus (eqCong Mor.suc hrEq) hsEqY) hxLtY
      let w := s -ₙ natSucT r
      let hSRPos : θ2 ⊢ₜ ((s -ₙ r) =ₜ natSucT w) := natSubPosOfLt hrLtS
      let hxComp :=
        eqTrans (eqCong condNat (eqPairIntro hSRPos (eqPairIntro (eqReflEntails θ2 s) hrEq)))
          (entailsOfValid θ2 (eqOfProof (condNatSuc_cong w s x)))
      let hyComp :=
        eqTrans (eqCong condNat (eqPairIntro hSRPos (eqPairIntro (eqReflEntails θ2 (r -ₙ s)) hsEqY)))
          (entailsOfValid θ2 (eqOfProof (condNatSuc_cong w (r -ₙ s) y)))
      eqTrans (entailsOfValid θ2 (eqOfProof (szudzikUnpairEval n)))
        (eqTrans (eqPairIntro hxComp hyComp) (entailsOfValid θ2 (eqOfProof hIdEq)))
    validOfTtEntails (orElimCtx (entailsOfValid θ (natLeDecidable y x)) branchGe branchLt))
  (by exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

private theorem szudzikUnpairPairUniv_isPure : szudzikUnpairPairUniv.isPure = Bool.true := by
  have _ := szudzikPairMor_isPure; have _ := szudzikUnpairMor_isPure
  have _ := condNat_isPure; have _ := isqrt_isPure
  have ⟨hSE1, hSE2⟩ := szudzikEval_isPure; have _ := @hSE1; have _ := @hSE2
  have _ := @natSqrtUnique_isPure; have _ := @natSubPosOfLt_isPure; have _ := @natSucLeMono_isPure
  have _ := @natAddSubCancelL_isPure; have _ := @isqrtSpec_isPure
  have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure
  have _ := @natAddLeMono_isPure; have _ := @natLeRefl_isPure; have _ := @natLeTrans_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeOfAdd_isPure; have _ := @natPoly1_isPure; have _ := @natPoly2_isPure
  have _ := @condNatZero_cong_isPure; have _ := @condNatSuc_cong_isPure
  have _ := @validOfTtEntails_isPure; have _ := @orElimCtx_isPure
  have _ := @Proof.pairEta_isPure
  dsimp only [szudzikUnpairPairUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def szudzikUnpair_pair {Γ : Ob} (θ : Pred Γ) (x y : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (szudzikUnpairT (szudzikPairT x y) =ₜ Mor.pair x y) :=
  let σ := Mor.pair x y
  let eqSub :
      ((szudzikUnpairT (szudzikPairT (Mor.fst (X := Ob.nat) (Y := Ob.nat)) Mor.snd) =ₜ Mor.id) ∘ σ) ≅
      (szudzikUnpairT (szudzikPairT x y) =ₜ Mor.pair x y) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (szudzikUnpairSubst σ _ ⟫ szudzikUnpairCong
        (szudzikPairSubst σ Mor.fst Mor.snd ⟫ Proof.compCongR szudzikPairMor
          (Protop.Proof.pairCong (Protop.Proof.pair1 x y) (Protop.Proof.pair2 x y))))
      (Protop.Proof.leftId σ)
  entailsOfValid θ (validCong eqSub (validSubst σ szudzikUnpairPairUniv))

theorem szudzikUnpair_pair_isPure {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) (hy : y.isPure = Bool.true) :
    (szudzikUnpair_pair θ x y).isPure = Bool.true := by
  have _ := hθ; have _ := hx; have _ := hy
  have _ := szudzikUnpairPairUniv_isPure
  have ⟨hS1, hS2, hC⟩ := szudzikSubstCong_isPure; have _ := @hS1; have _ := @hS2; have _ := @hC
  have _ := szudzikPairMor_isPure; have _ := szudzikUnpairMor_isPure
  dsimp only [szudzikUnpair_pair]; prove_pure

/-- Signed integer zigzag encoding `ℤₜ ⟶ ℕ`: nonneg `n ↦ 2n`, negative `-(k+1) ↦ 2k+1`. -/
def intToNatMor : ℤₜ ⟶ Ob.nat := Mor.delay fun () =>
  let a := intPosGap
  let b := intNegGap
  natCondT b (a +ₙ a) (natPredT (b +ₙ b))

def intToNatT {Γ : Ob} (z : Γ ⟶ ℤₜ) : Γ ⟶ Ob.nat := intToNatMor ∘ z

theorem intToNatMor_isPure : intToNatMor.isPure = Bool.true := by
  have _ := intPosGap_isPure; have _ := intNegGap_isPure
  have _ := condNat_isPure; have _ := predRaw_isPure
  dsimp only [intToNatMor]; exact Mor.delay_isPure (by prove_pure)

theorem intToNatT_isPure {Γ : Ob} {z : Γ ⟶ ℤₜ} (hz : z.isPure = Bool.true) :
    (intToNatT z).isPure = Bool.true := by
  have _ := intToNatMor_isPure; prove_pure

/-- Exact inverse `ℕ ⟶ ℤₜ` of signed zigzag using VM-accelerated `natDivT`/`natModT`. -/
def natToIntMor : Ob.nat ⟶ ℤₜ := Mor.delay fun () =>
  let q := natDivT (Mor.id (X := Ob.nat)) (natNumT 2)
  let r := natModT (Mor.id (X := Ob.nat)) (natNumT 2)
  condObj r (intNegT (intOfNat (natSucT q))) (intOfNat q)

def natToIntT {Γ : Ob} (n : Γ ⟶ Ob.nat) : Γ ⟶ ℤₜ := natToIntMor ∘ n

theorem natToIntMor_isPure : natToIntMor.isPure = Bool.true := by
  have _ := intOb_isPure; have _ := intOfNatMor_isPure; have _ := intNeg_isPure
  have _ := natDiv_isPure; have _ := natMod_isPure
  have _ := condNat_isPure; have _ := natCaseMor_isPure (Ob.exp_isPure intOb_isPure Ob.top_isPure)
  dsimp only [natToIntMor]; exact Mor.delay_isPure (by prove_pure)

theorem natToIntT_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (natToIntT n).isPure = Bool.true := by
  have _ := natToIntMor_isPure; prove_pure

private def natToIntEval {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    let q := natDivT n (natNumT 2)
    let r := natModT n (natNumT 2)
    natToIntT n ≅ condObj r (intNegT (intOfNat (natSucT q))) (intOfNat q) :=
  let eqQ : (natDivT (Mor.id (X := Ob.nat)) (natNumT 2) ∘ n) ≅ natDivT n (natNumT 2) :=
    binComp natDiv n Mor.id (natNumT 2) ⟫ binCong natDiv (Protop.Proof.leftId n) (natNumSubst 2 n)
  let eqR : (natModT (Mor.id (X := Ob.nat)) (natNumT 2) ∘ n) ≅ natModT n (natNumT 2) :=
    binComp natMod n Mor.id (natNumT 2) ⟫ binCong natMod (Protop.Proof.leftId n) (natNumSubst 2 n)
  let eqT : ((intNegT (intOfNat (natSucT (natDivT Mor.id (natNumT 2))))) ∘ n) ≅
      intNegT (intOfNat (natSucT (natDivT n (natNumT 2)))) :=
    Protop.Proof.ass intNeg _ n ⟫ Proof.compCongR intNeg
      (intOfNatSubst n _ ⟫ Proof.compCongR intOfNatMor (Protop.Proof.ass Mor.suc _ n ⟫ Proof.compCongR Mor.suc eqQ))
  let eqE : (intOfNat (natDivT Mor.id (natNumT 2)) ∘ n) ≅ intOfNat (natDivT n (natNumT 2)) :=
    intOfNatSubst n _ ⟫ Proof.compCongR intOfNatMor eqQ
  condObjSubst n _ _ _ ⟫ condObjCong eqR eqT eqE

private def natToIntDiv2Even {Γ : Ob} {θ : Pred Γ} (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (natToIntT (k +ₙ k) =ₜ intOfNat k) :=
  let n := k +ₙ k
  let two := natNumT (Γ := Γ) 2
  let hTwoPos : θ ⊢ₜ (natZeroT <ₙ two) :=
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc (Mor.suc ∘ Mor.zero) (Mor.bang Γ)))))
      (natZeroLtSuc θ (natNumT 1))
  let hSpec := natDivModSpec n two hTwoPos
  let q := natDivT n two; let r := natModT n two
  let hEqSum : θ ⊢ₜ (((q *ₙ two) +ₙ r) =ₜ ((k *ₙ two) +ₙ natZeroT)) :=
    eqTrans (eqSymm (andElim1Ctx hSpec)) (entailsOfValid θ (eqOfProof (natPoly1 k (.add (.atom 0) (.atom 0)) (.add (.mul (.atom 0) (.num 2)) (.num 0)))))
  let hU := divModUnique hEqSum (andElim2Ctx hSpec) hTwoPos
  let hQ := andElim1Ctx hU; let hR := andElim2Ctx hU
  let hCond := condObjZeroCtx hR (intNegT (intOfNat (natSucT q))) (intOfNat q)
  eqTrans (entailsOfValid θ (eqOfProof (natToIntEval n)))
    (eqTrans hCond (eqCong intOfNatMor hQ))

private def natToIntDiv2Odd {Γ : Ob} {θ : Pred Γ} (k : Γ ⟶ Ob.nat) :
    θ ⊢ₜ (natToIntT (natSucT (k +ₙ k)) =ₜ intNegT (intOfNat (natSucT k))) :=
  let n := natSucT (k +ₙ k)
  let two := natNumT (Γ := Γ) 2
  let one := natNumT (Γ := Γ) 1
  let hTwoPos : θ ⊢ₜ (natZeroT <ₙ two) :=
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (Protop.Proof.refl _) (Protop.Proof.ass Mor.suc (Mor.suc ∘ Mor.zero) (Mor.bang Γ)))))
      (natZeroLtSuc θ (natNumT 1))
  let hOneLtTwo : θ ⊢ₜ (one <ₙ two) :=
    eqTrans (entailsOfValid θ (eqOfProof (binCong monus (Protop.Proof.refl (natSucT one)) (Protop.Proof.ass Mor.suc (Mor.suc ∘ Mor.zero) (Mor.bang Γ)))))
      (natLtSelfSuc θ one)
  let hSpec := natDivModSpec n two hTwoPos
  let q := natDivT n two; let r := natModT n two
  let hEqSum : θ ⊢ₜ (((q *ₙ two) +ₙ r) =ₜ ((k *ₙ two) +ₙ one)) :=
    eqTrans (eqSymm (andElim1Ctx hSpec))
      (entailsOfValid θ (eqOfProof (natPoly1 k (.suc (.add (.atom 0) (.atom 0))) (.add (.mul (.atom 0) (.num 2)) (.num 1)))))
  let hU := divModUnique hEqSum (andElim2Ctx hSpec) hOneLtTwo
  let hQ := andElim1Ctx hU; let hR := andElim2Ctx hU
  let hRSuc : θ ⊢ₜ (r =ₜ natSucT natZeroT) :=
    eqTrans hR (entailsOfValid θ (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Γ))))
  let hCond := condObjSucCtx hRSuc (intNegT (intOfNat (natSucT q))) (intOfNat q)
  eqTrans (entailsOfValid θ (eqOfProof (natToIntEval n)))
    (eqTrans hCond (eqCong intNeg (eqCong intOfNatMor (eqCong Mor.suc hQ))))

private theorem natToIntDiv2_isPure :
    (∀ {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → k.isPure = Bool.true → (natToIntDiv2Even (θ := θ) k).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat},
      θ.isPure = Bool.true → k.isPure = Bool.true → (natToIntDiv2Odd (θ := θ) k).isPure = Bool.true) := by
  have _ := intOb_isPure; have _ := intOfNatMor_isPure; have _ := intNeg_isPure
  have _ := natToIntMor_isPure; have _ := natDiv_isPure; have _ := natMod_isPure
  have _ := condNat_isPure; have _ := natCaseMor_isPure (Ob.exp_isPure intOb_isPure Ob.top_isPure)
  have _ := @natDivModSpec_isPure; have _ := @divModUnique_isPure; have _ := @natPoly1_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @natLtSelfSuc_isPure
  have _ := @condObjSubst_isPure; have _ := @condObjCong_isPure
  have ⟨hCZ, hCS⟩ := condObjCtx_isPure; have _ := @hCZ; have _ := @hCS
  refine ⟨fun hθ hk => ?_, fun hθ hk => ?_⟩
  · have _ := Ob.dom_isPure_of_mor hθ; dsimp only [natToIntDiv2Even, natToIntEval]; prove_pure
  · have _ := Ob.dom_isPure_of_mor hθ; dsimp only [natToIntDiv2Odd, natToIntEval]; prove_pure

private def intToNatNatToIntUniv :
    Valid (natToIntT (intToNatT (Mor.id (X := ℤₜ))) =ₜ Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let z := Mor.id (X := ℤₜ)
    let θ := tt (Γ := ℤₜ)
    let a := intPosGapT z; let b := intNegGapT z
    let hEval : Valid (intToNatT z =ₜ natCondT b (a +ₙ a) (natPredT (b +ₙ b))) :=
      eqOfProof (Protop.Proof.ass condNat _ z ⟫
        Proof.compCongR condNat
          (Protop.Proof.pairComp intNegGap _ z ⟫
           Protop.Proof.pairCong (Protop.Proof.refl b)
             (Protop.Proof.pairComp _ _ z ⟫
              Protop.Proof.pairCong (binComp add z intPosGap intPosGap)
                (Protop.Proof.ass predRaw _ z ⟫ Proof.compCongR predRaw (binComp add z intNegGap intNegGap)))))
    let brNN : (θ ∧ₜ (intZeroT ≤ᵢ z)) ⊢ₜ (natToIntT (intToNatT z) =ₜ z) :=
      let θ1 := θ ∧ₜ (intZeroT ≤ᵢ z)
      let hNN := intNonnegToNat (andElim2 _ _)
      let haEq : θ1 ⊢ₜ (intOfNat a =ₜ z) := andElim1Ctx hNN
      let hbZ : θ1 ⊢ₜ (b =ₜ natZeroT) := andElim2Ctx hNN
      let hI2N : θ1 ⊢ₜ (intToNatT z =ₜ (a +ₙ a)) :=
        eqTrans (entailsOfValid θ1 hEval)
          (eqTrans (eqCong condNat (eqPairIntro hbZ (eqReflEntails θ1 _)))
            (entailsOfValid θ1 (eqOfProof (condNatZero_cong (a +ₙ a) (natPredT (b +ₙ b))))))
      eqTrans (eqCong natToIntMor hI2N) (eqTrans (natToIntDiv2Even a) haEq)
    let brNP : (θ ∧ₜ (z ≤ᵢ intZeroT)) ⊢ₜ (natToIntT (intToNatT z) =ₜ z) :=
      let θ2 := θ ∧ₜ (z ≤ᵢ intZeroT)
      let hNP := intNonposToNegGap (andElim2 _ _)
      let hbEq : θ2 ⊢ₜ (intOfNat b =ₜ intNegT z) := andElim1Ctx hNP
      let haZ : θ2 ⊢ₜ (a =ₜ natZeroT) := andElim2Ctx hNP
      let hZNegNeg : θ2 ⊢ₜ (intNegT (intOfNat b) =ₜ z) :=
        eqTrans (eqCong intNeg hbEq) (entailsOfValid θ2 (eqOfProof (intNegNeg_cong z)))
      orElimCtx (entailsOfValid θ2 (natLeDecidable b natZeroT))
        (let θ20 := θ2 ∧ₜ (b ≤ₙ natZeroT)
         let hb0 : θ20 ⊢ₜ (b =ₜ natZeroT) :=
           eqTrans (entailsOfValid θ20 (eqOfProof (Protop.Proof.sym (monusZeroR_cong b)))) (andElim2 _ _)
         let hZeroSum : θ20 ⊢ₜ ((a +ₙ a) =ₜ (natZeroT +ₙ natZeroT)) :=
           eqBinCong add (entailsTrans (andElim1 _ _) haZ) (entailsTrans (andElim1 _ _) haZ)
         let hI2N : θ20 ⊢ₜ (intToNatT z =ₜ (natZeroT +ₙ natZeroT)) :=
           eqTrans (entailsOfValid θ20 hEval)
             (eqTrans (eqCong condNat (eqPairIntro hb0 (eqReflEntails θ20 _)))
               (eqTrans (entailsOfValid θ20 (eqOfProof (condNatZero_cong (a +ₙ a) (natPredT (b +ₙ b))))) hZeroSum))
         let hZeroEqZ : θ20 ⊢ₜ (intOfNat natZeroT =ₜ z) :=
           let h1 : θ20 ⊢ₜ (intNegT (intOfNat natZeroT) =ₜ z) :=
             eqTrans (eqCong intNeg (eqCong intOfNatMor (eqSymm hb0))) (entailsTrans (andElim1 _ _) hZNegNeg)
           eqTrans (entailsOfValid θ20 (eqOfProof (Protop.Proof.sym
             (Proof.compCongR intNeg (Protop.Proof.sym (Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang _))) ⟫
              intNegZero_cong ⟫ Protop.Proof.ass intOfNatMor Mor.zero (Mor.bang _))))) h1
         eqTrans (eqCong natToIntMor hI2N) (eqTrans (natToIntDiv2Even natZeroT) hZeroEqZ))
        (let θ2s := θ2 ∧ₜ (¬ₜ (b ≤ₙ natZeroT))
         let hbPos : θ2s ⊢ₜ (natZeroT <ₙ b) := natNotLeToLt (andElim2 _ _)
         let b' := natPredT b
         let hbSuc : θ2s ⊢ₜ (b =ₜ natSucT b') := eqSymm (natPosToSucPred hbPos)
         let hPredEq : θ2s ⊢ₜ (natPredT (b +ₙ b) =ₜ natSucT (b' +ₙ b')) :=
           eqTrans (eqCong predRaw (eqTrans (eqBinCong add hbSuc hbSuc)
             (entailsOfValid θ2s (eqOfProof (natPoly1 b' (.add (.suc (.atom 0)) (.suc (.atom 0))) (.suc (.suc (.add (.atom 0) (.atom 0)))))))))
             (entailsOfValid θ2s (eqOfProof (predSuc_cong (natSucT (b' +ₙ b')))))
         let hI2N : θ2s ⊢ₜ (intToNatT z =ₜ natSucT (b' +ₙ b')) :=
           eqTrans (entailsOfValid θ2s hEval)
             (eqTrans (eqCong condNat (eqPairIntro hbSuc (eqReflEntails θ2s _)))
               (eqTrans (entailsOfValid θ2s (eqOfProof (condNatSuc_cong b' (a +ₙ a) (natPredT (b +ₙ b))))) hPredEq))
         let hNegZ : θ2s ⊢ₜ (intNegT (intOfNat (natSucT b')) =ₜ z) :=
           eqTrans (eqCong intNeg (eqCong intOfNatMor (eqSymm hbSuc))) (entailsTrans (andElim1 _ _) hZNegNeg)
         eqTrans (eqCong natToIntMor hI2N) (eqTrans (natToIntDiv2Odd b') hNegZ))
    validOfTtEntails (orElimCtx (entailsOfValid θ (intLeTotality intZeroT z)) brNN brNP))
  (by exact validOfEntails_extEq_of_h _ _ (orElimCtx_extEq _ _ _))

private theorem intToNatNatToIntUniv_isPure : intToNatNatToIntUniv.isPure = Bool.true := by
  have _ := intOb_isPure; have _ := intOfNatMor_isPure; have _ := intNeg_isPure
  have _ := intPosGap_isPure; have _ := intNegGap_isPure; have _ := intLeOp_isPure
  have _ := intToNatMor_isPure; have _ := natToIntMor_isPure; have _ := condNat_isPure; have _ := predRaw_isPure
  have _ := @intNonnegToNat_isPure; have _ := @intNonposToNegGap_isPure; have _ := @intLeTotality_isPure
  have _ := intRingOps_isPure; have _ := @rNegNeg_cong_isPure; have _ := @rNegZero_cong_isPure
  have ⟨hDE, hDO⟩ := natToIntDiv2_isPure; have _ := @hDE; have _ := @hDO
  have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure; have _ := @monusZeroR_cong_isPure
  have _ := @natPosToSucPred_isPure; have _ := @natPoly1_isPure
  have _ := @predSuc_cong_isPure; have _ := @condNatZero_cong_isPure; have _ := @condNatSuc_cong_isPure
  have _ := @validOfTtEntails_isPure; have _ := @orElimCtx_isPure
  dsimp only [intToNatNatToIntUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def natToInt_intToNat {Γ : Ob} (θ : Pred Γ) (z : Γ ⟶ ℤₜ) :
    θ ⊢ₜ (natToIntT (intToNatT z) =ₜ z) :=
  let eqSub : ((natToIntT (intToNatT (Mor.id (X := ℤₜ))) =ₜ Mor.id) ∘ z) ≅
      (natToIntT (intToNatT z) =ₜ z) :=
    eqSubstMap z _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass natToIntMor (intToNatT (Mor.id (X := ℤₜ))) z ⟫
       Proof.compCongR natToIntMor (Protop.Proof.ass intToNatMor Mor.id z ⟫ Proof.compCongR intToNatMor (Protop.Proof.leftId z)))
      (Protop.Proof.leftId z)
  entailsOfValid θ (validCong eqSub (validSubst z intToNatNatToIntUniv))

theorem natToInt_intToNat_isPure {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℤₜ}
    (hθ : θ.isPure = Bool.true) (hz : z.isPure = Bool.true) :
    (natToInt_intToNat θ z).isPure = Bool.true := by
  have _ := hθ; have _ := hz
  have _ := intToNatNatToIntUniv_isPure; have _ := intToNatMor_isPure; have _ := natToIntMor_isPure
  dsimp only [natToInt_intToNat]; prove_pure

/-- Fair dyadic triple encoding `(prec, w) : Ob.nat ×ₜ IntComplex ↦ ℕ`. -/
def encodeDyadicMor : (Ob.nat ×ₜ IntComplex) ⟶ Ob.nat := Mor.delay fun () =>
  let prec := Mor.fst (X := Ob.nat) (Y := IntComplex)
  let w := Mor.snd (X := Ob.nat) (Y := IntComplex)
  szudzikPairT prec (szudzikPairT (intToNatT (intCRe w)) (intToNatT (intCIm w)))

def encodeDyadicT {Γ : Ob} (prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) : Γ ⟶ Ob.nat :=
  encodeDyadicMor ∘ Mor.pair prec w

theorem encodeDyadicMor_isPure : encodeDyadicMor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := szudzikPairMor_isPure; have _ := intToNatMor_isPure
  dsimp only [encodeDyadicMor]; exact Mor.delay_isPure (by prove_pure)

theorem encodeDyadicT_isPure {Γ : Ob} {prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (encodeDyadicT prec w).isPure = Bool.true := by
  have _ := encodeDyadicMor_isPure; prove_pure

/-- Fair dyadic enumeration `k ↦ (prec, w) : Ob.nat ×ₜ IntComplex`. -/
def enumDyadicMor : Ob.nat ⟶ (Ob.nat ×ₜ IntComplex) := Mor.delay fun () =>
  let p1 := szudzikUnpairT (Mor.id (X := Ob.nat))
  let p2 := szudzikUnpairT (Mor.snd ∘ p1)
  Mor.pair (Mor.fst ∘ p1) (intCMk (natToIntT (Mor.fst ∘ p2)) (natToIntT (Mor.snd ∘ p2)))

def enumDyadicT {Γ : Ob} (k : Γ ⟶ Ob.nat) : Γ ⟶ (Ob.nat ×ₜ IntComplex) :=
  enumDyadicMor ∘ k

theorem enumDyadicMor_isPure : enumDyadicMor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := szudzikUnpairMor_isPure; have _ := natToIntMor_isPure
  dsimp only [enumDyadicMor]; exact Mor.delay_isPure (by prove_pure)

theorem enumDyadicT_isPure {Γ : Ob} {k : Γ ⟶ Ob.nat} (hk : k.isPure = Bool.true) :
    (enumDyadicT k).isPure = Bool.true := by
  have _ := enumDyadicMor_isPure; prove_pure

private def enumDyadicEncodeUniv :
    Valid (enumDyadicT (encodeDyadicT (Mor.fst (X := Ob.nat) (Y := IntComplex)) Mor.snd) =ₜ Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let θ := tt (Γ := Ob.nat ×ₜ IntComplex)
    let prec := Mor.fst (X := Ob.nat) (Y := IntComplex)
    let w := Mor.snd (X := Ob.nat) (Y := IntComplex)
    let a := intToNatT (intCRe w); let b := intToNatT (intCIm w)
    let enc := encodeDyadicT prec w
    let p1 := szudzikUnpairT enc; let p2 := szudzikUnpairT (Mor.snd ∘ p1)
    let eqEnc : enc ≅ szudzikPairT prec (szudzikPairT a b) :=
      let σ := Mor.pair prec w
      Protop.Proof.ass szudzikPairMor _ σ ⟫ Proof.compCongR szudzikPairMor
        (Protop.Proof.pairComp Mor.fst _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair1 prec w)
          (szudzikPairSubst σ _ _ ⟫ Proof.compCongR szudzikPairMor
            (Protop.Proof.pairCong
              (Protop.Proof.ass intToNatMor (Mor.fst ∘ Mor.snd) σ ⟫ Proof.compCongR intToNatMor (Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 prec w)))
              (Protop.Proof.ass intToNatMor (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR intToNatMor (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 prec w))))))
    let eqEnum : enumDyadicT enc ≅
        Mor.pair (Mor.fst ∘ p1) (intCMk (natToIntT (Mor.fst ∘ p2)) (natToIntT (Mor.snd ∘ p2))) :=
      let eqP1 : (szudzikUnpairT Mor.id ∘ enc) ≅ p1 :=
        szudzikUnpairSubst enc Mor.id ⟫ szudzikUnpairCong (Protop.Proof.leftId enc)
      let eqP2 : (szudzikUnpairT (Mor.snd ∘ szudzikUnpairT Mor.id) ∘ enc) ≅ p2 :=
        szudzikUnpairSubst enc _ ⟫ szudzikUnpairCong (Protop.Proof.ass Mor.snd _ enc ⟫ Proof.compCongR Mor.snd eqP1)
      Protop.Proof.pairComp _ _ enc ⟫ Protop.Proof.pairCong
        (Protop.Proof.ass Mor.fst _ enc ⟫ Proof.compCongR Mor.fst eqP1)
        (Protop.Proof.pairComp _ _ enc ⟫ Protop.Proof.pairCong
          (Protop.Proof.ass natToIntMor _ enc ⟫ Proof.compCongR natToIntMor (Protop.Proof.ass Mor.fst _ enc ⟫ Proof.compCongR Mor.fst eqP2))
          (Protop.Proof.ass natToIntMor _ enc ⟫ Proof.compCongR natToIntMor (Protop.Proof.ass Mor.snd _ enc ⟫ Proof.compCongR Mor.snd eqP2)))
    let hU1 : θ ⊢ₜ (p1 =ₜ Mor.pair prec (szudzikPairT a b)) :=
      eqTrans (entailsOfValid θ (eqOfProof (szudzikUnpairCong eqEnc))) (szudzikUnpair_pair θ prec (szudzikPairT a b))
    let hFst : θ ⊢ₜ ((Mor.fst ∘ p1) =ₜ prec) :=
      eqTrans (eqCong Mor.fst hU1) (entailsOfValid θ (eqOfProof (Protop.Proof.pair1 prec (szudzikPairT a b))))
    let hSnd : θ ⊢ₜ ((Mor.snd ∘ p1) =ₜ szudzikPairT a b) :=
      eqTrans (eqCong Mor.snd hU1) (entailsOfValid θ (eqOfProof (Protop.Proof.pair2 prec (szudzikPairT a b))))
    let hU2 : θ ⊢ₜ (p2 =ₜ Mor.pair a b) :=
      eqTrans (eqCong szudzikUnpairMor hSnd) (szudzikUnpair_pair θ a b)
    let hRe : θ ⊢ₜ (natToIntT (Mor.fst ∘ p2) =ₜ intCRe w) :=
      eqTrans (eqCong natToIntMor (eqTrans (eqCong Mor.fst hU2) (entailsOfValid θ (eqOfProof (Protop.Proof.pair1 a b)))))
        (natToInt_intToNat θ (intCRe w))
    let hIm : θ ⊢ₜ (natToIntT (Mor.snd ∘ p2) =ₜ intCIm w) :=
      eqTrans (eqCong natToIntMor (eqTrans (eqCong Mor.snd hU2) (entailsOfValid θ (eqOfProof (Protop.Proof.pair2 a b)))))
        (natToInt_intToNat θ (intCIm w))
    let hW : θ ⊢ₜ (intCMk (natToIntT (Mor.fst ∘ p2)) (natToIntT (Mor.snd ∘ p2)) =ₜ w) :=
      eqTrans (eqPairIntro hRe hIm) (entailsOfValid θ (eqOfProof (pairEtaProj w)))
    validOfTtEntails (eqTrans (entailsOfValid θ (eqOfProof eqEnum))
      (eqTrans (eqPairIntro hFst hW) (entailsOfValid θ (eqOfProof Proof.pairEta)))))
  (by exact validOfEntails_extEq_of_h _ _ (eqTrans_extEq _ _))

private theorem enumDyadicEncodeUniv_isPure : enumDyadicEncodeUniv.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := encodeDyadicMor_isPure; have _ := enumDyadicMor_isPure
  have _ := szudzikPairMor_isPure; have _ := szudzikUnpairMor_isPure
  have _ := intToNatMor_isPure; have _ := natToIntMor_isPure
  have ⟨hS1, hS2, hSC⟩ := szudzikSubstCong_isPure; have _ := @hS1; have _ := @hS2; have _ := @hSC
  have _ := @szudzikUnpair_pair_isPure; have _ := @natToInt_intToNat_isPure; have _ := @validOfTtEntails_isPure
  have _ := @Proof.pairEta_isPure; have _ := @pairEtaProj_isPure
  dsimp only [enumDyadicEncodeUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def enumDyadic_encodeDyadic {Γ : Ob} (θ : Pred Γ) (prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    θ ⊢ₜ (enumDyadicT (encodeDyadicT prec w) =ₜ Mor.pair prec w) :=
  let σ := Mor.pair prec w
  let eqSub :
      ((enumDyadicT (encodeDyadicT (Mor.fst (X := Ob.nat) (Y := IntComplex)) Mor.snd) =ₜ Mor.id) ∘ σ) ≅
      (enumDyadicT (encodeDyadicT prec w) =ₜ Mor.pair prec w) :=
    eqSubstMap σ _ _ ⟫
    eqCongTerm
      (Protop.Proof.ass enumDyadicMor (encodeDyadicT (Mor.fst (X := Ob.nat) (Y := IntComplex)) Mor.snd) σ ⟫
       Proof.compCongR enumDyadicMor
         (Protop.Proof.ass encodeDyadicMor (Mor.pair Mor.fst Mor.snd) σ ⟫
          Proof.compCongR encodeDyadicMor
            (Protop.Proof.pairComp Mor.fst Mor.snd σ ⟫
             Protop.Proof.pairCong (Protop.Proof.pair1 prec w) (Protop.Proof.pair2 prec w))))
      (Protop.Proof.leftId σ)
  entailsOfValid θ (validCong eqSub (validSubst σ enumDyadicEncodeUniv))

theorem enumDyadic_encodeDyadic_isPure {Γ : Ob} {θ : Pred Γ} {prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    (hθ : θ.isPure = Bool.true) (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (enumDyadic_encodeDyadic θ prec w).isPure = Bool.true := by
  have _ := hθ; have _ := hp; have _ := hw
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := enumDyadicEncodeUniv_isPure; have _ := encodeDyadicMor_isPure; have _ := enumDyadicMor_isPure
  have _ := szudzikPairMor_isPure; have _ := intToNatMor_isPure
  dsimp only [enumDyadic_encodeDyadic]; prove_pure

-- ============================================================
-- 2. Hybrid 8-Direction Multi-Seed Descent + Fair Enumeration
-- ============================================================

-- Phase 1: 8-direction local descent in `RawIC` at `prec = 8` (`S = 256`)

private def rawCandNE : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair Mor.snd natZeroT) (Mor.pair Mor.snd natZeroT))

private def rawCandNW : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair natZeroT Mor.snd) (Mor.pair Mor.snd natZeroT))

private def rawCandSE : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair Mor.snd natZeroT) (Mor.pair natZeroT Mor.snd))

private def rawCandSW : RawSolverState ⟶ RawIC :=
  rawICAddT Mor.fst (Mor.pair (Mor.pair natZeroT Mor.snd) (Mor.pair natZeroT Mor.snd))

private theorem rawCandDiagDirs_isPure :
    rawCandNE.isPure = Bool.true ∧ rawCandNW.isPure = Bool.true ∧
    rawCandSE.isPure = Bool.true ∧ rawCandSW.isPure = Bool.true := by
  have ⟨_, _, _, _, _, hA, _, _, _, _, _, _, _⟩ := rawICPrimitives_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure, by prove_pure⟩

private def rawDescentStep8Mor : (RawSolverEnv ×ₜ RawSolverState) ⟶ RawSolverState := Mor.delay fun () =>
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
      (rawTryCandStep rawCandSW ∘ (rawTryCandStep rawCandSE ∘
       (rawTryCandStep rawCandNW ∘ (rawTryCandStep rawCandNE ∘
       (rawTryCandStep rawCandDown ∘ (rawTryCandStep rawCandUp ∘
       (rawTryCandStep rawCandLeft ∘ (rawTryCandStep rawCandRight ∘ init))))))))
  let stepAfterEval : ((RawSolverEnv ×ₜ RawSolverState) ×ₜ RawHomOut) ⟶ RawSolverState :=
    condObj ok0 (Mor.pair (Mor.fst ∘ st') natZeroT) search
  condObj (Mor.snd ∘ st) (stepAfterEval ∘ Mor.pair (Mor.id (X := RawSolverEnv ×ₜ RawSolverState)) ev0) st

private theorem rawDescentStep8Mor_isPure : rawDescentStep8Mor.isPure = Bool.true := by
  have ⟨_, _, _, _, _, _, _, _, hL1, _, _, _, _⟩ := rawICPrimitives_isPure
  have ⟨_, _, _, hHE⟩ := rawHomEval_ops_isPure
  have _ := condNat_isPure
  have ⟨hR, hL, hU, hD⟩ := rawCandDirs_isPure
  have ⟨hNE, hNW, hSE, hSW⟩ := rawCandDiagDirs_isPure
  have _ := rawTryCandStep_isPure hR; have _ := rawTryCandStep_isPure hL
  have _ := rawTryCandStep_isPure hU; have _ := rawTryCandStep_isPure hD
  have _ := rawTryCandStep_isPure hNE; have _ := rawTryCandStep_isPure hNW
  have _ := rawTryCandStep_isPure hSE; have _ := rawTryCandStep_isPure hSW
  have _ := rawFinishSearchMor_isPure
  have hS : RawSolverState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hS Ob.top_isPure)
  dsimp only [rawDescentStep8Mor, rawHomEval, rawHomIsSmall]
  exact Mor.delay_isPure (by prove_pure)

private def rawDescentLoop8Curried : Ob.nat ⟶ (RawSolverState ^ₜ (RawSolverState ×ₜ RawSolverEnv)) :=
  let zBody : (Ob.top ×ₜ (RawSolverState ×ₜ RawSolverEnv)) ⟶ RawSolverState := Mor.fst ∘ Mor.snd
  let sBody : ((RawSolverState ^ₜ (RawSolverState ×ₜ RawSolverEnv)) ×ₜ (RawSolverState ×ₜ RawSolverEnv)) ⟶ RawSolverState :=
    let curSt := Mor.eval ∘ Mor.pair Mor.fst Mor.snd
    let env := Mor.snd ∘ Mor.snd
    rawDescentStep8Mor ∘ Mor.pair env curSt
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

private theorem rawDescentLoop8Curried_isPure : rawDescentLoop8Curried.isPure = Bool.true := by
  have _ := rawDescentStep8Mor_isPure
  prove_pure

private def rawRunSeedMor (seed : Ob.top ⟶ RawIC) : (RawSolverEnv ×ₜ Ob.nat) ⟶ (RawIC ×ₜ Ob.nat) :=
  let env  := Mor.fst (X := RawSolverEnv) (Y := Ob.nat)
  let fuel := Mor.snd (X := RawSolverEnv) (Y := Ob.nat)
  let st0  := Mor.pair (seed ∘ Mor.bang (RawSolverEnv ×ₜ Ob.nat)) (natNumT 1024)
  let wFin := Mor.fst ∘ (Mor.eval ∘ Mor.pair (rawDescentLoop8Curried ∘ fuel) (Mor.pair st0 env))
  let stageW : (RawSolverEnv ×ₜ Ob.nat) ⟶ (RawSolverEnv ×ₜ RawIC) := Mor.pair env wFin
  let checkW : (RawSolverEnv ×ₜ RawIC) ⟶ (RawIC ×ₜ Ob.nat) :=
    let e := Mor.fst (X := RawSolverEnv) (Y := RawIC)
    let w := Mor.snd (X := RawSolverEnv) (Y := RawIC)
    let d := Mor.fst ∘ (Mor.fst ∘ e)
    let c := Mor.snd ∘ (Mor.fst ∘ e)
    let S := Mor.fst ∘ (Mor.snd ∘ e)
    let eNum := Mor.fst ∘ (Mor.snd ∘ (Mor.snd ∘ e))
    let eDen := Mor.snd ∘ (Mor.snd ∘ (Mor.snd ∘ e))
    let ev := rawHomEval d c w S
    let ok := rawHomIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
    Mor.pair w ok
  checkW ∘ stageW

private theorem rawRunSeedMor_isPure {seed : Ob.top ⟶ RawIC} (hs : seed.isPure = Bool.true) :
    (rawRunSeedMor seed).isPure = Bool.true := by
  have _ := hs; have _ := rawDescentLoop8Curried_isPure
  have ⟨_, _, _, _, _, _, _, _, hL1, _, _, _, _⟩ := rawICPrimitives_isPure
  have ⟨_, _, _, hHE⟩ := rawHomEval_ops_isPure
  have _ := condNat_isPure
  dsimp only [rawRunSeedMor, rawHomEval, rawHomIsSmall]; prove_pure

private def rawSeed (rx nx iy ny : Nat) : Ob.top ⟶ RawIC :=
  Mor.pair (Mor.pair (natNumT rx) (natNumT nx)) (Mor.pair (natNumT iy) (natNumT ny))

private theorem rawSeed_isPure (rx nx iy ny : Nat) : (rawSeed rx nx iy ny).isPure = Bool.true := by
  dsimp only [rawSeed]; prove_pure

/-- Phase 1 heuristic: run 8-direction local descent sequentially across seeds
    `(128, 64)`, `(128, 128)`, `(0, 0)` at `prec = 8` (`S = 256`), short-circuiting lazily. -/
private abbrev Phase1In : Ob := (Ob.nat ×ₜ IntComplexSeq) ×ₜ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))

private def rawPhase1Mor : Phase1In ⟶ IntComplex := Mor.delay fun () =>
  let d      := Mor.fst ∘ (Mor.fst (X := Ob.nat ×ₜ IntComplexSeq) (Y := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)))
  let c      := Mor.snd ∘ (Mor.fst (X := Ob.nat ×ₜ IntComplexSeq) (Y := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)))
  let budget := Mor.fst ∘ (Mor.snd (X := Ob.nat ×ₜ IntComplexSeq) (Y := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat)))
  let eNum   := Mor.fst ∘ (Mor.snd ∘ (Mor.snd (X := Ob.nat ×ₜ IntComplexSeq) (Y := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))))
  let eDen   := Mor.snd ∘ (Mor.snd ∘ (Mor.snd (X := Ob.nat ×ₜ IntComplexSeq) (Y := Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))))
  let fuel1  := natCondT (natNumT 32 -ₙ budget) (natNumT 32) budget
  let rawEnv := Mor.pair (Mor.pair d (rawICSeqOfIntCSeqMor ∘ c)) (Mor.pair (natNumT 256) (Mor.pair eNum eDen))
  let ctx0   := Mor.pair rawEnv fuel1
  let run2 := rawRunSeedMor (rawSeed 128 0 128 0)
  let run3 := rawRunSeedMor (rawSeed 0 0 0 0)
  let sel2 : ((RawSolverEnv ×ₜ Ob.nat) ×ₜ (RawIC ×ₜ Ob.nat)) ⟶ IntComplex :=
    let c2 := Mor.fst (X := RawSolverEnv ×ₜ Ob.nat) (Y := RawIC ×ₜ Ob.nat)
    let r2 := Mor.snd (X := RawSolverEnv ×ₜ Ob.nat) (Y := RawIC ×ₜ Ob.nat)
    intCOfRawICMor ∘ condObj (Mor.snd ∘ r2) (Mor.fst ∘ r2) (Mor.fst ∘ (run3 ∘ c2))
  let after2 : (RawSolverEnv ×ₜ Ob.nat) ⟶ IntComplex := sel2 ∘ Mor.pair Mor.id run2
  let run1 := rawRunSeedMor (rawSeed 128 0 64 0)
  let sel1 : ((RawSolverEnv ×ₜ Ob.nat) ×ₜ (RawIC ×ₜ Ob.nat)) ⟶ IntComplex :=
    let c1 := Mor.fst (X := RawSolverEnv ×ₜ Ob.nat) (Y := RawIC ×ₜ Ob.nat)
    let r1 := Mor.snd (X := RawSolverEnv ×ₜ Ob.nat) (Y := RawIC ×ₜ Ob.nat)
    condObj (Mor.snd ∘ r1) (intCOfRawICMor ∘ (Mor.fst ∘ r1)) (after2 ∘ c1)
  (sel1 ∘ Mor.pair Mor.id run1) ∘ ctx0

private theorem rawPhase1Mor_isPure : rawPhase1Mor.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have ⟨_, _, _, _, _, _, _, _, _, _, hFromRaw, hSeqToRaw, _⟩ := rawICPrimitives_isPure
  have _ := rawRunSeedMor_isPure (rawSeed_isPure 0 0 0 0)
  have _ := rawRunSeedMor_isPure (rawSeed_isPure 128 0 128 0)
  have _ := rawRunSeedMor_isPure (rawSeed_isPure 128 0 64 0)
  have _ := condNat_isPure
  have _ := natCaseMor_isPure (Ob.exp_isPure hIC Ob.top_isPure)
  have hRawIC : RawIC.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hRawIC Ob.top_isPure)
  dsimp only [rawPhase1Mor]; exact Mor.delay_isPure (by prove_pure)

-- Phase 2: Complete Fair Enumeration over `(prec, w)` using exact `homPolyEval`

abbrev FairEnv   : Ob := (Ob.nat ×ₜ IntComplexSeq) ×ₜ (Ob.nat ×ₜ Ob.nat)
abbrev FairCand  : Ob := Ob.nat ×ₜ IntComplex
abbrev FairState : Ob := Ob.nat ×ₜ (Ob.nat ×ₜ FairCand)

def evalCandSmallMor : (FairEnv ×ₜ FairCand) ⟶ Ob.nat := Mor.delay fun () =>
  let env  := Mor.fst (X := FairEnv) (Y := FairCand)
  let cand := Mor.snd (X := FairEnv) (Y := FairCand)
  let d    := Mor.fst ∘ (Mor.fst ∘ env)
  let c    := Mor.snd ∘ (Mor.fst ∘ env)
  let eNum := Mor.fst ∘ (Mor.snd ∘ env)
  let eDen := Mor.snd ∘ (Mor.snd ∘ env)
  let prec := Mor.fst ∘ cand
  let w    := Mor.snd ∘ cand
  let ev   := homPolyEval d c w (natPow2T prec)
  homEvalIsSmallMor ∘ Mor.pair ev (Mor.pair eNum eDen)

theorem evalCandSmallMor_isPure : evalCandSmallMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := homPolyEvalMor_isPure; have _ := pow2_isPure; have _ := homEvalIsSmallMor_isPure
  dsimp only [evalCandSmallMor]; exact Mor.delay_isPure (by prove_pure)

private def evalCandSmall_eq {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    (evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)) ≅
      homIsSmall (Mor.fst ∘ homPolyEval d c w (natPow2T prec))
                 (Mor.snd ∘ homPolyEval d c w (natPow2T prec)) eNum eDen :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  let cand := Mor.pair prec w
  let σ := Mor.pair env cand
  let eqEnv : (Mor.fst (X := FairEnv) (Y := FairCand) ∘ σ) ≅ env := Protop.Proof.pair1 _ _
  let eqCand : (Mor.snd (X := FairEnv) (Y := FairCand) ∘ σ) ≅ cand := Protop.Proof.pair2 _ _
  let eqDC : ((Mor.fst ∘ Mor.fst (X := FairEnv) (Y := FairCand)) ∘ σ) ≅ Mor.pair d c :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst eqEnv ⟫ Protop.Proof.pair1 _ _
  let eqD : ((Mor.fst ∘ (Mor.fst ∘ Mor.fst (X := FairEnv) (Y := FairCand))) ∘ σ) ≅ d :=
    Protop.Proof.ass Mor.fst (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.fst eqDC ⟫ Protop.Proof.pair1 _ _
  let eqC : ((Mor.snd ∘ (Mor.fst ∘ Mor.fst (X := FairEnv) (Y := FairCand))) ∘ σ) ≅ c :=
    Protop.Proof.ass Mor.snd (Mor.fst ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.snd eqDC ⟫ Protop.Proof.pair2 _ _
  let eqED : ((Mor.snd ∘ Mor.fst (X := FairEnv) (Y := FairCand)) ∘ σ) ≅ Mor.pair eNum eDen :=
    Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd eqEnv ⟫ Protop.Proof.pair2 _ _
  let eqNum : ((Mor.fst ∘ (Mor.snd ∘ Mor.fst (X := FairEnv) (Y := FairCand))) ∘ σ) ≅ eNum :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.fst eqED ⟫ Protop.Proof.pair1 _ _
  let eqDen : ((Mor.snd ∘ (Mor.snd ∘ Mor.fst (X := FairEnv) (Y := FairCand))) ∘ σ) ≅ eDen :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.fst) σ ⟫ Proof.compCongR Mor.snd eqED ⟫ Protop.Proof.pair2 _ _
  let eqPrec : ((Mor.fst ∘ Mor.snd (X := FairEnv) (Y := FairCand)) ∘ σ) ≅ prec :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst eqCand ⟫ Protop.Proof.pair1 _ _
  let eqW : ((Mor.snd ∘ Mor.snd (X := FairEnv) (Y := FairCand)) ∘ σ) ≅ w :=
    Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd eqCand ⟫ Protop.Proof.pair2 _ _
  let eqEv : (homPolyEval _ _ _ (natPow2T _) ∘ σ) ≅ homPolyEval d c w (natPow2T prec) :=
    homPolyEvalSubst σ _ _ _ _ ⟫ homPolyEvalCong eqD eqC eqW (Protop.Proof.ass pow2 _ σ ⟫ Proof.compCongR pow2 eqPrec)
  Protop.Proof.ass homEvalIsSmallMor _ σ ⟫
  Proof.compCongR homEvalIsSmallMor
    (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqEv
      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqNum eqDen)) ⟫
  homEvalIsSmallMor_eq (homPolyEval d c w (natPow2T prec)) eNum eDen

private theorem evalCandSmall_eq_isPure {Γ : Ob} {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq}
    {eNum eDen prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (evalCandSmall_eq d c eNum eDen prec w).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := hd; have _ := hc; have _ := hn; have _ := hhd; have _ := hp; have _ := hw
  have _ := evalCandSmallMor_isPure; have _ := homPolyEvalMor_isPure; have _ := pow2_isPure
  have _ := homEvalIsSmallMor_isPure; have _ := @homEvalIsSmallMor_eq_isPure
  dsimp only [evalCandSmall_eq, evalCandSmallMor]; prove_pure

private abbrev FairTryCtx : Ob := (Ob.nat ×ₜ (FairCand ×ₜ FairCand)) ×ₜ Ob.nat

private def fairTryStepMor : (FairState ×ₜ FairEnv) ⟶ FairState := Mor.delay fun () =>
  let cur := Mor.fst (X := FairState) (Y := FairEnv)
  let _env := Mor.snd (X := FairState) (Y := FairEnv)
  let k := Mor.fst ∘ cur
  let _curCand := Mor.snd ∘ (Mor.snd ∘ cur)
  let stage1 : (FairState ×ₜ FairEnv) ⟶ ((FairState ×ₜ FairEnv) ×ₜ FairCand) :=
    Mor.pair (Mor.id (X := FairState ×ₜ FairEnv)) (enumDyadicT k)
  let stage2 : ((FairState ×ₜ FairEnv) ×ₜ FairCand) ⟶ FairTryCtx :=
    let base := Mor.fst (X := FairState ×ₜ FairEnv) (Y := FairCand)
    let newCand := Mor.snd (X := FairState ×ₜ FairEnv) (Y := FairCand)
    let cur' := Mor.fst ∘ base
    let env' := Mor.snd ∘ base
    let k' := Mor.fst ∘ cur'
    let curCand' := Mor.snd ∘ (Mor.snd ∘ cur')
    let ok := evalCandSmallMor ∘ Mor.pair env' newCand
    Mor.pair (Mor.pair k' (Mor.pair curCand' newCand)) ok
  let decideMor : FairTryCtx ⟶ FairState :=
    let info := Mor.fst (X := Ob.nat ×ₜ (FairCand ×ₜ FairCand)) (Y := Ob.nat)
    let ok := Mor.snd (X := Ob.nat ×ₜ (FairCand ×ₜ FairCand)) (Y := Ob.nat)
    let k'' := Mor.fst ∘ info
    let cOld := Mor.fst ∘ (Mor.snd ∘ info)
    let cNew := Mor.snd ∘ (Mor.snd ∘ info)
    Mor.pair (natSucT k'') (condObj ok (Mor.pair (natNumT 1) cNew) (Mor.pair natZeroT cOld))
  decideMor ∘ (stage2 ∘ stage1)

private theorem fairTryStepMor_isPure : fairTryStepMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := enumDyadicMor_isPure; have _ := evalCandSmallMor_isPure; have _ := condNat_isPure
  have hPair : (Ob.nat ×ₜ FairCand).isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hPair Ob.top_isPure)
  dsimp only [fairTryStepMor]; exact Mor.delay_isPure (by prove_pure)

def fairEnumStepMor : (FairState ×ₜ FairEnv) ⟶ FairState := Mor.delay fun () =>
  let cur := Mor.fst (X := FairState) (Y := FairEnv)
  let k := Mor.fst ∘ cur
  let found := Mor.fst ∘ (Mor.snd ∘ cur)
  let cand := Mor.snd ∘ (Mor.snd ∘ cur)
  let stay := Mor.pair (natSucT k) (Mor.pair found cand)
  condObj found stay (fairTryStepMor ∘ Mor.id)

theorem fairEnumStepMor_isPure : fairEnumStepMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := fairTryStepMor_isPure; have _ := condNat_isPure
  have hSt : FairState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hSt Ob.top_isPure)
  dsimp only [fairEnumStepMor]; exact Mor.delay_isPure (by prove_pure)

def fairEnumLoopCurried : Ob.nat ⟶ (FairState ^ₜ FairEnv) :=
  let zBody : (Ob.top ×ₜ FairEnv) ⟶ FairState :=
    Mor.pair natZeroT (Mor.pair natZeroT (Mor.pair natZeroT (intCMk intZeroT intZeroT)))
  let sBody : ((FairState ^ₜ FairEnv) ×ₜ FairEnv) ⟶ FairState :=
    let cur := Mor.eval ∘ Mor.pair Mor.fst Mor.snd
    fairEnumStepMor ∘ Mor.pair cur Mor.snd
  Mor.natRec (Mor.curry zBody) (Mor.curry sBody)

theorem fairEnumLoopCurried_isPure : fairEnumLoopCurried.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := fairEnumStepMor_isPure; have _ := intZeroUniv_isPure
  dsimp only [fairEnumLoopCurried]; prove_pure

def fairEnumLoop {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ FairState :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  Mor.eval ∘ Mor.pair (fairEnumLoopCurried ∘ budget) env

theorem fairEnumLoop_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq}
    {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (fairEnumLoop budget d c eNum eDen).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := fairEnumLoopCurried_isPure
  dsimp only [fairEnumLoop]; prove_pure

/-- Phase-2-only pure fair enumeration solver (useful for direct CEK testing). -/
def complexFTASolveEnumDyadic {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ FairCand :=
  Mor.snd ∘ (Mor.snd ∘ fairEnumLoop budget d c eNum eDen)

theorem complexFTASolveEnumDyadic_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveEnumDyadic budget d c eNum eDen).isPure = Bool.true :=
  Mor.comp_isPure (by have ⟨_, _⟩ := intComplexOb_isPure; prove_pure)
    (Mor.comp_isPure (by have ⟨_, _⟩ := intComplexOb_isPure; prove_pure) (fairEnumLoop_isPure hb hd hc hn hhd))

def complexFTASolveEnumCert {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  evalCandSmallMor ∘ Mor.pair env (complexFTASolveEnumDyadic budget d c eNum eDen)

theorem complexFTASolveEnumCert_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveEnumCert budget d c eNum eDen).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := evalCandSmallMor_isPure
  have _ := complexFTASolveEnumDyadic_isPure hb hd hc hn hhd
  dsimp only [complexFTASolveEnumCert]; prove_pure

-- Combined Hybrid Solver

private def fairHybridSelectMor : ((FairEnv ×ₜ Ob.nat) ×ₜ IntComplex) ⟶ FairCand := Mor.delay fun () =>
  let base   := Mor.fst (X := FairEnv ×ₜ Ob.nat) (Y := IntComplex)
  let env    := Mor.fst ∘ base
  let _budget := Mor.snd ∘ base
  let w1     := Mor.snd (X := FairEnv ×ₜ Ob.nat) (Y := IntComplex)
  let cand1  := Mor.pair (natNumT 8) w1
  let stageC : ((FairEnv ×ₜ Ob.nat) ×ₜ IntComplex) ⟶ (((FairEnv ×ₜ Ob.nat) ×ₜ FairCand) ×ₜ Ob.nat) :=
    Mor.pair (Mor.pair base cand1) (evalCandSmallMor ∘ Mor.pair env cand1)
  let selFin : (((FairEnv ×ₜ Ob.nat) ×ₜ FairCand) ×ₜ Ob.nat) ⟶ FairCand :=
    let info := Mor.fst (X := (FairEnv ×ₜ Ob.nat) ×ₜ FairCand) (Y := Ob.nat)
    let ok1  := Mor.snd (X := (FairEnv ×ₜ Ob.nat) ×ₜ FairCand) (Y := Ob.nat)
    let b'   := Mor.fst ∘ info
    let env' := Mor.fst ∘ b'
    let bud' := Mor.snd ∘ b'
    let c1'  := Mor.snd ∘ info
    condObj ok1 c1' (Mor.snd ∘ (Mor.snd ∘ (Mor.eval ∘ Mor.pair (fairEnumLoopCurried ∘ bud') env')))
  selFin ∘ stageC

private theorem fairHybridSelectMor_isPure : fairHybridSelectMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := evalCandSmallMor_isPure; have _ := fairEnumLoopCurried_isPure; have _ := condNat_isPure
  have hFC : FairCand.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hFC Ob.top_isPure)
  dsimp only [fairHybridSelectMor]; exact Mor.delay_isPure (by prove_pure)

/-- Hybrid complete dyadic FTA solver returning `(prec, w) : Ob.nat ×ₜ IntComplex`.
    Runs fast multi-seed 8-direction local descent at `prec = 8` first, lazily falling
    back to fair Szudzik enumeration `fairEnumLoop` if Phase 1 does not certify. -/
def complexFTASolveFairDyadic {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ FairCand :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  let w1 := rawPhase1Mor ∘ Mor.pair (Mor.pair d c) (Mor.pair budget (Mor.pair eNum eDen))
  fairHybridSelectMor ∘ Mor.pair (Mor.pair env budget) w1

theorem complexFTASolveFairDyadic_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveFairDyadic budget d c eNum eDen).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := rawPhase1Mor_isPure; have _ := fairHybridSelectMor_isPure
  dsimp only [complexFTASolveFairDyadic]; prove_pure

private def fairToRatPostMor : FairCand ⟶ RatComplex :=
  ratCOfDyadic Mor.fst Mor.snd

private theorem fairToRatPostMor_isPure : fairToRatPostMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  dsimp only [fairToRatPostMor]; prove_pure

private def fairToWithStatusPostMor : (FairEnv ×ₜ FairCand) ⟶ (RatComplex ×ₜ Ob.nat) :=
  let cand := Mor.snd (X := FairEnv) (Y := FairCand)
  Mor.pair (fairToRatPostMor ∘ cand) (evalCandSmallMor ∘ Mor.id)

private theorem fairToWithStatusPostMor_isPure : fairToWithStatusPostMor.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := fairToRatPostMor_isPure; have _ := evalCandSmallMor_isPure
  dsimp only [fairToWithStatusPostMor]; prove_pure

/-- Complete hybrid dyadic rational root output in `RatComplex`. -/
def complexFTASolveFair {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ RatComplex :=
  fairToRatPostMor ∘ complexFTASolveFairDyadic budget d c eNum eDen

theorem complexFTASolveFair_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveFair budget d c eNum eDen).isPure = Bool.true :=
  Mor.comp_isPure fairToRatPostMor_isPure (complexFTASolveFairDyadic_isPure hb hd hc hn hhd)

/-- Residual certificate for `complexFTASolveFair` (`1` iff certified `< eNum / eDen`). -/
def complexFTASolveFairCert {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ Ob.nat :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  evalCandSmallMor ∘ Mor.pair env (complexFTASolveFairDyadic budget d c eNum eDen)

theorem complexFTASolveFairCert_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveFairCert budget d c eNum eDen).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := evalCandSmallMor_isPure
  have _ := complexFTASolveFairDyadic_isPure hb hd hc hn hhd
  dsimp only [complexFTASolveFairCert]; prove_pure

/-- Single-pass bundled root and status `(root, status)` for the complete hybrid solver. -/
def complexFTASolveFairWithStatus {Γ : Ob} (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq)
    (eNum eDen : Γ ⟶ Ob.nat) : Γ ⟶ (RatComplex ×ₜ Ob.nat) :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  fairToWithStatusPostMor ∘ Mor.pair env (complexFTASolveFairDyadic budget d c eNum eDen)

theorem complexFTASolveFairWithStatus_isPure {Γ : Ob} {budget d : Γ ⟶ Ob.nat}
    {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveFairWithStatus budget d c eNum eDen).isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := fairToWithStatusPostMor_isPure
  have _ := complexFTASolveFairDyadic_isPure hb hd hc hn hhd
  dsimp only [complexFTASolveFairWithStatus]; prove_pure

-- ============================================================
-- 3. Pure Soundness of Hybrid Solver
-- ============================================================

private def complexFTASolveFairWithStatus_eqs {Γ : Ob}
    (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat) :
    let res := complexFTASolveFairWithStatus budget d c eNum eDen
    let root := complexFTASolveFair budget d c eNum eDen
    let cert := complexFTASolveFairCert budget d c eNum eDen
    (Mor.fst ∘ res ≅ root) × (Mor.snd ∘ res ≅ cert) :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  let resDy := complexFTASolveFairDyadic budget d c eNum eDen
  let σ := Mor.pair env resDy
  let eqFst : (Mor.fst ∘ (fairToWithStatusPostMor ∘ σ)) ≅ (fairToRatPostMor ∘ resDy) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.fst fairToWithStatusPostMor σ) ⟫
    Proof.compCongL (Protop.Proof.pair1 _ _) σ ⟫
    Protop.Proof.ass fairToRatPostMor Mor.snd σ ⟫
    Proof.compCongR fairToRatPostMor (Protop.Proof.pair2 env resDy)
  let eqSnd : (Mor.snd ∘ (fairToWithStatusPostMor ∘ σ)) ≅ (evalCandSmallMor ∘ σ) :=
    Protop.Proof.sym (Protop.Proof.ass Mor.snd fairToWithStatusPostMor σ) ⟫
    Proof.compCongL (Protop.Proof.pair2 _ _) σ ⟫
    Protop.Proof.ass evalCandSmallMor Mor.id σ ⟫
    Proof.compCongR evalCandSmallMor (Protop.Proof.leftId σ)
  (eqFst, eqSnd)

private theorem complexFTASolveFairWithStatus_eqs_isPure {Γ : Ob}
    {budget d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true) :
    (complexFTASolveFairWithStatus_eqs budget d c eNum eDen).1.isPure = Bool.true ∧
    (complexFTASolveFairWithStatus_eqs budget d c eNum eDen).2.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := fairToRatPostMor_isPure; have _ := evalCandSmallMor_isPure
  have _ := fairToWithStatusPostMor_isPure
  have _ := complexFTASolveFairDyadic_isPure hb hd hc hn hhd
  dsimp only [complexFTASolveFairWithStatus_eqs, complexFTASolveFair, complexFTASolveFairCert,
    complexFTASolveFairWithStatus]
  exact ⟨by prove_pure, by prove_pure⟩

private def complexFTASolveFair_ratEq {Γ : Ob}
    (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat) :
    let resDy := complexFTASolveFairDyadic budget d c eNum eDen
    complexFTASolveFair budget d c eNum eDen ≅ ratCOfDyadic (Mor.fst ∘ resDy) (Mor.snd ∘ resDy) :=
  let resDy := complexFTASolveFairDyadic budget d c eNum eDen
  ratCOfDyadicSubst resDy Mor.fst Mor.snd

def complexFTASolveFair_sound {Γ : Ob} {θ : Pred Γ}
    (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hCert : θ ⊢ₜ (complexFTASolveFairCert budget d c eNum eDen =ₜ natNumT 1)) :
    θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c)
            (complexOfRatC (complexFTASolveFair budget d c eNum eDen)))
          <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let resDy := complexFTASolveFairDyadic budget d c eNum eDen
  let prec := Mor.fst ∘ resDy
  let w := Mor.snd ∘ resDy
  let ev := homPolyEval d c w (natPow2T prec)
  let hSpec := homPolyEval_spec θ d prec c w
  let eqCand : complexFTASolveFairCert budget d c eNum eDen ≅
      evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w) :=
    Proof.compCongR evalCandSmallMor
      (Protop.Proof.pairCong (Protop.Proof.refl _) (Protop.Proof.sym (pairEtaProj resDy)))
  let hSmall : θ ⊢ₜ (homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen =ₜ natNumT 1) :=
    predCong (eqCongTerm (eqCand ⟫ evalCandSmall_eq d c eNum eDen prec w) (Protop.Proof.refl _)) hCert
  let hRoot := homIsSmall_sound (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
    (polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))
    hDen (andElim1Ctx hSpec) hSmall (andElim2Ctx hSpec)
  predCong (realCLtCong (complexAbsCong (polyEvalCong (Protop.Proof.refl d) (Protop.Proof.refl _)
    (complexOfRatCCong (Protop.Proof.sym (complexFTASolveFair_ratEq budget d c eNum eDen)))))
    (Protop.Proof.refl _)) hRoot

theorem complexFTASolveFair_sound_isPure {Γ : Ob} {θ : Pred Γ}
    {budget d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    {hCert : θ ⊢ₜ (complexFTASolveFairCert budget d c eNum eDen =ₜ natNumT 1)}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hDp : hDen.isPure = Bool.true) (hCp : hCert.isPure = Bool.true) :
    (complexFTASolveFair_sound budget d c eNum eDen hDen hCert).isPure = Bool.true := by
  have hθ := entails_ant_isPure hDp
  have _ := hθ; have _ := hCp
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure; have _ := complexOb_isPure
  have hDy := complexFTASolveFairDyadic_isPure hb hd hc hn hhd
  have hp : (Mor.fst ∘ complexFTASolveFairDyadic budget d c eNum eDen).isPure = Bool.true :=
    Mor.comp_isPure (Mor.fst_isPure Ob.nat_isPure hIC) hDy
  have hw : (Mor.snd ∘ complexFTASolveFairDyadic budget d c eNum eDen).isPure = Bool.true :=
    Mor.comp_isPure (Mor.snd_isPure Ob.nat_isPure hIC) hDy
  have _ := complexFTASolveFair_isPure hb hd hc hn hhd
  have _ := evalCandSmallMor_isPure
  have _ := evalCandSmall_eq_isPure hd hc hn hhd hp hw
  have _ := homPolyEval_spec_isPure hθ hd hp hc hw
  have _ := homPolyEvalMor_isPure; have _ := pow2_isPure; have _ := polyEvalMor_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfRatCMor_isPure; have _ := complexAbsMor_isPure
  have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure; have _ := realCOfRatMor_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure; have _ := realCLtOp_isPure
  have _ := @Proof.pairEta_isPure; have _ := @pairEtaProj_isPure
  have _ := @ratOfIntSubst_isPure; have _ := @ratPow2InvSubst_isPure
  dsimp only [complexFTASolveFair_sound, complexFTASolveFair_ratEq, complexFTASolveFairCert]
  exact predCong_isPure (by prove_pure) (homIsSmall_sound_isPure hDp (by prove_pure) (by prove_pure) (by prove_pure))

def complexFTASolveFairWithStatus_sound {Γ : Ob} {θ : Pred Γ}
    (budget d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hStat : θ ⊢ₜ (Mor.snd ∘ complexFTASolveFairWithStatus budget d c eNum eDen =ₜ natNumT 1)) :
    θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c)
            (complexOfRatC (Mor.fst ∘ complexFTASolveFairWithStatus budget d c eNum eDen)))
          <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let eqs := complexFTASolveFairWithStatus_eqs budget d c eNum eDen
  let hCert : θ ⊢ₜ (complexFTASolveFairCert budget d c eNum eDen =ₜ natNumT 1) :=
    predCong (eqCongTerm eqs.2 (Protop.Proof.refl _)) hStat
  let hRoot := complexFTASolveFair_sound budget d c eNum eDen hDen hCert
  predCong (realCLtCong (complexAbsCong (polyEvalCong (Protop.Proof.refl d) (Protop.Proof.refl _)
    (complexOfRatCCong (Protop.Proof.sym eqs.1)))) (Protop.Proof.refl _)) hRoot

theorem complexFTASolveFairWithStatus_sound_isPure {Γ : Ob} {θ : Pred Γ}
    {budget d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    {hStat : θ ⊢ₜ (Mor.snd ∘ complexFTASolveFairWithStatus budget d c eNum eDen =ₜ natNumT 1)}
    (hb : budget.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hDp : hDen.isPure = Bool.true) (hSp : hStat.isPure = Bool.true) :
    (complexFTASolveFairWithStatus_sound budget d c eNum eDen hDen hStat).isPure = Bool.true := by
  have _ := entails_ant_isPure hDp; have _ := hSp
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure; have _ := complexOb_isPure
  have ⟨hEq1, hEq2⟩ := complexFTASolveFairWithStatus_eqs_isPure hb hd hc hn hhd
  have _ := hEq1; have _ := hEq2
  have _ := complexFTASolveFair_isPure hb hd hc hn hhd
  have _ := complexFTASolveFairCert_isPure hb hd hc hn hhd
  have _ := complexFTASolveFairWithStatus_isPure hb hd hc hn hhd
  have _ := @complexFTASolveFair_sound_isPure
  have _ := polyEvalMor_isPure; have _ := complexSeqOfIntCMor_isPure
  have _ := complexOfRatCMor_isPure; have _ := complexAbsMor_isPure; have _ := realCLtOp_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure; have _ := realCOfRatMor_isPure
  dsimp only [complexFTASolveFairWithStatus_sound]
  exact predCong_isPure (by prove_pure) (complexFTASolveFair_sound_isPure hb hd hc hn hhd hDp (by prove_pure))

-- ============================================================
-- 4. Pure Eventual Completeness
-- ============================================================

private theorem realCAddLeMono_isPure_loc {Γ : Ob} {θ : Pred Γ} {a b c d : Γ ⟶ ℝ_C}
    {hab : θ ⊢ₜ (a ≤c b)} {hcd : θ ⊢ₜ (c ≤c d)}
    (h1 : hab.isPure = Bool.true) (h2 : hcd.isPure = Bool.true) :
    (realCAddLeMono hab hcd).isPure = Bool.true := by
  have _ := entails_ant_isPure h1; have _ := @realDAddLeMono_isPure
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindAdd_isPure
  have _ := cauchyToDedekind_isPure; have _ := realCAdd_isPure; have _ := realDAdd_isPure
  have _ := realCLeOp_isPure; have _ := realDLeOp_isPure
  prove_pure

private def predSubstEqTransport {Γ X : Ob} {θ : Pred Γ} (φ : Pred X) {a b : Γ ⟶ X}
    (hab : θ ⊢ₜ (a =ₜ b)) (ha : θ ⊢ₜ (φ ∘ a)) : θ ⊢ₜ (φ ∘ b) :=
  let R : (X ×ₜ Ob.top) ⟶ Ob.omega := φ ∘ Mor.fst
  let eqP (x : Γ ⟶ X) : (R ∘ Mor.pair x (Mor.bang Γ)) ≅ (φ ∘ x) :=
    Protop.Proof.ass φ Mor.fst (Mor.pair x (Mor.bang Γ)) ⟫
    Proof.compCongR φ (Protop.Proof.pair1 x (Mor.bang Γ))
  predCong (eqP b) (predEqCongL R hab (Mor.bang Γ) (predCong (Protop.Proof.sym (eqP a)) ha))

private theorem predSubstEqTransport_isPure {Γ X : Ob} {θ : Pred Γ} {φ : Pred X} {a b : Γ ⟶ X}
    {hab : θ ⊢ₜ (a =ₜ b)} {ha : θ ⊢ₜ (φ ∘ a)}
    (hφ : φ.isPure = Bool.true) (hh1 : hab.isPure = Bool.true) (hh2 : ha.isPure = Bool.true) :
    (predSubstEqTransport φ hab ha).isPure = Bool.true := by
  have _ := hφ; have _ := hh1; have _ := hh2
  have _ := entails_ant_isPure hh1
  have _ := Ob.dom_isPure_of_mor hφ
  dsimp only [predSubstEqTransport]; prove_pure

private def existsIntroCtxAt {Δ Γ X : Ob} {θ : Pred Δ} {φ : Pred (Γ ×ₜ X)}
    (σ : Δ ⟶ Γ) (t : Δ ⟶ X) (h : θ ⊢ₜ (φ ∘ Mor.pair σ t)) :
    θ ⊢ₜ (existsₜ (X := X) φ ∘ σ) :=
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
  have _ := hσ; have _ := ht
  dsimp only [existsIntroCtxAt]; prove_pure

private def realCOfNatSuc_cong {Γ : Ob} (n : Γ ⟶ Ob.nat) :
    realCOfNat (natSucT n) ≅ (realCOfNat n +c realCOneT) :=
  Proof.compCongR realCOfNatMor (natPoly1 n (.suc (.atom 0)) (.add (.atom 0) (.num 1))) ⟫
  Protop.Proof.sym (realCOfNatAdd_cong n (natNumT 1)) ⟫
  binCong realCAdd (Protop.Proof.refl (realCOfNat n)) realCOfNatOne_cong

private theorem realCOfNatSuc_cong_isPure {Γ : Ob} {n : Γ ⟶ Ob.nat} (hn : n.isPure = Bool.true) :
    (realCOfNatSuc_cong n).isPure = Bool.true := by
  have _ := hn; have hΓ := Ob.dom_isPure_of_mor hn
  have _ := realCOfNatMor_isPure; have _ := realCAdd_isPure; have _ := realCOneUniv_isPure
  have _ := @natPoly1_isPure; have _ := @realCOfNatAdd_cong_isPure
  have _ := realCOfNatZeroOne_cong_isPure hΓ
  dsimp only [realCOfNatSuc_cong]; prove_pure

private def natLtBool_eqOne_of_lt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (h : θ ⊢ₜ (a <ₙ b)) : θ ⊢ₜ (natLtBoolT a b =ₜ natNumT 1) :=
  let k := b -ₙ natSucT a
  let hSub : θ ⊢ₜ ((b -ₙ a) =ₜ natSucT k) := natSubPosOfLt h
  eqTrans (eqCong condNat (eqPairIntro hSub (eqReflEntails θ (Mor.pair natZeroT (natNumT 1)))))
    (entailsOfValid θ (eqOfProof (condNatSuc_cong k natZeroT (natNumT 1))))

private theorem natLtBool_eqOne_of_lt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    {h : θ ⊢ₜ (a <ₙ b)} (hh : h.isPure = Bool.true) :
    (natLtBool_eqOne_of_lt h).isPure = Bool.true := by
  have _ := entails_ant_isPure hh; have _ := condNat_isPure
  have _ := @natSubPosOfLt_isPure; have _ := @condNatSuc_cong_isPure
  dsimp only [natLtBool_eqOne_of_lt, natLtBoolT]; prove_pure

private def natLtBool_zeroOrOne {Γ : Ob} (θ : Pred Γ) (a b : Γ ⟶ Ob.nat) :
    θ ⊢ₜ ((natLtBoolT a b =ₜ natZeroT) ∨ₜ (natLtBoolT a b =ₜ natNumT 1)) :=
  orElimCtx (entailsOfValid θ (natLeDecidable b a))
    (let ant := θ ∧ₜ (b ≤ₙ a)
     let hLe : ant ⊢ₜ ((b -ₙ a) =ₜ natZeroT) := andElim2 _ _
     let hZ : ant ⊢ₜ (natLtBoolT a b =ₜ natZeroT) :=
       eqTrans (eqCong condNat (eqPairIntro hLe (eqReflEntails ant (Mor.pair natZeroT (natNumT 1)))))
         (entailsOfValid ant (eqOfProof (condNatZero_cong natZeroT (natNumT 1))))
     (orIntro1Ctx hZ : ant ⊢ₜ ((natLtBoolT a b =ₜ natZeroT) ∨ₜ (natLtBoolT a b =ₜ natNumT 1))))
    (orIntro2Ctx (natLtBool_eqOne_of_lt (natNotLeToLt (andElim2 _ _))))

private theorem natLtBool_zeroOrOne_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (ha : a.isPure = Bool.true) (hb : b.isPure = Bool.true) :
    (natLtBool_zeroOrOne θ a b).isPure = Bool.true := by
  have _ := hθ; have _ := ha; have _ := hb
  have _ := condNat_isPure; have _ := @natLeDecidable_isPure; have _ := @natNotLeToLt_isPure
  have _ := @condNatZero_cong_isPure; have _ := @natLtBool_eqOne_of_lt_isPure
  dsimp only [natLtBool_zeroOrOne, natLtBoolT]; prove_pure

private def evalCandSmall_zeroOrOne {Γ : Ob} (θ : Pred Γ)
    (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex) :
    let ok := evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)
    θ ⊢ₜ ((ok =ₜ natZeroT) ∨ₜ (ok =ₜ natNumT 1)) :=
  let ok := evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)
  let ev := homPolyEval d c w (natPow2T prec)
  let sm := homIsSmall (Mor.fst ∘ ev) (Mor.snd ∘ ev) eNum eDen
  let hEq : ok ≅ sm := evalCandSmall_eq d c eNum eDen prec w
  predCong (orCong (eqCongTerm (Protop.Proof.sym hEq) (Protop.Proof.refl natZeroT))
    (eqCongTerm (Protop.Proof.sym hEq) (Protop.Proof.refl (natNumT 1))))
    (natLtBool_zeroOrOne θ (intCL1T (Mor.fst ∘ ev) *ₙ eDen) (eNum *ₙ (Mor.snd ∘ ev)))

private theorem evalCandSmall_zeroOrOne_isPure {Γ : Ob} {θ : Pred Γ}
    {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    (hθ : θ.isPure = Bool.true) (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) :
    (evalCandSmall_zeroOrOne θ d c eNum eDen prec w).isPure = Bool.true := by
  have _ := hθ; have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := evalCandSmallMor_isPure; have _ := homPolyEvalMor_isPure; have _ := pow2_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure
  have _ := evalCandSmall_eq_isPure hd hc hn hhd hp hw
  have _ := @natLtBool_zeroOrOne_isPure
  dsimp only [evalCandSmall_zeroOrOne, homIsSmall, intCL1T]; prove_pure

private def natLtPow2Univ : Valid (Mor.id (X := Ob.nat) <ₙ natPow2T Mor.id) :=
  Protop.Proof.delayFalse (fun () =>
    let P : Pred Ob.nat := Mor.id (X := Ob.nat) <ₙ natPow2T Mor.id
    let hz : Valid (P ∘ Mor.zero) :=
      let eqZeroTop : Mor.zero ≅ natZeroT (Γ := Ob.top) :=
        Protop.Proof.sym (Protop.Proof.rightId Mor.zero) ⟫
        Proof.compCongR Mor.zero (Protop.Proof.term (Mor.id (X := Ob.top)) (Mor.bang Ob.top))
      let eqP : (P ∘ Mor.zero) ≅ (natZeroT <ₙ natNumT 1) :=
        natLtSubst Mor.zero Mor.id (natPow2T Mor.id) ⟫
        natLtCong (Protop.Proof.leftId Mor.zero ⟫ eqZeroTop)
          (Protop.Proof.ass pow2 Mor.id Mor.zero ⟫ Proof.compCongR pow2 (Protop.Proof.leftId Mor.zero ⟫ eqZeroTop) ⟫ pow2Zero_cong)
      let h1 : Valid (natZeroT <ₙ natNumT 1) :=
        validOfTtEntails (predCong (natLtCong (Protop.Proof.refl natZeroT) (Protop.Proof.sym (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang Ob.top))))
          (natZeroLtSuc (tt (Γ := Ob.top)) natZeroT))
      validCong (Protop.Proof.sym eqP) h1
    let hs : P ⊢ₜ (P ∘ Mor.suc) :=
      let x : Ob.nat ⟶ Ob.nat := Mor.id
      let m := natPow2T x
      let hLt : P ⊢ₜ (natSucT x ≤ₙ m) := entailsRefl P
      let hPos : P ⊢ₜ (natSucT natZeroT ≤ₙ m) := pow2Pos P x
      let hSum : P ⊢ₜ ((natSucT x +ₙ natSucT natZeroT) ≤ₙ (m +ₙ m)) :=
        natAddLeMono hLt hPos
      let eqSuc : natSucT (natSucT x) ≅ (natSucT x +ₙ natSucT natZeroT) :=
        natPoly1 x (.suc (.suc (.atom 0))) (.add (.suc (.atom 0)) (.suc (.num 0)))
      let eqSub : (P ∘ Mor.suc) ≅ (natSucT x <ₙ natPow2T (natSucT x)) :=
        natLtSubst Mor.suc Mor.id (natPow2T Mor.id) ⟫
        natLtCong (Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc))
          (Protop.Proof.ass pow2 Mor.id Mor.suc ⟫ Proof.compCongR pow2 (Protop.Proof.leftId Mor.suc ⟫ Protop.Proof.sym (Protop.Proof.rightId Mor.suc)))
      entailsCong (Protop.Proof.refl P) (Protop.Proof.sym eqSub)
        (eqTrans (entailsOfValid P (eqOfProof (binCong monus eqSuc (pow2Suc_cong x)))) hSum)
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem natLtPow2Univ_isPure : natLtPow2Univ.isPure = Bool.true := by
  have _ := Ob.top_isPure
  have _ := pow2_isPure; have _ := pow2Zero_cong_isPure Ob.top_isPure; have _ := @pow2Suc_cong_isPure
  have _ := @pow2Pos_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natAddLeMono_isPure
  have _ := @natPoly1_isPure; have _ := @natIndClosed_isPure; have _ := @validOfTtEntails_isPure
  dsimp only [natLtPow2Univ]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def natLtPow2 {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) : θ ⊢ₜ (n <ₙ natPow2T n) :=
  let eqSub : ((Mor.id (X := Ob.nat) <ₙ natPow2T Mor.id) ∘ n) ≅ (n <ₙ natPow2T n) :=
    natLtSubst n Mor.id (natPow2T Mor.id) ⟫
    natLtCong (Protop.Proof.leftId n) (Protop.Proof.ass pow2 Mor.id n ⟫ Proof.compCongR pow2 (Protop.Proof.leftId n))
  entailsOfValid θ (validCong eqSub (validSubst n natLtPow2Univ))

theorem natLtPow2_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (natLtPow2 θ n).isPure = Bool.true := by
  have _ := hθ; have _ := hn; have _ := natLtPow2Univ_isPure; have _ := pow2_isPure
  dsimp only [natLtPow2]; prove_pure

private abbrev PolyMonoParam : Ob := ComplexSeq ×ₜ ℝ_C ×ₜ ℝ_C

private def polyAbsSumMonoUniv :
    Valid (forallₜ (X := PolyMonoParam)
      (let d := Mor.fst (X := Ob.nat) (Y := PolyMonoParam)
       let p := Mor.snd (X := Ob.nat) (Y := PolyMonoParam)
       let s := Mor.fst ∘ p
       let r1 := Mor.fst ∘ (Mor.snd ∘ p)
       let r2 := Mor.snd ∘ (Mor.snd ∘ p)
       (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ (polyAbsSum d s r1 ≤c polyAbsSum d s r2)))) :=
  Protop.Proof.delayFalse (fun () =>
    let d0 := Mor.fst (X := Ob.nat) (Y := PolyMonoParam)
    let p0 := Mor.snd (X := Ob.nat) (Y := PolyMonoParam)
    let s0 := Mor.fst ∘ p0
    let r10 := Mor.fst ∘ (Mor.snd ∘ p0)
    let r20 := Mor.snd ∘ (Mor.snd ∘ p0)
    let body : Pred (Ob.nat ×ₜ PolyMonoParam) :=
      ((realCZeroT ≤c r10) ∧ₜ (r10 ≤c r20)) ⇒ₜ (polyAbsSum d0 s0 r10 ≤c polyAbsSum d0 s0 r20)
    let φ : Pred Ob.nat := forallₜ (X := PolyMonoParam) body
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := PolyMonoParam)
      let p : (Ob.top ×ₜ PolyMonoParam) ⟶ PolyMonoParam := Mor.snd
      let s := Mor.fst (X := ComplexSeq) ∘ p
      let r1 := Mor.fst (X := ℝ_C) ∘ (Mor.snd ∘ p)
      let r2 := Mor.snd (X := ℝ_C) ∘ (Mor.snd ∘ p)
      let hdM : (d0 ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫
        Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫
        Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hsM : (s0 ∘ m) ≅ s := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let hrP : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ p) :=
        Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId p)
      let hr1M : (r10 ∘ m) ≅ r1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst hrP
      let hr2M : (r20 ∘ m) ≅ r2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd hrP
      let c0 := complexAbs (cAt s natZeroT)
      let hGoal : ((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⊢ₜ (polyAbsSum natZeroT s r1 ≤c polyAbsSum natZeroT s r2) :=
        predCong (realCLeCong (Protop.Proof.sym (polyAbsSumZero s r1)) (Protop.Proof.sym (polyAbsSumZero s r2)))
          (realCLeRefl ((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) c0)
      let hImp : Valid (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ (polyAbsSum natZeroT s r1 ≤c polyAbsSum natZeroT s r2)) :=
        validOfTtEntails (impIntro (entailsTrans (andElim2 _ _) hGoal))
      let eqBody : (body ∘ m) ≅ (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ (polyAbsSum natZeroT s r1 ≤c polyAbsSum natZeroT s r2)) :=
        impSubst m _ _ ⟫ impCong
          (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hr1M) (realCLeSubst m _ _ ⟫ realCLeCong hr1M hr2M))
          (realCLeSubst m _ _ ⟫ realCLeCong
            (polyAbsSumSubst m _ _ _ ⟫ polyAbsSumCong hdM hsM hr1M)
            (polyAbsSumSubst m _ _ _ ⟫ polyAbsSumCong hdM hsM hr2M))
      validCong (Protop.Proof.sym (forallSubst σ0 body)) (forallIntroValid (validCong (Protop.Proof.sym eqBody) hImp))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := PolyMonoParam)
      let d := d0; let s := s0; let r1 := r10; let r2 := r20
      let σIH := Mor.pair (cShift s) (Mor.pair r1 r2)
      let hElim := forallElim (entailsCong (Protop.Proof.refl _) (forallSubst d body) (entailsSubst Mor.fst (entailsRefl φ))) σIH
      let hShiftS : (s0 ∘ Mor.pair d σIH) ≅ cShift s :=
        Protop.Proof.ass Mor.fst Mor.snd (Mor.pair d σIH) ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d σIH) ⟫ Protop.Proof.pair1 _ _
      let hPairR : ((Mor.snd ∘ Mor.snd) ∘ Mor.pair d σIH) ≅ Mor.pair r1 r2 :=
        Protop.Proof.ass Mor.snd Mor.snd (Mor.pair d σIH) ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d σIH) ⟫ Protop.Proof.pair2 _ _
      let hR1S : (r10 ∘ Mor.pair d σIH) ≅ r1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) _ ⟫ Proof.compCongR Mor.fst hPairR ⟫ Protop.Proof.pair1 _ _
      let hR2S : (r20 ∘ Mor.pair d σIH) ≅ r2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) _ ⟫ Proof.compCongR Mor.snd hPairR ⟫ Protop.Proof.pair2 _ _
      let eqSubIH : (body ∘ Mor.pair d σIH) ≅
          (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ (polyAbsSum d (cShift s) r1 ≤c polyAbsSum d (cShift s) r2)) :=
        impSubst _ _ _ ⟫ impCong
          (andSubst _ _ _ ⟫ andCong (realCLeSubst _ _ _ ⟫ realCLeCong (realCZeroSubst _) hR1S) (realCLeSubst _ _ _ ⟫ realCLeCong hR1S hR2S))
          (realCLeSubst _ _ _ ⟫ realCLeCong
            (polyAbsSumSubst _ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d σIH) hShiftS hR1S)
            (polyAbsSumSubst _ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d σIH) hShiftS hR2S))
      let ant := (φ ∘ Mor.fst) ∧ₜ ((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2))
      let hr1 : ant ⊢ₜ (realCZeroT ≤c r1) := andElim1Ctx (andElim2 _ _)
      let hr12 : ant ⊢ₜ (r1 ≤c r2) := andElim2Ctx (andElim2 _ _)
      let hIH : ant ⊢ₜ (polyAbsSum d (cShift s) r1 ≤c polyAbsSum d (cShift s) r2) :=
        impElim (entailsTrans (andElim1 _ _) (entailsCong (Protop.Proof.refl _)
          (Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id σIH) ⟫
           Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id σIH ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId σIH)) ⟫
           eqSubIH) hElim)) (andElim2 _ _)
      let hS1NN : ant ⊢ₜ (realCZeroT ≤c polyAbsSum d (cShift s) r1) :=
        polyAbsSumNonneg d (cShift s) r1 hr1
      let hMul : ant ⊢ₜ ((r1 *c polyAbsSum d (cShift s) r1) ≤c (r2 *c polyAbsSum d (cShift s) r2)) :=
        realCMulLeMono hr1 hS1NN hr12 hIH
      let hStep : (φ ∘ Mor.fst) ⊢ₜ (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ
          (polyAbsSum (natSucT d) s r1 ≤c polyAbsSum (natSucT d) s r2)) :=
        impIntro (predCong (realCLeCong (Protop.Proof.sym (polyAbsSumSuc d s r1)) (Protop.Proof.sym (polyAbsSumSuc d s r2)))
          (realCAddLeMono (realCLeRefl ant (complexAbs (cAt s natZeroT))) hMul))
      let hdM : (d0 ∘ m) ≅ natSucT d := Proof.fstProdMap Mor.suc Mor.id
      let hsM : (s0 ∘ m) ≅ s := Protop.Proof.ass Mor.fst Mor.snd m ⟫ Proof.compCongR Mor.fst (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId p0)
      let hrP : ((Mor.snd ∘ Mor.snd) ∘ m) ≅ (Mor.snd ∘ p0) :=
        Protop.Proof.ass Mor.snd Mor.snd m ⟫ Proof.compCongR Mor.snd (Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId p0)
      let hr1M : (r10 ∘ m) ≅ r1 := Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.fst hrP
      let hr2M : (r20 ∘ m) ≅ r2 := Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) m ⟫ Proof.compCongR Mor.snd hrP
      let eqBodyM : (body ∘ m) ≅ (((realCZeroT ≤c r1) ∧ₜ (r1 ≤c r2)) ⇒ₜ (polyAbsSum (natSucT d) s r1 ≤c polyAbsSum (natSucT d) s r2)) :=
        impSubst m _ _ ⟫ impCong
          (andSubst m _ _ ⟫ andCong (realCLeSubst m _ _ ⟫ realCLeCong (realCZeroSubst m) hr1M) (realCLeSubst m _ _ ⟫ realCLeCong hr1M hr2M))
          (realCLeSubst m _ _ ⟫ realCLeCong
            (polyAbsSumSubst m _ _ _ ⟫ polyAbsSumCong hdM hsM hr1M)
            (polyAbsSumSubst m _ _ _ ⟫ polyAbsSumCong hdM hsM hr2M))
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyM) hStep))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem polyAbsSumMonoUniv_isPure : polyAbsSumMonoUniv.isPure = Bool.true := by
  have _ := complexSeqOb_isPure; have _ := realCOb_isPure; have _ := complexOb_isPure
  have _ := polyAbsSumMor_isPure; have _ := cShiftMor_isPure; have _ := complexAbsMor_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLeOp_isPure; have _ := realCZeroUniv_isPure
  have ⟨hAS, hAC, hAZ, hASuc⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @hAZ; have _ := @hASuc
  have ⟨hCS, _⟩ := cAtLaws_isPure; have _ := @hCS
  have _ := @polyAbsSumNonneg_isPure; have _ := @realCLeRefl_isPure; have _ := @realCAddLeMono_isPure_loc
  have ⟨_, _, _, _, _, _, _, _, _, hMM, _, _, _, _⟩ := realCOrderTransfers_isPure; have _ := @hMM
  have _ := @natIndClosed_isPure; have _ := @validOfTtEntails_isPure
  dsimp only [polyAbsSumMonoUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def polyAbsSum_mono {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (s : Γ ⟶ ComplexSeq)
    {r₁ r₂ : Γ ⟶ ℝ_C} (hr1 : θ ⊢ₜ (realCZeroT ≤c r₁)) (hLe : θ ⊢ₜ (r₁ ≤c r₂)) :
    θ ⊢ₜ (polyAbsSum d s r₁ ≤c polyAbsSum d s r₂) :=
  let arg : Γ ⟶ PolyMonoParam := Mor.pair s (Mor.pair r₁ r₂)
  let σ : Γ ⟶ (Ob.nat ×ₜ PolyMonoParam) := Mor.pair d arg
  let hElim := forallElim (entailsCong (Protop.Proof.refl θ) (forallSubst d _) (entailsOfValid θ (validSubst d polyAbsSumMonoUniv))) arg
  let hs : ((Mor.fst ∘ Mor.snd) ∘ σ) ≅ s :=
    Protop.Proof.ass Mor.fst Mor.snd σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair2 d arg) ⟫ Protop.Proof.pair1 _ _
  let hr1S : ((Mor.fst ∘ (Mor.snd ∘ Mor.snd)) ∘ σ) ≅ r₁ :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.fst
      (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d arg) ⟫ Protop.Proof.pair2 _ _) ⟫
    Protop.Proof.pair1 _ _
  let hr2S : ((Mor.snd ∘ (Mor.snd ∘ Mor.snd)) ∘ σ) ≅ r₂ :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.snd) σ ⟫ Proof.compCongR Mor.snd
      (Protop.Proof.ass Mor.snd Mor.snd σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair2 d arg) ⟫ Protop.Proof.pair2 _ _) ⟫
    Protop.Proof.pair2 _ _
  let eqSub :=
    Protop.Proof.ass _ (d ×ₘ Mor.id) (Mor.pair Mor.id arg) ⟫
    Proof.compCongR _ (Proof.prodMapPair d Mor.id Mor.id arg ⟫ Protop.Proof.pairCong (Protop.Proof.rightId d) (Protop.Proof.leftId arg)) ⟫
    impSubst σ _ _ ⟫ impCong
      (andSubst σ _ _ ⟫ andCong (realCLeSubst σ _ _ ⟫ realCLeCong (realCZeroSubst σ) hr1S) (realCLeSubst σ _ _ ⟫ realCLeCong hr1S hr2S))
      (realCLeSubst σ _ _ ⟫ realCLeCong
        (polyAbsSumSubst σ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d arg) hs hr1S)
        (polyAbsSumSubst σ _ _ _ ⟫ polyAbsSumCong (Protop.Proof.pair1 d arg) hs hr2S))
  impElim (entailsCong (Protop.Proof.refl θ) eqSub hElim) (andIntro hr1 hLe)

theorem polyAbsSum_mono_isPure {Γ : Ob} {θ : Pred Γ} {d : Γ ⟶ Ob.nat} {s : Γ ⟶ ComplexSeq}
    {r₁ r₂ : Γ ⟶ ℝ_C} {hr1 : θ ⊢ₜ (realCZeroT ≤c r₁)} {hLe : θ ⊢ₜ (r₁ ≤c r₂)}
    (hd : d.isPure = Bool.true) (hs : s.isPure = Bool.true) (hh1 : hr1.isPure = Bool.true) (hh2 : hLe.isPure = Bool.true) :
    (polyAbsSum_mono d s hr1 hLe).isPure = Bool.true := by
  have _ := hd; have _ := hs; have _ := hh1; have _ := hh2; have _ := entails_ant_isPure hh1
  have _ := complexSeqOb_isPure; have _ := realCOb_isPure; have _ := polyAbsSumMor_isPure
  have _ := polyAbsSumMonoUniv_isPure; have _ := realCLeOp_isPure; have _ := realCZeroUniv_isPure
  have ⟨hAS, hAC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC
  dsimp only [polyAbsSum_mono]; prove_pure

private def realCApproxNatBody : Pred (Ob.nat ×ₜ ℝ_C) :=
  let M := Mor.fst (X := Ob.nat) (Y := ℝ_C)
  let y := Mor.snd (X := Ob.nat) (Y := ℝ_C)
  ((realCZeroT <c y) ∧ₜ (y <c realCOfNat M)) ⇒ₜ
  existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((y ∘ Mor.fst) +c realCOneT)) ∧ₜ
    ((y ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT)))

private theorem realCApproxNatBody_isPure : realCApproxNatBody.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCOfNatMor_isPure; have _ := realCAdd_isPure; have _ := realCLtOp_isPure
  dsimp only [realCApproxNatBody]; prove_pure

private def realCApproxNatUniv : Valid (forallₜ (X := ℝ_C) realCApproxNatBody) :=
  Protop.Proof.delayFalse (fun () =>
    let φ : Pred Ob.nat := forallₜ (X := ℝ_C) realCApproxNatBody
    let body := realCApproxNatBody
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := ℝ_C)
      let y : (Ob.top ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
      let hMy : (Mor.fst (X := Ob.nat) (Y := ℝ_C) ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫
        Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫
        Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hyM : (Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ m) ≅ y := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId y
      let ant0 : Pred (Ob.top ×ₜ ℝ_C) := (realCZeroT <c y) ∧ₜ (y <c realCOfNat natZeroT)
      let hY0 : ant0 ⊢ₜ (y <c realCZeroT) :=
        predCong (realCLtCong (Protop.Proof.refl y) realCOfNatZero_cong) (andElim2 _ _)
      let hContra : ant0 ⊢ₜ (y <c y) := realCLtTrans hY0 (andElim1 _ _)
      let concl0 := existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((y ∘ Mor.fst) +c realCOneT)) ∧ₜ
        ((y ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT)))
      let hImp0 : Valid (ant0 ⇒ₜ concl0) := validOfTtEntails (impIntro (ffElimCtx (realCLtIrrefl (entailsTrans (andElim2 _ _) hContra)) concl0))
      let eqEx : (existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ Mor.fst) +c realCOneT)) ∧ₜ
          ((Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT))) ∘ m) ≅ concl0 :=
        existsSubst m _ ⟫ existsCong
          (andSubst _ _ _ ⟫ andCong
            (realCLtSubst _ _ _ ⟫ realCLtCong (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId _))
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ m Mor.fst) ⟫ Proof.compCongL hyM Mor.fst) (realCOneSubst _)))
            (realCLtSubst _ _ _ ⟫ realCLtCong
              (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ m Mor.fst) ⟫ Proof.compCongL hyM Mor.fst)
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId _)) (realCOneSubst _))))
      let eqBody0 : (body ∘ m) ≅ (ant0 ⇒ₜ concl0) :=
        impSubst m _ _ ⟫ impCong
          (andSubst m _ _ ⟫ andCong (realCLtSubst m _ _ ⟫ realCLtCong (realCZeroSubst m) hyM)
            (realCLtSubst m _ _ ⟫ realCLtCong hyM (realCOfNatSubst m _ ⟫ Proof.compCongR realCOfNatMor hMy)))
          eqEx
      validCong (Protop.Proof.sym (forallSubst σ0 body)) (forallIntroValid (validCong (Protop.Proof.sym eqBody0) hImp0))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := ℝ_C)
      let M : (Ob.nat ×ₜ ℝ_C) ⟶ Ob.nat := Mor.fst
      let y : (Ob.nat ×ₜ ℝ_C) ⟶ ℝ_C := Mor.snd
      let hM : (Mor.fst (X := Ob.nat) (Y := ℝ_C) ∘ m) ≅ natSucT M := Proof.fstProdMap Mor.suc Mor.id
      let hyM : (Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ m) ≅ y := Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId y
      let ant := (φ ∘ M) ∧ₜ ((realCZeroT <c y) ∧ₜ (y <c realCOfNat (natSucT M)))
      let h0Y : ant ⊢ₜ (realCZeroT <c y) := andElim1Ctx (andElim2 _ _)
      let hYLtM1 : ant ⊢ₜ (y <c (realCOfNat M +c realCOneT)) :=
        predCong (realCLtCong (Protop.Proof.refl y) (realCOfNatSuc_cong M)) (andElim2Ctx (andElim2 _ _))
      let hNeg1Lt0 : ant ⊢ₜ (realCNegT realCOneT <c realCZeroT) :=
        predCong (realCLtCong (realCPoly1 realCOneT (.add (.neg .one) .zero) (.neg .one) rfl)
          (rAddNegL_cong realCRingOps realCOneT))
          (realCAddLtMonoL (realCNegT realCOneT) (realCZeroLtOne ant))
      let hSubLt : ant ⊢ₜ ((realCOfNat M -c realCOneT) <c realCOfNat M) :=
        predCong (realCLtCong (Protop.Proof.refl _) (rAddZeroR_cong realCRingOps (realCOfNat M)))
          (realCAddLtMonoL (realCOfNat M) hNeg1Lt0)
      let hLoc : ant ⊢ₜ (((realCOfNat M -c realCOneT) <c y) ∨ₜ (y <c realCOfNat M)) :=
        realCLtLocated y hSubLt
      let conclS := existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((y ∘ Mor.fst) +c realCOneT)) ∧ₜ
        ((y ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT)))
      let br1 : (ant ∧ₜ ((realCOfNat M -c realCOneT) <c y)) ⊢ₜ conclS :=
        let ant1 := ant ∧ₜ ((realCOfNat M -c realCOneT) <c y)
        let hMLtY1 : ant1 ⊢ₜ (realCOfNat M <c (y +c realCOneT)) :=
          predCong (realCLtCong (realCPoly2 (realCOfNat M) realCOneT (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl) (Protop.Proof.refl _))
            (realCAddLtMonoR (andElim2 _ _) realCOneT)
        let hBoth : ant1 ⊢ₜ ((realCOfNat M <c (y +c realCOneT)) ∧ₜ (y <c (realCOfNat M +c realCOneT))) :=
          andIntro hMLtY1 (entailsTrans (andElim1 _ _) hYLtM1)
        let σW : (Ob.nat ×ₜ ℝ_C) ⟶ ((Ob.nat ×ₜ ℝ_C) ×ₜ Ob.nat) := Mor.pair (Mor.id (X := Ob.nat ×ₜ ℝ_C)) M
        let eqWit : (((realCOfNat Mor.snd <c ((y ∘ Mor.fst) +c realCOneT)) ∧ₜ ((y ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT))) ∘ σW) ≅
            ((realCOfNat M <c (y +c realCOneT)) ∧ₜ (y <c (realCOfNat M +c realCOneT))) :=
          andSubst σW _ _ ⟫ andCong
            (realCLtSubst σW _ _ ⟫ realCLtCong (realCOfNatSubst σW Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 _ M))
              (binComp realCAdd σW _ _ ⟫ binCong realCAdd (Protop.Proof.ass y Mor.fst σW ⟫ Proof.compCongR y (Protop.Proof.pair1 _ M) ⟫ Protop.Proof.rightId y) (realCOneSubst σW)))
            (realCLtSubst σW _ _ ⟫ realCLtCong (Protop.Proof.ass y Mor.fst σW ⟫ Proof.compCongR y (Protop.Proof.pair1 _ M) ⟫ Protop.Proof.rightId y)
              (binComp realCAdd σW _ _ ⟫ binCong realCAdd (realCOfNatSubst σW Mor.snd ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair2 _ M)) (realCOneSubst σW)))
        existsIntroCtx M (predCong (Protop.Proof.sym eqWit) hBoth)
      let br2 : (ant ∧ₜ (y <c realCOfNat M)) ⊢ₜ conclS :=
        let ant2 := ant ∧ₜ (y <c realCOfNat M)
        let hIH : ant2 ⊢ₜ ((body ∘ (M ×ₘ Mor.id)) ∘ Mor.pair Mor.id y) :=
          entailsTrans (andElim1 _ _) (entailsTrans (andElim1 _ _)
            (forallElim (entailsCong (Protop.Proof.refl _) (forallSubst M body) (entailsRefl (φ ∘ M))) y))
        let eqToPair : ((body ∘ (M ×ₘ Mor.id)) ∘ Mor.pair Mor.id y) ≅ (body ∘ Mor.pair M y) :=
          Protop.Proof.ass body (M ×ₘ Mor.id) (Mor.pair Mor.id y) ⟫
          Proof.compCongR body (Proof.prodMapPair M Mor.id Mor.id y ⟫ Protop.Proof.pairCong (Protop.Proof.rightId M) (Protop.Proof.leftId y))
        let hEx : ant2 ⊢ₜ (body ∘ Mor.pair M y) := predCong eqToPair hIH
        let hPair : (Mor.pair M y) ≅ Mor.id := Proof.pairEta
        let hBodyId : ant2 ⊢ₜ body := predCong (Proof.compCongR body hPair ⟫ Protop.Proof.rightId body) hEx
        impElim hBodyId (andIntro (entailsTrans (andElim1 _ _) h0Y) (andElim2 _ _))
      let hStep : (φ ∘ M) ⊢ₜ (((realCZeroT <c y) ∧ₜ (y <c realCOfNat (natSucT M))) ⇒ₜ conclS) :=
        impIntro (orElimCtx hLoc br1 br2)
      let eqExS : (existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ Mor.fst) +c realCOneT)) ∧ₜ
          ((Mor.snd (X := Ob.nat) (Y := ℝ_C) ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT))) ∘ m) ≅ conclS :=
        existsSubst m _ ⟫ existsCong
          (andSubst _ _ _ ⟫ andCong
            (realCLtSubst _ _ _ ⟫ realCLtCong (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId _))
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ m Mor.fst) ⟫ Proof.compCongL hyM Mor.fst) (realCOneSubst _)))
            (realCLtSubst _ _ _ ⟫ realCLtCong
              (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap m Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ m Mor.fst) ⟫ Proof.compCongL hyM Mor.fst)
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (realCOfNatSubst _ Mor.snd ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap m Mor.id ⟫ Protop.Proof.leftId _)) (realCOneSubst _))))
      let eqBodyS : (body ∘ m) ≅ (((realCZeroT <c y) ∧ₜ (y <c realCOfNat (natSucT M))) ⇒ₜ conclS) :=
        impSubst m _ _ ⟫ impCong
          (andSubst m _ _ ⟫ andCong (realCLtSubst m _ _ ⟫ realCLtCong (realCZeroSubst m) hyM)
            (realCLtSubst m _ _ ⟫ realCLtCong hyM (realCOfNatSubst m _ ⟫ Proof.compCongR realCOfNatMor hM)))
          eqExS
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym eqBodyS) hStep))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem realCApproxNatUniv_isPure : realCApproxNatUniv.isPure = Bool.true := by
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCOfNatMor_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLtOp_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure
  have _ := @rAddNegL_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @realCZeroLtOne_isPure; have _ := @realCOfNatSuc_cong_isPure
  have ⟨_, _⟩ := realCOfNatZeroOne_cong_isPure (Ob.prod_isPure Ob.top_isPure realCOb_isPure)
  have ⟨hMono, _⟩ := realCOrderTransfers_isPure
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoR h c).isPure = Bool.true :=
    fun c hh hc => (hMono c hh hc).1
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoL c h).isPure = Bool.true :=
    fun c hh hc => (hMono c hh hc).2
  have _ := @realCLtTrans_isPure; have _ := @realCLtIrrefl_isPure; have _ := @realCLtLocated_isPure
  have _ := @Proof.pairEta_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := @natIndClosed_isPure; have _ := @validOfTtEntails_isPure
  have _ := realCApproxNatBody_isPure
  dsimp only [realCApproxNatUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

def realCApproxInt {Γ : Ob} (θ : Pred Γ) (x : Γ ⟶ ℝ_C) :
    θ ⊢ₜ existsₜ (X := ℤₜ)
      ((realCOfRat (ratOfInt Mor.snd) <c ((x ∘ Mor.fst) +c realCOneT)) ∧ₜ
       ((x ∘ Mor.fst) <c (realCOfRat (ratOfInt Mor.snd) +c realCOneT))) :=
  let hExK := realCUpperNat θ (realCNegT x)
  existsElimCtx hExK (
    let Γ1 := Γ ×ₜ Ob.nat
    let θ1 := (θ ∘ Mor.fst) ∧ₜ ((realCNegT x ∘ Mor.fst) <c realCOfNat Mor.snd)
    let K : Γ1 ⟶ Ob.nat := Mor.snd
    let x1 : Γ1 ⟶ ℝ_C := x ∘ Mor.fst
    let y1 : Γ1 ⟶ ℝ_C := x1 +c realCOfNat K
    let hNegX : θ1 ⊢ₜ (realCNegT x1 <c realCOfNat K) :=
      predCong (realCLtCong (Protop.Proof.ass realCNeg x Mor.fst) (Protop.Proof.refl (realCOfNat K))) (andElim2 _ _)
    let h0LtY1 : θ1 ⊢ₜ (realCZeroT <c y1) :=
      predCong (realCLtCong (rAddNegL_cong realCRingOps x1) (realCPoly2 (realCOfNat K) x1 (.add (.atom 0) (.atom 1)) (.add (.atom 1) (.atom 0)) rfl))
        (realCAddLtMonoR hNegX x1)
    let hExM := realCUpperNat θ1 y1
    existsElimCtx hExM (
      let Γ2 := Γ1 ×ₜ Ob.nat
      let θ2 := (θ1 ∘ Mor.fst) ∧ₜ ((y1 ∘ Mor.fst) <c realCOfNat Mor.snd)
      let M : Γ2 ⟶ Ob.nat := Mor.snd
      let x2 : Γ2 ⟶ ℝ_C := x1 ∘ Mor.fst
      let K2 : Γ2 ⟶ Ob.nat := K ∘ Mor.fst
      let y2 : Γ2 ⟶ ℝ_C := x2 +c realCOfNat K2
      let eqY2 : (y1 ∘ Mor.fst) ≅ y2 :=
        binComp realCAdd Mor.fst x1 (realCOfNat K) ⟫
        binCong realCAdd (Protop.Proof.refl x2) (realCOfNatSubst Mor.fst K)
      let h0LtY2 : θ2 ⊢ₜ (realCZeroT <c y2) :=
        predCong (realCLtSubst Mor.fst realCZeroT y1 ⟫ realCLtCong (realCZeroSubst Mor.fst) eqY2)
          (entailsTrans (andElim1 _ _) (entailsSubst Mor.fst h0LtY1))
      let hY2LtM : θ2 ⊢ₜ (y2 <c realCOfNat M) :=
        predCong (realCLtCong eqY2 (Protop.Proof.refl _)) (andElim2 _ _)
      let hBody := entailsCong (Protop.Proof.refl θ2) (forallSubst M realCApproxNatBody)
        (entailsOfValid θ2 (validSubst M realCApproxNatUniv))
      let hInst := forallElim hBody y2
      let eqBody : ((realCApproxNatBody ∘ (M ×ₘ Mor.id)) ∘ Mor.pair Mor.id y2) ≅
          (((realCZeroT <c y2) ∧ₜ (y2 <c realCOfNat M)) ⇒ₜ
           existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((y2 ∘ Mor.fst) +c realCOneT)) ∧ₜ
             ((y2 ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT)))) :=
        Protop.Proof.ass realCApproxNatBody (M ×ₘ Mor.id) (Mor.pair Mor.id y2) ⟫
        Proof.compCongR realCApproxNatBody (Proof.prodMapPair M Mor.id Mor.id y2 ⟫ Protop.Proof.pairCong (Protop.Proof.rightId M) (Protop.Proof.leftId y2)) ⟫
        impSubst (Mor.pair M y2) _ _ ⟫ impCong
          (andSubst _ _ _ ⟫ andCong (realCLtSubst _ _ _ ⟫ realCLtCong (realCZeroSubst _) (Protop.Proof.pair2 M y2))
            (realCLtSubst _ _ _ ⟫ realCLtCong (Protop.Proof.pair2 M y2) (realCOfNatSubst _ _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.pair1 M y2))))
          (existsSubst _ _ ⟫ existsCong
            (andSubst _ _ _ ⟫ andCong
              (realCLtSubst _ _ _ ⟫ realCLtCong (realCOfNatSubst _ _ ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd))
                (binComp realCAdd _ _ _ ⟫ binCong realCAdd (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap _ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 M y2) Mor.fst) (realCOneSubst _)))
              (realCLtSubst _ _ _ ⟫ realCLtCong (Protop.Proof.ass _ Mor.fst _ ⟫ Proof.compCongR _ (Proof.fstProdMap _ Mor.id) ⟫ Protop.Proof.sym (Protop.Proof.ass _ _ Mor.fst) ⟫ Proof.compCongL (Protop.Proof.pair2 M y2) Mor.fst)
                (binComp realCAdd _ _ _ ⟫ binCong realCAdd (realCOfNatSubst _ _ ⟫ Proof.compCongR realCOfNatMor (Proof.sndProdMap _ Mor.id ⟫ Protop.Proof.leftId Mor.snd)) (realCOneSubst _)))))
      let hExN : θ2 ⊢ₜ existsₜ (X := Ob.nat) ((realCOfNat Mor.snd <c ((y2 ∘ Mor.fst) +c realCOneT)) ∧ₜ
          ((y2 ∘ Mor.fst) <c (realCOfNat Mor.snd +c realCOneT))) :=
        impElim (entailsCong (Protop.Proof.refl θ2) eqBody hInst) (andIntro h0LtY2 hY2LtM)
      existsElimCtx hExN (
        let Γ3 := Γ2 ×ₜ Ob.nat
        let n3 : Γ3 ⟶ Ob.nat := Mor.snd
        let K3 : Γ3 ⟶ Ob.nat := K2 ∘ Mor.fst
        let x3 : Γ3 ⟶ ℝ_C := x2 ∘ Mor.fst
        let RK := realCOfNat K3
        let RN := realCOfNat n3
        let y3 := x3 +c RK
        let eqY3 : (y2 ∘ Mor.fst) ≅ y3 :=
          binComp realCAdd Mor.fst x2 (realCOfNat K2) ⟫ binCong realCAdd (Protop.Proof.refl x3) (realCOfNatSubst Mor.fst K2)
        let h1 : _ ⊢ₜ (RN <c (y3 +c realCOneT)) :=
          predCong (realCLtCong (Protop.Proof.refl RN) (binCong realCAdd eqY3 (Protop.Proof.refl realCOneT)))
            (andElim1Ctx (andElim2 _ _))
        let h2 : _ ⊢ₜ (y3 <c (RN +c realCOneT)) :=
          predCong (realCLtCong eqY3 (Protop.Proof.refl _)) (andElim2Ctx (andElim2 _ _))
        let m : Γ3 ⟶ ℤₜ := intOfNat n3 +ᵢ intNegT (intOfNat K3)
        let eqMReal : realCOfRat (ratOfInt m) ≅ (RN -c RK) :=
          Proof.compCongR realCOfRatMor
            (Protop.Proof.sym (ratOfIntAdd_cong (intOfNat n3) (intNegT (intOfNat K3))) ⟫
             binCong ratAdd (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor n3))
               (ratOfIntNeg_cong (intOfNat K3) ⟫
                Proof.compCongR ratNeg (Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOfNatMor K3)))) ⟫
          Protop.Proof.sym (realCOfRatAdd_cong (ratOfNat n3) (ratNegT (ratOfNat K3))) ⟫
          binCong realCAdd (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor n3))
            (Protop.Proof.sym (realCOfRatNeg_cong (ratOfNat K3)) ⟫ Proof.compCongR realCNeg (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor K3)))
        let hLoM : _ ⊢ₜ (realCOfRat (ratOfInt m) <c (x3 +c realCOneT)) :=
          predCong (realCLtCong (Protop.Proof.sym eqMReal)
            (realCPoly3 x3 RK realCOneT (.add (.add (.add (.atom 0) (.atom 1)) (.atom 2)) (.neg (.atom 1))) (.add (.atom 0) (.atom 2)) rfl))
            (realCAddLtMonoR h1 (realCNegT RK))
        let hHiM : _ ⊢ₜ (x3 <c (realCOfRat (ratOfInt m) +c realCOneT)) :=
          predCong (realCLtCong (realCPoly2 x3 RK (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 1))) (.atom 0) rfl)
            (realCPoly3 RN realCOneT RK (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 2))) (.add (.sub (.atom 0) (.atom 2)) (.atom 1)) rfl ⟫
             binCong realCAdd (Protop.Proof.sym eqMReal) (Protop.Proof.refl realCOneT)))
            (realCAddLtMonoR h2 (realCNegT RK))
        let σBase : Γ3 ⟶ Γ := ((Mor.fst ∘ Mor.fst) ∘ Mor.fst)
        let eqX3 : (x ∘ σBase) ≅ x3 :=
          Protop.Proof.sym (Proof.compCongL (Protop.Proof.ass x Mor.fst Mor.fst) Mor.fst ⟫ Protop.Proof.ass x (Mor.fst ∘ Mor.fst) Mor.fst)
        let eqOut : (((realCOfRat (ratOfInt Mor.snd) <c ((x ∘ Mor.fst) +c realCOneT)) ∧ₜ
            ((x ∘ Mor.fst) <c (realCOfRat (ratOfInt Mor.snd) +c realCOneT))) ∘ Mor.pair σBase m) ≅
            ((realCOfRat (ratOfInt m) <c (x3 +c realCOneT)) ∧ₜ (x3 <c (realCOfRat (ratOfInt m) +c realCOneT))) :=
          andSubst _ _ _ ⟫ andCong
            (realCLtSubst _ _ _ ⟫ realCLtCong (realCOfRatSubst _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntSubst _ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 σBase m)))
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 σBase m) ⟫ eqX3) (realCOneSubst _)))
            (realCLtSubst _ _ _ ⟫ realCLtCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 σBase m) ⟫ eqX3)
              (binComp realCAdd _ _ _ ⟫ binCong realCAdd (realCOfRatSubst _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntSubst _ Mor.snd ⟫ Proof.compCongR ratOfIntMor (Protop.Proof.pair2 σBase m))) (realCOneSubst _)))
        predCong (Protop.Proof.sym (Proof.compCongL (Protop.Proof.ass _ Mor.fst Mor.fst) Mor.fst ⟫ Protop.Proof.ass _ (Mor.fst ∘ Mor.fst) Mor.fst))
          (existsIntroCtxAt σBase m (predCong (Protop.Proof.sym eqOut) (andIntro hLoM hHiM))))))

theorem realCApproxInt_isPure {Γ : Ob} {θ : Pred Γ} {x : Γ ⟶ ℝ_C}
    (hθ : θ.isPure = Bool.true) (hx : x.isPure = Bool.true) :
    (realCApproxInt θ x).isPure = Bool.true := by
  have _ := hθ; have _ := hx
  have _ := intOb_isPure; have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := intOfNatMor_isPure; have _ := intAdd_isPure; have _ := intNeg_isPure
  have _ := ratOfIntMor_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratOfNatMor_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @rAddNegL_cong_isPure; have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatNeg_cong_isPure
  have _ := @ratOfIntAdd_cong_isPure; have _ := @ratOfIntNeg_cong_isPure; have _ := @ratOfIntSubst_isPure
  have _ := @realCUpperNat_isPure
  have ⟨hMono, _⟩ := realCOrderTransfers_isPure
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoR h c).isPure = Bool.true :=
    fun c hh hc => (hMono c hh hc).1
  have _ := realCApproxNatBody_isPure; have _ := realCApproxNatUniv_isPure; have _ := @existsIntroCtxAt_isPure
  dsimp only [realCApproxInt]; prove_pure

private def dyadicCoordSqBound {Γ : Ob} {θ : Pred Γ} (prec : Γ ⟶ Ob.nat) (g : Γ ⟶ ℤₜ) (c : Γ ⟶ ℝ_C)
    (h1 : θ ⊢ₜ (realCOfRat (ratOfInt g) <c ((realCOfNat (natPow2T prec) *c c) +c realCOneT)))
    (h2 : θ ⊢ₜ ((realCOfNat (natPow2T prec) *c c) <c (realCOfRat (ratOfInt g) +c realCOneT))) :
    let d := (realCOfRat (ratOfInt g) *c realCOfRat (ratPow2InvT prec)) -c c
    let invP := realCOfRat (ratPow2InvT prec)
    θ ⊢ₜ ((d *c d) <c (invP *c invP)) :=
  let P := realCOfNat (natPow2T prec)
  let invP := realCOfRat (ratPow2InvT prec)
  let r := realCOfRat (ratOfInt g)
  let d := (r *c invP) -c c
  let pd := P *c d
  let eqPd : pd ≅ (r -c (P *c c)) :=
    realCPoly3 P (r *c invP) c (.mul (.atom 0) (.sub (.atom 1) (.atom 2)))
      (.sub (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2))) rfl ⟫
    binCong realCAdd
      (realCPoly3 P r invP (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
        (.mul (.mul (.atom 0) (.atom 2)) (.atom 1)) rfl ⟫
       binCong realCMul (realCPow2MulInv prec) (Protop.Proof.refl r) ⟫
       rMulOneL_cong realCRingOps r)
      (Protop.Proof.refl (realCNegT (P *c c)))
  let hPdLt1 : θ ⊢ₜ (pd <c realCOneT) :=
    predCong (realCLtCong (Protop.Proof.sym eqPd)
      (realCPoly2 (P *c c) realCOneT (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 0))) (.atom 1) rfl))
      (realCAddLtMonoR h1 (realCNegT (P *c c)))
  let h1SubPdPos : θ ⊢ₜ (realCZeroT <c (realCOneT -c pd)) :=
    iffValidFwd (realCSubPosIff pd realCOneT) hPdLt1
  let h0Lt1AddPd : θ ⊢ₜ (realCZeroT <c (realCOneT +c pd)) :=
    predCong (realCLtCong (rAddNegR_cong realCRingOps (P *c c))
      (realCPoly3 r realCOneT (P *c c) (.add (.add (.atom 0) (.atom 1)) (.neg (.atom 2)))
        (.add (.atom 1) (.sub (.atom 0) (.atom 2))) rfl ⟫
       binCong realCAdd (Protop.Proof.refl realCOneT) (Protop.Proof.sym eqPd)))
      (realCAddLtMonoR h2 (realCNegT (P *c c)))
  let hProdPos : θ ⊢ₜ (realCZeroT <c ((realCOneT -c pd) *c (realCOneT +c pd))) :=
    realCMulPos h1SubPdPos h0Lt1AddPd
  let hPdSqLt1 : θ ⊢ₜ ((pd *c pd) <c realCOneT) :=
    let hSubSqPos : θ ⊢ₜ (realCZeroT <c (realCOneT -c (pd *c pd))) :=
      predCong (realCLtCong (Protop.Proof.refl realCZeroT)
        (realCPoly2 realCOneT pd (.mul (.sub (.atom 0) (.atom 1)) (.add (.atom 0) (.atom 1)))
          (.sub (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫
         binCong realCAdd (realCPoly1 pd (.mul .one .one) .one rfl) (Protop.Proof.refl _))) hProdPos
    iffValidBwd (realCSubPosIff (pd *c pd) realCOneT) hSubSqPos
  let hInvPos : θ ⊢ₜ (realCZeroT <c invP) :=
    predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl invP))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT prec)) (ratPow2InvPos θ prec))
  let hInvSqPos : θ ⊢ₜ (realCZeroT <c (invP *c invP)) := realCMulPos hInvPos hInvPos
  let hScaled := realCMulLtMonoL hInvSqPos hPdSqLt1
  let eqInvPd : (invP *c pd) ≅ d :=
    realCPoly3 invP P d (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
      (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
    binCong realCMul (realCPow2MulInv prec) (Protop.Proof.refl d) ⟫
    rMulOneL_cong realCRingOps d
  let eqL : ((invP *c invP) *c (pd *c pd)) ≅ (d *c d) :=
    realCPoly2 invP pd (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
      (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl ⟫
    binCong realCMul eqInvPd eqInvPd
  predCong (realCLtCong eqL (rMulOneR_cong realCRingOps (invP *c invP))) hScaled

private theorem dyadicCoordSqBound_isPure {Γ : Ob} {θ : Pred Γ} {prec : Γ ⟶ Ob.nat} {g : Γ ⟶ ℤₜ} {c : Γ ⟶ ℝ_C}
    {h1 : θ ⊢ₜ (realCOfRat (ratOfInt g) <c ((realCOfNat (natPow2T prec) *c c) +c realCOneT))}
    {h2 : θ ⊢ₜ ((realCOfNat (natPow2T prec) *c c) <c (realCOfRat (ratOfInt g) +c realCOneT))}
    (hh1 : h1.isPure = Bool.true) (hh2 : h2.isPure = Bool.true) :
    (dyadicCoordSqBound prec g c h1 h2).isPure = Bool.true := by
  have _ := hh1; have _ := hh2; have _ := entails_ant_isPure hh1
  have _ := realCOb_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := ratPow2Inv_isPure; have _ := pow2_isPure; have _ := realCAdd_isPure; have _ := realCNeg_isPure
  have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @rAddNegR_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realCPow2MulInv_isPure; have _ := @realCZero_eq_ofRat_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have ⟨hAddM, _, hSubIff, _, _, hMPos, _, hMLtM, _, _, _, _, _, _⟩ := realCOrderTransfers_isPure
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoR h c).isPure = Bool.true :=
    fun c hh hc => (hAddM c hh hc).1
  have _ : ∀ {Γ : Ob} {a b : Γ ⟶ ℝ_C},
      a.isPure = Bool.true → b.isPure = Bool.true → (realCSubPosIff a b).isPure = Bool.true :=
    fun ha hb => (hSubIff ha hb).1
  have _ := @hMPos
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoL hc hab).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).2
  dsimp only [dyadicCoordSqBound]; prove_pure

def complexDyadicApprox {Γ : Ob} (θ : Pred Γ) (z0 : Γ ⟶ ℂ) (p : Γ ⟶ Ob.nat) :
    θ ⊢ₜ existsₜ (X := IntComplex)
      (complexAbs (complexOfRatC (ratCOfDyadic (natSucT (p ∘ Mor.fst)) Mor.snd) -ℂ (z0 ∘ Mor.fst))
        <c realCOfRat (ratPow2InvT (p ∘ Mor.fst))) :=
  let prec := natSucT p
  let P := realCOfNat (natPow2T prec)
  let hExX := realCApproxInt θ (P *c complexRe z0)
  existsElimCtx hExX (
    let Γ1 := Γ ×ₜ ℤₜ
    let p1 : Γ1 ⟶ Γ := Mor.fst
    let gx1 : Γ1 ⟶ ℤₜ := Mor.snd
    let p1s := p ∘ p1; let prec1 := natSucT p1s
    let P1 := realCOfNat (natPow2T prec1)
    let z01 := z0 ∘ p1
    let θ1 := (θ ∘ p1) ∧ₜ
      ((realCOfRat (ratOfInt gx1) <c (((P *c complexRe z0) ∘ p1) +c realCOneT)) ∧ₜ
       (((P *c complexRe z0) ∘ p1) <c (realCOfRat (ratOfInt gx1) +c realCOneT)))
    let eqP1 : (P ∘ p1) ≅ P1 :=
      realCOfNatSubst p1 _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 prec p1 ⟫ Proof.compCongR pow2 (Protop.Proof.ass Mor.suc p p1))
    let eqPC1 : ((P *c complexRe z0) ∘ p1) ≅ (P1 *c complexRe z01) :=
      binComp realCMul p1 P (complexRe z0) ⟫ binCong realCMul eqP1 (complexReSubst p1 z0)
    let hXLo1 : θ1 ⊢ₜ (realCOfRat (ratOfInt gx1) <c ((P1 *c complexRe z01) +c realCOneT)) :=
      predCong (realCLtCong (Protop.Proof.refl _) (binCong realCAdd eqPC1 (Protop.Proof.refl _))) (andElim1Ctx (andElim2 _ _))
    let hXHi1 : θ1 ⊢ₜ ((P1 *c complexRe z01) <c (realCOfRat (ratOfInt gx1) +c realCOneT)) :=
      predCong (realCLtCong eqPC1 (Protop.Proof.refl _)) (andElim2Ctx (andElim2 _ _))
    let hExY := realCApproxInt θ1 (P1 *c complexIm z01)
    existsElimCtx hExY (
      let Γ2 := Γ1 ×ₜ ℤₜ
      let p2 : Γ2 ⟶ Γ1 := Mor.fst
      let gy2 : Γ2 ⟶ ℤₜ := Mor.snd
      let gx2 : Γ2 ⟶ ℤₜ := gx1 ∘ p2
      let σBase : Γ2 ⟶ Γ := p1 ∘ p2
      let p2s := p ∘ σBase; let prec2 := natSucT p2s
      let P2 := realCOfNat (natPow2T prec2); let invP2 := realCOfRat (ratPow2InvT prec2)
      let z02 := z0 ∘ σBase
      let eqP2s : (p1s ∘ p2) ≅ p2s := Protop.Proof.ass p p1 p2
      let eqPrec2 : (prec1 ∘ p2) ≅ prec2 := Protop.Proof.ass Mor.suc p1s p2 ⟫ Proof.compCongR Mor.suc eqP2s
      let eqP2 : (P1 ∘ p2) ≅ P2 :=
        realCOfNatSubst p2 _ ⟫ Proof.compCongR realCOfNatMor (Protop.Proof.ass pow2 prec1 p2 ⟫ Proof.compCongR pow2 eqPrec2)
      let eqZ02 : (z01 ∘ p2) ≅ z02 := Protop.Proof.ass z0 p1 p2
      let eqPI2 : ((P1 *c complexIm z01) ∘ p2) ≅ (P2 *c complexIm z02) :=
        binComp realCMul p2 P1 (complexIm z01) ⟫ binCong realCMul eqP2 (complexImSubst p2 z01 ⟫ complexImCong eqZ02)
      let ant2 := (θ1 ∘ p2) ∧ₜ
        ((realCOfRat (ratOfInt gy2) <c (((P1 *c complexIm z01) ∘ p2) +c realCOneT)) ∧ₜ
         (((P1 *c complexIm z01) ∘ p2) <c (realCOfRat (ratOfInt gy2) +c realCOneT)))
      let hXLo2 : ant2 ⊢ₜ (realCOfRat (ratOfInt gx2) <c ((P2 *c complexRe z02) +c realCOneT)) :=
        predCong (realCLtSubst p2 _ _ ⟫ realCLtCong
          (realCOfRatSubst p2 _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntSubst p2 gx1))
          (binComp realCAdd p2 _ _ ⟫ binCong realCAdd
            (binComp realCMul p2 _ _ ⟫ binCong realCMul eqP2 (complexReSubst p2 z01 ⟫ complexReCong eqZ02))
            (realCOneSubst p2)))
          (entailsTrans (andElim1 _ _) (entailsSubst p2 hXLo1))
      let hXHi2 : ant2 ⊢ₜ ((P2 *c complexRe z02) <c (realCOfRat (ratOfInt gx2) +c realCOneT)) :=
        predCong (realCLtSubst p2 _ _ ⟫ realCLtCong
          (binComp realCMul p2 _ _ ⟫ binCong realCMul eqP2 (complexReSubst p2 z01 ⟫ complexReCong eqZ02))
          (binComp realCAdd p2 _ _ ⟫ binCong realCAdd
            (realCOfRatSubst p2 _ ⟫ Proof.compCongR realCOfRatMor (ratOfIntSubst p2 gx1))
            (realCOneSubst p2)))
          (entailsTrans (andElim1 _ _) (entailsSubst p2 hXHi1))
      let hYLo2 : ant2 ⊢ₜ (realCOfRat (ratOfInt gy2) <c ((P2 *c complexIm z02) +c realCOneT)) :=
        predCong (realCLtCong (Protop.Proof.refl _) (binCong realCAdd eqPI2 (Protop.Proof.refl _))) (andElim1Ctx (andElim2 _ _))
      let hYHi2 : ant2 ⊢ₜ ((P2 *c complexIm z02) <c (realCOfRat (ratOfInt gy2) +c realCOneT)) :=
        predCong (realCLtCong eqPI2 (Protop.Proof.refl _)) (andElim2Ctx (andElim2 _ _))
      let hSqX := dyadicCoordSqBound prec2 gx2 (complexRe z02) hXLo2 hXHi2
      let hSqY := dyadicCoordSqBound prec2 gy2 (complexIm z02) hYLo2 hYHi2
      let w2 : Γ2 ⟶ IntComplex := intCMk gx2 gy2
      let zw := complexOfRatC (ratCOfDyadic prec2 w2)
      let diff := zw -ℂ z02
      let eqDx : complexRe diff ≅ ((realCOfRat (ratOfInt gx2) *c invP2) -c complexRe z02) :=
        complexReSub zw z02 ⟫ binCong realCAdd
          (complexReOfRatC (ratCOfDyadic prec2 w2) ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair1 _ _) ⟫
           Proof.compCongR realCOfRatMor (binCong ratMul (Proof.compCongR ratOfIntMor (Protop.Proof.pair1 gx2 gy2)) (Protop.Proof.refl (ratPow2InvT prec2))) ⟫
           Protop.Proof.sym (realCOfRatMul_cong (ratOfInt gx2) (ratPow2InvT prec2)))
          (Protop.Proof.refl _)
      let eqDy : complexIm diff ≅ ((realCOfRat (ratOfInt gy2) *c invP2) -c complexIm z02) :=
        complexImSub zw z02 ⟫ binCong realCAdd
          (complexImOfRatC (ratCOfDyadic prec2 w2) ⟫ Proof.compCongR realCOfRatMor (Protop.Proof.pair2 _ _) ⟫
           Proof.compCongR realCOfRatMor (binCong ratMul (Proof.compCongR ratOfIntMor (Protop.Proof.pair2 gx2 gy2)) (Protop.Proof.refl (ratPow2InvT prec2))) ⟫
           Protop.Proof.sym (realCOfRatMul_cong (ratOfInt gy2) (ratPow2InvT prec2)))
          (Protop.Proof.refl _)
      let hNormLt : ant2 ⊢ₜ (complexNormSq diff <c ((invP2 *c invP2) +c (invP2 *c invP2))) :=
        predCong (realCLtCong (Protop.Proof.sym (complexNormSqDef_cong diff ⟫
          binCong realCAdd (binCong realCMul eqDx eqDx) (binCong realCMul eqDy eqDy))) (Protop.Proof.refl _))
          (realCAddLtMono hSqX hSqY)
      let hInvPos : ant2 ⊢ₜ (realCZeroT <c invP2) :=
        predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl invP2))
          (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT prec2)) (ratPow2InvPos ant2 prec2))
      let hInv2Pos : ant2 ⊢ₜ (realCZeroT <c (invP2 +c invP2)) :=
        predCong (realCLtCong (rAddZeroR_cong realCRingOps realCZeroT) (Protop.Proof.refl _)) (realCAddLtMono hInvPos hInvPos)
      let hInvLt2Inv : ant2 ⊢ₜ (invP2 <c (invP2 +c invP2)) :=
        predCong (realCLtCong (rAddZeroL_cong realCRingOps invP2) (Protop.Proof.refl _)) (realCAddLtMonoR hInvPos invP2)
      let h2InvSq : ant2 ⊢ₜ (((invP2 *c invP2) +c (invP2 *c invP2)) <c ((invP2 +c invP2) *c (invP2 +c invP2))) :=
        predCong (realCLtCong (realCPoly1 invP2 (.mul (.atom 0) (.add (.atom 0) (.atom 0))) (.add (.mul (.atom 0) (.atom 0)) (.mul (.atom 0) (.atom 0))) rfl)
          (Protop.Proof.refl _))
          (realCMulLtMonoR hInvLt2Inv hInv2Pos)
      let invP := realCOfRat (ratPow2InvT p2s)
      let hInvPPos : ant2 ⊢ₜ (realCZeroT <c invP) :=
        predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl invP))
          (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT p2s)) (ratPow2InvPos ant2 p2s))
      let eqDouble : (invP2 +c invP2) ≅ invP :=
        realCOfRatAdd_cong (ratPow2InvT prec2) (ratPow2InvT prec2) ⟫
        Proof.compCongR realCOfRatMor (ratPow2InvHalf_cong p2s)
      let hAbsSqLt : ant2 ⊢ₜ ((complexAbs diff *c complexAbs diff) <c (invP *c invP)) :=
        predCong (realCLtCong (Protop.Proof.refl _) (binCong realCMul eqDouble eqDouble))
          (predEqCongL realCLtOp (eqSymm (complexAbsSq diff)) _ (realCLtTrans hNormLt h2InvSq))
      let hAbsLt : ant2 ⊢ₜ (complexAbs diff <c invP) :=
        realCLtOfSqLt (complexAbsNonneg ant2 diff) (realCLeOfLt hInvPPos) hAbsSqLt
      let eqPOut : ((p ∘ Mor.fst) ∘ Mor.pair σBase w2) ≅ p2s :=
        Protop.Proof.ass p Mor.fst _ ⟫ Proof.compCongR p (Protop.Proof.pair1 σBase w2)
      let eqZOut : ((z0 ∘ Mor.fst) ∘ Mor.pair σBase w2) ≅ z02 :=
        Protop.Proof.ass z0 Mor.fst _ ⟫ Proof.compCongR z0 (Protop.Proof.pair1 σBase w2)
      let eqDy : (ratCOfDyadic (natSucT (p ∘ Mor.fst)) Mor.snd ∘ Mor.pair σBase w2) ≅ ratCOfDyadic prec2 w2 :=
        ratCOfDyadicSubst (Mor.pair σBase w2) _ Mor.snd ⟫
        ratCOfDyadicCong (Protop.Proof.ass Mor.suc _ _ ⟫ Proof.compCongR Mor.suc eqPOut) (Protop.Proof.pair2 σBase w2)
      let eqConcl :
          ((complexAbs (complexOfRatC (ratCOfDyadic (natSucT (p ∘ Mor.fst)) Mor.snd) -ℂ (z0 ∘ Mor.fst))
            <c realCOfRat (ratPow2InvT (p ∘ Mor.fst))) ∘ Mor.pair σBase w2) ≅
          (complexAbs diff <c invP) :=
        realCLtSubst (Mor.pair σBase w2) _ _ ⟫ realCLtCong
          (complexAbsSubst (Mor.pair σBase w2) _ ⟫ complexAbsCong
            (binComp complexAdd (Mor.pair σBase w2) _ _ ⟫ binCong complexAdd
              (complexOfRatCSubst (Mor.pair σBase w2) _ ⟫ complexOfRatCCong eqDy)
              (Protop.Proof.ass complexNeg _ (Mor.pair σBase w2) ⟫ Proof.compCongR complexNeg eqZOut)))
          (realCOfRatSubst (Mor.pair σBase w2) _ ⟫ Proof.compCongR realCOfRatMor
            (ratPow2InvSubst (Mor.pair σBase w2) _ ⟫ ratPow2InvCong eqPOut))
      predCong (Protop.Proof.sym (Protop.Proof.ass (existsₜ (X := IntComplex) _) p1 p2))
        (existsIntroCtxAt σBase w2 (predCong (Protop.Proof.sym eqConcl) hAbsLt))))

theorem complexDyadicApprox_isPure {Γ : Ob} {θ : Pred Γ} {z0 : Γ ⟶ ℂ} {p : Γ ⟶ Ob.nat}
    (hθ : θ.isPure = Bool.true) (hz : z0.isPure = Bool.true) (hp : p.isPure = Bool.true) :
    (complexDyadicApprox θ z0 p).isPure = Bool.true := by
  have _ := hθ; have _ := hz; have _ := hp
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure; have _ := complexOb_isPure
  have _ := realCOb_isPure; have _ := ratOb_isPure; have _ := intOb_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCOfNatMor_isPure
  have _ := realCOfRatMor_isPure; have _ := ratOfIntMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure
  have _ := pow2_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure
  have _ := complexAbsMor_isPure; have _ := complexNormSqMor_isPure; have _ := complexOfRatCMor_isPure
  have ⟨hCN, hCA, _, _⟩ := complexOps_isPure; have _ := realCRingOps_isPure
  have _ := @realCPoly1_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatMul_cong_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvHalf_cong_isPure
  have _ := @iffValidBwd_isPure; have _ := @realCLtTrans_isPure; have _ := @realCLeOfLt_isPure
  have _ := @complexNormSqDef_cong_isPure; have _ := @complexAbsSq_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @ratPow2InvSubst_isPure; have _ := @ratOfIntSubst_isPure; have _ := @existsIntroCtxAt_isPure
  have _ := @realCApproxInt_isPure; have _ := @dyadicCoordSqBound_isPure
  have ⟨hAddM, hAddB, _, _, _, _, _, hMLtM, _, _, _, _, hLtSq, _⟩ := realCOrderTransfers_isPure
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoR h c).isPure = Bool.true :=
    fun c hh hc => (hAddM c hh hc).1
  have _ := @hAddB
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoR hab hc).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).1
  have _ := @hLtSq
  dsimp only [complexDyadicApprox, ratCOfDyadic]; prove_pure

-- 4.3 Residual & Threshold Completeness Bridges

private def epsMulDen_eq_num {Γ : Ob} {θ : Pred Γ} (eNum eDen : Γ ⟶ Ob.nat)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen)) :
    let εRat := ratPair (intOfNat eNum) (natPredT eDen)
    θ ⊢ₜ (((εRat *ᵣ ratOfNat eDen) =ₜ ratOfNat eNum) ∧ₜ
          ((realCOfRat εRat *c realCOfNat eDen) =ₜ realCOfNat eNum)) :=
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
  andIntro hRatEpsDen hRealEpsDen

private theorem epsMulDen_eq_num_isPure {Γ : Ob} {θ : Pred Γ} {eNum eDen : Γ ⟶ Ob.nat}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)} (hn : eNum.isPure = Bool.true) (hd : hDen.isPure = Bool.true) :
    (epsMulDen_eq_num eNum eDen hDen).isPure = Bool.true := by
  have _ := hn; have _ := hd; have _ := entails_ant_isPure hd
  have _ := ratOb_isPure; have _ := realCOb_isPure; have _ := intOb_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure
  have _ := ratOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := ratMul_isPure; have _ := intMul_isPure; have _ := realCMul_isPure; have _ := intRingOps_isPure
  have _ := @natPosToSucPred_isPure; have _ := @ratDen_dProd_cong_isPure; have _ := @ratDenZero_cong_isPure
  have _ := @rMulOneR_cong_isPure (R := ℤₜ); have _ := @ratOfNatPair_cong_isPure
  have _ := @ratMulPair_cong_isPure; have _ := @ratPairSound_isPure; have _ := @realCOfRatMul_cong_isPure
  dsimp only [epsMulDen_eq_num]; prove_pure

private def realEps_pos {Γ : Ob} {θ : Pred Γ} (eNum eDen : Γ ⟶ Ob.nat)
    (hNum : θ ⊢ₜ (natZeroT <ₙ eNum)) (hDen : θ ⊢ₜ (natZeroT <ₙ eDen)) :
    θ ⊢ₜ (realCZeroT <c realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))) :=
  let εRat := ratPair (intOfNat eNum) (natPredT eDen)
  let qDen := ratOfNat eDen
  let qNum := ratOfNat eNum
  let qInv := ratInvTotalT qDen
  let hRatEpsDen := andElim1Ctx (epsMulDen_eq_num eNum eDen hDen)
  let hDenPos : θ ⊢ₜ (ratZeroT <ᵣ qDen) := ratOfNatPosOfPos hDen
  let hNumPos : θ ⊢ₜ (ratZeroT <ᵣ qNum) := ratOfNatPosOfPos hNum
  let hInvPos : θ ⊢ₜ (ratZeroT <ᵣ qInv) := ratInvPos hDenPos
  let hDenNe0 : θ ⊢ₜ (¬ₜ (qDen =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) hDenPos)))
  let hMulInv : θ ⊢ₜ ((qDen *ᵣ qInv) =ₜ ratOneT) := ratMulInvR hDenNe0
  let hEpsEq : θ ⊢ₜ ((qNum *ᵣ qInv) =ₜ εRat) :=
    eqTrans (eqBinCong ratMul (eqSymm hRatEpsDen) (eqReflEntails θ qInv))
      (eqTrans (entailsOfValid θ (eqOfProof (rMulAssoc_cong ratRingOps εRat qDen qInv)))
        (eqTrans (eqBinCong ratMul (eqReflEntails θ εRat) hMulInv)
          (entailsOfValid θ (eqOfProof (rMulOneR_cong ratRingOps εRat)))))
  let hRatPos : θ ⊢ₜ (ratZeroT <ᵣ εRat) :=
    predEqCongR ratLtOp ratZeroT hEpsEq (ratMulPos hNumPos hInvPos)
  predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl (realCOfRat εRat)))
    (iffValidBwd (realCOfRatLtIff ratZeroT εRat) hRatPos)

private theorem realEps_pos_isPure {Γ : Ob} {θ : Pred Γ} {eNum eDen : Γ ⟶ Ob.nat}
    {hNum : θ ⊢ₜ (natZeroT <ₙ eNum)} {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    (hEN : eNum.isPure = Bool.true)
    (hn : hNum.isPure = Bool.true) (hd : hDen.isPure = Bool.true) :
    (realEps_pos eNum eDen hNum hDen).isPure = Bool.true := by
  have _ := hn; have _ := hd; have _ := entails_ant_isPure hn
  have _ := hEN
  have _ := ratOb_isPure; have _ := realCOb_isPure; have _ := intOb_isPure
  have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure
  have _ := ratOfNatMor_isPure; have _ := ratInvTotal_isPure; have _ := realCOfRatMor_isPure
  have _ := ratMul_isPure; have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := ratLtOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure; have _ := ratRingOps_isPure
  have _ := epsMulDen_eq_num_isPure hEN hd
  have _ := @ratOfNatPosOfPos_isPure; have _ := @ratInvPos_isPure; have _ := @ratMulInvR_isPure
  have _ := @ratMulPos_isPure; have _ := @ratLtIrrefl_isPure
  have _ := @rMulAssoc_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realCZero_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @iffValidBwd_isPure
  dsimp only [realEps_pos]; prove_pure

private def intCL1_le_twoAbs {Γ : Ob} (θ : Pred Γ) (val : Γ ⟶ IntComplex) :
    θ ⊢ₜ (realCOfNat (intCL1T val) ≤c (complexAbs (complexOfIntC val) +c complexAbs (complexOfIntC val))) :=
  let vx := intCRe val; let vy := intCIm val
  let ax := realCOfNat (intAbsT vx); let ay := realCOfNat (intAbsT vy)
  let cabs := complexAbs (complexOfIntC val)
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
  let hAbsSq : θ ⊢ₜ ((cabs *c cabs) =ₜ ((ax *c ax) +c (ay *c ay))) :=
    let pNS := complexNormSqDef_cong (complexOfIntC val) ⟫
      binCong realCAdd (binCong realCMul (complexReOfIntC val) (complexReOfIntC val))
        (binCong realCMul (complexImOfIntC val) (complexImOfIntC val))
    eqTrans (complexAbsSq (complexOfIntC val))
      (eqTrans (entailsOfValid θ (eqOfProof pNS)) (eqSymm (eqBinCong realCAdd (sqEq vx) (sqEq vy))))
  let hAxNN := realCZeroLeOfNat θ (intAbsT vx)
  let hAyNN := realCZeroLeOfNat θ (intAbsT vy)
  let hAxSqNN := realCMulNonneg hAxNN hAxNN
  let hAySqNN := realCMulNonneg hAyNN hAyNN
  let hAxSqLe := predCong (realCLeCong (rAddZeroR_cong realCRingOps (ax *c ax)) (Protop.Proof.refl _))
    (realCAddLeMono (realCLeRefl θ (ax *c ax)) hAySqNN)
  let hAySqLe := predCong (realCLeCong (rAddZeroL_cong realCRingOps (ay *c ay)) (Protop.Proof.refl _))
    (realCAddLeMono hAxSqNN (realCLeRefl θ (ay *c ay)))
  let hAxLe := realCLeOfSqLe hAxNN (complexAbsNonneg θ (complexOfIntC val))
    (predEqCongR realCLeOp (ax *c ax) (eqSymm hAbsSq) hAxSqLe)
  let hAyLe := realCLeOfSqLe hAyNN (complexAbsNonneg θ (complexOfIntC val))
    (predEqCongR realCLeOp (ay *c ay) (eqSymm hAbsSq) hAySqLe)
  let eqSum : (ax +c ay) ≅ realCOfNat (intCL1T val) :=
    binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor _) (Protop.Proof.ass realCOfRatMor ratOfNatMor _) ⟫
    realCOfRatAdd_cong _ _ ⟫ Proof.compCongR realCOfRatMor (ratOfNatAdd_cong _ _) ⟫
    Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (intCL1T val))
  predCong (realCLeCong eqSum (Protop.Proof.refl (cabs +c cabs))) (realCAddLeMono hAxLe hAyLe)

private theorem intCL1_le_twoAbs_isPure {Γ : Ob} {θ : Pred Γ} {val : Γ ⟶ IntComplex}
    (hθ : θ.isPure = Bool.true) (hv : val.isPure = Bool.true) :
    (intCL1_le_twoAbs θ val).isPure = Bool.true := by
  have _ := hθ; have _ := hv
  have _ := intAbs_isPure; have _ := intOfNatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := ratOfNatMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := complexAbsMor_isPure; have _ := complexNormSqMor_isPure; have _ := complexOfIntCMor_isPure
  have _ := realCMul_isPure; have _ := realCAdd_isPure; have _ := realCZeroUniv_isPure; have _ := realCLeOp_isPure
  have _ := realCRingOps_isPure; have _ := @rAddZeroR_cong_isPure; have _ := @rAddZeroL_cong_isPure
  have _ := @intAbsSqEq_isPure; have _ := @realCOfRatMul_cong_isPure; have _ := @ratOfIntMul_cong_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @ratOfNatAdd_cong_isPure
  have _ := @complexNormSqDef_cong_isPure; have _ := @complexAbsSq_isPure; have _ := @complexAbsNonneg_isPure
  have _ := @realCZeroLeOfNat_isPure; have _ := @realCLeRefl_isPure; have _ := @realCAddLeMono_isPure_loc
  have ⟨_, _, _, _, _, _, hMNN, _, _, _, _, _, _, hCSqLe⟩ := realCOrderTransfers_isPure
  have _ := @hMNN; have _ := @hCSqLe
  dsimp only [intCL1_le_twoAbs]; prove_pure

def homIsSmall_of_complexAbs_lt_half {Γ : Ob} {θ : Pred Γ}
    (d prec : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex)
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen))
    (hSmall : θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))
      <c realCHalfT (realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))))) :
    let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
    θ ⊢ₜ ((evalCandSmallMor ∘ Mor.pair env (Mor.pair prec w)) =ₜ natNumT 1) :=
  let ev := homPolyEval d c w (natPow2T prec)
  let val := Mor.fst ∘ ev
  let spow := Mor.snd ∘ ev
  let P := polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w))
  let hSpec := homPolyEval_spec θ d prec c w
  let hSpow := andElim1Ctx hSpec
  let hPoly := andElim2Ctx hSpec
  let εRat := ratPair (intOfNat eNum) (natPredT eDen)
  let ε := realCOfRat εRat
  let hRealEpsDen := andElim2Ctx (epsMulDen_eq_num eNum eDen hDen)
  let hTwoAbsLt : θ ⊢ₜ ((complexAbs P +c complexAbs P) <c ε) :=
    predCong (realCLtCong (Protop.Proof.refl _) (realCHalfAddHalf ε)) (realCAddLtMono hSmall hSmall)
  let hAbsValEq : θ ⊢ₜ (complexAbs (complexOfIntC val) =ₜ (realCOfNat spow *c complexAbs P)) :=
    eqTrans (eqCong complexAbsMor hPoly)
      (eqTrans (complexAbsMul θ (complexOfNat spow) P)
        (eqBinCong realCMul (complexAbsOfRealNonneg (realCZeroLeOfNat θ spow)) (eqReflEntails θ (complexAbs P))))
  let hTwoValEq : θ ⊢ₜ ((complexAbs (complexOfIntC val) +c complexAbs (complexOfIntC val)) =ₜ
      (realCOfNat spow *c (complexAbs P +c complexAbs P))) :=
    eqTrans (eqBinCong realCAdd hAbsValEq hAbsValEq)
      (entailsOfValid θ (eqOfProof (realCPoly2 (realCOfNat spow) (complexAbs P)
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
        (.mul (.atom 0) (.add (.atom 1) (.atom 1))) rfl)))
  let hL1Le : θ ⊢ₜ (realCOfNat (intCL1T val) ≤c (realCOfNat spow *c (complexAbs P +c complexAbs P))) :=
    predEqCongR realCLeOp (realCOfNat (intCL1T val)) hTwoValEq (intCL1_le_twoAbs θ val)
  let hSpowRPos : θ ⊢ₜ (realCZeroT <c realCOfNat spow) :=
    predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _))
      (iffValidBwd (realCOfNatLtIff natZeroT spow) hSpow)
  let hL1Lt : θ ⊢ₜ (realCOfNat (intCL1T val) <c (realCOfNat spow *c ε)) :=
    realCLtOfLeOfLt hL1Le (realCMulLtMonoL hSpowRPos hTwoAbsLt)
  let hDenRPos : θ ⊢ₜ (realCZeroT <c realCOfNat eDen) :=
    predCong (realCLtCong realCOfNatZero_cong (Protop.Proof.refl _))
      (iffValidBwd (realCOfNatLtIff natZeroT eDen) hDen)
  let hScaled := realCMulLtMonoR hL1Lt hDenRPos
  let eqRHS : ((realCOfNat spow *c ε) *c realCOfNat eDen) ≅ (realCOfNat spow *c (ε *c realCOfNat eDen)) :=
    realCPoly3 (realCOfNat spow) ε (realCOfNat eDen)
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl
  let hMulEps : θ ⊢ₜ ((realCOfNat spow *c (ε *c realCOfNat eDen)) =ₜ realCOfNat (eNum *ₙ spow)) :=
    eqTrans (eqBinCong realCMul (eqReflEntails θ (realCOfNat spow)) hRealEpsDen)
      (entailsOfValid θ (eqOfProof (rMulComm_cong realCRingOps (realCOfNat spow) (realCOfNat eNum) ⟫
        realCOfNatMul_cong eNum spow)))
  let hRealLt : θ ⊢ₜ (realCOfNat (intCL1T val *ₙ eDen) <c realCOfNat (eNum *ₙ spow)) :=
    predEqCongR realCLtOp (realCOfNat (intCL1T val *ₙ eDen)) hMulEps
      (predCong (realCLtCong (realCOfNatMul_cong (intCL1T val) eDen) eqRHS) hScaled)
  let hNatLt : θ ⊢ₜ ((intCL1T val *ₙ eDen) <ₙ (eNum *ₙ spow)) :=
    iffValidFwd (realCOfNatLtIff (intCL1T val *ₙ eDen) (eNum *ₙ spow)) hRealLt
  let hBool := natLtBool_eqOne_of_lt hNatLt
  eqTrans (entailsOfValid θ (eqOfProof (evalCandSmall_eq d c eNum eDen prec w))) hBool

theorem homIsSmall_of_complexAbs_lt_half_isPure {Γ : Ob} {θ : Pred Γ}
    {d prec : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    {hSmall : θ ⊢ₜ (complexAbs (polyEval d (complexSeqOfIntC c) (complexOfRatC (ratCOfDyadic prec w)))
      <c realCHalfT (realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))))}
    (hd : d.isPure = Bool.true) (hp : prec.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hEDen : eDen.isPure = Bool.true) (hw : w.isPure = Bool.true)
    (hhD : hDen.isPure = Bool.true) (hhS : hSmall.isPure = Bool.true) :
    (homIsSmall_of_complexAbs_lt_half d prec c eNum eDen w hDen hSmall).isPure = Bool.true := by
  have _ := hd; have _ := hp; have _ := hc; have _ := hn; have _ := hEDen; have _ := hw
  have _ := hhS
  have hθ := entails_ant_isPure hhD
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure; have _ := complexOb_isPure
  have _ := realCOb_isPure; have _ := ratOb_isPure
  have _ := evalCandSmallMor_isPure; have _ := homPolyEvalMor_isPure; have _ := pow2_isPure
  have _ := evalCandSmall_eq_isPure hd hc hn hEDen hp hw
  have _ := homPolyEval_spec_isPure hθ hd hp hc hw
  have _ := epsMulDen_eq_num_isPure hn hhD
  have _ := @intCL1_le_twoAbs_isPure; have _ := @natLtBool_eqOne_of_lt_isPure
  have _ := complexAbsMor_isPure; have _ := complexOfIntCMor_isPure; have _ := complexOfRatCMor_isPure
  have _ := polyEvalMor_isPure; have _ := complexSeqOfIntCMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure
  have _ := intAbs_isPure; have _ := condNat_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCRingOps_isPure; have _ := @realCPoly2_isPure; have _ := @realCPoly3_isPure
  have _ := @rMulComm_cong_isPure (R := ℝ_C); have ⟨hHH, _, _, _⟩ := realCHalfLaws_isPure; have _ := @hHH
  have _ := @complexAbsMul_isPure; have _ := @complexAbsOfRealNonneg_isPure; have _ := @realCZeroLeOfNat_isPure
  have _ := @realCOfNatMul_cong_isPure; have _ := @realCOfNatLtIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have ⟨hAddB1, hAddB, _, _, _, _, _, hMLtM, _, _, _, _, _, _⟩ := realCOrderTransfers_isPure
  have _ := @hAddB1; have _ := @hAddB
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoR hab hc).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).1
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoL hc hab).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).2
  have _ := @realCLtOfLeOfLt_isPure; have _ := (complexHomHelpers_isPure).2.1 (Ob.dom_isPure_of_mor hθ)
  dsimp only [homIsSmall_of_complexAbs_lt_half, homIsSmall, intCL1T]; prove_pure

-- 4.4 Fair Enumeration Loop Invariants & Witness Reduction

private def fairEnumLoopRaw {Γ : Ob} (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) : Γ ⟶ FairState :=
  Mor.eval ∘ Mor.pair (fairEnumLoopCurried ∘ n) env

private def fairEnumLoopRawSubst {Δ Γ : Ob} (σ : Δ ⟶ Γ) (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) :
    (fairEnumLoopRaw n env ∘ σ) ≅ fairEnumLoopRaw (n ∘ σ) (env ∘ σ) :=
  Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
    (Protop.Proof.pairComp _ env σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass fairEnumLoopCurried n σ) (Protop.Proof.refl (env ∘ σ)))

private def fairEnumLoopRawCong {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {env₁ env₂ : Γ ⟶ FairEnv}
    (hn : n₁ ≅ n₂) (he : env₁ ≅ env₂) :
    fairEnumLoopRaw n₁ env₁ ≅ fairEnumLoopRaw n₂ env₂ :=
  Proof.compCongR Mor.eval (Protop.Proof.pairCong (Proof.compCongR fairEnumLoopCurried hn) he)

private theorem fairEnumLoopRawLaws_isPure :
    (∀ {Γ : Ob} {n : Γ ⟶ Ob.nat} {env : Γ ⟶ FairEnv},
      n.isPure = Bool.true → env.isPure = Bool.true → (fairEnumLoopRaw n env).isPure = Bool.true) ∧
    (∀ {Δ Γ : Ob} {σ : Δ ⟶ Γ} {n : Γ ⟶ Ob.nat} {env : Γ ⟶ FairEnv},
      σ.isPure = Bool.true → n.isPure = Bool.true → env.isPure = Bool.true → (fairEnumLoopRawSubst σ n env).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {n₁ n₂ : Γ ⟶ Ob.nat} {env₁ env₂ : Γ ⟶ FairEnv} {hn : n₁ ≅ n₂} {he : env₁ ≅ env₂},
      hn.isPure = Bool.true → he.isPure = Bool.true → (fairEnumLoopRawCong hn he).isPure = Bool.true) := by
  have ⟨_, _⟩ := intComplexOb_isPure; have _ := fairEnumLoopCurried_isPure
  refine ⟨fun _ _ => by dsimp only [fairEnumLoopRaw]; prove_pure,
    fun _ _ _ => by dsimp only [fairEnumLoopRawSubst, fairEnumLoopRaw]; prove_pure,
    fun _ _ => by dsimp only [fairEnumLoopRawCong, fairEnumLoopRaw]; prove_pure⟩

private def fairEnumLoopRawZero {Γ : Ob} (env : Γ ⟶ FairEnv) :
    fairEnumLoopRaw (natZeroT (Γ := Γ)) env ≅
      Mor.pair natZeroT (Mor.pair natZeroT (Mor.pair natZeroT (intCMk intZeroT intZeroT))) :=
  let zBody : (Ob.top ×ₜ FairEnv) ⟶ FairState :=
    Mor.pair natZeroT (Mor.pair natZeroT (Mor.pair natZeroT (intCMk intZeroT intZeroT)))
  let sBody : ((FairState ^ₜ FairEnv) ×ₜ FairEnv) ⟶ FairState :=
    fairEnumStepMor ∘ Mor.pair (Mor.eval ∘ Mor.pair Mor.fst Mor.snd) Mor.snd
  let eqCur : (fairEnumLoopCurried ∘ natZeroT (Γ := Γ)) ≅ (Mor.curry zBody ∘ Mor.bang Γ) :=
    Protop.Proof.sym (Protop.Proof.ass fairEnumLoopCurried Mor.zero (Mor.bang Γ)) ⟫
    Proof.compCongL (Protop.Proof.recZ (Mor.curry zBody) (Mor.curry sBody)) (Mor.bang Γ)
  let σ := Mor.pair (Mor.bang Γ) env
  let eqZBody : (zBody ∘ σ) ≅ Mor.pair natZeroT (Mor.pair natZeroT (Mor.pair natZeroT (intCMk intZeroT intZeroT))) :=
    Protop.Proof.pairComp natZeroT _ σ ⟫ Protop.Proof.pairCong (natZeroSubst σ)
      (Protop.Proof.pairComp natZeroT _ σ ⟫ Protop.Proof.pairCong (natZeroSubst σ)
        (Protop.Proof.pairComp natZeroT _ σ ⟫ Protop.Proof.pairCong (natZeroSubst σ)
          (Protop.Proof.pairComp intZeroT intZeroT σ ⟫ Protop.Proof.pairCong (intZeroSubst σ) (intZeroSubst σ))))
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqCur (Protop.Proof.refl env)) ⟫
  Protop.Proof.betaExp zBody (Mor.bang Γ) env ⟫ eqZBody

private def fairEnumLoopRawSuc {Γ : Ob} (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) :
    fairEnumLoopRaw (natSucT n) env ≅ fairEnumStepMor ∘ Mor.pair (fairEnumLoopRaw n env) env :=
  let zBody : (Ob.top ×ₜ FairEnv) ⟶ FairState :=
    Mor.pair natZeroT (Mor.pair natZeroT (Mor.pair natZeroT (intCMk intZeroT intZeroT)))
  let sBody : ((FairState ^ₜ FairEnv) ×ₜ FairEnv) ⟶ FairState :=
    fairEnumStepMor ∘ Mor.pair (Mor.eval ∘ Mor.pair Mor.fst Mor.snd) Mor.snd
  let eqCur : (fairEnumLoopCurried ∘ natSucT n) ≅ (Mor.curry sBody ∘ (fairEnumLoopCurried ∘ n)) :=
    Protop.Proof.sym (Protop.Proof.ass fairEnumLoopCurried Mor.suc n) ⟫
    Proof.compCongL (Protop.Proof.recS (Mor.curry zBody) (Mor.curry sBody)) n ⟫
    Protop.Proof.ass (Mor.curry sBody) fairEnumLoopCurried n
  let σ := Mor.pair (fairEnumLoopCurried ∘ n) env
  let eqSBody : (sBody ∘ σ) ≅ fairEnumStepMor ∘ Mor.pair (fairEnumLoopRaw n env) env :=
    Protop.Proof.ass fairEnumStepMor _ σ ⟫ Proof.compCongR fairEnumStepMor
      (Protop.Proof.pairComp _ Mor.snd σ ⟫ Protop.Proof.pairCong
        (Protop.Proof.ass Mor.eval _ σ ⟫ Proof.compCongR Mor.eval
          (Protop.Proof.pairComp Mor.fst Mor.snd σ ⟫ Protop.Proof.pairCong
            (Protop.Proof.pair1 (fairEnumLoopCurried ∘ n) env) (Protop.Proof.pair2 (fairEnumLoopCurried ∘ n) env)))
        (Protop.Proof.pair2 (fairEnumLoopCurried ∘ n) env))
  Proof.compCongR Mor.eval (Protop.Proof.pairCong eqCur (Protop.Proof.refl env)) ⟫
  Protop.Proof.betaExp sBody (fairEnumLoopCurried ∘ n) env ⟫ eqSBody

private def fairTryStepEval {Γ : Ob} (cur : Γ ⟶ FairState) (env : Γ ⟶ FairEnv) :
    let k := Mor.fst ∘ cur
    let cand := Mor.snd ∘ (Mor.snd ∘ cur)
    let newCand := enumDyadicT k
    let ok := evalCandSmallMor ∘ Mor.pair env newCand
    (fairTryStepMor ∘ Mor.pair cur env) ≅ Mor.pair (natSucT k) (condObj ok (Mor.pair (natNumT 1) newCand) (Mor.pair natZeroT cand)) :=
  let σ := Mor.pair cur env
  let k := Mor.fst ∘ cur
  let cand := Mor.snd ∘ (Mor.snd ∘ cur)
  let newCand := enumDyadicT k
  let ok := evalCandSmallMor ∘ Mor.pair env newCand
  let stage1 : (FairState ×ₜ FairEnv) ⟶ ((FairState ×ₜ FairEnv) ×ₜ FairCand) :=
    Mor.pair (Mor.id (X := FairState ×ₜ FairEnv)) (enumDyadicT (Mor.fst ∘ Mor.fst))
  let stage2 : ((FairState ×ₜ FairEnv) ×ₜ FairCand) ⟶ FairTryCtx :=
    let base := Mor.fst (X := FairState ×ₜ FairEnv) (Y := FairCand)
    let newC := Mor.snd (X := FairState ×ₜ FairEnv) (Y := FairCand)
    let cur' := Mor.fst ∘ base
    let env' := Mor.snd ∘ base
    let k' := Mor.fst ∘ cur'
    let cand' := Mor.snd ∘ (Mor.snd ∘ cur')
    Mor.pair (Mor.pair k' (Mor.pair cand' newC)) (evalCandSmallMor ∘ Mor.pair env' newC)
  let decideMor : FairTryCtx ⟶ FairState :=
    let info := Mor.fst (X := Ob.nat ×ₜ (FairCand ×ₜ FairCand)) (Y := Ob.nat)
    let ok' := Mor.snd (X := Ob.nat ×ₜ (FairCand ×ₜ FairCand)) (Y := Ob.nat)
    let k'' := Mor.fst ∘ info
    let cOld := Mor.fst ∘ (Mor.snd ∘ info)
    let cNew := Mor.snd ∘ (Mor.snd ∘ info)
    Mor.pair (natSucT k'') (condObj ok' (Mor.pair (natNumT 1) cNew) (Mor.pair natZeroT cOld))
  let eqK : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ k :=
    Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.pair1 cur env)
  let eqStage1 : (stage1 ∘ σ) ≅ Mor.pair σ newCand :=
    Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.leftId σ)
      (Protop.Proof.ass enumDyadicMor _ σ ⟫ Proof.compCongR enumDyadicMor eqK)
  let σ1 := Mor.pair σ newCand
  let eqBase : (Mor.fst (X := FairState ×ₜ FairEnv) (Y := FairCand) ∘ σ1) ≅ σ := Protop.Proof.pair1 σ newCand
  let eqCur1 : ((Mor.fst ∘ Mor.fst) ∘ σ1) ≅ cur :=
    Protop.Proof.ass Mor.fst Mor.fst σ1 ⟫ Proof.compCongR Mor.fst eqBase ⟫ Protop.Proof.pair1 cur env
  let eqEnv1 : ((Mor.snd ∘ Mor.fst) ∘ σ1) ≅ env :=
    Protop.Proof.ass Mor.snd Mor.fst σ1 ⟫ Proof.compCongR Mor.snd eqBase ⟫ Protop.Proof.pair2 cur env
  let eqNewC1 : (Mor.snd (X := FairState ×ₜ FairEnv) (Y := FairCand) ∘ σ1) ≅ newCand := Protop.Proof.pair2 σ newCand
  let eqK1 : ((Mor.fst ∘ (Mor.fst ∘ Mor.fst)) ∘ σ1) ≅ k :=
    Protop.Proof.ass Mor.fst _ σ1 ⟫ Proof.compCongR Mor.fst eqCur1
  let eqCand1 : ((Mor.snd ∘ (Mor.snd ∘ (Mor.fst ∘ Mor.fst))) ∘ σ1) ≅ cand :=
    Protop.Proof.ass Mor.snd _ σ1 ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.snd _ σ1 ⟫ Proof.compCongR Mor.snd eqCur1)
  let eqStage2 : (stage2 ∘ σ1) ≅ Mor.pair (Mor.pair k (Mor.pair cand newCand)) ok :=
    Protop.Proof.pairComp _ _ σ1 ⟫ Protop.Proof.pairCong
      (Protop.Proof.pairComp _ _ σ1 ⟫ Protop.Proof.pairCong eqK1 (Protop.Proof.pairComp _ _ σ1 ⟫ Protop.Proof.pairCong eqCand1 eqNewC1))
      (Protop.Proof.ass evalCandSmallMor _ σ1 ⟫ Proof.compCongR evalCandSmallMor (Protop.Proof.pairComp _ _ σ1 ⟫ Protop.Proof.pairCong eqEnv1 eqNewC1))
  let σ2 := Mor.pair (Mor.pair k (Mor.pair cand newCand)) ok
  let eqInfo : (Mor.fst ∘ σ2) ≅ Mor.pair k (Mor.pair cand newCand) := Protop.Proof.pair1 _ ok
  let eqOk2 : (Mor.snd ∘ σ2) ≅ ok := Protop.Proof.pair2 _ ok
  let eqK2 : ((Mor.fst ∘ Mor.fst) ∘ σ2) ≅ k := Protop.Proof.ass Mor.fst Mor.fst σ2 ⟫ Proof.compCongR Mor.fst eqInfo ⟫ Protop.Proof.pair1 _ _
  let eqPairC2 : ((Mor.snd ∘ Mor.fst) ∘ σ2) ≅ Mor.pair cand newCand :=
    Protop.Proof.ass Mor.snd Mor.fst σ2 ⟫ Proof.compCongR Mor.snd eqInfo ⟫ Protop.Proof.pair2 _ _
  let eqCOld2 : ((Mor.fst ∘ (Mor.snd ∘ Mor.fst)) ∘ σ2) ≅ cand :=
    Protop.Proof.ass Mor.fst (Mor.snd ∘ Mor.fst) σ2 ⟫ Proof.compCongR Mor.fst eqPairC2 ⟫ Protop.Proof.pair1 _ _
  let eqCNew2 : ((Mor.snd ∘ (Mor.snd ∘ Mor.fst)) ∘ σ2) ≅ newCand :=
    Protop.Proof.ass Mor.snd (Mor.snd ∘ Mor.fst) σ2 ⟫ Proof.compCongR Mor.snd eqPairC2 ⟫ Protop.Proof.pair2 _ _
  let eqDecide : (decideMor ∘ σ2) ≅ Mor.pair (natSucT k) (condObj ok (Mor.pair (natNumT 1) newCand) (Mor.pair natZeroT cand)) :=
    Protop.Proof.pairComp _ _ σ2 ⟫ Protop.Proof.pairCong
      (Protop.Proof.ass Mor.suc _ σ2 ⟫ Proof.compCongR Mor.suc eqK2)
      (condObjSubst σ2 _ _ _ ⟫ condObjCong eqOk2
        (Protop.Proof.pairComp _ _ σ2 ⟫ Protop.Proof.pairCong (natNumSubst 1 σ2) eqCNew2)
        (Protop.Proof.pairComp _ _ σ2 ⟫ Protop.Proof.pairCong (natZeroSubst σ2) eqCOld2))
  Protop.Proof.ass decideMor (stage2 ∘ stage1) σ ⟫ Proof.compCongR decideMor
    (Protop.Proof.ass stage2 stage1 σ ⟫ Proof.compCongR stage2 eqStage1 ⟫ eqStage2) ⟫ eqDecide

private def fairEnumStepEval {Γ : Ob} (cur : Γ ⟶ FairState) (env : Γ ⟶ FairEnv) :
    let k := Mor.fst ∘ cur
    let found := Mor.fst ∘ (Mor.snd ∘ cur)
    let cand := Mor.snd ∘ (Mor.snd ∘ cur)
    let stay := Mor.pair (natSucT k) (Mor.pair found cand)
    (fairEnumStepMor ∘ Mor.pair cur env) ≅ condObj found stay (fairTryStepMor ∘ Mor.pair cur env) :=
  let σ := Mor.pair cur env
  let k := Mor.fst ∘ cur
  let found := Mor.fst ∘ (Mor.snd ∘ cur)
  let cand := Mor.snd ∘ (Mor.snd ∘ cur)
  let stay := Mor.pair (natSucT k) (Mor.pair found cand)
  let eqCur : (Mor.fst (X := FairState) (Y := FairEnv) ∘ σ) ≅ cur := Protop.Proof.pair1 cur env
  let eqK : ((Mor.fst ∘ Mor.fst) ∘ σ) ≅ k := Protop.Proof.ass Mor.fst Mor.fst σ ⟫ Proof.compCongR Mor.fst eqCur
  let eqSnd : ((Mor.snd ∘ Mor.fst) ∘ σ) ≅ (Mor.snd ∘ cur) := Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd eqCur
  let eqFound : ((Mor.fst ∘ (Mor.snd ∘ Mor.fst)) ∘ σ) ≅ found := Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst eqSnd
  let eqCand : ((Mor.snd ∘ (Mor.snd ∘ Mor.fst)) ∘ σ) ≅ cand := Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSnd
  let eqStay : (Mor.pair (natSucT (Mor.fst ∘ Mor.fst)) (Mor.pair (Mor.fst ∘ (Mor.snd ∘ Mor.fst)) (Mor.snd ∘ (Mor.snd ∘ Mor.fst))) ∘ σ) ≅ stay :=
    Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
      (Protop.Proof.ass Mor.suc _ σ ⟫ Proof.compCongR Mor.suc eqK)
      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong eqFound eqCand)
  condObjSubst σ _ _ (fairTryStepMor ∘ Mor.id) ⟫
  condObjCong eqFound eqStay (Protop.Proof.ass fairTryStepMor Mor.id σ ⟫ Proof.compCongR fairTryStepMor (Protop.Proof.leftId σ))

private theorem fairStepEval_isPure :
    (∀ {Γ : Ob} {env : Γ ⟶ FairEnv}, env.isPure = Bool.true → (fairEnumLoopRawZero env).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {n : Γ ⟶ Ob.nat} {env : Γ ⟶ FairEnv}, n.isPure = Bool.true → env.isPure = Bool.true → (fairEnumLoopRawSuc n env).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {cur : Γ ⟶ FairState} {env : Γ ⟶ FairEnv}, cur.isPure = Bool.true → env.isPure = Bool.true → (fairTryStepEval cur env).isPure = Bool.true) ∧
    (∀ {Γ : Ob} {cur : Γ ⟶ FairState} {env : Γ ⟶ FairEnv}, cur.isPure = Bool.true → env.isPure = Bool.true → (fairEnumStepEval cur env).isPure = Bool.true) := by
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := fairEnumLoopCurried_isPure; have _ := fairEnumStepMor_isPure; have _ := fairTryStepMor_isPure
  have _ := enumDyadicMor_isPure; have _ := evalCandSmallMor_isPure; have _ := intZeroUniv_isPure
  have _ := condNat_isPure; have _ := @condObjSubst_isPure; have _ := @condObjCong_isPure
  have hPair : (Ob.nat ×ₜ FairCand).isPure = Bool.true := by prove_pure
  have hSt : FairState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hPair Ob.top_isPure)
  have _ := natCaseMor_isPure (Ob.exp_isPure hSt Ob.top_isPure)
  refine ⟨fun he => ?_, fun hn he => ?_, fun hc he => ?_, fun hc he => ?_⟩
  · have _ := Ob.dom_isPure_of_mor he
    dsimp only [fairEnumLoopRawZero, fairEnumLoopRaw, fairEnumLoopCurried]; prove_pure
  · have _ := Ob.dom_isPure_of_mor he
    dsimp only [fairEnumLoopRawSuc, fairEnumLoopRaw, fairEnumLoopCurried]; prove_pure
  · have _ := Ob.dom_isPure_of_mor he
    dsimp only [fairTryStepEval, fairTryStepMor]; prove_pure
  · have _ := Ob.dom_isPure_of_mor he
    dsimp only [fairEnumStepEval, fairEnumStepMor]; prove_pure

private def fairEnumLoopInvBody : Pred (Ob.nat ×ₜ FairEnv) :=
  let n := Mor.fst (X := Ob.nat) (Y := FairEnv)
  let env := Mor.snd (X := Ob.nat) (Y := FairEnv)
  let st := fairEnumLoopRaw n env
  let k := Mor.fst ∘ st
  let found := Mor.fst ∘ (Mor.snd ∘ st)
  let cand := Mor.snd ∘ (Mor.snd ∘ st)
  (k =ₜ n) ∧ₜ ((found =ₜ natZeroT) ∨ₜ ((found =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env cand) =ₜ natNumT 1)))

private theorem fairEnumLoopInvBody_isPure : fairEnumLoopInvBody.isPure = Bool.true := by
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := fairEnumLoopCurried_isPure
  have _ := evalCandSmallMor_isPure
  dsimp only [fairEnumLoopInvBody, fairEnumLoopRaw]; prove_pure

private def fairEnumLoopInvUniv : Valid (forallₜ (X := FairEnv) fairEnumLoopInvBody) :=
  Protop.Proof.delayFalse (fun () =>
    let body := fairEnumLoopInvBody
    let φ : Pred Ob.nat := forallₜ (X := FairEnv) body
    let stOf {Γ : Ob} (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) := fairEnumLoopRaw n env
    let kOf {Γ : Ob} (st : Γ ⟶ FairState) := Mor.fst ∘ st
    let foundOf {Γ : Ob} (st : Γ ⟶ FairState) := Mor.fst ∘ (Mor.snd ∘ st)
    let candOf {Γ : Ob} (st : Γ ⟶ FairState) := Mor.snd ∘ (Mor.snd ∘ st)
    let mkInv {Γ : Ob} (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) : Pred Γ :=
      let st := stOf n env
      (kOf st =ₜ n) ∧ₜ ((foundOf st =ₜ natZeroT) ∨ₜ ((foundOf st =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env (candOf st)) =ₜ natNumT 1)))
    let substBody {Γ : Ob} (σ : Γ ⟶ (Ob.nat ×ₜ FairEnv)) (n' : Γ ⟶ Ob.nat) (env' : Γ ⟶ FairEnv)
        (hn : (Mor.fst ∘ σ) ≅ n') (he : (Mor.snd ∘ σ) ≅ env') :
        (body ∘ σ) ≅ mkInv n' env' :=
      let eqSt : (fairEnumLoopRaw Mor.fst Mor.snd ∘ σ) ≅ stOf n' env' :=
        fairEnumLoopRawSubst σ Mor.fst Mor.snd ⟫ fairEnumLoopRawCong hn he
      andSubst σ _ _ ⟫ andCong
        (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst eqSt) hn)
        (orSubst σ _ _ ⟫ orCong
          (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt)) (natZeroSubst σ))
          (andSubst σ _ _ ⟫ andCong
            (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt)) (natNumSubst 1 σ))
            (eqSubstMap σ _ _ ⟫ eqCongTerm
              (Protop.Proof.ass evalCandSmallMor _ σ ⟫ Proof.compCongR evalCandSmallMor
                (Protop.Proof.pairComp Mor.snd _ σ ⟫ Protop.Proof.pairCong he
                  (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt))))
              (natNumSubst 1 σ))))
    let hz : Valid (φ ∘ Mor.zero) :=
      let σ0 : Ob.top ⟶ Ob.nat := Mor.zero
      let m := σ0 ×ₘ Mor.id (X := FairEnv)
      let env : (Ob.top ×ₜ FairEnv) ⟶ FairEnv := Mor.snd
      let hZero : (Mor.fst (X := Ob.nat) (Y := FairEnv) ∘ m) ≅ natZeroT :=
        Proof.fstProdMap σ0 Mor.id ⟫
        Proof.compCongL (Protop.Proof.sym (Protop.Proof.rightId σ0) ⟫ Proof.compCongR σ0 (Protop.Proof.term _ _)) _ ⟫
        Protop.Proof.ass σ0 (Mor.bang _) Mor.fst ⟫ Proof.compCongR σ0 (Proof.bangComp Mor.fst)
      let hEnv : (Mor.snd (X := Ob.nat) (Y := FairEnv) ∘ m) ≅ env := Proof.sndProdMap σ0 Mor.id ⟫ Protop.Proof.leftId env
      let eval0 := fairEnumLoopRawZero env
      let hK0 : (tt (Γ := Ob.top ×ₜ FairEnv)) ⊢ₜ (kOf (stOf natZeroT env) =ₜ natZeroT) :=
        entailsOfValid _ (eqOfProof (Proof.compCongR Mor.fst eval0 ⟫ Protop.Proof.pair1 _ _))
      let hF0 : (tt (Γ := Ob.top ×ₜ FairEnv)) ⊢ₜ (foundOf (stOf natZeroT env) =ₜ natZeroT) :=
        entailsOfValid _ (eqOfProof (Proof.compCongR Mor.fst (Proof.compCongR Mor.snd eval0 ⟫ Protop.Proof.pair2 _ _) ⟫ Protop.Proof.pair1 _ _))
      let hValid0 : Valid (mkInv natZeroT env) :=
        validOfTtEntails (andIntro hK0 (orIntro1Ctx hF0))
      validCong (Protop.Proof.sym (forallSubst σ0 body))
        (forallIntroValid (validCong (Protop.Proof.sym (substBody m natZeroT env hZero hEnv)) hValid0))
    let hs : φ ⊢ₜ (φ ∘ Mor.suc) :=
      let m := Mor.suc ×ₘ Mor.id (X := FairEnv)
      let n : (Ob.nat ×ₜ FairEnv) ⟶ Ob.nat := Mor.fst
      let env : (Ob.nat ×ₜ FairEnv) ⟶ FairEnv := Mor.snd
      let hN : (Mor.fst (X := Ob.nat) (Y := FairEnv) ∘ m) ≅ natSucT n := Proof.fstProdMap Mor.suc Mor.id
      let hEnv : (Mor.snd (X := Ob.nat) (Y := FairEnv) ∘ m) ≅ env := Proof.sndProdMap Mor.suc Mor.id ⟫ Protop.Proof.leftId env
      let st0 := stOf n env; let k0 := kOf st0; let f0 := foundOf st0; let c0 := candOf st0
      let st1 := stOf (natSucT n) env; let k1 := kOf st1; let f1 := foundOf st1; let c1 := candOf st1
      let eqIH : ((body ∘ (n ×ₘ Mor.id)) ∘ Mor.pair Mor.id env) ≅ mkInv n env :=
        Protop.Proof.ass body (n ×ₘ Mor.id) (Mor.pair Mor.id env) ⟫
        Proof.compCongR body (Proof.prodMapPair n Mor.id Mor.id env ⟫ Protop.Proof.pairCong (Protop.Proof.rightId n) (Protop.Proof.leftId env)) ⟫
        substBody (Mor.pair n env) n env (Protop.Proof.pair1 n env) (Protop.Proof.pair2 n env)
      let hIH : (φ ∘ n) ⊢ₜ mkInv n env :=
        entailsCong (Protop.Proof.refl _) eqIH
          (forallElim (entailsCong (Protop.Proof.refl _) (forallSubst n body) (entailsRefl (φ ∘ n))) env)
      let hk0 : (φ ∘ n) ⊢ₜ (k0 =ₜ n) := andElim1Ctx hIH
      let eqStep : st1 ≅ fairEnumStepMor ∘ Mor.pair st0 env := fairEnumLoopRawSuc n env
      let eqStepEval : st1 ≅ condObj f0 (Mor.pair (natSucT k0) (Mor.pair f0 c0)) (fairTryStepMor ∘ Mor.pair st0 env) :=
        eqStep ⟫ fairEnumStepEval st0 env
      let eqTry : (fairTryStepMor ∘ Mor.pair st0 env) ≅
          Mor.pair (natSucT k0) (condObj (evalCandSmallMor ∘ Mor.pair env (enumDyadicT k0))
            (Mor.pair (natNumT 1) (enumDyadicT k0)) (Mor.pair natZeroT c0)) :=
        fairTryStepEval st0 env
      let br0 : ((φ ∘ n) ∧ₜ (f0 =ₜ natZeroT)) ⊢ₜ mkInv (natSucT n) env :=
        let θ0 := (φ ∘ n) ∧ₜ (f0 =ₜ natZeroT)
        let hToTry : θ0 ⊢ₜ (st1 =ₜ Mor.pair (natSucT k0) (condObj (evalCandSmallMor ∘ Mor.pair env (enumDyadicT k0))
            (Mor.pair (natNumT 1) (enumDyadicT k0)) (Mor.pair natZeroT c0))) :=
          eqTrans (entailsOfValid θ0 (eqOfProof eqStepEval))
            (eqTrans (condObjZeroCtx (andElim2 _ _) _ _) (entailsOfValid θ0 (eqOfProof eqTry)))
        let hk1 : θ0 ⊢ₜ (k1 =ₜ natSucT n) :=
          eqTrans (eqCong Mor.fst hToTry)
            (eqTrans (entailsOfValid θ0 (eqOfProof (Protop.Proof.pair1 _ _)))
              (eqCong Mor.suc (entailsTrans (andElim1 _ _) hk0)))
        let dE := Mor.fst ∘ (Mor.fst ∘ env); let cE := Mor.snd ∘ (Mor.fst ∘ env)
        let eNumE := Mor.fst ∘ (Mor.snd ∘ env); let eDenE := Mor.snd ∘ (Mor.snd ∘ env)
        let newC := enumDyadicT k0
        let okNew := evalCandSmallMor ∘ Mor.pair env newC
        let eqEnvDec : env ≅ Mor.pair (Mor.pair dE cE) (Mor.pair eNumE eDenE) :=
          Protop.Proof.sym (Protop.Proof.pairCong (pairEtaProj (Mor.fst ∘ env)) (pairEtaProj (Mor.snd ∘ env)) ⟫ pairEtaProj env)
        let okNewDec := evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair dE cE) (Mor.pair eNumE eDenE)) (Mor.pair (Mor.fst ∘ newC) (Mor.snd ∘ newC))
        let eqOkDec : okNew ≅ okNewDec :=
          Proof.compCongR evalCandSmallMor (Protop.Proof.pairCong eqEnvDec (Protop.Proof.sym (pairEtaProj newC)))
        let hSplit : θ0 ⊢ₜ ((okNew =ₜ natZeroT) ∨ₜ (okNew =ₜ natNumT 1)) :=
          predCong (orCong (eqCongTerm (Protop.Proof.sym eqOkDec) (Protop.Proof.refl natZeroT))
            (eqCongTerm (Protop.Proof.sym eqOkDec) (Protop.Proof.refl (natNumT 1))))
            (evalCandSmall_zeroOrOne θ0 dE cE eNumE eDenE (Mor.fst ∘ newC) (Mor.snd ∘ newC))
        let hTail : θ0 ⊢ₜ ((Mor.snd ∘ st1) =ₜ condObj okNew (Mor.pair (natNumT 1) newC) (Mor.pair natZeroT c0)) :=
          eqTrans (eqCong Mor.snd hToTry) (entailsOfValid θ0 (eqOfProof (Protop.Proof.pair2 _ _)))
        let sub0 : (θ0 ∧ₜ (okNew =ₜ natZeroT)) ⊢ₜ mkInv (natSucT n) env :=
          let θ00 := θ0 ∧ₜ (okNew =ₜ natZeroT)
          let hTail0 : θ00 ⊢ₜ ((Mor.snd ∘ st1) =ₜ Mor.pair natZeroT c0) :=
            eqTrans (entailsTrans (andElim1 _ _) hTail) (condObjZeroCtx (andElim2 _ _) _ _)
          let hf1Z : θ00 ⊢ₜ (f1 =ₜ natZeroT) :=
            eqTrans (eqCong Mor.fst hTail0) (entailsOfValid θ00 (eqOfProof (Protop.Proof.pair1 natZeroT c0)))
          andIntro (entailsTrans (andElim1 _ _) hk1) (orIntro1Ctx hf1Z)
        let sub1 : (θ0 ∧ₜ (okNew =ₜ natNumT 1)) ⊢ₜ mkInv (natSucT n) env :=
          let θ01 := θ0 ∧ₜ (okNew =ₜ natNumT 1)
          let hOkSuc : θ01 ⊢ₜ (okNew =ₜ natSucT natZeroT) :=
            eqTrans (andElim2 _ _) (entailsOfValid θ01 (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))
          let hTail1 : θ01 ⊢ₜ ((Mor.snd ∘ st1) =ₜ Mor.pair (natNumT 1) newC) :=
            eqTrans (entailsTrans (andElim1 _ _) hTail) (condObjSucCtx hOkSuc _ _)
          let hf11 : θ01 ⊢ₜ (f1 =ₜ natNumT 1) :=
            eqTrans (eqCong Mor.fst hTail1) (entailsOfValid θ01 (eqOfProof (Protop.Proof.pair1 (natNumT 1) newC)))
          let hc1New : θ01 ⊢ₜ (c1 =ₜ newC) :=
            eqTrans (eqCong Mor.snd hTail1) (entailsOfValid θ01 (eqOfProof (Protop.Proof.pair2 (natNumT 1) newC)))
          let hOkC1 : θ01 ⊢ₜ ((evalCandSmallMor ∘ Mor.pair env c1) =ₜ natNumT 1) :=
            eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ01 env) hc1New)) (andElim2 _ _)
          andIntro (entailsTrans (andElim1 _ _) hk1) (orIntro2Ctx (andIntro hf11 hOkC1))
        orElimCtx hSplit sub0 sub1
      let br1 : ((φ ∘ n) ∧ₜ ((f0 =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env c0) =ₜ natNumT 1))) ⊢ₜ mkInv (natSucT n) env :=
        let θ1 := (φ ∘ n) ∧ₜ ((f0 =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env c0) =ₜ natNumT 1))
        let hf0Suc : θ1 ⊢ₜ (f0 =ₜ natSucT natZeroT) :=
          eqTrans (andElim1Ctx (andElim2 _ _)) (entailsOfValid θ1 (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))
        let hStay : θ1 ⊢ₜ (st1 =ₜ Mor.pair (natSucT k0) (Mor.pair f0 c0)) :=
          eqTrans (entailsOfValid θ1 (eqOfProof eqStepEval)) (condObjSucCtx hf0Suc _ _)
        let hk1 : θ1 ⊢ₜ (k1 =ₜ natSucT n) :=
          eqTrans (eqCong Mor.fst hStay)
            (eqTrans (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair1 _ _)))
              (eqCong Mor.suc (entailsTrans (andElim1 _ _) hk0)))
        let hTail1 : θ1 ⊢ₜ ((Mor.snd ∘ st1) =ₜ Mor.pair f0 c0) :=
          eqTrans (eqCong Mor.snd hStay) (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair2 _ _)))
        let hf1 : θ1 ⊢ₜ (f1 =ₜ natNumT 1) :=
          eqTrans (eqTrans (eqCong Mor.fst hTail1) (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair1 f0 c0))))
            (andElim1Ctx (andElim2 _ _))
        let hc1 : θ1 ⊢ₜ (c1 =ₜ c0) :=
          eqTrans (eqCong Mor.snd hTail1) (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair2 f0 c0)))
        let hOk1 : θ1 ⊢ₜ ((evalCandSmallMor ∘ Mor.pair env c1) =ₜ natNumT 1) :=
          eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ1 env) hc1)) (andElim2Ctx (andElim2 _ _))
        andIntro hk1 (orIntro2Ctx (andIntro hf1 hOk1))
      let hStep : (φ ∘ Mor.fst) ⊢ₜ mkInv (natSucT n) env :=
        orElimCtx (andElim2Ctx hIH) br0 br1
      entailsCong (Protop.Proof.refl φ) (Protop.Proof.sym (forallSubst Mor.suc body))
        (forallIntro (entailsCong (Protop.Proof.refl _) (Protop.Proof.sym (substBody m (natSucT n) env hN hEnv)) hStep))
    natIndClosed hz hs)
  (by exact natIndClosed_extEq _ _)

private theorem fairEnumLoopInvUniv_isPure : fairEnumLoopInvUniv.isPure = Bool.true := by
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := fairEnumLoopInvBody_isPure
  have _ := fairEnumLoopCurried_isPure; have _ := fairEnumStepMor_isPure; have _ := fairTryStepMor_isPure
  have _ := enumDyadicMor_isPure; have _ := evalCandSmallMor_isPure; have _ := intZeroUniv_isPure
  have _ := condNat_isPure
  have hPair : (Ob.nat ×ₜ FairCand).isPure = Bool.true := by prove_pure
  have hSt : FairState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hPair Ob.top_isPure)
  have _ := natCaseMor_isPure (Ob.exp_isPure hSt Ob.top_isPure)
  have ⟨hRL1, hRL2, hRL3⟩ := fairEnumLoopRawLaws_isPure; have _ := @hRL1; have _ := @hRL2; have _ := @hRL3
  have ⟨hZ, hS, hT, hE⟩ := fairStepEval_isPure; have _ := @hZ; have _ := @hS; have _ := @hT; have _ := @hE
  have ⟨hCZ, hCS⟩ := condObjCtx_isPure; have _ := @hCZ; have _ := @hCS
  have _ := @pairEtaProj_isPure; have _ := @evalCandSmall_zeroOrOne_isPure
  have _ := @natIndClosed_isPure; have _ := @validOfTtEntails_isPure; have _ := @orElimCtx_isPure
  dsimp only [fairEnumLoopInvUniv]
  exact Protop.Proof.delayFalse_isPure (by prove_pure)

private def fairEnumLoop_inv {Γ : Ob} (θ : Pred Γ) (n : Γ ⟶ Ob.nat) (env : Γ ⟶ FairEnv) :
    let st := fairEnumLoopRaw n env
    θ ⊢ₜ ((Mor.fst ∘ st =ₜ n) ∧ₜ
      ((Mor.fst ∘ (Mor.snd ∘ st) =ₜ natZeroT) ∨ₜ
       ((Mor.fst ∘ (Mor.snd ∘ st) =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env (Mor.snd ∘ (Mor.snd ∘ st))) =ₜ natNumT 1)))) :=
  let hElim := forallElim (entailsCong (Protop.Proof.refl θ) (forallSubst n fairEnumLoopInvBody)
    (entailsOfValid θ (validSubst n fairEnumLoopInvUniv))) env
  let m := n ×ₘ Mor.id (X := FairEnv)
  let σ := Mor.pair n env
  let eqSt : (fairEnumLoopRaw Mor.fst Mor.snd ∘ σ) ≅ fairEnumLoopRaw n env :=
    fairEnumLoopRawSubst σ Mor.fst Mor.snd ⟫ fairEnumLoopRawCong (Protop.Proof.pair1 n env) (Protop.Proof.pair2 n env)
  let eqSub :=
    Protop.Proof.ass fairEnumLoopInvBody m (Mor.pair Mor.id env) ⟫
    Proof.compCongR fairEnumLoopInvBody (Proof.prodMapPair n Mor.id Mor.id env ⟫ Protop.Proof.pairCong (Protop.Proof.rightId n) (Protop.Proof.leftId env)) ⟫
    andSubst σ _ _ ⟫ andCong
      (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst eqSt) (Protop.Proof.pair1 n env))
      (orSubst σ _ _ ⟫ orCong
        (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt)) (natZeroSubst σ))
        (andSubst σ _ _ ⟫ andCong
          (eqSubstMap σ _ _ ⟫ eqCongTerm (Protop.Proof.ass Mor.fst _ σ ⟫ Proof.compCongR Mor.fst (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt)) (natNumSubst 1 σ))
          (eqSubstMap σ _ _ ⟫ eqCongTerm
            (Protop.Proof.ass evalCandSmallMor _ σ ⟫ Proof.compCongR evalCandSmallMor
              (Protop.Proof.pairComp Mor.snd _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 n env)
                (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.ass Mor.snd _ σ ⟫ Proof.compCongR Mor.snd eqSt))))
            (natNumSubst 1 σ))))
  entailsCong (Protop.Proof.refl θ) eqSub hElim

private theorem fairEnumLoop_inv_isPure {Γ : Ob} {θ : Pred Γ} {n : Γ ⟶ Ob.nat} {env : Γ ⟶ FairEnv}
    (hθ : θ.isPure = Bool.true) (hn : n.isPure = Bool.true) (he : env.isPure = Bool.true) :
    (fairEnumLoop_inv θ n env).isPure = Bool.true := by
  have _ := hθ; have _ := hn; have _ := he
  have ⟨_, _⟩ := intComplexOb_isPure
  have _ := fairEnumLoopInvUniv_isPure; have _ := fairEnumLoopInvBody_isPure
  have _ := fairEnumLoopCurried_isPure; have _ := evalCandSmallMor_isPure
  have ⟨hRL1, hRL2, hRL3⟩ := fairEnumLoopRawLaws_isPure; have _ := @hRL1; have _ := @hRL2; have _ := @hRL3
  dsimp only [fairEnumLoop_inv]; prove_pure

private def fairEnumLoop_complete_of_witness {Γ : Ob} {θ : Pred Γ}
    (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex)
    (hSmall : θ ⊢ₜ ((evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)) =ₜ natNumT 1)) :
    θ ⊢ₜ (complexFTASolveEnumCert (natSucT (encodeDyadicT prec w)) d c eNum eDen =ₜ natNumT 1) :=
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  let k0 := encodeDyadicT prec w
  let budget := natSucT k0
  let st0 := fairEnumLoopRaw k0 env
  let f0 := Mor.fst ∘ (Mor.snd ∘ st0)
  let c0 := Mor.snd ∘ (Mor.snd ∘ st0)
  let st1 := fairEnumLoopRaw budget env
  let hInv := fairEnumLoop_inv θ k0 env
  let hK0 := andElim1Ctx hInv
  let eqStep : st1 ≅ condObj f0 (Mor.pair (natSucT (Mor.fst ∘ st0)) (Mor.pair f0 c0)) (fairTryStepMor ∘ Mor.pair st0 env) :=
    fairEnumLoopRawSuc k0 env ⟫ fairEnumStepEval st0 env
  let eqTry : (fairTryStepMor ∘ Mor.pair st0 env) ≅
      Mor.pair (natSucT (Mor.fst ∘ st0)) (condObj (evalCandSmallMor ∘ Mor.pair env (enumDyadicT (Mor.fst ∘ st0)))
        (Mor.pair (natNumT 1) (enumDyadicT (Mor.fst ∘ st0))) (Mor.pair natZeroT c0)) :=
    fairTryStepEval st0 env
  let br0 : (θ ∧ₜ (f0 =ₜ natZeroT)) ⊢ₜ (complexFTASolveEnumCert budget d c eNum eDen =ₜ natNumT 1) :=
    let θ0 := θ ∧ₜ (f0 =ₜ natZeroT)
    let hNew : θ0 ⊢ₜ (enumDyadicT (Mor.fst ∘ st0) =ₜ Mor.pair prec w) :=
      eqTrans (eqCong enumDyadicMor (entailsTrans (andElim1 _ _) hK0)) (enumDyadic_encodeDyadic θ0 prec w)
    let hOkSuc : θ0 ⊢ₜ ((evalCandSmallMor ∘ Mor.pair env (enumDyadicT (Mor.fst ∘ st0))) =ₜ natSucT natZeroT) :=
      eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ0 env) hNew))
        (eqTrans (entailsTrans (andElim1 _ _) hSmall) (entailsOfValid θ0 (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _)))))
    let hToTry : θ0 ⊢ₜ (st1 =ₜ Mor.pair (natSucT (Mor.fst ∘ st0)) (condObj (evalCandSmallMor ∘ Mor.pair env (enumDyadicT (Mor.fst ∘ st0)))
        (Mor.pair (natNumT 1) (enumDyadicT (Mor.fst ∘ st0))) (Mor.pair natZeroT c0))) :=
      eqTrans (entailsOfValid θ0 (eqOfProof eqStep)) (eqTrans (condObjZeroCtx (andElim2 _ _) _ _) (entailsOfValid θ0 (eqOfProof eqTry)))
    let hTail : θ0 ⊢ₜ ((Mor.snd ∘ st1) =ₜ Mor.pair (natNumT 1) (enumDyadicT (Mor.fst ∘ st0))) :=
      eqTrans (eqTrans (eqCong Mor.snd hToTry) (entailsOfValid θ0 (eqOfProof (Protop.Proof.pair2 _ _))))
        (condObjSucCtx hOkSuc (Mor.pair (natNumT 1) (enumDyadicT (Mor.fst ∘ st0))) (Mor.pair natZeroT c0))
    let hCand : θ0 ⊢ₜ (complexFTASolveEnumDyadic budget d c eNum eDen =ₜ Mor.pair prec w) :=
      eqTrans (eqCong Mor.snd hTail) (eqTrans (entailsOfValid θ0 (eqOfProof (Protop.Proof.pair2 (natNumT 1) _))) hNew)
    eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ0 env) hCand)) (entailsTrans (andElim1 _ _) hSmall)
  let br1 : (θ ∧ₜ ((f0 =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env c0) =ₜ natNumT 1))) ⊢ₜ
      (complexFTASolveEnumCert budget d c eNum eDen =ₜ natNumT 1) :=
    let θ1 := θ ∧ₜ ((f0 =ₜ natNumT 1) ∧ₜ ((evalCandSmallMor ∘ Mor.pair env c0) =ₜ natNumT 1))
    let hF0Suc : θ1 ⊢ₜ (f0 =ₜ natSucT natZeroT) :=
      eqTrans (andElim1Ctx (andElim2 _ _)) (entailsOfValid θ1 (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))
    let hStay : θ1 ⊢ₜ (st1 =ₜ Mor.pair (natSucT (Mor.fst ∘ st0)) (Mor.pair f0 c0)) :=
      eqTrans (entailsOfValid θ1 (eqOfProof eqStep)) (condObjSucCtx hF0Suc _ _)
    let hCand : θ1 ⊢ₜ (complexFTASolveEnumDyadic budget d c eNum eDen =ₜ c0) :=
      eqTrans (eqCong Mor.snd (eqTrans (eqCong Mor.snd hStay) (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair2 _ _)))))
        (entailsOfValid θ1 (eqOfProof (Protop.Proof.pair2 f0 c0)))
    eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ1 env) hCand)) (andElim2Ctx (andElim2 _ _))
  orElimCtx (andElim2Ctx hInv) br0 br1

private theorem fairEnumLoop_complete_of_witness_isPure {Γ : Ob} {θ : Pred Γ}
    {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    {hSmall : θ ⊢ₜ ((evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)) =ₜ natNumT 1)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hn : eNum.isPure = Bool.true) (hEDen : eDen.isPure = Bool.true)
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) (hhS : hSmall.isPure = Bool.true) :
    (fairEnumLoop_complete_of_witness d c eNum eDen prec w hSmall).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hn; have _ := hEDen; have _ := hp; have _ := hw; have _ := hhS
  have hθ := entails_ant_isPure hhS
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := encodeDyadicMor_isPure; have _ := enumDyadicMor_isPure; have _ := evalCandSmallMor_isPure
  have _ := fairEnumLoopCurried_isPure; have _ := fairTryStepMor_isPure; have _ := fairEnumStepMor_isPure
  have ⟨hRL1, _, _⟩ := fairEnumLoopRawLaws_isPure; have _ := @hRL1
  have hPair : (Ob.nat ×ₜ FairCand).isPure = Bool.true := by prove_pure
  have hSt : FairState.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hPair Ob.top_isPure)
  have _ := natCaseMor_isPure (Ob.exp_isPure hSt Ob.top_isPure)
  have ⟨_, hS, hT, hE⟩ := fairStepEval_isPure; have _ := @hS; have _ := @hT; have _ := @hE
  have ⟨hCZ, hCS⟩ := condObjCtx_isPure; have _ := @hCZ; have _ := @hCS
  have _ := @fairEnumLoop_inv_isPure; have _ := @enumDyadic_encodeDyadic_isPure
  have _ := @orElimCtx_isPure
  dsimp only [fairEnumLoop_complete_of_witness, complexFTASolveEnumCert, complexFTASolveEnumDyadic,
    fairEnumLoop, encodeDyadicT, enumDyadicT, fairEnumLoopRaw]; prove_pure

private def fairHybrid_complete_of_witness {Γ : Ob} {θ : Pred Γ}
    (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen prec : Γ ⟶ Ob.nat) (w : Γ ⟶ IntComplex)
    (hSmall : θ ⊢ₜ ((evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)) =ₜ natNumT 1)) :
    θ ⊢ₜ (complexFTASolveFairCert (natSucT (encodeDyadicT prec w)) d c eNum eDen =ₜ natNumT 1) :=
  let budget := natSucT (encodeDyadicT prec w)
  let env := Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)
  let w1 := rawPhase1Mor ∘ Mor.pair (Mor.pair d c) (Mor.pair budget (Mor.pair eNum eDen))
  let cand1 := Mor.pair (natNumT 8) w1
  let ok1 := evalCandSmallMor ∘ Mor.pair env cand1
  let σH := Mor.pair (Mor.pair env budget) w1
  let baseH := Mor.fst (X := FairEnv ×ₜ Ob.nat) (Y := IntComplex)
  let candH := Mor.pair (natNumT 8) Mor.snd
  let stageCH : ((FairEnv ×ₜ Ob.nat) ×ₜ IntComplex) ⟶ (((FairEnv ×ₜ Ob.nat) ×ₜ FairCand) ×ₜ Ob.nat) :=
    Mor.pair (Mor.pair baseH candH) (evalCandSmallMor ∘ Mor.pair (Mor.fst ∘ baseH) candH)
  let selFinH : (((FairEnv ×ₜ Ob.nat) ×ₜ FairCand) ×ₜ Ob.nat) ⟶ FairCand :=
    let info := Mor.fst (X := (FairEnv ×ₜ Ob.nat) ×ₜ FairCand) (Y := Ob.nat)
    let ok' := Mor.snd (X := (FairEnv ×ₜ Ob.nat) ×ₜ FairCand) (Y := Ob.nat)
    let b' := Mor.fst ∘ info
    condObj ok' (Mor.snd ∘ info) (Mor.snd ∘ (Mor.snd ∘ (Mor.eval ∘ Mor.pair (fairEnumLoopCurried ∘ (Mor.snd ∘ b')) (Mor.fst ∘ b'))))
  let eqBaseH : (baseH ∘ σH) ≅ Mor.pair env budget := Protop.Proof.pair1 _ w1
  let eqW1H : (Mor.snd ∘ σH) ≅ w1 := Protop.Proof.pair2 _ w1
  let eqEnvH : ((Mor.fst ∘ baseH) ∘ σH) ≅ env := Protop.Proof.ass Mor.fst baseH σH ⟫ Proof.compCongR Mor.fst eqBaseH ⟫ Protop.Proof.pair1 env budget
  let eqCandH : (candH ∘ σH) ≅ cand1 := Protop.Proof.pairComp (natNumT 8) Mor.snd σH ⟫ Protop.Proof.pairCong (natNumSubst 8 σH) eqW1H
  let eqStageCH : (stageCH ∘ σH) ≅ Mor.pair (Mor.pair (Mor.pair env budget) cand1) ok1 :=
    Protop.Proof.pairComp _ _ σH ⟫ Protop.Proof.pairCong (Protop.Proof.pairComp _ _ σH ⟫ Protop.Proof.pairCong eqBaseH eqCandH)
      (Protop.Proof.ass evalCandSmallMor _ σH ⟫ Proof.compCongR evalCandSmallMor (Protop.Proof.pairComp _ _ σH ⟫ Protop.Proof.pairCong eqEnvH eqCandH))
  let σS := Mor.pair (Mor.pair (Mor.pair env budget) cand1) ok1
  let eqInfo : (Mor.fst ∘ σS) ≅ Mor.pair (Mor.pair env budget) cand1 := Protop.Proof.pair1 _ ok1
  let eqOkS : (Mor.snd ∘ σS) ≅ ok1 := Protop.Proof.pair2 _ ok1
  let eqB' : ((Mor.fst ∘ Mor.fst) ∘ σS) ≅ Mor.pair env budget := Protop.Proof.ass Mor.fst Mor.fst σS ⟫ Proof.compCongR Mor.fst eqInfo ⟫ Protop.Proof.pair1 _ cand1
  let eqCand1' : ((Mor.snd ∘ Mor.fst) ∘ σS) ≅ cand1 := Protop.Proof.ass Mor.snd Mor.fst σS ⟫ Proof.compCongR Mor.snd eqInfo ⟫ Protop.Proof.pair2 _ cand1
  let eqEnv' : ((Mor.fst ∘ (Mor.fst ∘ Mor.fst)) ∘ σS) ≅ env := Protop.Proof.ass Mor.fst _ σS ⟫ Proof.compCongR Mor.fst eqB' ⟫ Protop.Proof.pair1 env budget
  let eqBud' : ((Mor.snd ∘ (Mor.fst ∘ Mor.fst)) ∘ σS) ≅ budget := Protop.Proof.ass Mor.snd _ σS ⟫ Proof.compCongR Mor.snd eqB' ⟫ Protop.Proof.pair2 env budget
  let eqLoop' : ((Mor.snd ∘ (Mor.snd ∘ (Mor.eval ∘ Mor.pair (fairEnumLoopCurried ∘ (Mor.snd ∘ (Mor.fst ∘ Mor.fst))) (Mor.fst ∘ (Mor.fst ∘ Mor.fst))))) ∘ σS) ≅
      complexFTASolveEnumDyadic budget d c eNum eDen :=
    Protop.Proof.ass Mor.snd _ σS ⟫ Proof.compCongR Mor.snd
      (Protop.Proof.ass Mor.snd _ σS ⟫ Proof.compCongR Mor.snd
        (Protop.Proof.ass Mor.eval _ σS ⟫ Proof.compCongR Mor.eval
          (Protop.Proof.pairComp _ _ σS ⟫ Protop.Proof.pairCong (Protop.Proof.ass fairEnumLoopCurried _ σS ⟫ Proof.compCongR fairEnumLoopCurried eqBud') eqEnv')))
  let eqSelH : (selFinH ∘ σS) ≅ condObj ok1 cand1 (complexFTASolveEnumDyadic budget d c eNum eDen) :=
    condObjSubst σS _ _ _ ⟫ condObjCong eqOkS eqCand1' eqLoop'
  let eqFair : complexFTASolveFairDyadic budget d c eNum eDen ≅
      condObj ok1 cand1 (complexFTASolveEnumDyadic budget d c eNum eDen) :=
    Protop.Proof.ass selFinH stageCH σH ⟫ Proof.compCongR selFinH eqStageCH ⟫ eqSelH
  let hEnum := fairEnumLoop_complete_of_witness d c eNum eDen prec w hSmall
  let hSplit := evalCandSmall_zeroOrOne θ d c eNum eDen (natNumT 8) w1
  let br0 : (θ ∧ₜ (ok1 =ₜ natZeroT)) ⊢ₜ (complexFTASolveFairCert budget d c eNum eDen =ₜ natNumT 1) :=
    let θ0 := θ ∧ₜ (ok1 =ₜ natZeroT)
    let hDy : θ0 ⊢ₜ (complexFTASolveFairDyadic budget d c eNum eDen =ₜ complexFTASolveEnumDyadic budget d c eNum eDen) :=
      eqTrans (entailsOfValid θ0 (eqOfProof eqFair)) (condObjZeroCtx (andElim2 _ _) cand1 _)
    eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ0 env) hDy)) (entailsTrans (andElim1 _ _) hEnum)
  let br1 : (θ ∧ₜ (ok1 =ₜ natNumT 1)) ⊢ₜ (complexFTASolveFairCert budget d c eNum eDen =ₜ natNumT 1) :=
    let θ1 := θ ∧ₜ (ok1 =ₜ natNumT 1)
    let hOkSuc : θ1 ⊢ₜ (ok1 =ₜ natSucT natZeroT) :=
      eqTrans (andElim2 _ _) (entailsOfValid θ1 (eqOfProof (Protop.Proof.ass Mor.suc Mor.zero (Mor.bang _))))
    let hDy : θ1 ⊢ₜ (complexFTASolveFairDyadic budget d c eNum eDen =ₜ cand1) :=
      eqTrans (entailsOfValid θ1 (eqOfProof eqFair)) (condObjSucCtx hOkSuc cand1 _)
    eqTrans (eqCong evalCandSmallMor (eqPairIntro (eqReflEntails θ1 env) hDy)) (andElim2 _ _)
  orElimCtx hSplit br0 br1

private theorem fairHybrid_complete_of_witness_isPure {Γ : Ob} {θ : Pred Γ}
    {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen prec : Γ ⟶ Ob.nat} {w : Γ ⟶ IntComplex}
    {hSmall : θ ⊢ₜ ((evalCandSmallMor ∘ Mor.pair (Mor.pair (Mor.pair d c) (Mor.pair eNum eDen)) (Mor.pair prec w)) =ₜ natNumT 1)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true) (hn : eNum.isPure = Bool.true) (hEDen : eDen.isPure = Bool.true)
    (hp : prec.isPure = Bool.true) (hw : w.isPure = Bool.true) (hhS : hSmall.isPure = Bool.true) :
    (fairHybrid_complete_of_witness d c eNum eDen prec w hSmall).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hn; have _ := hEDen; have _ := hp; have _ := hw; have _ := hhS
  have hθ := entails_ant_isPure hhS
  have ⟨hIC, _⟩ := intComplexOb_isPure
  have _ := encodeDyadicMor_isPure; have _ := evalCandSmallMor_isPure; have _ := rawPhase1Mor_isPure
  have _ := fairHybridSelectMor_isPure; have _ := fairEnumLoopCurried_isPure; have _ := condNat_isPure
  have hFC : FairCand.isPure = Bool.true := by prove_pure
  have _ := natCaseMor_isPure (Ob.exp_isPure hFC Ob.top_isPure)
  have _ := complexFTASolveFairDyadic_isPure (Mor.comp_isPure Mor.suc_isPure (encodeDyadicT_isPure hp hw)) hd hc hn hEDen
  have _ := complexFTASolveEnumDyadic_isPure (Mor.comp_isPure Mor.suc_isPure (encodeDyadicT_isPure hp hw)) hd hc hn hEDen
  have ⟨hCZ, hCS⟩ := condObjCtx_isPure; have _ := @hCZ; have _ := @hCS
  have _ := @condObjSubst_isPure; have _ := @condObjCong_isPure
  have _ := @fairEnumLoop_complete_of_witness_isPure; have _ := @evalCandSmall_zeroOrOne_isPure
  have _ := @orElimCtx_isPure
  dsimp only [fairHybrid_complete_of_witness, complexFTASolveFairCert, complexFTASolveFairDyadic,
    fairHybridSelectMor, complexFTASolveEnumDyadic, fairEnumLoop, encodeDyadicT]
  prove_pure

-- 4.5 Top-Level Pure Eventual Completeness Theorems

private def realCZeroLtAddOfLeLt {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    (ha : θ ⊢ₜ (realCZeroT ≤c a)) (hb : θ ⊢ₜ (realCZeroT <c b)) :
    θ ⊢ₜ (realCZeroT <c (a +c b)) :=
  realCLtOfLeOfLt ha
    (predCong (realCLtCong (rAddZeroR_cong realCRingOps a) (Protop.Proof.refl (a +c b)))
      (realCAddLtMonoL a hb))

private theorem realCZeroLtAddOfLeLt_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C}
    {ha : θ ⊢ₜ (realCZeroT ≤c a)} {hb : θ ⊢ₜ (realCZeroT <c b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (realCZeroLtAddOfLeLt ha hb).isPure = Bool.true := by
  have _ := h1; have _ := h2; have _ := entails_ant_isPure h1
  have _ := realCAdd_isPure; have _ := realCZeroUniv_isPure; have _ := realCRingOps_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @realCLtOfLeOfLt_isPure
  have ⟨hAddM, _⟩ := realCOrderTransfers_isPure
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℝ_C} {h : θ ⊢ₜ (a <c b)} (c : Γ ⟶ ℝ_C),
      h.isPure = Bool.true → c.isPure = Bool.true → (realCAddLtMonoL c h).isPure = Bool.true :=
    fun c hh hc => (hAddM c hh hc).2
  dsimp only [realCZeroLtAddOfLeLt]; prove_pure

def complexFTASolveFair_complete {Γ : Ob} {θ : Pred Γ}
    (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat)
    (hDeg : θ ⊢ₜ (natZeroT <ₙ d))
    (hLead : θ ⊢ₜ (cAt (complexSeqOfIntC c) d #ℂ complexZeroT))
    (hNum : θ ⊢ₜ (natZeroT <ₙ eNum))
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen)) :
    θ ⊢ₜ existsₜ (X := Ob.nat)
      (complexFTASolveFairCert Mor.snd (d ∘ Mor.fst) (c ∘ Mor.fst) (eNum ∘ Mor.fst) (eDen ∘ Mor.fst) =ₜ natNumT 1) :=
  let d' := natPredT d
  let hSucD : θ ⊢ₜ (natSucT d' =ₜ d) := natPosToSucPred hDeg
  let φLead : Pred (Γ ×ₜ Ob.nat) := cAt (complexSeqOfIntC (c ∘ Mor.fst)) Mor.snd #ℂ complexZeroT
  let eqLead (x : Γ ⟶ Ob.nat) : (φLead ∘ Mor.pair Mor.id x) ≅ (cAt (complexSeqOfIntC c) x #ℂ complexZeroT) :=
    let σ := Mor.pair Mor.id x
    complexApartSubst σ _ _ ⟫ complexApartCong
      (cAtSubst σ _ _ ⟫ cAtCong (Protop.Proof.ass complexSeqOfIntCMor (c ∘ Mor.fst) σ ⟫
        Proof.compCongR complexSeqOfIntCMor
          (Protop.Proof.ass c Mor.fst σ ⟫ Proof.compCongR c (Protop.Proof.pair1 Mor.id x) ⟫ Protop.Proof.rightId c))
        (Protop.Proof.pair2 Mor.id x))
      (complexZeroSubst σ)
  let hLead' : θ ⊢ₜ (cAt (complexSeqOfIntC c) (natSucT d') #ℂ complexZeroT) :=
    predCong (eqLead (natSucT d'))
      (predSubstEqTransport φLead (eqPairIntro (eqReflEntails θ (Mor.id (X := Γ))) (eqSymm hSucD))
        (predCong (Protop.Proof.sym (eqLead d)) hLead))
  let ε := realCOfRat (ratPair (intOfNat eNum) (natPredT eDen))
  let ε2 := realCHalfT ε
  let ε4 := realCHalfT ε2
  let hEpsPos : θ ⊢ₜ (realCZeroT <c ε) := realEps_pos eNum eDen hNum hDen
  let hEps2Pos : θ ⊢ₜ (realCZeroT <c ε2) := realCHalfPos hEpsPos
  let hEps4Pos : θ ⊢ₜ (realCZeroT <c ε4) := realCHalfPos hEps2Pos
  let hExZ := complexFTA_approx d' (complexSeqOfIntC c) ε4 hLead' hEps4Pos
  existsElimCtx hExZ (
    let Γ1 := Γ ×ₜ ℂ
    let p1 : Γ1 ⟶ Γ := Mor.fst
    let z0 : Γ1 ⟶ ℂ := Mor.snd
    let θ1 := (θ ∘ p1) ∧ₜ (complexAbs (polyEval (natSucT (d' ∘ p1)) (complexSeqOfIntC c ∘ p1) z0) <c (ε4 ∘ p1))
    let d1 := d ∘ p1; let d1' := natPredT d1; let c1 := c ∘ p1
    let eNum1 := eNum ∘ p1; let eDen1 := eDen ∘ p1
    let lift1 {φ : Pred Γ} (h : θ ⊢ₜ φ) : θ1 ⊢ₜ (φ ∘ p1) := entailsTrans (andElim1 _ _) (entailsSubst p1 h)
    let eqD1' : (d' ∘ p1) ≅ d1' := Protop.Proof.ass predRaw d p1
    let eqSucD1' : natSucT (d' ∘ p1) ≅ natSucT d1' := Proof.compCongR Mor.suc eqD1'
    let eqC1 : (complexSeqOfIntC c ∘ p1) ≅ complexSeqOfIntC c1 := Protop.Proof.ass complexSeqOfIntCMor c p1
    let ε1 := realCOfRat (ratPair (intOfNat eNum1) (natPredT eDen1))
    let eqEps1 : (ε ∘ p1) ≅ ε1 :=
      realCOfRatSubst p1 _ ⟫ Proof.compCongR realCOfRatMor (ratPairComp p1 _ _ ⟫
        Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.ass intOfNatMor eNum p1)
          (Protop.Proof.ass predRaw eDen p1)))
    let ε41 := realCHalfT (realCHalfT ε1)
    let eqEps41 : (ε4 ∘ p1) ≅ ε41 := realCHalfSubst p1 ε2 ⟫ realCHalfCong (realCHalfSubst p1 ε ⟫ realCHalfCong eqEps1)
    let hPz0Lt : θ1 ⊢ₜ (complexAbs (polyEval (natSucT d1') (complexSeqOfIntC c1) z0) <c ε41) :=
      predCong (realCLtCong (complexAbsCong (polyEvalCong eqSucD1' eqC1 (Protop.Proof.refl z0))) eqEps41) (andElim2 _ _)
    let hEps41Pos : θ1 ⊢ₜ (realCZeroT <c ε41) :=
      predCong (realCLtSubst p1 realCZeroT ε4 ⟫ realCLtCong (realCZeroSubst p1) eqEps41) (lift1 hEps4Pos)
    let s1 := polyShift (natSucT d1') (complexSeqOfIntC c1) z0
    let sum1 := polyAbsSum d1' (cShift s1) realCOneT
    let M1 := sum1 +c realCOneT
    let hExN := realCArchimedean M1 ε41 hEps41Pos
    existsElimCtx hExN (
      let Γ2 := Γ1 ×ₜ Ob.nat
      let p2 : Γ2 ⟶ Γ1 := Mor.fst
      let N : Γ2 ⟶ Ob.nat := Mor.snd
      let θ2 := (θ1 ∘ p2) ∧ₜ ((M1 ∘ p2) <c realCScaleNatT N (ε41 ∘ p2))
      let lift2 {φ : Pred Γ1} (h : θ1 ⊢ₜ φ) : θ2 ⊢ₜ (φ ∘ p2) := entailsTrans (andElim1 _ _) (entailsSubst p2 h)
      let σ12 : Γ2 ⟶ Γ := p1 ∘ p2
      let d2 := d ∘ σ12; let d2' := natPredT d2; let c2 := c ∘ σ12
      let eNum2 := eNum ∘ σ12; let eDen2 := eDen ∘ σ12
      let z02 := z0 ∘ p2
      let ε2_2 := realCOfRat (ratPair (intOfNat eNum2) (natPredT eDen2))
      let ε42 := realCHalfT (realCHalfT ε2_2)
      let eqD12 : (d1 ∘ p2) ≅ d2 := Protop.Proof.ass d p1 p2
      let eqD2' : (d1' ∘ p2) ≅ d2' := Protop.Proof.ass predRaw d1 p2 ⟫ Proof.compCongR predRaw eqD12
      let eqC12 : (c1 ∘ p2) ≅ c2 := Protop.Proof.ass c p1 p2
      let eqENum2 : (eNum1 ∘ p2) ≅ eNum2 := Protop.Proof.ass eNum p1 p2
      let eqEDen2 : (eDen1 ∘ p2) ≅ eDen2 := Protop.Proof.ass eDen p1 p2
      let eqEps2 : (ε1 ∘ p2) ≅ ε2_2 :=
        realCOfRatSubst p2 _ ⟫ Proof.compCongR realCOfRatMor (ratPairComp p2 _ _ ⟫
          Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.ass intOfNatMor eNum1 p2 ⟫ Proof.compCongR intOfNatMor eqENum2)
            (Protop.Proof.ass predRaw eDen1 p2 ⟫ Proof.compCongR predRaw eqEDen2)))
      let eqEps42 : (ε41 ∘ p2) ≅ ε42 := realCHalfSubst p2 _ ⟫ realCHalfCong (realCHalfSubst p2 _ ⟫ realCHalfCong eqEps2)
      let s2 := polyShift (natSucT d2') (complexSeqOfIntC c2) z02
      let eqS2 : (s1 ∘ p2) ≅ s2 :=
        polyShiftSubst p2 _ _ z0 ⟫ polyShiftCong (Protop.Proof.ass Mor.suc d1' p2 ⟫ Proof.compCongR Mor.suc eqD2') (Protop.Proof.ass complexSeqOfIntCMor c1 p2 ⟫ Proof.compCongR complexSeqOfIntCMor eqC12) (Protop.Proof.refl z02)
      let sum2 := polyAbsSum d2' (cShift s2) realCOneT
      let M2 := sum2 +c realCOneT
      let eqM2 : (M1 ∘ p2) ≅ M2 :=
        binComp realCAdd p2 sum1 realCOneT ⟫ binCong realCAdd
          (polyAbsSumSubst p2 d1' (cShift s1) realCOneT ⟫ polyAbsSumCong eqD2' (cShiftSubst p2 s1 ⟫ cShiftCong eqS2) (realCOneSubst p2))
          (realCOneSubst p2)
      let hMLtScale : θ2 ⊢ₜ (M2 <c (realCOfNat N *c ε42)) :=
        predCong (realCLtCong eqM2 (realCScaleNatEqMul N (ε41 ∘ p2) ⟫ binCong realCMul (Protop.Proof.refl _) eqEps42)) (andElim2 _ _)
      let hExW := complexDyadicApprox θ2 z02 N
      existsElimCtx hExW (
        let Γ3 := Γ2 ×ₜ IntComplex
        let p3 : Γ3 ⟶ Γ2 := Mor.fst
        let w : Γ3 ⟶ IntComplex := Mor.snd
        let θ3 := (θ2 ∘ p3) ∧ₜ (complexAbs (complexOfRatC (ratCOfDyadic (natSucT (N ∘ p3)) w) -ℂ (z02 ∘ p3)) <c
          realCOfRat (ratPow2InvT (N ∘ p3)))
        let lift3 {φ : Pred Γ2} (h : θ2 ⊢ₜ φ) : θ3 ⊢ₜ (φ ∘ p3) := entailsTrans (andElim1 _ _) (entailsSubst p3 h)
        let σ123 : Γ3 ⟶ Γ := σ12 ∘ p3
        let d3 := d ∘ σ123; let d3' := natPredT d3; let c3 := c ∘ σ123
        let eNum3 := eNum ∘ σ123; let eDen3 := eDen ∘ σ123
        let N3 := N ∘ p3; let prec := natSucT N3; let z03 := z02 ∘ p3
        let eqD23 : (d2 ∘ p3) ≅ d3 := Protop.Proof.ass d σ12 p3
        let eqD3' : (d2' ∘ p3) ≅ d3' := Protop.Proof.ass predRaw d2 p3 ⟫ Proof.compCongR predRaw eqD23
        let eqC23 : (c2 ∘ p3) ≅ c3 := Protop.Proof.ass c σ12 p3
        let eqENum3 : (eNum2 ∘ p3) ≅ eNum3 := Protop.Proof.ass eNum σ12 p3
        let eqEDen3 : (eDen2 ∘ p3) ≅ eDen3 := Protop.Proof.ass eDen σ12 p3
        let ε3 := realCOfRat (ratPair (intOfNat eNum3) (natPredT eDen3))
        let ε2_3 := realCHalfT ε3; let ε43 := realCHalfT ε2_3
        let eqEps3 : (ε2_2 ∘ p3) ≅ ε3 :=
          realCOfRatSubst p3 _ ⟫ Proof.compCongR realCOfRatMor (ratPairComp p3 _ _ ⟫
            Proof.compCongR ratProj (Protop.Proof.pairCong (Protop.Proof.ass intOfNatMor eNum2 p3 ⟫ Proof.compCongR intOfNatMor eqENum3)
              (Protop.Proof.ass predRaw eDen2 p3 ⟫ Proof.compCongR predRaw eqEDen3)))
        let eqEps23 : (realCHalfT ε2_2 ∘ p3) ≅ ε2_3 := realCHalfSubst p3 ε2_2 ⟫ realCHalfCong eqEps3
        let eqEps43 : (ε42 ∘ p3) ≅ ε43 := realCHalfSubst p3 _ ⟫ realCHalfCong eqEps23
        let z := complexOfRatC (ratCOfDyadic prec w)
        let δ := z -ℂ z03
        let s3 := polyShift (natSucT d3') (complexSeqOfIntC c3) z03
        let eqS3 : (s2 ∘ p3) ≅ s3 :=
          polyShiftSubst p3 _ _ z02 ⟫ polyShiftCong (Protop.Proof.ass Mor.suc d2' p3 ⟫ Proof.compCongR Mor.suc eqD3')
            (Protop.Proof.ass complexSeqOfIntCMor c2 p3 ⟫ Proof.compCongR complexSeqOfIntCMor eqC23) (Protop.Proof.refl z03)
        let invN := realCOfRat (ratPow2InvT N3)
        let hDeltaLtInvN : θ3 ⊢ₜ (complexAbs δ <c invN) := andElim2 _ _
        let hInvNPos : θ3 ⊢ₜ (realCZeroT <c invN) :=
          predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl invN))
            (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT N3)) (ratPow2InvPos θ3 N3))
        let hInvNLe1 : θ3 ⊢ₜ (invN ≤c realCOneT) :=
          predCong (realCLeCong (Protop.Proof.refl invN) (Protop.Proof.sym realCOne_eq_ofRat))
            (iffValidBwd (realCOfRatLeIff (ratPow2InvT N3) ratOneT) (ratPow2InvLeOne θ3 N3))
        let hDeltaNN : θ3 ⊢ₜ (realCZeroT ≤c complexAbs δ) := complexAbsNonneg θ3 δ
        let hDeltaLe1 : θ3 ⊢ₜ (complexAbs δ ≤c realCOneT) := realCLeTrans (realCLeOfLt hDeltaLtInvN) hInvNLe1
        let sum3 := polyAbsSum d3' (cShift s3) realCOneT
        let M3 := sum3 +c realCOneT
        let hSumNN : θ3 ⊢ₜ (realCZeroT ≤c sum3) := polyAbsSumNonneg d3' (cShift s3) realCOneT (realCLeOfLt (realCZeroLtOne θ3))
        let hMPos : θ3 ⊢ₜ (realCZeroT <c M3) := realCZeroLtAddOfLeLt hSumNN (realCZeroLtOne θ3)
        let eqM3 : (M2 ∘ p3) ≅ M3 :=
          binComp realCAdd p3 sum2 realCOneT ⟫ binCong realCAdd
            (polyAbsSumSubst p3 d2' (cShift s2) realCOneT ⟫ polyAbsSumCong eqD3' (cShiftSubst p3 s2 ⟫ cShiftCong eqS3) (realCOneSubst p3))
            (realCOneSubst p3)
        let hMLtScale3 : θ3 ⊢ₜ (M3 <c (realCOfNat N3 *c ε43)) :=
          predCong (realCLtSubst p3 _ _ ⟫ realCLtCong eqM3 (binComp realCMul p3 (realCOfNat N) ε42 ⟫ binCong realCMul (realCOfNatSubst p3 N) eqEps43))
            (lift3 hMLtScale)
        let hEps43Pos : θ3 ⊢ₜ (realCZeroT <c ε43) :=
          predCong (realCLtSubst p3 realCZeroT ε42 ⟫ realCLtCong (realCZeroSubst p3) eqEps43)
            (lift3 (predCong (realCLtSubst p2 realCZeroT ε41 ⟫ realCLtCong (realCZeroSubst p2) eqEps42) (lift2 hEps41Pos)))
        let hNLtPow2 : θ3 ⊢ₜ (realCOfNat N3 <c realCOfNat (natPow2T N3)) :=
          iffValidBwd (realCOfNatLtIff N3 (natPow2T N3)) (natLtPow2 θ3 N3)
        let hM3LtPow2Eps : θ3 ⊢ₜ (M3 <c (realCOfNat (natPow2T N3) *c ε43)) :=
          realCLtTrans hMLtScale3 (realCMulLtMonoR hNLtPow2 hEps43Pos)
        let eqInvPowEps : (invN *c (realCOfNat (natPow2T N3) *c ε43)) ≅ ε43 :=
          realCPoly3 invN (realCOfNat (natPow2T N3)) ε43
            (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
          binCong realCMul (realCPow2MulInv N3) (Protop.Proof.refl ε43) ⟫ rMulOneL_cong realCRingOps ε43
        let hInvM3LtEps4 : θ3 ⊢ₜ ((invN *c M3) <c ε43) :=
          predCong (realCLtCong (Protop.Proof.refl _) eqInvPowEps) (realCMulLtMonoL hInvNPos hM3LtPow2Eps)
        let hPolySumLe : θ3 ⊢ₜ (polyAbsSum d3' (cShift s3) (complexAbs δ) ≤c M3) :=
          realCLeTrans (polyAbsSum_mono d3' (cShift s3) hDeltaNN hDeltaLe1)
            (predCong (realCLeCong (rAddZeroR_cong realCRingOps sum3) (Protop.Proof.refl M3))
              (realCAddLeMono (realCLeRefl θ3 sum3) (realCLeOfLt (realCZeroLtOne θ3))))
        let hTailLe : θ3 ⊢ₜ (complexAbs (polyEval (natSucT d3') s3 δ -ℂ cAt s3 natZeroT) ≤c (complexAbs δ *c M3)) :=
          realCLeTrans (polyAbsTailBound θ3 d3' s3 δ) (realCMulLeMonoL hDeltaNN hPolySumLe)
        let hTailLt : θ3 ⊢ₜ (complexAbs (polyEval (natSucT d3') s3 δ -ℂ cAt s3 natZeroT) <c ε43) :=
          realCLtTrans (realCLtOfLeOfLt hTailLe (realCMulLtMonoR hDeltaLtInvN hMPos)) hInvM3LtEps4
        let hPz0Lt2 : θ2 ⊢ₜ (complexAbs (polyEval (natSucT d2') (complexSeqOfIntC c2) z02) <c ε42) :=
          predCong (realCLtSubst p2 _ _ ⟫ realCLtCong
            (complexAbsSubst p2 _ ⟫ complexAbsCong (polyEvalSubst p2 (natSucT d1') (complexSeqOfIntC c1) z0 ⟫
              polyEvalCong (Protop.Proof.ass Mor.suc d1' p2 ⟫ Proof.compCongR Mor.suc eqD2')
                (Protop.Proof.ass complexSeqOfIntCMor c1 p2 ⟫ Proof.compCongR complexSeqOfIntCMor eqC12)
                (Protop.Proof.refl z02)))
            eqEps42) (lift2 hPz0Lt)
        let hPz0Lt3 : θ3 ⊢ₜ (complexAbs (polyEval (natSucT d3') (complexSeqOfIntC c3) z03) <c ε43) :=
          predCong (realCLtSubst p3 _ _ ⟫ realCLtCong
            (complexAbsSubst p3 _ ⟫ complexAbsCong (polyEvalSubst p3 (natSucT d2') (complexSeqOfIntC c2) z02 ⟫
              polyEvalCong (Protop.Proof.ass Mor.suc d2' p3 ⟫ Proof.compCongR Mor.suc eqD3')
                (Protop.Proof.ass complexSeqOfIntCMor c2 p3 ⟫ Proof.compCongR complexSeqOfIntCMor eqC23)
                (Protop.Proof.refl z03)))
            eqEps43) (lift3 hPz0Lt2)
        let hAt0Lt : θ3 ⊢ₜ (complexAbs (cAt s3 natZeroT) <c ε43) :=
          predCong (realCLtCong (complexAbsCong (Protop.Proof.sym (polyShiftZeroAt (natSucT d3') (complexSeqOfIntC c3) z03))) (Protop.Proof.refl ε43)) hPz0Lt3
        let eqPolySum : polyEval (natSucT d3') (complexSeqOfIntC c3) z ≅
            ((polyEval (natSucT d3') s3 δ -ℂ cAt s3 natZeroT) +ℂ cAt s3 natZeroT) :=
          polyEvalCong (Protop.Proof.refl _) (Protop.Proof.refl _)
            (complexPoly2 z03 z (.atom 1) (.add (.atom 0) (.sub (.atom 1) (.atom 0))) rfl) ⟫
          Protop.Proof.sym (polyShiftSpec (natSucT d3') (complexSeqOfIntC c3) z03 δ) ⟫
          complexPoly2 (polyEval (natSucT d3') s3 δ) (cAt s3 natZeroT) (.atom 0) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) rfl
        let hPzSucLt : θ3 ⊢ₜ (complexAbs (polyEval (natSucT d3') (complexSeqOfIntC c3) z) <c ε2_3) :=
          predCong (realCLtCong (Protop.Proof.sym (complexAbsCong eqPolySum)) (realCHalfAddHalf ε2_3))
            (realCLtOfLeOfLt (complexAbsAddLe θ3 _ _) (realCAddLtMono hTailLt hAt0Lt))
        let hDeg1 : θ1 ⊢ₜ (natZeroT <ₙ d1) :=
          predCong (natLtSubst p1 natZeroT d ⟫ natLtCong (natZeroSubst p1) (Protop.Proof.refl d1)) (lift1 hDeg)
        let hDeg2 : θ2 ⊢ₜ (natZeroT <ₙ d2) :=
          predCong (natLtSubst p2 natZeroT d1 ⟫ natLtCong (natZeroSubst p2) eqD12) (lift2 hDeg1)
        let hDeg3 : θ3 ⊢ₜ (natZeroT <ₙ d3) :=
          predCong (natLtSubst p3 natZeroT d2 ⟫ natLtCong (natZeroSubst p3) eqD23) (lift3 hDeg2)
        let hSucD3 : θ3 ⊢ₜ (natSucT d3' =ₜ d3) := natPosToSucPred hDeg3
        let φAbs : Pred (Γ3 ×ₜ Ob.nat) :=
          complexAbs (polyEval Mor.snd (complexSeqOfIntC (c3 ∘ Mor.fst)) (complexOfRatC (ratCOfDyadic prec w ∘ Mor.fst))) <c (ε2_3 ∘ Mor.fst)
        let eqAbs (x : Γ3 ⟶ Ob.nat) : (φAbs ∘ Mor.pair Mor.id x) ≅
            (complexAbs (polyEval x (complexSeqOfIntC c3) z) <c ε2_3) :=
          let σ := Mor.pair Mor.id x
          realCLtSubst σ _ _ ⟫ realCLtCong
            (complexAbsSubst σ _ ⟫ complexAbsCong (polyEvalSubst σ _ _ _ ⟫ polyEvalCong (Protop.Proof.pair2 Mor.id x)
              (Protop.Proof.ass complexSeqOfIntCMor _ _ ⟫ Proof.compCongR complexSeqOfIntCMor (Protop.Proof.ass c3 Mor.fst σ ⟫ Proof.compCongR c3 (Protop.Proof.pair1 Mor.id x) ⟫ Protop.Proof.rightId c3))
              (Protop.Proof.ass complexOfRatCMor _ _ ⟫ Proof.compCongR complexOfRatCMor (Protop.Proof.ass (ratCOfDyadic prec w) Mor.fst σ ⟫ Proof.compCongR (ratCOfDyadic prec w) (Protop.Proof.pair1 Mor.id x) ⟫ Protop.Proof.rightId _))))
            (Protop.Proof.ass ε2_3 Mor.fst σ ⟫ Proof.compCongR ε2_3 (Protop.Proof.pair1 Mor.id x) ⟫ Protop.Proof.rightId ε2_3)
        let hPzLt : θ3 ⊢ₜ (complexAbs (polyEval d3 (complexSeqOfIntC c3) z) <c ε2_3) :=
          predCong (eqAbs d3) (predSubstEqTransport φAbs (eqPairIntro (eqReflEntails θ3 (Mor.id (X := Γ3))) hSucD3)
            (predCong (Protop.Proof.sym (eqAbs (natSucT d3'))) hPzSucLt))
        let hDen1 : θ1 ⊢ₜ (natZeroT <ₙ eDen1) :=
          predCong (natLtSubst p1 natZeroT eDen ⟫ natLtCong (natZeroSubst p1) (Protop.Proof.refl eDen1)) (lift1 hDen)
        let hDen2 : θ2 ⊢ₜ (natZeroT <ₙ eDen2) :=
          predCong (natLtSubst p2 natZeroT eDen1 ⟫ natLtCong (natZeroSubst p2) eqEDen2) (lift2 hDen1)
        let hDen3 : θ3 ⊢ₜ (natZeroT <ₙ eDen3) :=
          predCong (natLtSubst p3 natZeroT eDen2 ⟫ natLtCong (natZeroSubst p3) eqEDen3) (lift3 hDen2)
        let hSmall3 := homIsSmall_of_complexAbs_lt_half d3 prec c3 eNum3 eDen3 w hDen3 hPzLt
        let hCert3 := fairHybrid_complete_of_witness d3 c3 eNum3 eDen3 prec w hSmall3
        let budget3 := natSucT (encodeDyadicT prec w)
        let goalPred : Pred (Γ ×ₜ Ob.nat) :=
          complexFTASolveFairCert Mor.snd (d ∘ Mor.fst) (c ∘ Mor.fst) (eNum ∘ Mor.fst) (eDen ∘ Mor.fst) =ₜ natNumT 1
        let eqGoal : (goalPred ∘ Mor.pair σ123 budget3) ≅ (complexFTASolveFairCert budget3 d3 c3 eNum3 eDen3 =ₜ natNumT 1) :=
          let σ := Mor.pair σ123 budget3
          eqSubstMap σ _ _ ⟫ eqCongTerm
            (Protop.Proof.ass evalCandSmallMor _ σ ⟫ Proof.compCongR evalCandSmallMor
              (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                  (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass d Mor.fst σ ⟫ Proof.compCongR d (Protop.Proof.pair1 σ123 budget3))
                    (Protop.Proof.ass c Mor.fst σ ⟫ Proof.compCongR c (Protop.Proof.pair1 σ123 budget3)))
                  (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass eNum Mor.fst σ ⟫ Proof.compCongR eNum (Protop.Proof.pair1 σ123 budget3))
                    (Protop.Proof.ass eDen Mor.fst σ ⟫ Proof.compCongR eDen (Protop.Proof.pair1 σ123 budget3))))
                (Protop.Proof.ass fairHybridSelectMor _ σ ⟫ Proof.compCongR fairHybridSelectMor
                  (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                    (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                        (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass d Mor.fst σ ⟫ Proof.compCongR d (Protop.Proof.pair1 σ123 budget3))
                          (Protop.Proof.ass c Mor.fst σ ⟫ Proof.compCongR c (Protop.Proof.pair1 σ123 budget3)))
                        (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass eNum Mor.fst σ ⟫ Proof.compCongR eNum (Protop.Proof.pair1 σ123 budget3))
                          (Protop.Proof.ass eDen Mor.fst σ ⟫ Proof.compCongR eDen (Protop.Proof.pair1 σ123 budget3))))
                      (Protop.Proof.pair2 σ123 budget3))
                    (Protop.Proof.ass rawPhase1Mor _ σ ⟫ Proof.compCongR rawPhase1Mor
                      (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong
                        (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass d Mor.fst σ ⟫ Proof.compCongR d (Protop.Proof.pair1 σ123 budget3))
                          (Protop.Proof.ass c Mor.fst σ ⟫ Proof.compCongR c (Protop.Proof.pair1 σ123 budget3)))
                        (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.pair2 σ123 budget3)
                          (Protop.Proof.pairComp _ _ σ ⟫ Protop.Proof.pairCong (Protop.Proof.ass eNum Mor.fst σ ⟫ Proof.compCongR eNum (Protop.Proof.pair1 σ123 budget3))
                            (Protop.Proof.ass eDen Mor.fst σ ⟫ Proof.compCongR eDen (Protop.Proof.pair1 σ123 budget3))))))))))
            (natNumSubst 1 σ)
        let hEx3 : θ3 ⊢ₜ (existsₜ (X := Ob.nat) goalPred ∘ σ123) :=
          existsIntroCtxAt σ123 budget3 (predCong (Protop.Proof.sym eqGoal) hCert3)
        predCong (Protop.Proof.sym (Proof.compCongL (Protop.Proof.ass (existsₜ (X := Ob.nat) goalPred) p1 p2) p3 ⟫
          Protop.Proof.ass (existsₜ (X := Ob.nat) goalPred) σ12 p3)) hEx3)))

theorem complexFTASolveFair_complete_isPure {Γ : Ob} {θ : Pred Γ}
    {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    {hDeg : θ ⊢ₜ (natZeroT <ₙ d)}
    {hLead : θ ⊢ₜ (cAt (complexSeqOfIntC c) d #ℂ complexZeroT)}
    {hNum : θ ⊢ₜ (natZeroT <ₙ eNum)}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hhDeg : hDeg.isPure = Bool.true) (hhL : hLead.isPure = Bool.true)
    (hhN : hNum.isPure = Bool.true) (hhD : hDen.isPure = Bool.true) :
    (complexFTASolveFair_complete d c eNum eDen hDeg hLead hNum hDen).isPure = Bool.true := by
  have _ := hd; have _ := hc; have _ := hn; have _ := hhd
  have _ := hhDeg; have _ := hhL; have _ := hhN; have _ := hhD
  have hθ := entails_ant_isPure hhDeg
  have ⟨hIC, _⟩ := intComplexOb_isPure; have _ := ratComplexOb_isPure
  have _ := complexOb_isPure; have _ := complexSeqOb_isPure; have _ := realCOb_isPure
  have _ := ratOb_isPure; have _ := intOb_isPure
  have _ := complexSeqOfIntCMor_isPure; have _ := complexOfRatCMor_isPure; have _ := complexAbsMor_isPure
  have _ := polyEvalMor_isPure; have _ := polyShiftMor_isPure; have _ := cShiftMor_isPure
  have _ := realCHalfMor_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := ratOfIntMor_isPure; have _ := intOfNatMor_isPure; have _ := predRaw_isPure; have _ := ratProj_isPure
  have _ := pow2_isPure; have _ := ratPow2Inv_isPure; have _ := realCScaleNat_isPure
  have _ := realCAdd_isPure; have _ := realCMul_isPure; have _ := realCLtOp_isPure; have _ := realCLeOp_isPure
  have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCRingOps_isPure
  have ⟨_, hCZ, _, _, _⟩ := complexConstEmbed_isPure
  have ⟨hCNeg, hCAdd, hCMul, _⟩ := complexOps_isPure
  have _ := complexRingOps_isPure
  have _ := @complexZeroSubst_isPure
  have _ := evalCandSmallMor_isPure; have _ := rawPhase1Mor_isPure; have _ := fairHybridSelectMor_isPure
  have _ := encodeDyadicMor_isPure
  have ⟨hCS, hCC⟩ := cAtLaws_isPure; have _ := @hCS; have _ := @hCC
  have ⟨hPS, hPC, _, _⟩ := polyEvalLaws_isPure; have _ := @hPS; have _ := @hPC
  have ⟨hShS, hShC, _, _⟩ := polyShiftLaws_isPure; have _ := @hShS; have _ := @hShC
  have _ := @polyShiftSpec_isPure; have _ := @polyShiftZeroAt_isPure
  have ⟨hAS, hAC, _, _⟩ := polyAbsSumLaws_isPure; have _ := @hAS; have _ := @hAC; have _ := @polyAbsSumNonneg_isPure
  have _ := @polyAbsTailBound_isPure; have _ := @polyAbsSum_mono_isPure
  have ⟨hHH, _, hHP, _⟩ := realCHalfLaws_isPure; have _ := @hHH; have _ := @hHP
  have _ := @complexAbsSubst_isPure; have _ := @complexAbsCong_isPure
  have _ := @realEps_pos_isPure; have _ := @complexFTA_approx_isPure; have _ := @realCArchimedean_isPure
  have _ := @complexDyadicApprox_isPure; have _ := @homIsSmall_of_complexAbs_lt_half_isPure
  have _ := @fairHybrid_complete_of_witness_isPure; have _ := @natPosToSucPred_isPure
  have _ := @natLtPow2_isPure; have _ := @realCPow2MulInv_isPure; have _ := @realCScaleNatEqMul_isPure
  have _ := @realCZeroLtOne_isPure; have _ := @realCZeroLtAddOfLeLt_isPure; have _ := @realCZero_eq_ofRat_isPure
  have _ := @realCOne_eq_ofRat_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @realCOfRatLeIff_isPure
  have _ := @realCOfNatLtIff_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvLeOne_isPure
  have _ := @iffValidBwd_isPure; have _ := @realCLeRefl_isPure; have _ := @realCLeOfLt_isPure
  have _ := @realCLeTrans_isPure; have _ := @realCLtTrans_isPure; have _ := @realCLtOfLeOfLt_isPure
  have _ := @realCAddLeMono_isPure_loc; have _ := @complexAbsNonneg_isPure; have _ := @complexAbsAddLe_isPure
  have _ := @complexPoly2_isPure; have _ := @realCPoly3_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @rMulOneL_cong_isPure; have _ := @predSubstEqTransport_isPure; have _ := @existsIntroCtxAt_isPure
  have ⟨_, hAddB, _, _, _, _, _, hMLtM, hMLeM, _, _, _, _, _⟩ := realCOrderTransfers_isPure
  have _ := @hAddB
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoR hab hc).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).1
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a <c b)} {hc : θ ⊢ₜ (realCZeroT <c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLtMonoL hc hab).isPure = Bool.true :=
    fun h1 h2 => (hMLtM h1 h2).2
  have _ : ∀ {Γ : Ob} {θ : Pred Γ} {a b c : Γ ⟶ ℝ_C} {hab : θ ⊢ₜ (a ≤c b)} {hc : θ ⊢ₜ (realCZeroT ≤c c)},
      hab.isPure = Bool.true → hc.isPure = Bool.true → (realCMulLeMonoL hc hab).isPure = Bool.true :=
    fun h1 h2 => (hMLeM h1 h2).2
  have _ := (complexConsts_isPure (Ob.dom_isPure_of_mor hθ)).1
  have _ := (complexConsts_isPure (Ob.prod_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure)).1
  dsimp only [complexFTASolveFair_complete, complexFTASolveFairCert, ratCOfDyadic,
    realCHalfSubst, realCHalfCong, cShiftSubst, cShiftCong, complexSubT]
  prove_pure

def complexFTASolveFairWithStatus_complete {Γ : Ob} {θ : Pred Γ}
    (d : Γ ⟶ Ob.nat) (c : Γ ⟶ IntComplexSeq) (eNum eDen : Γ ⟶ Ob.nat)
    (hDeg : θ ⊢ₜ (natZeroT <ₙ d))
    (hLead : θ ⊢ₜ (cAt (complexSeqOfIntC c) d #ℂ complexZeroT))
    (hNum : θ ⊢ₜ (natZeroT <ₙ eNum))
    (hDen : θ ⊢ₜ (natZeroT <ₙ eDen)) :
    θ ⊢ₜ existsₜ (X := Ob.nat)
      ((Mor.snd ∘ complexFTASolveFairWithStatus Mor.snd (d ∘ Mor.fst) (c ∘ Mor.fst) (eNum ∘ Mor.fst) (eDen ∘ Mor.fst)) =ₜ natNumT 1) :=
  let eqStat := (complexFTASolveFairWithStatus_eqs
    (Mor.snd (X := Γ) (Y := Ob.nat)) (d ∘ Mor.fst) (c ∘ Mor.fst) (eNum ∘ Mor.fst) (eDen ∘ Mor.fst)).2
  entailsCong (Protop.Proof.refl θ)
    (existsCong (eqCongTerm (Protop.Proof.sym eqStat) (Protop.Proof.refl (natNumT 1))))
    (complexFTASolveFair_complete d c eNum eDen hDeg hLead hNum hDen)

theorem complexFTASolveFairWithStatus_complete_isPure {Γ : Ob} {θ : Pred Γ}
    {d : Γ ⟶ Ob.nat} {c : Γ ⟶ IntComplexSeq} {eNum eDen : Γ ⟶ Ob.nat}
    {hDeg : θ ⊢ₜ (natZeroT <ₙ d)}
    {hLead : θ ⊢ₜ (cAt (complexSeqOfIntC c) d #ℂ complexZeroT)}
    {hNum : θ ⊢ₜ (natZeroT <ₙ eNum)}
    {hDen : θ ⊢ₜ (natZeroT <ₙ eDen)}
    (hd : d.isPure = Bool.true) (hc : c.isPure = Bool.true)
    (hn : eNum.isPure = Bool.true) (hhd : eDen.isPure = Bool.true)
    (hhDeg : hDeg.isPure = Bool.true) (hhL : hLead.isPure = Bool.true)
    (hhN : hNum.isPure = Bool.true) (hhD : hDen.isPure = Bool.true) :
    (complexFTASolveFairWithStatus_complete d c eNum eDen hDeg hLead hNum hDen).isPure = Bool.true := by
  have _ := complexFTASolveFair_complete_isPure hd hc hn hhd hhDeg hhL hhN hhD
  have hθ := entails_ant_isPure hhDeg
  have hΓN := Ob.prod_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure
  have _ := complexFTASolveFairWithStatus_eqs_isPure (Mor.snd_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure)
    (Mor.comp_isPure hd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hc (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hn (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hhd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
  have _ := ratComplexOb_isPure
  have _ := complexFTASolveFairWithStatus_isPure (Mor.snd_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure)
    (Mor.comp_isPure hd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hc (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hn (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hhd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
  have _ := complexFTASolveFairCert_isPure (Mor.snd_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure)
    (Mor.comp_isPure hd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hc (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hn (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
    (Mor.comp_isPure hhd (Mor.fst_isPure (Ob.dom_isPure_of_mor hθ) Ob.nat_isPure))
  have _ := hΓN
  dsimp only [complexFTASolveFairWithStatus_complete]; prove_pure

end Protop.Analysis

