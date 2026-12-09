/-
  Protop/Analysis/Examples.lean

  Phase 4 executable computational analysis examples:
  - 8 pure constructive arithmetic / Cauchy real examples (`*_isPure`, zero axioms)
  - 2 opt-in AC_ℕ + Dedekind real examples (`*_not_pure`, O(1) zero-axiom proofs)
-/
import Protop.Analysis.RealsAC

namespace Protop.Analysis.Examples

open Protop
open Protop.Internal
open Protop.Analysis

-- ============================================================
-- 1. Pure Natural Arithmetic Examples
-- ============================================================

def exDiv42By5 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natDivT (natNumT 42) (natNumT 5)

theorem exDiv42By5_isPure : exDiv42By5.isPure = Bool.true := by
  prove_pure

def exMod42By5 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natModT (natNumT 42) (natNumT 5)

theorem exMod42By5_isPure : exMod42By5.isPure = Bool.true := by
  prove_pure

def n100 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natNumT 10 *ₙ natNumT 10

theorem n100_isPure : n100.isPure = Bool.true := by
  prove_pure

def n1000 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natNumT 10 *ₙ n100

theorem n1000_isPure : n1000.isPure = Bool.true := by
  have _ := n100_isPure
  prove_pure

def n20000 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natNumT 2 *ₙ (n100 *ₙ n100)

theorem n20000_isPure : n20000.isPure = Bool.true := by
  have _ := n100_isPure
  prove_pure

def exIsqrt20000 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  natSqrtT n20000

theorem exIsqrt20000_isPure : exIsqrt20000.isPure = Bool.true := by
  have _ := n20000_isPure
  prove_pure

-- ============================================================
-- 2. Pure Constructive `sqrt2C` Helpers and Examples
-- ============================================================

private def natNumPos {n : Nat} : Valid (natZeroT (Γ := Ob.top) <ₙ natNumT (Γ := Ob.top) (n + 1)) :=
  validOfTtEntails (predCong
    (natLtCong (Protop.Proof.refl (natZeroT (Γ := Ob.top))) (Protop.Proof.sym (natNumSucc_cong n)))
    (natZeroLtSuc (tt (Γ := Ob.top)) (natNumT n)))

private theorem natNumPos_isPure {n : Nat} : (natNumPos (n := n)).isPure = Bool.true := by
  have _ := @natZeroLtSuc_isPure
  have _ := @natNumSucc_cong_isPure
  have _ := @validOfTtEntails_isPure
  have _ := @predCong_isPure
  prove_pure

private theorem andIntro_extEq {Γ : Ob} {θ φ ψ : Pred Γ} (hφ : θ ⊢ₜ φ) (hψ : θ ⊢ₜ ψ) :
    (andIntro hφ hψ).extEq = false := by
  dsimp only [andIntro, andIntroValid]
  exact validCong_extEq_of_h _ _
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _)))))

private def h10Pos : Valid (natZeroT (Γ := Ob.top) <ₙ natNumT (Γ := Ob.top) 10) := Protop.Proof.delayFalse (fun () => natNumPos (n := 9))
  (by dsimp only [natNumPos, validOfTtEntails, predCong, natZeroLtSuc]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (natEqEraseDelay_extEq _)))
private theorem h10Pos_isPure : h10Pos.isPure = Bool.true := natNumPos_isPure

private def h100Pos : Valid (natZeroT (Γ := Ob.top) <ₙ n100) := Protop.Proof.delayFalse (fun () =>
  validOfTtEntails (natMulPosOfPos (entailsOfValid (tt (Γ := Ob.top)) h10Pos) (entailsOfValid (tt (Γ := Ob.top)) h10Pos)))
  (by dsimp only [validOfTtEntails, natMulPosOfPos]; exact validOfEntails_extEq_of_h _ _ (impElim_extEq _ _))

private theorem h100Pos_isPure : h100Pos.isPure = Bool.true := by
  have _ := h10Pos_isPure; have _ := n100_isPure; have _ := @natMulPosOfPos_isPure; prove_pure

private def h1000Pos : Valid (natZeroT (Γ := Ob.top) <ₙ n1000) := Protop.Proof.delayFalse (fun () =>
  validOfTtEntails (natMulPosOfPos (entailsOfValid (tt (Γ := Ob.top)) h10Pos) (entailsOfValid (tt (Γ := Ob.top)) h100Pos)))
  (by dsimp only [validOfTtEntails, natMulPosOfPos]; exact validOfEntails_extEq_of_h _ _ (impElim_extEq _ _))

private theorem h1000Pos_isPure : h1000Pos.isPure = Bool.true := by
  have _ := h10Pos_isPure; have _ := h100Pos_isPure; have _ := n100_isPure; have _ := n1000_isPure
  have _ := @natMulPosOfPos_isPure; prove_pure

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

private def sqrt2SeqAt {Γ : Ob} (g : Γ ⟶ Ob.top) (n : Γ ⟶ Ob.nat) :
    cauchyAt (sqrt2Seq ∘ g) n ≅ sqrt2Term n :=
  seqAtCong
    (Protop.Proof.sym (Protop.Proof.ass cauchyInc sqrt2Seq g) ⟫ Proof.compCongL sqrt2IncEq g)
    (Protop.Proof.refl n) ⟫
  Protop.Proof.betaExp (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) g n ⟫
  sqrt2TermSubst (Mor.pair g n) Mor.snd ⟫
  sqrt2TermCong (Protop.Proof.pair2 g n)

private theorem sqrt2SeqAt_isPure {Γ : Ob} {g : Γ ⟶ Ob.top} {n : Γ ⟶ Ob.nat}
    (hg : g.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2SeqAt g n).isPure = Bool.true := by
  have _ := hg; have _ := hn
  have _ := sqrt2IncEq_isPure; have _ := cauchyInc_isPure; have _ := sqrt2Seq_isPure
  have _ := sqrt2TermMor_isPure; have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure
  have _ := cauchySeq_isPure
  prove_pure

private def sqrt2CScaleNonneg (k : Ob.top ⟶ Ob.nat) (hk : Valid (natZeroT <ₙ k)) :
    Valid (realCOfNat natZeroT ≤c realCScaleNatT k sqrt2C) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := Ob.top)
  let s := realCScaleNatSeq ∘ Mor.pair k sqrt2Seq
  let q := natNumT 0 +ₙ expBoundT k
  let hkEnt : θ ⊢ₜ (natSucT natZeroT ≤ₙ k) := entailsOfValid θ hk
  let h1LeK : θ ⊢ₜ (ratOneT ≤ᵣ ratOfNat k) :=
    predCong (ratLeCong (Protop.Proof.sym ratOne_eq_ratOfNatOne) (Protop.Proof.refl (ratOfNat k)))
      (iffValidBwd (ratOfNatLeIff (natNumT 1) k)
        (predCong (natLeCong (Protop.Proof.sym (natNumSucc_cong 0)) (Protop.Proof.refl k)) hkEnt))
  let h1LeSq : θ ⊢ₜ (ratOneT ≤ᵣ sqrt2Term q) := sqrt2TermGeOne θ q
  let h0Le1 : θ ⊢ₜ (ratZeroT ≤ᵣ ratOneT) := ratLeOfLt (ratZeroLtOne θ)
  let h1LeProd : θ ⊢ₜ (ratOneT ≤ᵣ (ratOfNat k *ᵣ sqrt2Term q)) :=
    predCong (ratLeCong (ratMulOneL_cong ratOneT) (Protop.Proof.refl _))
      (ratMulLeMono h1LeK h1LeSq h0Le1 (ratOfNatNonneg θ k))
  let eqEval : cauchyAt s (natNumT 0) ≅ (ratOfNat k *ᵣ sqrt2Term q) :=
    realCScaleNatEval k sqrt2Seq (natNumT 0) ⟫
    binCong ratMul (Protop.Proof.refl (ratOfNat k))
      (cauchyAtCong (Protop.Proof.sym (Protop.Proof.rightId sqrt2Seq)) (Protop.Proof.refl q) ⟫
        sqrt2SeqAt (Mor.id (X := Ob.top)) q)
  let hDiffNonneg : θ ⊢ₜ (ratZeroT ≤ᵣ (cauchyAt s (natNumT 0) -ᵣ ratPow2InvT (natNumT 0))) :=
    let hSub := ratAddLeMonoL h1LeProd (ratNegT ratOneT)
    predCong
      (ratLeCong
        (ratPoly1 ratOneT (.add (.atom 0) (.neg (.atom 0))) .zero rfl)
        (binCong ratAdd (Protop.Proof.sym eqEval) (Proof.compCongR ratNeg (Protop.Proof.sym ratPow2InvZero_cong))))
      hSub
  let hRad := cauchyAtRadiusLower θ s (natNumT 0)
  let hZeroC : θ ⊢ₜ (realCOfNat natZeroT ≤c realCOfRat (cauchyAt s (natNumT 0) -ᵣ ratPow2InvT (natNumT 0))) :=
    predCong
      (realCLeCong
        (Proof.compCongR realCOfRatMor ratZero_eq_ratOfNatZero ⟫
          Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor natZeroT))
        (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLeIff ratZeroT (cauchyAt s (natNumT 0) -ᵣ ratPow2InvT (natNumT 0))) hDiffNonneg)
  let hRes := realCLeTrans hZeroC hRad
  validOfTtEntails (entailsCong (Protop.Proof.refl θ)
    (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym (realCScaleNatProj_cong k sqrt2Seq))) hRes))
  (by dsimp only [validOfTtEntails, realCLeTrans]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (impElim_extEq _ _)))

private theorem sqrt2CScaleNonneg_isPure {k : Ob.top ⟶ Ob.nat} {hk : Valid (natZeroT <ₙ k)}
    (hkP : k.isPure = Bool.true) (hhk : hk.isPure = Bool.true) :
    (sqrt2CScaleNonneg k hk).isPure = Bool.true := by
  have _ := hkP; have _ := hhk
  have _ := realCScaleNatSeq_isPure; have _ := sqrt2Seq_isPure; have _ := sqrt2IncEq_isPure
  have _ := cauchyInc_isPure; have _ := cauchySeq_isPure; have _ := ratOb_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCScaleNat_isPure; have _ := realCLeOp_isPure
  have _ := sqrt2TermMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratOneUniv_isPure; have _ := ratZeroUniv_isPure
  have _ := @realCScaleNatEval_isPure; have _ := @realCScaleNatProj_cong_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @ratOfNatLeIff_isPure; have _ := @ratMulLeMono_isPure
  have _ := @sqrt2TermGeOne_isPure; have _ := @ratZeroLtOne_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratAddLeMonoL_isPure; have _ := @iffValidBwd_isPure; have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @ratZero_eq_ratOfNatZero_isPure
  have _ := @sqrt2SeqAt_isPure; have _ := @ratOfNatNonneg_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @ratPow2InvZero_cong_isPure; have _ := @rMulOneL_cong_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure; have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure
  prove_pure

def exFloor10Sqrt2C : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  floorAwayFromGrid (realCScaleNatT (natNumT 10) sqrt2C)
    (sqrt2CScaleNonneg (natNumT 10) h10Pos)
    (sqrt2C_scale_awayFromGridTop (natNumT 10) h10Pos)

theorem exFloor10Sqrt2C_isPure : exFloor10Sqrt2C.isPure = Bool.true := by
  have _ := @floorAwayFromGrid_isPure; have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure
  have _ := h10Pos_isPure; have _ := @sqrt2CScaleNonneg_isPure; have _ := @sqrt2C_scale_awayFromGridTop_isPure
  prove_pure

def exFloor100Sqrt2C : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  floorAwayFromGrid (realCScaleNatT n100 sqrt2C)
    (sqrt2CScaleNonneg n100 h100Pos)
    (sqrt2C_scale_awayFromGridTop n100 h100Pos)

theorem exFloor100Sqrt2C_isPure : exFloor100Sqrt2C.isPure = Bool.true := by
  have _ := @floorAwayFromGrid_isPure; have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure; have _ := n100_isPure
  have _ := h100Pos_isPure; have _ := @sqrt2CScaleNonneg_isPure; have _ := @sqrt2C_scale_awayFromGridTop_isPure
  prove_pure

def exFloor1000Sqrt2C : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  floorAwayFromGrid (realCScaleNatT n1000 sqrt2C)
    (sqrt2CScaleNonneg n1000 h1000Pos)
    (sqrt2C_scale_awayFromGridTop n1000 h1000Pos)

theorem exFloor1000Sqrt2C_isPure : exFloor1000Sqrt2C.isPure = Bool.true := by
  have _ := @floorAwayFromGrid_isPure; have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure; have _ := n1000_isPure
  have _ := h1000Pos_isPure; have _ := @sqrt2CScaleNonneg_isPure; have _ := @sqrt2C_scale_awayFromGridTop_isPure
  prove_pure

-- Rounding `sqrt2C *c sqrt2C` (= 2) and `10 * sqrt2C` (≈ 14.142)

private def sqrt2CSqNear2 : Valid (nearNat (sqrt2C *c sqrt2C) (natNumT 2)) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := Ob.top)
  let twoC := realCOfNat (natNumT 2)
  let q := ratPow2InvT (Γ := Ob.top) (natNumT 2)
  let hPos : θ ⊢ₜ (ratZeroT ≤ᵣ q) := ratLeOfLt (ratPow2InvPos θ (natNumT 2))
  let hLe1 : θ ⊢ₜ (twoC ≤c (twoC +c realCOfRat q)) :=
    let hRat := predCong (ratLeCong (ratAddZeroR_cong (ratOfNat (natNumT 2))) (Protop.Proof.refl _))
      (ratAddLeMonoR (ratOfNat (natNumT 2)) hPos)
    entailsCong (Protop.Proof.refl θ)
      (realCLeCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2)))
        (Protop.Proof.sym (realCOfRatAdd_cong (ratOfNat (natNumT 2)) q) ⟫
          Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2))) (Protop.Proof.refl _))))
      (iffValidBwd (realCOfRatLeIff (ratOfNat (natNumT 2)) (ratOfNat (natNumT 2) +ᵣ q)) hRat)
  let hLe2 : θ ⊢ₜ ((twoC -c realCOfRat q) ≤c twoC) :=
    let hNegQ : θ ⊢ₜ (ratNegT q ≤ᵣ ratZeroT) :=
      predCong (ratLeCong (Protop.Proof.refl (ratNegT q)) ratNegZero_cong)
        (iffValidFwd (ratNegLeIff ratZeroT q) hPos)
    let hRat := predCong (ratLeCong (Protop.Proof.refl _) (ratAddZeroR_cong (ratOfNat (natNumT 2))))
      (ratAddLeMonoR (ratOfNat (natNumT 2)) hNegQ)
    entailsCong (Protop.Proof.refl θ)
      (realCLeCong
        (Protop.Proof.sym (realCOfRatSub_cong (ratOfNat (natNumT 2)) q) ⟫
          Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2))) (Protop.Proof.refl _)))
        (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2))))
      (iffValidBwd (realCOfRatLeIff (ratOfNat (natNumT 2) -ᵣ q) (ratOfNat (natNumT 2))) hRat)
  validOfTtEntails (entailsCong (Protop.Proof.refl θ)
    (Protop.Proof.sym (realCDistLeCong sqrt2C_sq (Protop.Proof.refl twoC) (Protop.Proof.refl q)))
    (andIntro hLe1 hLe2)))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (entailsCong_extEq_of_h _ _ _ (andIntro_extEq _ _)))

private theorem sqrt2CSqNear2_isPure : sqrt2CSqNear2.isPure = Bool.true := by
  have _ := sqrt2C_isPure; have _ := sqrt2C_sq_isPure
  have _ := realCMul_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLeOp_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratZeroUniv_isPure
  have _ := @realCDistLeCong_isPure; have _ := @realCLeCong_isPure; have _ := @realCOfRatAdd_cong_isPure
  have _ := @realCOfRatSub_cong_isPure; have _ := @realCOfRatLeIff_isPure; have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratAddLeMonoR_isPure
  have _ := @ratNegLeIff_isPure; have _ := @rNegZero_cong_isPure; have _ := @rAddZeroR_cong_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure; have _ := ratRingOps_isPure
  prove_pure

private def sqrt2CSqNear2Ex : Valid (existsₜ (nearNat ((sqrt2C *c sqrt2C) ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  existsIntroValid (natNumT 2)
    (validCong (Protop.Proof.sym (nearNatSubst (Mor.pair Mor.id (natNumT 2)) _ _ ⟫
      nearNatCong (Protop.Proof.ass (sqrt2C *c sqrt2C) Mor.fst _ ⟫
        Proof.compCongR (sqrt2C *c sqrt2C) (Protop.Proof.pair1 Mor.id (natNumT 2)) ⟫
        Protop.Proof.rightId _)
        (Protop.Proof.pair2 Mor.id (natNumT 2))))
      sqrt2CSqNear2))
  (by dsimp only; exact existsIntroValid_extEq _ _)

private theorem sqrt2CSqNear2Ex_isPure : sqrt2CSqNear2Ex.isPure = Bool.true := by
  have _ := sqrt2CSqNear2_isPure; have _ := sqrt2C_isPure
  have _ := realCMul_isPure; have _ := @nearNatSubst_isPure; have _ := @nearNatCong_isPure
  have _ := @natNumSubst_isPure
  prove_pure

def exRoundSqrt2CSq : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt (sqrt2C *c sqrt2C) sqrt2CSqNear2Ex

theorem exRoundSqrt2CSq_isPure : exRoundSqrt2CSq.isPure = Bool.true := by
  have _ := @roundNearInt_isPure; have _ := sqrt2C_isPure; have _ := realCMul_isPure
  have _ := sqrt2CSqNear2Ex_isPure
  prove_pure

private def sqrt2C10Near14 : Valid (nearNat (realCScaleNatT (natNumT 10) sqrt2C) (natNumT 14)) := Protop.Proof.delayFalse (fun () =>
  let θ := tt (Γ := Ob.top)
  let s := realCScaleNatSeq ∘ Mor.pair (natNumT 10) sqrt2Seq
  let n : Ob.top ⟶ Ob.nat := natNumT 8
  let m : Ob.top ⟶ Ob.nat := n +ₙ expBoundT (natNumT 10)
  let t := sqrt2Term m
  let δ := ratPow2InvT m
  let e8 := ratPow2InvT n
  let e2 := ratPow2InvT (natNumT 2)
  let hNLeM : θ ⊢ₜ (n ≤ₙ m) :=
    natLeOfAdd n m (expBoundT (natNumT 10)) (entailsOfValid θ (eqRefl m))
  let hDeltaLeE8 : θ ⊢ₜ (δ ≤ᵣ e8) := ratPow2InvAnti hNLeM
  let eqEval : cauchyAt s n ≅ (ratOfNat (natNumT 10) *ᵣ t) :=
    realCScaleNatEval (natNumT 10) sqrt2Seq n ⟫
    binCong ratMul (Protop.Proof.refl (ratOfNat (natNumT 10)))
      (cauchyAtCong (Protop.Proof.sym (Protop.Proof.rightId sqrt2Seq)) (Protop.Proof.refl m) ⟫
        sqrt2SeqAt (Mor.id (X := Ob.top)) m)
  let h0T : θ ⊢ₜ (ratZeroT ≤ᵣ t) := sqrt2TermNonneg θ m
  let h0D : θ ⊢ₜ (ratZeroT ≤ᵣ δ) := ratLeOfLt (ratPow2InvPos θ m)
  let h0E8 : θ ⊢ₜ (ratZeroT ≤ᵣ e8) := ratLeOfLt (ratPow2InvPos θ n)
  let u := t +ᵣ δ
  let h0U : θ ⊢ₜ (ratZeroT ≤ᵣ u) :=
    predCong (ratLeCong (ratAddZeroR_cong ratZeroT) (Protop.Proof.refl u)) (ratAddLeMono h0T h0D)
  -- Helper: ratZeroT ≤ ratOfNat k
  let h0Nat (k : Nat) : θ ⊢ₜ (ratZeroT ≤ᵣ ratOfNat (natNumT k)) :=
    ratOfNatNonneg θ (natNumT k)
  -- Lower bound: 7 < 5 * (t + δ), from 50 ≤ 49 contradiction
  let h7Lt5U : θ ⊢ₜ (ratOfNat (natNumT 7) <ᵣ (ratOfNat (natNumT 5) *ᵣ u)) :=
    let C₁ := θ ∧ₜ ((ratOfNat (natNumT 5) *ᵣ u) ≤ᵣ ratOfNat (natNumT 7))
    let h5ULt7 : C₁ ⊢ₜ ((ratOfNat (natNumT 5) *ᵣ u) ≤ᵣ ratOfNat (natNumT 7)) := andElim2 _ _
    let h0_5U : C₁ ⊢ₜ (ratZeroT ≤ᵣ (ratOfNat (natNumT 5) *ᵣ u)) :=
      ratMulNonneg (ratOfNatNonneg C₁ (natNumT 5)) (entailsTrans (andElim1 _ _) h0U)
    let hSqLe49 : C₁ ⊢ₜ ((ratOfNat (natNumT 25) *ᵣ (u *ᵣ u)) ≤ᵣ ratOfNat (natNumT 49)) :=
      let p25 : (ratOfNat (natNumT 25) *ᵣ (u *ᵣ u)) ≅
          ((ratOfNat (natNumT 5) *ᵣ u) *ᵣ (ratOfNat (natNumT 5) *ᵣ u)) :=
        binCong ratMul (Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumMul_cong 5 5)) ⟫
          Protop.Proof.sym (ratOfNatMul_cong (natNumT 5) (natNumT 5))) (Protop.Proof.refl _) ⟫
        ratPoly2 (ratOfNat (natNumT 5)) u
          (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
          (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl
      let p49 : (ratOfNat (natNumT 7) *ᵣ ratOfNat (natNumT 7)) ≅ ratOfNat (natNumT 49) :=
        ratOfNatMul_cong (natNumT 7) (natNumT 7) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 7 7)
      predCong (ratLeCong (Protop.Proof.sym p25) p49)
        (ratMulLeMono h5ULt7 h5ULt7 h0_5U (ratOfNatNonneg C₁ (natNumT 7)))
    let h50Le25U2 : C₁ ⊢ₜ (ratOfNat (natNumT 50) ≤ᵣ (ratOfNat (natNumT 25) *ᵣ (u *ᵣ u))) :=
      let p50 : (ratOfNat (natNumT 25) *ᵣ ratOfNat (natNumT 2)) ≅ ratOfNat (natNumT 50) :=
        ratOfNatMul_cong (natNumT 25) (natNumT 2) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 25 2)
      predCong (ratLeCong p50 (Protop.Proof.refl _))
        (ratMulLeMonoL (ratOfNat (natNumT 25)) (ratOfNatNonneg C₁ (natNumT 25))
          (ratLeOfLt (sqrt2TermSqLtSuc C₁ m)))
    let hBot : C₁ ⊢ₜ ff :=
      natNumLeFalse 50 49 (Nat.lt_succ_self 49)
        (iffValidFwd (ratOfNatLeIff (natNumT 50) (natNumT 49)) (ratLeTrans h50Le25U2 hSqLe49))
    ratNotLeToLt (notIntro hBot)
  let h14Lt10U : θ ⊢ₜ (ratOfNat (natNumT 14) ≤ᵣ ((ratOfNat (natNumT 10) *ᵣ t) +ᵣ (ratOfNat (natNumT 10) *ᵣ δ))) :=
    let hM := ratMulLeMonoL (ratOfNat (natNumT 2)) (h0Nat 2) (ratLeOfLt h7Lt5U)
    let pL : (ratOfNat (natNumT 2) *ᵣ ratOfNat (natNumT 7)) ≅ ratOfNat (natNumT 14) :=
      ratOfNatMul_cong (natNumT 2) (natNumT 7) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 2 7)
    let pR : (ratOfNat (natNumT 2) *ᵣ (ratOfNat (natNumT 5) *ᵣ u)) ≅
        ((ratOfNat (natNumT 10) *ᵣ t) +ᵣ (ratOfNat (natNumT 10) *ᵣ δ)) :=
      ratPoly4 (ratOfNat (natNumT 2)) (ratOfNat (natNumT 5)) t δ
        (.mul (.atom 0) (.mul (.atom 1) (.add (.atom 2) (.atom 3))))
        (.add (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.mul (.atom 0) (.atom 1)) (.atom 3))) rfl ⟫
      binCong ratAdd
        (binCong ratMul (ratOfNatMul_cong (natNumT 2) (natNumT 5) ⟫
          Proof.compCongR ratOfNatMor (natNumMul_cong 2 5)) (Protop.Proof.refl t))
        (binCong ratMul (ratOfNatMul_cong (natNumT 2) (natNumT 5) ⟫
          Proof.compCongR ratOfNatMor (natNumMul_cong 2 5)) (Protop.Proof.refl δ))
    predCong (ratLeCong pL pR) hM
  -- 64 * e8 ≅ e2 (via 64 = 2^6 and 2^{-8} = 2^{-6} * 2^{-2})
  let eq64E8 : (ratOfNat (natNumT 64) *ᵣ e8) ≅ e2 :=
    binCong ratMul (Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumPow2_cong 6)))
      (Proof.compCongR ratPow2Inv (Protop.Proof.sym (natNumAdd_cong 6 2)) ⟫
        Protop.Proof.sym (ratPow2InvAdd_cong (natNumT 6) (natNumT 2))) ⟫
    ratPoly3 (ratOfNat (natPow2T (natNumT 6))) (ratPow2InvT (natNumT 6)) e2
      (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
      (.mul (.mul (.atom 1) (.atom 0)) (.atom 2)) rfl ⟫
    binCong ratMul (ratPow2InvMulPow2_cong (natNumT 6)) (Protop.Proof.refl e2) ⟫
    ratMulOneL_cong e2
  let h10D8LeE2 : θ ⊢ₜ (((ratOfNat (natNumT 10) *ᵣ δ) +ᵣ e8) ≤ᵣ e2) :=
    let hStep1 : θ ⊢ₜ (((ratOfNat (natNumT 10) *ᵣ δ) +ᵣ e8) ≤ᵣ ((ratOfNat (natNumT 10) *ᵣ e8) +ᵣ e8)) :=
      ratAddLeMonoL (ratMulLeMonoL (ratOfNat (natNumT 10)) (h0Nat 10) hDeltaLeE8) e8
    let p11 : ((ratOfNat (natNumT 10) *ᵣ e8) +ᵣ e8) ≅ (ratOfNat (natNumT 11) *ᵣ e8) :=
      binCong ratAdd (Protop.Proof.refl _) (Protop.Proof.sym (ratMulOneL_cong e8)) ⟫
      ratPoly3 (ratOfNat (natNumT 10)) ratOneT e8
        (.add (.mul (.atom 0) (.atom 2)) (.mul (.atom 1) (.atom 2)))
        (.mul (.add (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
      binCong ratMul (binCong ratAdd (Protop.Proof.refl _) ratOne_eq_ratOfNatOne ⟫
        ratOfNatAdd_cong (natNumT 10) (natNumT 1) ⟫
        Proof.compCongR ratOfNatMor (natNumAdd_cong 10 1)) (Protop.Proof.refl e8)
    let h11Le64 : θ ⊢ₜ (natNumT 11 ≤ₙ natNumT 64) := natNumLeAdd θ 11 53
    let hStep2 : θ ⊢ₜ ((ratOfNat (natNumT 11) *ᵣ e8) ≤ᵣ (ratOfNat (natNumT 64) *ᵣ e8)) :=
      ratMulLeMonoR (iffValidBwd (ratOfNatLeIff (natNumT 11) (natNumT 64)) h11Le64) h0E8
    ratLeTrans hStep1 (ratLeTrans (predCong (ratLeCong (Protop.Proof.sym p11) eq64E8) hStep2) (ratLeRefl θ e2))
  let hLower : θ ⊢ₜ ((ratOfNat (natNumT 14) -ᵣ e2) ≤ᵣ (cauchyAt s n -ᵣ e8)) :=
    let hNeg : θ ⊢ₜ (ratNegT e2 ≤ᵣ ratNegT ((ratOfNat (natNumT 10) *ᵣ δ) +ᵣ e8)) :=
      iffValidFwd (ratNegLeIff ((ratOfNat (natNumT 10) *ᵣ δ) +ᵣ e8) e2) h10D8LeE2
    let hSub := ratAddLeMono h14Lt10U hNeg
    let pCancel : (((ratOfNat (natNumT 10) *ᵣ t) +ᵣ (ratOfNat (natNumT 10) *ᵣ δ)) +ᵣ
                   ratNegT ((ratOfNat (natNumT 10) *ᵣ δ) +ᵣ e8)) ≅
                  ((ratOfNat (natNumT 10) *ᵣ t) -ᵣ e8) :=
      ratPoly3 (ratOfNat (natNumT 10) *ᵣ t) (ratOfNat (natNumT 10) *ᵣ δ) e8
        (.add (.add (.atom 0) (.atom 1)) (.neg (.add (.atom 1) (.atom 2))))
        (.sub (.atom 0) (.atom 2)) rfl
    predCong (ratLeCong (Protop.Proof.refl _) (pCancel ⟫ binCong ratAdd (Protop.Proof.sym eqEval) (Protop.Proof.refl (ratNegT e8)))) hSub
  -- Upper bound: 12 * t < 17, from 289 ≤ 288 contradiction
  let h12TLt17 : θ ⊢ₜ ((ratOfNat (natNumT 12) *ᵣ t) <ᵣ ratOfNat (natNumT 17)) :=
    let C₂ := θ ∧ₜ (ratOfNat (natNumT 17) ≤ᵣ (ratOfNat (natNumT 12) *ᵣ t))
    let h17Le12T : C₂ ⊢ₜ (ratOfNat (natNumT 17) ≤ᵣ (ratOfNat (natNumT 12) *ᵣ t)) := andElim2 _ _
    let h0_12T : C₂ ⊢ₜ (ratZeroT ≤ᵣ (ratOfNat (natNumT 12) *ᵣ t)) :=
      ratMulNonneg (ratOfNatNonneg C₂ (natNumT 12)) (entailsTrans (andElim1 _ _) h0T)
    let h289LeSq : C₂ ⊢ₜ (ratOfNat (natNumT 289) ≤ᵣ (ratOfNat (natNumT 144) *ᵣ (t *ᵣ t))) :=
      let p289 : (ratOfNat (natNumT 17) *ᵣ ratOfNat (natNumT 17)) ≅ ratOfNat (natNumT 289) :=
        ratOfNatMul_cong (natNumT 17) (natNumT 17) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 17 17)
      let p144 : ((ratOfNat (natNumT 12) *ᵣ t) *ᵣ (ratOfNat (natNumT 12) *ᵣ t)) ≅
          (ratOfNat (natNumT 144) *ᵣ (t *ᵣ t)) :=
        ratPoly2 (ratOfNat (natNumT 12)) t
          (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1)))
          (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1))) rfl ⟫
        binCong ratMul (ratOfNatMul_cong (natNumT 12) (natNumT 12) ⟫
          Proof.compCongR ratOfNatMor (natNumMul_cong 12 12)) (Protop.Proof.refl _)
      predCong (ratLeCong p289 p144)
        (ratMulLeMono h17Le12T h17Le12T (ratOfNatNonneg C₂ (natNumT 17)) h0_12T)
    let hSqLe288 : C₂ ⊢ₜ ((ratOfNat (natNumT 144) *ᵣ (t *ᵣ t)) ≤ᵣ ratOfNat (natNumT 288)) :=
      let p288 : (ratOfNat (natNumT 144) *ᵣ ratOfNat (natNumT 2)) ≅ ratOfNat (natNumT 288) :=
        ratOfNatMul_cong (natNumT 144) (natNumT 2) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 144 2)
      predCong (ratLeCong (Protop.Proof.refl _) p288)
        (ratMulLeMonoL (ratOfNat (natNumT 144)) (ratOfNatNonneg C₂ (natNumT 144)) (sqrt2TermSqLe C₂ m))
    let hBot : C₂ ⊢ₜ ff :=
      natNumLeFalse 289 288 (Nat.lt_succ_self 288)
        (iffValidFwd (ratOfNatLeIff (natNumT 289) (natNumT 288)) (ratLeTrans h289LeSq hSqLe288))
    let _ := h0_12T
    ratNotLeToLt (notIntro hBot)
  let h12_10TLe170 : θ ⊢ₜ ((ratOfNat (natNumT 12) *ᵣ (ratOfNat (natNumT 10) *ᵣ t)) ≤ᵣ ratOfNat (natNumT 170)) :=
    let hM := ratMulLeMonoL (ratOfNat (natNumT 10)) (h0Nat 10) (ratLeOfLt h12TLt17)
    let pL : (ratOfNat (natNumT 10) *ᵣ (ratOfNat (natNumT 12) *ᵣ t)) ≅
        (ratOfNat (natNumT 12) *ᵣ (ratOfNat (natNumT 10) *ᵣ t)) :=
      ratPoly3 (ratOfNat (natNumT 10)) (ratOfNat (natNumT 12)) t
        (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
        (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl
    let pR : (ratOfNat (natNumT 10) *ᵣ ratOfNat (natNumT 17)) ≅ ratOfNat (natNumT 170) :=
      ratOfNatMul_cong (natNumT 10) (natNumT 17) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 10 17)
    predCong (ratLeCong pL pR) hM
  let h12E8Le1 : θ ⊢ₜ ((ratOfNat (natNumT 12) *ᵣ e8) ≤ᵣ ratOneT) :=
    let hLe256 : θ ⊢ₜ (natNumT 12 ≤ₙ natNumT 256) := natNumLeAdd θ 12 244
    let hR := ratMulLeMonoR (iffValidBwd (ratOfNatLeIff (natNumT 12) (natNumT 256)) hLe256) h0E8
    let p256 : (ratOfNat (natNumT 256) *ᵣ e8) ≅ ratOneT :=
      binCong ratMul (Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumPow2_cong 8))) (Protop.Proof.refl e8) ⟫
      ratMulComm_cong (ratOfNat (natPow2T n)) e8 ⟫
      ratPow2InvMulPow2_cong n
    predCong (ratLeCong (Protop.Proof.refl _) p256) hR
  let h12Upper : θ ⊢ₜ ((ratOfNat (natNumT 12) *ᵣ (cauchyAt s n +ᵣ e8)) ≤ᵣ
                        (ratOfNat (natNumT 12) *ᵣ (ratOfNat (natNumT 14) +ᵣ e2))) :=
    let hSum := ratAddLeMono h12_10TLe170 h12E8Le1
    let pL : ((ratOfNat (natNumT 12) *ᵣ (ratOfNat (natNumT 10) *ᵣ t)) +ᵣ (ratOfNat (natNumT 12) *ᵣ e8)) ≅
        (ratOfNat (natNumT 12) *ᵣ (cauchyAt s n +ᵣ e8)) :=
      ratPoly3 (ratOfNat (natNumT 12)) (ratOfNat (natNumT 10) *ᵣ t) e8
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2)))
        (.mul (.atom 0) (.add (.atom 1) (.atom 2))) rfl ⟫
      binCong ratMul (Protop.Proof.refl _) (binCong ratAdd (Protop.Proof.sym eqEval) (Protop.Proof.refl e8))
    let pR : (ratOfNat (natNumT 170) +ᵣ ratOneT) ≅ (ratOfNat (natNumT 12) *ᵣ (ratOfNat (natNumT 14) +ᵣ e2)) :=
      binCong ratAdd (Protop.Proof.refl _) ratOne_eq_ratOfNatOne ⟫
      ratOfNatAdd_cong (natNumT 170) (natNumT 1) ⟫
      Proof.compCongR ratOfNatMor (natNumAdd_cong 170 1) ⟫
      Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumAdd_cong 168 3)) ⟫
      Protop.Proof.sym (ratOfNatAdd_cong (natNumT 168) (natNumT 3)) ⟫
      binCong ratAdd
        (Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumMul_cong 12 14)) ⟫
          Protop.Proof.sym (ratOfNatMul_cong (natNumT 12) (natNumT 14)))
        (Protop.Proof.sym (ratMulOneR_cong (ratOfNat (natNumT 3))) ⟫
          binCong ratMul (Protop.Proof.refl _)
            (Protop.Proof.sym (ratPow2InvMulPow2_cong (natNumT 2)) ⟫
             binCong ratMul (Protop.Proof.refl e2) (Proof.compCongR ratOfNatMor (natNumPow2_cong 2)) ⟫
             ratMulComm_cong e2 (ratOfNat (natNumT 4))) ⟫
          ratPoly3 (ratOfNat (natNumT 3)) (ratOfNat (natNumT 4)) e2
            (.mul (.atom 0) (.mul (.atom 1) (.atom 2)))
            (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) rfl ⟫
          binCong ratMul (ratOfNatMul_cong (natNumT 3) (natNumT 4) ⟫
            Proof.compCongR ratOfNatMor (natNumMul_cong 3 4)) (Protop.Proof.refl e2)) ⟫
      ratPoly3 (ratOfNat (natNumT 12)) (ratOfNat (natNumT 14)) e2
        (.add (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 2)))
        (.mul (.atom 0) (.add (.atom 1) (.atom 2))) rfl
    predCong (ratLeCong pL pR) hSum
  let h12Pos : θ ⊢ₜ (natZeroT <ₙ natNumT 12) := entailsOfValid θ (natNumPos (n := 11))
  let h0Lt12 : θ ⊢ₜ (ratZeroT <ᵣ ratOfNat (natNumT 12)) := ratOfNatPosOfPos h12Pos
  let inv12 := ratInvTotalT (ratOfNat (natNumT 12))
  let h12Ne0 : θ ⊢ₜ (¬ₜ (ratOfNat (natNumT 12) =ₜ ratZeroT)) :=
    notIntro (ratLtIrrefl (predEqCongR ratLtOp ratZeroT (andElim2 _ _) (entailsTrans (andElim1 _ _) h0Lt12)))
  let hInvMul : θ ⊢ₜ ((ratOfNat (natNumT 12) *ᵣ inv12) =ₜ ratOneT) := ratMulInvR h12Ne0
  let hUpper : θ ⊢ₜ ((cauchyAt s n +ᵣ e8) ≤ᵣ (ratOfNat (natNumT 14) +ᵣ e2)) :=
    let hM := ratMulLeMonoR h12Upper (ratLeOfLt (ratInvPos h0Lt12))
    let pSide (z : Ob.top ⟶ ℚₜ) :
        ((ratOfNat (natNumT 12) *ᵣ z) *ᵣ inv12) ≅ (z *ᵣ (ratOfNat (natNumT 12) *ᵣ inv12)) :=
      ratPoly3 (ratOfNat (natNumT 12)) z inv12
        (.mul (.mul (.atom 0) (.atom 1)) (.atom 2))
        (.mul (.atom 1) (.mul (.atom 0) (.atom 2))) rfl
    let hM' := predCong (ratLeCong (pSide (cauchyAt s n +ᵣ e8)) (pSide (ratOfNat (natNumT 14) +ᵣ e2))) hM
    let eqSide (z : Ob.top ⟶ ℚₜ) : θ ⊢ₜ ((z *ᵣ (ratOfNat (natNumT 12) *ᵣ inv12)) =ₜ z) :=
      eqTrans (eqBinCong ratMul (eqReflEntails θ z) hInvMul)
        (entailsOfValid θ (eqOfProof (ratMulOneR_cong z)))
    predEqCongR ratLeOp (cauchyAt s n +ᵣ e8) (eqSide (ratOfNat (natNumT 14) +ᵣ e2))
      (predEqCongL ratLeOp (eqSide (cauchyAt s n +ᵣ e8)) ((ratOfNat (natNumT 14) +ᵣ e2) *ᵣ (ratOfNat (natNumT 12) *ᵣ inv12)) hM')
  -- Lift to ℝ_C
  let hRadLo := cauchyAtRadiusLower θ s n
  let hRadHi := cauchyAtRadiusUpper θ s n
  let hLowC : θ ⊢ₜ ((realCOfNat (natNumT 14) -c realCOfRat e2) ≤c (realCProj ∘ s)) :=
    let hC := iffValidBwd (realCOfRatLeIff (ratOfNat (natNumT 14) -ᵣ e2) (cauchyAt s n -ᵣ e8)) hLower
    realCLeTrans (entailsCong (Protop.Proof.refl θ)
      (realCLeCong
        (Protop.Proof.sym (realCOfRatSub_cong (ratOfNat (natNumT 14)) e2) ⟫
          Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 14))) (Protop.Proof.refl _)))
        (Protop.Proof.refl _)) hC) hRadLo
  let hHighC : θ ⊢ₜ ((realCProj ∘ s) ≤c (realCOfNat (natNumT 14) +c realCOfRat e2)) :=
    let hC := iffValidBwd (realCOfRatLeIff (cauchyAt s n +ᵣ e8) (ratOfNat (natNumT 14) +ᵣ e2)) hUpper
    realCLeTrans hRadHi (entailsCong (Protop.Proof.refl θ)
      (realCLeCong (Protop.Proof.refl _)
        (Protop.Proof.sym (realCOfRatAdd_cong (ratOfNat (natNumT 14)) e2) ⟫
          Proof.compCongR realCAdd (Protop.Proof.pairCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 14))) (Protop.Proof.refl _)))) hC)
  let eqProj := Protop.Proof.sym (realCScaleNatProj_cong (natNumT 10) sqrt2Seq)
  validOfTtEntails (andIntro
    (entailsCong (Protop.Proof.refl θ) (realCLeCong eqProj (Protop.Proof.refl _)) hHighC)
    (entailsCong (Protop.Proof.refl θ) (realCLeCong (Protop.Proof.refl _) eqProj) hLowC)))
  (by dsimp only [validOfTtEntails]; exact validOfEntails_extEq_of_h _ _ (andIntro_extEq _ _))

private theorem sqrt2C10Near14_isPure : sqrt2C10Near14.isPure = Bool.true := by
  have _ := realCScaleNatSeq_isPure; have _ := sqrt2Seq_isPure; have _ := sqrt2IncEq_isPure; have _ := @sqrt2SeqAt_isPure
  have _ := cauchyInc_isPure; have _ := cauchySeq_isPure; have _ := ratOb_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCScaleNat_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLeOp_isPure
  have _ := sqrt2TermMor_isPure; have _ := expBound_isPure; have _ := pow2_isPure
  have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure; have _ := ratMul_isPure
  have _ := ratInvTotal_isPure; have _ := ratOneUniv_isPure; have _ := ratZeroUniv_isPure
  have _ := @realCScaleNatEval_isPure; have _ := @realCScaleNatProj_cong_isPure
  have _ := @cauchyAtRadiusLower_isPure; have _ := @cauchyAtRadiusUpper_isPure; have _ := @realCLeTrans_isPure
  have _ := @realCOfRatLeIff_isPure; have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatSub_cong_isPure
  have _ := @natLeOfAdd_isPure; have _ := @natNumLeAdd_isPure; have _ := @natNumLeFalse_isPure
  have _ := @natNumAdd_cong_isPure; have _ := @natNumMul_cong_isPure; have _ := @natNumPow2_cong_isPure
  have _ := @natNumSucc_cong_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natLtIrrefl_isPure
  have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratPow2InvAdd_cong_isPure
  have _ := @ratPow2InvMulPow2_cong_isPure
  have _ := @sqrt2TermNonneg_isPure; have _ := @sqrt2TermSqLe_isPure; have _ := @sqrt2TermSqLtSuc_isPure
  have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure
  have _ := @ratOfNatNonneg_isPure; have _ := @ratOfNatPosOfPos_isPure; have _ := @ratOfNatLeIff_isPure
  have _ := @ratOfNatAdd_cong_isPure; have _ := @ratOfNatMul_cong_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLeMonoL_isPure; have _ := @ratMulLeMono_isPure
  have _ := @ratMulLeMonoL_isPure; have _ := @ratMulLeMonoR_isPure; have _ := @ratMulNonneg_isPure
  have _ := @ratLeTrans_isPure; have _ := @ratLeOfLt_isPure; have _ := @ratLeRefl_isPure
  have _ := @ratNegLeIff_isPure; have _ := @ratNotLeToLt_isPure; have _ := @ratLtIrrefl_isPure
  have _ := @ratInvPos_isPure; have _ := @ratMulInvR_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := @rMulOneL_cong_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @rMulComm_cong_isPure; have _ := @ratOne_eq_ratOfNatOne_isPure
  have _ := ratRingOps_isPure; have _ := @ratPoly1_isPure; have _ := @ratPoly2_isPure
  have _ := @ratPoly3_isPure; have _ := @ratPoly4_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @predEqCongL_isPure; have _ := @predEqCongR_isPure
  prove_pure

private def sqrt2C10Near14Ex :
    Valid (existsₜ (nearNat (realCScaleNatT (natNumT 10) sqrt2C ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  existsIntroValid (natNumT 14)
    (validCong (Protop.Proof.sym (nearNatSubst (Mor.pair Mor.id (natNumT 14)) _ _ ⟫
      nearNatCong
        (Protop.Proof.ass (realCScaleNatT (natNumT 10) sqrt2C) Mor.fst _ ⟫
         Proof.compCongR (realCScaleNatT (natNumT 10) sqrt2C) (Protop.Proof.pair1 Mor.id (natNumT 14)) ⟫
         Protop.Proof.rightId _)
        (Protop.Proof.pair2 Mor.id (natNumT 14))))
      sqrt2C10Near14))
  (by dsimp only; exact existsIntroValid_extEq _ _)

private theorem sqrt2C10Near14Ex_isPure : sqrt2C10Near14Ex.isPure = Bool.true := by
  have _ := sqrt2C10Near14_isPure; have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure
  have _ := @nearNatSubst_isPure; have _ := @nearNatCong_isPure; have _ := @natNumSubst_isPure
  prove_pure

def exRound10Sqrt2C : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt (realCScaleNatT (natNumT 10) sqrt2C) sqrt2C10Near14Ex

theorem exRound10Sqrt2C_isPure : exRound10Sqrt2C.isPure = Bool.true := by
  have _ := @roundNearInt_isPure; have _ := realCScaleNat_isPure; have _ := sqrt2C_isPure
  have _ := sqrt2C10Near14Ex_isPure
  prove_pure

-- ============================================================
-- 3. Opt-in AC_ℕ + Dedekind Real Examples (`*_not_pure`, O(1) 0 Axioms)
-- ============================================================

private def sqrt2DSqEqC :
    (dedekindToCauchy ∘ (sqrt2D *d sqrt2D)) ≅ (sqrt2C *c sqrt2C) := Protop.Proof.delayFalse (fun () =>
  Proof.compCongR dedekindToCauchy sqrt2D_sq ⟫
  dedekindToCauchyOfNat (natNumT 2) ⟫
  Protop.Proof.sym sqrt2C_sq)
  (by dsimp only; exact Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.sym_extEq _ rfl rfl)))

private def sqrt2DSqNear2Ex :
    Valid (existsₜ (nearNat ((dedekindToCauchy ∘ (sqrt2D *d sqrt2D)) ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  validCong
    (existsCong (nearNatCong (Proof.compCongL (Protop.Proof.sym sqrt2DSqEqC) Mor.fst) (Protop.Proof.refl Mor.snd)))
    sqrt2CSqNear2Ex)
  (by dsimp only; exact validCong_extEq_of_h _ _ rfl)

def exRoundSqrt2DSq : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt (dedekindToCauchy ∘ (sqrt2D *d sqrt2D)) sqrt2DSqNear2Ex

theorem exRoundSqrt2DSq_not_pure : exRoundSqrt2DSq.isPure = false :=
  Protop.AC.not_true_is_false fun h => by
    dsimp only [exRoundSqrt2DSq] at h
    have h := Mor.delay_isPure_elim h
    dsimp only [roundNearInt] at h
    have hComp : (dedekindToCauchy ∘ (sqrt2D *d sqrt2D)).isPure = true :=
      Protop.AC.compLift_isPure_elimU (Mor.comp_rhs_isPure h)
    have hD : dedekindToCauchy.isPure = true := Mor.comp_lhs_isPure hComp
    exact Bool.noConfusion (Eq.symm hD ▸ dedekindToCauchy_not_pure)

private def sqrt2D10EqC :
    (dedekindToCauchy ∘ realDScaleNatT (natNumT 10) sqrt2D) ≅ realCScaleNatT (natNumT 10) sqrt2C := Protop.Proof.delayFalse (fun () =>
  Proof.compCongR dedekindToCauchy (Protop.Proof.sym (cauchyToDedekindScaleNat (natNumT 10) sqrt2C)) ⟫
  Protop.Proof.sym (Protop.Proof.ass dedekindToCauchy cauchyToDedekind _) ⟫
  Proof.compCongL dedekindToCauchy_cauchyToDedekind _ ⟫
  Protop.Proof.leftId _)
  (by dsimp only; exact Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_right _ _ rfl (Protop.Proof.trans_extEq_of_left _ _ rfl (Proof.compCongL_extEq _ _ rfl rfl))))

private def sqrt2D10Near14Ex :
    Valid (existsₜ (nearNat ((dedekindToCauchy ∘ realDScaleNatT (natNumT 10) sqrt2D) ∘ Mor.fst) Mor.snd)) := Protop.Proof.delayFalse (fun () =>
  validCong
    (existsCong (nearNatCong (Proof.compCongL (Protop.Proof.sym sqrt2D10EqC) Mor.fst) (Protop.Proof.refl Mor.snd)))
    sqrt2C10Near14Ex)
  (by dsimp only; exact validCong_extEq_of_h _ _ rfl)

def exRound10Sqrt2D : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt (dedekindToCauchy ∘ realDScaleNatT (natNumT 10) sqrt2D) sqrt2D10Near14Ex

theorem exRound10Sqrt2D_not_pure : exRound10Sqrt2D.isPure = false :=
  Protop.AC.not_true_is_false fun h => by
    dsimp only [exRound10Sqrt2D] at h
    have h := Mor.delay_isPure_elim h
    dsimp only [roundNearInt] at h
    have hComp : (dedekindToCauchy ∘ realDScaleNatT (natNumT 10) sqrt2D).isPure = true :=
      Protop.AC.compLift_isPure_elimU (Mor.comp_rhs_isPure h)
    have hD : dedekindToCauchy.isPure = true := Mor.comp_lhs_isPure hComp
    exact Bool.noConfusion (Eq.symm hD ▸ dedekindToCauchy_not_pure)

end Protop.Analysis.Examples
