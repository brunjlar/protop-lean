import Protop.Analysis.RealSqrt
import Protop.VM.Compile

set_option relaxedAutoImplicit false

open Protop Protop.Internal Protop.Analysis Protop.VM

-- ============================================================
-- 1. Pure Track A1 API, Purity, and Axiom-Free Type Checks
-- ============================================================

-- Rings & polynomials for ℝ_D and ℝ_C
example : realDRingOps.isPure = true := realDRingOps_isPure
example : realCRingOps.isPure = true := realCRingOps_isPure

example {Γ : Ob} (a b c d : Γ ⟶ ℝ_D)
    (e₁ e₂ : RingPoly [a, b, c, d]) (h : ringNF e₁ = ringNF e₂) :
    (RingPoly.eval realDRingOps e₁) ≅ (RingPoly.eval realDRingOps e₂) :=
  realDPoly4 a b c d e₁ e₂ h

example {Γ : Ob} (a b c d : Γ ⟶ ℝ_C)
    (e₁ e₂ : RingPoly [a, b, c, d]) (h : ringNF e₁ = ringNF e₂) :
    (RingPoly.eval realCRingOps e₁) ≅ (RingPoly.eval realCRingOps e₂) :=
  realCPoly4 a b c d e₁ e₂ h

-- Constructive apartness (`#d`, `#c`) & transfer
example {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_D} (h : θ ⊢ₜ (x #d y)) :
    θ ⊢ₜ ((x #d z) ∨ₜ (z #d y)) :=
  realDApartCotrans z h

example {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_D} (h : θ ⊢ₜ (¬ₜ (x #d y))) :
    θ ⊢ₜ (x =ₜ y) :=
  realDApartTight h

example {Γ : Ob} (x y : Γ ⟶ ℝ_C) :
    Valid (((cauchyToDedekind ∘ x) #d (cauchyToDedekind ∘ y)) ⇔ₜ (x #c y)) :=
  cauchyToDedekindApartIff x y

example {Γ : Ob} {θ : Pred Γ} {x y z : Γ ⟶ ℝ_C} (h : θ ⊢ₜ (x #c y)) :
    θ ⊢ₜ ((x #c z) ∨ₜ (z #c y)) :=
  realCApartCotrans z h

example {Γ : Ob} {θ : Pred Γ} {x y : Γ ⟶ ℝ_C} (h : θ ⊢ₜ (¬ₜ (x #c y))) :
    θ ⊢ₜ (x =ₜ y) :=
  realCApartTight h

-- Dedekind & Cauchy reciprocals on apartness units
example : RealDUnit.isPure = true := realDUnitDefs_isPure.2.1
example : realDInv.isPure = true := realDInv_isPure
example : realDInvSpec.isPure = true := realDInvSpec_isPure
example : Valid ((realDUnitInc *d realDInv) =ₜ realDOneT) := realDInvSpec

example {Γ : Ob} (x : Γ ⟶ ℝ_D) (h : Valid (x #d realDZeroT)) :
    Valid ((realDInvT x h) #d realDZeroT) :=
  realDInvApart x h

example : RealCUnit.isPure = true := realCUnitDefs_isPure.2.1
example : realCInv.isPure = true := realCInv_isPure
example : realCInvSpec.isPure = true := realCInvSpec_isPure
example : Valid ((realCUnitInc *c realCInv) =ₜ realCOneT) := realCInvSpec

example {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT)) :
    (cauchyToDedekind ∘ realCInvT x h) ≅
      realDInvT (cauchyToDedekind ∘ x) (validOfTtEntails (iffValidBwd (cauchyToDedekindApartZero x) (entailsOfValid _ h))) :=
  cauchyToDedekindInv x h

example {Γ : Ob} (x : Γ ⟶ ℝ_C) (h : Valid (x #c realCZeroT))
    (hx : x.isPure = true) (hh : h.isPure = true) :
    (cauchyToDedekindInv x h).isPure = true :=
  cauchyToDedekindInv_isPure hx hh

-- Prefix-max modulus reindexing & arbitrary-modulus completeness
example : modMonotone.isPure = true := modMonotone_isPure
example : realDModLim.isPure = true := realDModLim_isPure
example : realDModLimSpec.isPure = true := realDModLimSpec_isPure
example : realCModRatLim.isPure = true := realCModRatLim_isPure
example : realCModRatLimSpec.isPure = true := realCModRatLimSpec_isPure

-- ============================================================
-- 2. Concrete CEK Execution Witnesses (All `isPure = true`)
-- ============================================================

private def ratAddPosT {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    (ha : θ ⊢ₜ (ratZeroT <ᵣ a)) (hb : θ ⊢ₜ (ratZeroT <ᵣ b)) :
    θ ⊢ₜ (ratZeroT <ᵣ (a +ᵣ b)) :=
  ratLtOfLtOfLe ha (predCong (ratLeCong (ratAddZeroR_cong a) (Protop.Proof.refl (a +ᵣ b))) (ratAddLeMonoR a (ratLeOfLt hb)))

private theorem ratAddPosT_isPure {Γ : Ob} {θ : Pred Γ} {a b : Γ ⟶ ℚₜ}
    {ha : θ ⊢ₜ (ratZeroT <ᵣ a)} {hb : θ ⊢ₜ (ratZeroT <ᵣ b)}
    (h1 : ha.isPure = Bool.true) (h2 : hb.isPure = Bool.true) :
    (ratAddPosT ha hb).isPure = Bool.true := by
  have _ := @ratLtOfLtOfLe_isPure; have _ := @ratAddLeMonoR_isPure; have _ := @ratLeOfLt_isPure
  have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure; have _ := @predCong_isPure
  have _ := ratAdd_isPure; have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := ratLeOp_isPure
  prove_pure

-- Shared helper: `x ≅ realCOfNat m` implies `nearNat x m` (pure ℚₜ arithmetic only)
private def nearNatOfEq {Γ : Ob} (x : Γ ⟶ ℝ_C) (m : Γ ⟶ Ob.nat) (h : x ≅ realCOfNat m) :
    Valid (nearNat x m) :=
  let θ := tt (Γ := Γ)
  let rQ := ratOfNat m
  let q := ratPow2InvT (Γ := Γ) (natNumT 2)
  let h0LtQ : θ ⊢ₜ (ratZeroT <ᵣ q) := ratPow2InvPos θ (natNumT 2)
  let h0LeQ : θ ⊢ₜ (ratZeroT ≤ᵣ q) := ratLeOfLt h0LtQ
  let hNegLe0Q : θ ⊢ₜ (ratNegT q ≤ᵣ ratZeroT) :=
    predCong (ratLeCong (Protop.Proof.refl (ratNegT q)) ratNegZero_cong)
      (iffValidFwd (ratNegLeIff ratZeroT q) h0LeQ)
  let hUpQ : θ ⊢ₜ (rQ ≤ᵣ (rQ +ᵣ q)) :=
    predCong (ratLeCong (rAddZeroR_cong ratRingOps rQ) (Protop.Proof.refl (rQ +ᵣ q)))
      (ratAddLeMonoR rQ h0LeQ)
  let hLoQ : θ ⊢ₜ ((rQ -ᵣ q) ≤ᵣ rQ) :=
    predCong (ratLeCong (Protop.Proof.refl (rQ -ᵣ q)) (rAddZeroR_cong ratRingOps rQ))
      (ratAddLeMonoR rQ hNegLe0Q)
  let eqNat : realCOfNat m ≅ realCOfRat rQ :=
    Protop.Proof.ass realCOfRatMor ratOfNatMor m
  let eqRToX : realCOfRat rQ ≅ x :=
    Protop.Proof.sym (h ⟫ eqNat)
  let eqUpR : realCOfRat (rQ +ᵣ q) ≅ (realCOfNat m +c realCOfRat q) :=
    Protop.Proof.sym (realCOfRatAdd_cong rQ q) ⟫ binCong realCAdd (Protop.Proof.sym eqNat) (Protop.Proof.refl _)
  let eqLoL : realCOfRat (rQ -ᵣ q) ≅ (realCOfNat m -c realCOfRat q) :=
    Protop.Proof.sym (realCOfRatSub_cong rQ q) ⟫ binCong realCAdd (Protop.Proof.sym eqNat) (Protop.Proof.refl _)
  let hUp : θ ⊢ₜ (x ≤c (realCOfNat m +c realCOfRat q)) :=
    predCong (realCLeCong eqRToX eqUpR)
      (iffValidBwd (realCOfRatLeIff rQ (rQ +ᵣ q)) hUpQ)
  let hLo : θ ⊢ₜ ((realCOfNat m -c realCOfRat q) ≤c x) :=
    predCong (realCLeCong eqLoL eqRToX)
      (iffValidBwd (realCOfRatLeIff (rQ -ᵣ q) rQ) hLoQ)
  validOfTtEntails (andIntro hUp hLo)

private theorem nearNatOfEq_isPure {Γ : Ob} {x : Γ ⟶ ℝ_C} {m : Γ ⟶ Ob.nat} {h : x ≅ realCOfNat m}
    (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) (hh : h.isPure = Bool.true) :
    (nearNatOfEq x m h).isPure = Bool.true := by
  have _ := hx; have _ := hm; have _ := hh
  have _ := @ratPow2InvPos_isPure; have _ := @ratLeOfLt_isPure
  have _ := @ratNegLeIff_isPure; have _ := @rNegZero_cong_isPure
  have _ := @ratAddLeMonoR_isPure; have _ := @rAddZeroR_cong_isPure; have _ := ratRingOps_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatSub_cong_isPure
  have _ := @realCOfRatLeIff_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratPow2Inv_isPure; have _ := ratZeroUniv_isPure; have _ := ratNeg_isPure
  have _ := ratAdd_isPure; have _ := ratOfNatMor_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  have _ := realCAdd_isPure; have _ := realCNeg_isPure; have _ := realCLeOp_isPure
  prove_pure

private def nearNatExTop (x : Ob.top ⟶ ℝ_C) (m : Ob.top ⟶ Ob.nat) (hΓ : Valid (nearNat x m)) :
    Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd)) :=
  let σ := Mor.pair (Mor.id (X := Ob.top)) m
  let eqSub : (nearNat (x ∘ Mor.fst) Mor.snd ∘ σ) ≅ nearNat x m :=
    nearNatSubst σ (x ∘ Mor.fst) Mor.snd ⟫
    nearNatCong (Protop.Proof.ass x Mor.fst σ ⟫ Proof.compCongR x (Protop.Proof.pair1 Mor.id m) ⟫ Protop.Proof.rightId x)
      (Protop.Proof.pair2 Mor.id m)
  existsIntroValid m (validCong (Protop.Proof.sym eqSub) hΓ)

private theorem nearNatExTop_isPure {x : Ob.top ⟶ ℝ_C} {m : Ob.top ⟶ Ob.nat} {hΓ : Valid (nearNat x m)}
    (hx : x.isPure = Bool.true) (hm : m.isPure = Bool.true) (hh : hΓ.isPure = Bool.true) :
    (nearNatExTop x m hΓ).isPure = Bool.true := by
  have _ := hx; have _ := hm; have _ := hh
  have _ := @nearNatSubst_isPure; have _ := @nearNatCong_isPure
  prove_pure

-- 2A. Non-monotone modulus and its prefix-max reindexing via `modMonotone`
private def nonMonoMod : Ob.top ⟶ NatMod :=
  Mor.curry (natMaxT (natSucT (natSucT Mor.snd)) (natNumT 4 -ₙ Mor.snd))

private theorem nonMonoMod_isPure : nonMonoMod.isPure = Bool.true := by
  have _ := @natMaxT_isPure; prove_pure

private def nonMonoModAt1 : Ob.top ⟶ Ob.nat := modAt nonMonoMod (natNumT 1)
private def monModAt1 : Ob.top ⟶ Ob.nat := modAt (modMonotone ∘ nonMonoMod) (natNumT 1)
private def monModAt3 : Ob.top ⟶ Ob.nat := modAt (modMonotone ∘ nonMonoMod) (natNumT 3)

theorem nonMonoModCEK_isPure :
    nonMonoModAt1.isPure = Bool.true ∧ monModAt1.isPure = Bool.true ∧ monModAt3.isPure = Bool.true := by
  have _ := nonMonoMod_isPure; have _ := modMonotone_isPure; have _ := @modAt_isPure
  exact ⟨by prove_pure, by prove_pure, by prove_pure⟩

-- 2B. Apartness witness `sqrt2C #c 0` and pure reciprocal `1 / sqrt2C`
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

private def sqrt2SeqAtSubst {Γ : Ob} (g : Γ ⟶ Ob.top) (n : Γ ⟶ Ob.nat) :
    cauchyAt (sqrt2Seq ∘ g) n ≅ sqrt2Term n :=
  seqAtCong
    (Protop.Proof.sym (Protop.Proof.ass cauchyInc sqrt2Seq g) ⟫ Proof.compCongL sqrt2IncEq g)
    (Protop.Proof.refl n) ⟫
  Protop.Proof.betaExp (sqrt2Term (Mor.snd (X := Ob.top) (Y := Ob.nat))) g n ⟫
  sqrt2TermSubst (Mor.pair g n) Mor.snd ⟫
  sqrt2TermCong (Protop.Proof.pair2 g n)

private theorem sqrt2SeqAtSubst_isPure {Γ : Ob} {g : Γ ⟶ Ob.top} {n : Γ ⟶ Ob.nat}
    (hg : g.isPure = Bool.true) (hn : n.isPure = Bool.true) :
    (sqrt2SeqAtSubst g n).isPure = Bool.true := by
  have _ := hg; have _ := hn
  have _ := sqrt2IncEq_isPure; have _ := cauchyInc_isPure; have _ := sqrt2Seq_isPure
  have _ := sqrt2TermMor_isPure; have _ := @sqrt2TermSubst_isPure; have _ := @sqrt2TermCong_isPure
  have _ := cauchySeq_isPure
  prove_pure

private def sqrt2ApartZero : Valid (sqrt2C #c realCZeroT) :=
  let θ := tt (Γ := Ob.top)
  let e1 := ratPow2InvT (Γ := Ob.top) (natNumT 1)
  let e2 := ratPow2InvT (Γ := Ob.top) (natNumT 2)
  let sAt := cauchyAt sqrt2Seq (natNumT 2)
  let eqSAt : sAt ≅ sqrt2Term (natNumT 2) :=
    cauchyAtCong (Protop.Proof.sym (Protop.Proof.rightId sqrt2Seq)) (Protop.Proof.refl (natNumT 2)) ⟫
    sqrt2SeqAtSubst (Mor.id (X := Ob.top)) (natNumT 2)
  let hGeOne : θ ⊢ₜ (ratOneT ≤ᵣ sqrt2Term (natNumT 2)) := sqrt2TermGeOne θ (natNumT 2)
  let pOneSub : (ratOneT -ᵣ e2) ≅ (e1 +ᵣ e2) :=
    binCong ratAdd (Protop.Proof.sym ratHalfAddHalf_cong) (Protop.Proof.refl (ratNegT e2)) ⟫
    binCong ratAdd (binCong ratAdd (Protop.Proof.refl e1) (Protop.Proof.sym (ratPow2InvHalfR_cong 1))) (Protop.Proof.refl (ratNegT e2)) ⟫
    ratPoly2 e1 e2 (.sub (.add (.atom 0) (.add (.atom 1) (.atom 1))) (.atom 1)) (.add (.atom 0) (.atom 1)) rfl
  let hPosSum : θ ⊢ₜ (ratZeroT <ᵣ (e1 +ᵣ e2)) :=
    ratAddPosT (ratPow2InvPos θ (natNumT 1)) (ratPow2InvPos θ (natNumT 2))
  let hPosOneSub : θ ⊢ₜ (ratZeroT <ᵣ (ratOneT -ᵣ e2)) :=
    predCong (ratLtCong (Protop.Proof.refl ratZeroT) (Protop.Proof.sym pOneSub)) hPosSum
  let hLeSAtSub : θ ⊢ₜ ((ratOneT -ᵣ e2) ≤ᵣ (sAt -ᵣ e2)) :=
    predCong (ratLeCong (Protop.Proof.refl (ratOneT -ᵣ e2)) (binCong ratAdd (Protop.Proof.sym eqSAt) (Protop.Proof.refl (ratNegT e2))))
      (ratAddLeMonoL hGeOne (ratNegT e2))
  let hPosSub : θ ⊢ₜ (ratZeroT <ᵣ (sAt -ᵣ e2)) := ratLtOfLtOfLe hPosOneSub hLeSAtSub
  let hLtC : θ ⊢ₜ (realCZeroT <c realCOfRat (sAt -ᵣ e2)) :=
    predCong (realCLtCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratZeroUniv (Mor.bang Ob.top))) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (sAt -ᵣ e2)) hPosSub)
  let hLeC : θ ⊢ₜ (realCOfRat (sAt -ᵣ e2) ≤c sqrt2C) := cauchyAtRadiusLower θ sqrt2Seq (natNumT 2)
  orIntro2Valid (validOfTtEntails (realCLtOfLtOfLe hLtC hLeC))

private theorem sqrt2ApartZero_isPure : sqrt2ApartZero.isPure = Bool.true := by
  have _ := @sqrt2SeqAtSubst_isPure; have _ := @sqrt2TermGeOne_isPure
  have _ := @ratHalfAddHalf_cong_isPure; have _ := @ratPow2InvHalfR_cong_isPure
  have _ := @ratAddPosT_isPure; have _ := @ratPow2InvPos_isPure; have _ := @ratAddLeMonoL_isPure
  have _ := @ratLtOfLtOfLe_isPure; have _ := @realCOfRatLtIff_isPure; have _ := @cauchyAtRadiusLower_isPure
  have _ := @realCLtOfLtOfLe_isPure; have _ := @realCLtCong_isPure; have _ := @iffValidBwd_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := @ratPoly2_isPure; have _ := ratRingOps_isPure
  have _ := sqrt2C_isPure; have _ := sqrt2Seq_isPure; have _ := sqrt2TermMor_isPure
  have _ := cauchySeq_isPure; have _ := realCZeroUniv_isPure; have _ := realCOfRatMor_isPure
  have _ := realCLtOp_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := ratOneUniv_isPure
  prove_pure

private def invSqrt2C : Ob.top ⟶ ℝ_C := realCInvT sqrt2C sqrt2ApartZero
private def invSqrt2SqX2 : Ob.top ⟶ ℝ_C := realCScaleNatT (natNumT 2) (invSqrt2C *c invSqrt2C)

private def invSqrt2SqX2_eq_1 : invSqrt2SqX2 ≅ realCOfNat (natNumT 1) :=
  let eqScale := realCScaleNatEqMul (natNumT 2) (invSqrt2C *c invSqrt2C)
  let eqSub2 := binCong realCMul (Protop.Proof.sym sqrt2C_sq) (Protop.Proof.refl (invSqrt2C *c invSqrt2C))
  let eqSwap := realCPoly2 sqrt2C invSqrt2C
    (.mul (.mul (.atom 0) (.atom 0)) (.mul (.atom 1) (.atom 1)))
    (.mul (.mul (.atom 0) (.atom 1)) (.mul (.atom 0) (.atom 1))) rfl
  let eqInvOne : (sqrt2C *c invSqrt2C) ≅ realCOneT :=
    proofOfEq (validOfTtEntails (realCMulInvR (tt (Γ := Ob.top)) sqrt2C sqrt2ApartZero))
  let eqOne := Protop.Proof.ass realCOfRatMor ratOneUniv (Mor.bang Ob.top) ⟫
    Proof.compCongR realCOfRatMor ratOne_eq_ratOfNatOne ⟫
    Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 1))
  eqScale ⟫ eqSub2 ⟫ eqSwap ⟫ binCong realCMul eqInvOne eqInvOne ⟫
  rMulOneR_cong realCRingOps realCOneT ⟫ eqOne

private def roundInvSqrt2SqX2 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt invSqrt2SqX2 (nearNatExTop invSqrt2SqX2 (natNumT 1) (nearNatOfEq invSqrt2SqX2 (natNumT 1) invSqrt2SqX2_eq_1))

theorem invSqrt2CEK_isPure :
    invSqrt2C.isPure = Bool.true ∧ roundInvSqrt2SqX2.isPure = Bool.true := by
  have _ := sqrt2ApartZero_isPure; have _ := sqrt2C_isPure; have _ := sqrt2C_sq_isPure
  have _ := @realCInvT_isPure; have ⟨_, _⟩ := @realCMulInv_helpers_isPure; have _ := @realCScaleNatEqMul_isPure
  have _ := @realCPoly2_isPure; have _ := realCRingOps_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @ratOne_eq_ratOfNatOne_isPure; have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @nearNatOfEq_isPure; have _ := @nearNatExTop_isPure; have _ := @roundNearInt_isPure
  have _ := realCScaleNat_isPure; have _ := realCMul_isPure; have _ := realCOneUniv_isPure
  have _ := ratOneUniv_isPure; have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure
  exact ⟨by prove_pure, by prove_pure⟩

-- 2C. Pure reciprocal of non-dyadic rational `3/2`, scaled by `6` (= `4`)
private def threeHalves : Ob.top ⟶ ℚₜ := ratOfNat (natNumT 3) *ᵣ ratPow2InvT (natNumT 1)

private def threeHalvesApartZero : Valid (realCOfRat threeHalves #c realCZeroT) :=
  let θ := tt (Γ := Ob.top)
  let h3Nat : θ ⊢ₜ (natZeroT <ₙ natNumT 3) :=
    predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSuc_cong 2))) (natZeroLtSuc θ (natNumT 2))
  let h3Pos : θ ⊢ₜ (ratZeroT <ᵣ ratOfNat (natNumT 3)) := ratOfNatPosOfPos h3Nat
  let h32Pos : θ ⊢ₜ (ratZeroT <ᵣ threeHalves) := ratMulPos h3Pos (ratPow2InvPos θ (natNumT 1))
  let hLtC : θ ⊢ₜ (realCZeroT <c realCOfRat threeHalves) :=
    predCong (realCLtCong (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratZeroUniv (Mor.bang Ob.top))) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT threeHalves) h32Pos)
  orIntro2Valid (validOfTtEntails hLtC)

private theorem threeHalvesApartZero_isPure : threeHalvesApartZero.isPure = Bool.true := by
  have _ := @ratOfNatPosOfPos_isPure; have _ := @natZeroLtSuc_isPure; have _ := @natNumSuc_cong_isPure
  have _ := @ratMulPos_isPure; have _ := @ratPow2InvPos_isPure
  have _ := @realCOfRatLtIff_isPure; have _ := @realCLtCong_isPure; have _ := @iffValidBwd_isPure
  have _ := @validOfTtEntails_isPure; have _ := @predCong_isPure
  have _ := ratOfNatMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratZeroUniv_isPure
  have _ := realCOfRatMor_isPure; have _ := realCZeroUniv_isPure; have _ := realCLtOp_isPure
  prove_pure

private def invThreeHalves : Ob.top ⟶ ℝ_C := realCInvT (realCOfRat threeHalves) threeHalvesApartZero
private def invThreeHalvesX6 : Ob.top ⟶ ℝ_C := realCScaleNatT (natNumT 6) invThreeHalves

private def invThreeHalvesX6_eq_4 : invThreeHalvesX6 ≅ realCOfNat (natNumT 4) :=
  let half := ratPow2InvT (Γ := Ob.top) (natNumT 1)
  let r2 := ratOfNat (Γ := Ob.top) (natNumT 2)
  let r3 := ratOfNat (Γ := Ob.top) (natNumT 3)
  let r4 := ratOfNat (Γ := Ob.top) (natNumT 4)
  let eqOneHalf : ratOneT (Γ := Ob.top) ≅ (r2 *ᵣ half) :=
    Protop.Proof.sym (ratPow2InvMulPow2_cong (natNumT 1)) ⟫
    binCong ratMul (Protop.Proof.refl half) (Proof.compCongR ratOfNatMor (natNumPow2_cong 1)) ⟫
    rMulComm_cong ratRingOps half r2
  let eqTwoFour : r2 ≅ (r4 *ᵣ half) :=
    Protop.Proof.sym (rMulOneR_cong ratRingOps r2) ⟫
    binCong ratMul (Protop.Proof.refl r2) eqOneHalf ⟫
    Protop.Proof.sym (rMulAssoc_cong ratRingOps r2 r2 half) ⟫
    binCong ratMul (ratOfNatMul_cong (natNumT 2) (natNumT 2) ⟫ Proof.compCongR ratOfNatMor (natNumMul_cong 2 2))
      (Protop.Proof.refl half)
  let eqSixRat : ratOfNat (Γ := Ob.top) (natNumT 6) ≅ (r4 *ᵣ threeHalves) :=
    Proof.compCongR ratOfNatMor (Protop.Proof.sym (natNumMul_cong 2 3)) ⟫
    Protop.Proof.sym (ratOfNatMul_cong (natNumT 2) (natNumT 3)) ⟫
    binCong ratMul eqTwoFour (Protop.Proof.refl r3) ⟫
    ratPoly3 r4 half r3
      (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 2) (.atom 1))) rfl
  let eqSixC : realCOfNat (Γ := Ob.top) (natNumT 6) ≅ (realCOfNat (natNumT 4) *c realCOfRat threeHalves) :=
    Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 6) ⟫
    Proof.compCongR realCOfRatMor eqSixRat ⟫
    Protop.Proof.sym (realCOfRatMul_cong r4 threeHalves) ⟫
    binCong realCMul (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 4))) (Protop.Proof.refl _)
  let eqInvOne : (realCOfRat threeHalves *c invThreeHalves) ≅ realCOneT :=
    proofOfEq (validOfTtEntails (realCMulInvR (tt (Γ := Ob.top)) (realCOfRat threeHalves) threeHalvesApartZero))
  realCScaleNatEqMul (natNumT 6) invThreeHalves ⟫
  binCong realCMul eqSixC (Protop.Proof.refl invThreeHalves) ⟫
  realCPoly3 (realCOfNat (natNumT 4)) (realCOfRat threeHalves) invThreeHalves
    (.mul (.mul (.atom 0) (.atom 1)) (.atom 2)) (.mul (.atom 0) (.mul (.atom 1) (.atom 2))) rfl ⟫
  binCong realCMul (Protop.Proof.refl _) eqInvOne ⟫
  rMulOneR_cong realCRingOps (realCOfNat (natNumT 4))

private def roundInvThreeHalvesX6 : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt invThreeHalvesX6 (nearNatExTop invThreeHalvesX6 (natNumT 4) (nearNatOfEq invThreeHalvesX6 (natNumT 4) invThreeHalvesX6_eq_4))

theorem invThreeHalvesCEK_isPure :
    invThreeHalves.isPure = Bool.true ∧ roundInvThreeHalvesX6.isPure = Bool.true := by
  have _ := threeHalvesApartZero_isPure
  have _ := @natNumMul_cong_isPure; have _ := @natNumPow2_cong_isPure
  have _ := @ratOfNatMul_cong_isPure; have _ := @ratPow2InvMulPow2_cong_isPure; have _ := @rMulComm_cong_isPure
  have _ := @rMulAssoc_cong_isPure; have _ := @ratPoly3_isPure; have _ := ratRingOps_isPure; have _ := @rMulOneR_cong_isPure
  have _ := @realCOfRatMul_cong_isPure; have _ := @realCScaleNatEqMul_isPure
  have _ := @realCInvT_isPure; have ⟨_, _⟩ := @realCMulInv_helpers_isPure
  have _ := @realCPoly3_isPure; have _ := realCRingOps_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @nearNatOfEq_isPure; have _ := @nearNatExTop_isPure; have _ := @roundNearInt_isPure
  have _ := ratOfNatMor_isPure; have _ := ratPow2Inv_isPure; have _ := ratMul_isPure; have _ := ratOneUniv_isPure
  have _ := realCOfRatMor_isPure; have _ := realCOfNatMor_isPure; have _ := realCOneUniv_isPure
  have _ := realCScaleNat_isPure; have _ := realCMul_isPure
  exact ⟨by prove_pure, by prove_pure⟩

-- 2D. Non-monotone modulated `ModCauchyQSeq` for √2 and `realCModRatLim`
private def sSqrt2Q : Ob.top ⟶ QSeq := cauchyInc ∘ sqrt2Seq

private def modSqrt2Valid :
    Valid (isModCauchyQSeq ∘ Mor.pair sSqrt2Q nonMonoMod) :=
  modCauchyQIntro sSqrt2Q nonMonoMod (
    let Γ₃ := ((Ob.top ×ₜ Ob.nat) ×ₜ Ob.nat) ×ₜ Ob.nat
    let π₃ : Γ₃ ⟶ Ob.top := (Mor.fst ∘ Mor.fst) ∘ Mor.fst
    let k₃ : Γ₃ ⟶ Ob.nat := (Mor.snd ∘ Mor.fst) ∘ Mor.fst
    let m₃ : Γ₃ ⟶ Ob.nat := Mor.snd ∘ Mor.fst
    let n₃ : Γ₃ ⟶ Ob.nat := Mor.snd
    let s₃ := sSqrt2Q ∘ π₃
    let M₃ := nonMonoMod ∘ π₃
    let ant := (modAt M₃ k₃ ≤ₙ m₃) ∧ₜ (modAt M₃ k₃ ≤ₙ n₃)
    let pMod : modAt M₃ k₃ ≅ natMaxT (natSucT (natSucT k₃)) (natNumT 4 -ₙ k₃) :=
      Protop.Proof.betaExp (natMaxT (natSucT (natSucT Mor.snd)) (natNumT 4 -ₙ Mor.snd)) π₃ k₃ ⟫
      natMaxSubst (Mor.pair π₃ k₃) _ _ ⟫
      natMaxCong
        (Protop.Proof.ass Mor.suc (natSucT Mor.snd) (Mor.pair π₃ k₃) ⟫
         Proof.compCongR Mor.suc (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair π₃ k₃) ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 π₃ k₃)))
        (binComp monus (Mor.pair π₃ k₃) _ _ ⟫ binCong monus (natNumSubst 4 (Mor.pair π₃ k₃)) (Protop.Proof.pair2 π₃ k₃))
    let hK2LeMod : ant ⊢ₜ (natSucT (natSucT k₃) ≤ₙ modAt M₃ k₃) :=
      predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym pMod)) (natLeMaxL ant (natSucT (natSucT k₃)) (natNumT 4 -ₙ k₃))
    let hMGe : ant ⊢ₜ (natSucT (natSucT k₃) ≤ₙ m₃) := natLeTrans hK2LeMod (andElim1Ctx (entailsRefl ant))
    let hNGe : ant ⊢ₜ (natSucT (natSucT k₃) ≤ₙ n₃) := natLeTrans hK2LeMod (andElim2Ctx (entailsRefl ant))
    let eqAt (idx : Γ₃ ⟶ Ob.nat) : seqAt s₃ idx ≅ cauchyAt (sqrt2Seq ∘ π₃) idx :=
      seqAtCong (Protop.Proof.ass cauchyInc sqrt2Seq π₃) (Protop.Proof.refl idx)
    let hCMod := cauchyModulus ant (sqrt2Seq ∘ π₃) m₃ n₃
    let hBd1 : ant ⊢ₜ (ratAbsT (seqAt s₃ m₃ -ᵣ seqAt s₃ n₃) ≤ᵣ (ratPow2InvT m₃ +ᵣ ratPow2InvT n₃)) :=
      predCong (ratLeCong
        (Proof.compCongR ratAbs (binCong ratAdd (Protop.Proof.sym (eqAt m₃)) (Proof.compCongR ratNeg (Protop.Proof.sym (eqAt n₃)))))
        (Protop.Proof.refl _)) hCMod
    let hBd2 : ant ⊢ₜ ((ratPow2InvT m₃ +ᵣ ratPow2InvT n₃) ≤ᵣ ratPow2InvT (natSucT k₃)) :=
      predCong (ratLeCong (Protop.Proof.refl _) (ratPow2InvHalf_cong (natSucT k₃)))
        (ratAddLeMono (ratPow2InvAnti hMGe) (ratPow2InvAnti hNGe))
    let hBd3 : ant ⊢ₜ (ratPow2InvT (natSucT k₃) ≤ᵣ ratPow2InvT k₃) :=
      ratPow2InvAnti (natLeSelfSuc ant k₃)
    impIntroValid (ratLeTrans hBd1 (ratLeTrans hBd2 hBd3)))

private def pModSqrt2 : Ob.top ⟶ ModCauchyQSeq :=
  compLift isModCauchyQSeq (Mor.pair sSqrt2Q nonMonoMod) modSqrt2Valid

private def limModSqrt2 : Ob.top ⟶ ℝ_C := realCModRatLim ∘ pModSqrt2

private def distLeToInCenter {Γ : Ob} {θ : Pred Γ} (x : Γ ⟶ ℝ_C) (q eK δ : Γ ⟶ ℚₜ)
    (hDist : θ ⊢ₜ realCDistLe x (realCOfRat q) eK) (hLt : θ ⊢ₜ (eK <ᵣ δ)) :
    θ ⊢ₜ inCenter (cauchyToDedekind ∘ x) q δ :=
  let xd := cauchyToDedekind ∘ x
  let qLo := q -ᵣ eK
  let qHi := q +ᵣ eK
  let hLeHi : θ ⊢ₜ (xd ≤d realDOfRat qHi) :=
    iffValidBwd (cauchyToDedekindLeIff x (realCOfRat qHi))
      (predCong (realCLeCong (Protop.Proof.refl x) (realCOfRatAdd_cong q eK)) (andElim1Ctx hDist)) |> fun h =>
      predCong (realDLeCong (Protop.Proof.refl xd) (cauchyToDedekindOfRat qHi)) h
  let hLoLe : θ ⊢ₜ (realDOfRat qLo ≤d xd) :=
    iffValidBwd (cauchyToDedekindLeIff (realCOfRat qLo) x)
      (predCong (realCLeCong (realCOfRatSub_cong q eK) (Protop.Proof.refl x)) (andElim2Ctx hDist)) |> fun h =>
      predCong (realDLeCong (cauchyToDedekindOfRat qLo) (Protop.Proof.refl xd)) h
  let hLtLo : θ ⊢ₜ ((q -ᵣ δ) <ᵣ qLo) := ratAddLtMonoR q (iffValidFwd (ratNegLtIff eK δ) hLt)
  let hLtHi : θ ⊢ₜ (qHi <ᵣ (q +ᵣ δ)) := ratAddLtMonoR q hLt
  let hCutL : θ ⊢ₜ cutL xd (q -ᵣ δ) :=
    realDLeElim hLoLe (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDOfRatL_cong qLo (q -ᵣ δ))) hLtLo)
  let hCutU : θ ⊢ₜ cutU xd (q +ᵣ δ) :=
    realDLeElimU hLeHi (entailsCong (Protop.Proof.refl θ) (Protop.Proof.sym (realDOfRatU_cong qHi (q +ᵣ δ))) hLtHi)
  andIntro hCutL hCutU

private def limModSqrt2_eq_sqrt2C : limModSqrt2 ≅ sqrt2C := Protop.Proof.delayFalse (fun () =>
  let xd := cauchyToDedekind ∘ limModSqrt2
  let yd := cauchyToDedekind ∘ sqrt2C
  let Γ₁ := Ob.top ×ₜ ℚₜ
  let ε : Γ₁ ⟶ ℚₜ := Mor.snd
  let θ₁ : Pred Γ₁ := (tt (Γ := Ob.top) ∘ Mor.fst) ∧ₜ (ratZeroT <ᵣ ε)
  let g₁ : Γ₁ ⟶ Ob.top := Mor.fst
  let k : Γ₁ ⟶ Ob.nat := ratPow2InvWitness ε
  let p₁ : Γ₁ ⟶ ModCauchyQSeq := pModSqrt2 ∘ g₁
  let N₁ : Γ₁ ⟶ Ob.nat := modAt (modQMod ∘ p₁) (natSucT k)
  let eqPSeq : (modQSeq ∘ p₁) ≅ (cauchyInc ∘ (sqrt2Seq ∘ g₁)) :=
    Protop.Proof.sym (Protop.Proof.ass modQSeq pModSqrt2 g₁) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.fst (compInc isModCauchyQSeq) pModSqrt2 ⟫
      Proof.compCongR Mor.fst (compLiftComm isModCauchyQSeq (Mor.pair sSqrt2Q nonMonoMod) modSqrt2Valid) ⟫
      Protop.Proof.pair1 sSqrt2Q nonMonoMod) g₁ ⟫
    Protop.Proof.ass cauchyInc sqrt2Seq g₁
  let eqPMod : (modQMod ∘ p₁) ≅ (nonMonoMod ∘ g₁) :=
    Protop.Proof.sym (Protop.Proof.ass modQMod pModSqrt2 g₁) ⟫
    Proof.compCongL (Protop.Proof.ass Mor.snd (compInc isModCauchyQSeq) pModSqrt2 ⟫
      Proof.compCongR Mor.snd (compLiftComm isModCauchyQSeq (Mor.pair sSqrt2Q nonMonoMod) modSqrt2Valid) ⟫
      Protop.Proof.pair2 sSqrt2Q nonMonoMod) g₁
  let q : Γ₁ ⟶ ℚₜ := cauchyAt (sqrt2Seq ∘ g₁) N₁
  let eqQ : seqAt (modQSeq ∘ p₁) N₁ ≅ q := seqAtCong eqPSeq (Protop.Proof.refl N₁)
  let hLimDist : θ₁ ⊢ₜ realCDistLe (limModSqrt2 ∘ g₁) (realCOfRat q) (ratPow2InvT k) :=
    predCong (realCDistLeCong (Protop.Proof.sym (Protop.Proof.ass realCModRatLim pModSqrt2 g₁))
      (Proof.compCongR realCOfRatMor eqQ) (Protop.Proof.refl _))
      (realCModRatLimDyadicSpec p₁ k N₁ (natLeRefl θ₁ N₁))
  let s₂ := sqrt2Seq ∘ g₁
  let hSqrUp := cauchyAtRadiusUpper θ₁ s₂ N₁
  let hSqrLo := cauchyAtRadiusLower θ₁ s₂ N₁
  let eqSqrtG : (realCProj ∘ s₂) ≅ (sqrt2C ∘ g₁) := Protop.Proof.sym (Protop.Proof.ass realCProj sqrt2Seq g₁)
  let hSqrDistN : θ₁ ⊢ₜ realCDistLe (sqrt2C ∘ g₁) (realCOfRat q) (ratPow2InvT N₁) :=
    andIntro
      (predCong (realCLeCong eqSqrtG (Protop.Proof.sym (realCOfRatAdd_cong q (ratPow2InvT N₁)))) hSqrUp)
      (predCong (realCLeCong (Protop.Proof.sym (realCOfRatSub_cong q (ratPow2InvT N₁))) eqSqrtG) hSqrLo)
  let eqModEval : N₁ ≅ natMaxT (natSucT (natSucT (natSucT k))) (natNumT 4 -ₙ natSucT k) :=
    modAtCong eqPMod (Protop.Proof.refl (natSucT k)) ⟫
    Protop.Proof.betaExp (natMaxT (natSucT (natSucT Mor.snd)) (natNumT 4 -ₙ Mor.snd)) g₁ (natSucT k) ⟫
    natMaxSubst (Mor.pair g₁ (natSucT k)) _ _ ⟫
    natMaxCong
      (Protop.Proof.ass Mor.suc (natSucT Mor.snd) (Mor.pair g₁ (natSucT k)) ⟫
       Proof.compCongR Mor.suc (Protop.Proof.ass Mor.suc Mor.snd (Mor.pair g₁ (natSucT k)) ⟫ Proof.compCongR Mor.suc (Protop.Proof.pair2 g₁ (natSucT k))))
      (binComp monus (Mor.pair g₁ (natSucT k)) _ _ ⟫ binCong monus (natNumSubst 4 (Mor.pair g₁ (natSucT k))) (Protop.Proof.pair2 g₁ (natSucT k)))
  let hKLeN : θ₁ ⊢ₜ (k ≤ₙ N₁) :=
    natLeTrans (natLeSelfSuc θ₁ k)
      (natLeTrans (natLeSelfSuc θ₁ (natSucT k))
        (natLeTrans (natLeSelfSuc θ₁ (natSucT (natSucT k)))
          (predCong (natLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqModEval))
            (natLeMaxL θ₁ (natSucT (natSucT (natSucT k))) (natNumT 4 -ₙ natSucT k)))))
  let hSqrDist : θ₁ ⊢ₜ realCDistLe (sqrt2C ∘ g₁) (realCOfRat q) (ratPow2InvT k) :=
    realCDistLeMono hSqrDistN (ratPow2InvAnti hKLeN)
  let hEpsPos : θ₁ ⊢ₜ (ratPow2InvT k <ᵣ ε) := ratPow2InvLt (andElim2 _ _)
  let hInL := distLeToInCenter (limModSqrt2 ∘ g₁) q (ratPow2InvT k) ε hLimDist hEpsPos
  let hInS := distLeToInCenter (sqrt2C ∘ g₁) q (ratPow2InvT k) ε hSqrDist hEpsPos
  let σ : Γ₁ ⟶ (Γ₁ ×ₜ ℚₜ) := Mor.pair Mor.id q
  let eqSub : ((inCenter ((xd ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst) ∧ₜ
                inCenter ((yd ∘ Mor.fst) ∘ Mor.fst) Mor.snd (Mor.snd ∘ Mor.fst)) ∘ σ) ≅
               (inCenter (cauchyToDedekind ∘ (limModSqrt2 ∘ g₁)) q ε ∧ₜ
                inCenter (cauchyToDedekind ∘ (sqrt2C ∘ g₁)) q ε) :=
    andSubst σ _ _ ⟫ andCong
      (inCenterSubst σ _ _ _ ⟫ inCenterCong
        (Protop.Proof.ass (xd ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (xd ∘ Mor.fst) (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId _ ⟫
         Protop.Proof.ass cauchyToDedekind limModSqrt2 Mor.fst)
        (Protop.Proof.pair2 Mor.id q)
        (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId ε))
      (inCenterSubst σ _ _ _ ⟫ inCenterCong
        (Protop.Proof.ass (yd ∘ Mor.fst) Mor.fst σ ⟫ Proof.compCongR (yd ∘ Mor.fst) (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId _ ⟫
         Protop.Proof.ass cauchyToDedekind sqrt2C Mor.fst)
        (Protop.Proof.pair2 Mor.id q)
        (Protop.Proof.ass Mor.snd Mor.fst σ ⟫ Proof.compCongR Mor.snd (Protop.Proof.pair1 Mor.id q) ⟫ Protop.Proof.rightId ε))
  let hApprox := existsIntroCtx q (entailsCong (Protop.Proof.refl θ₁) (Protop.Proof.sym eqSub) (andIntro hInL hInS))
  proofOfEq (validOfTtEntails (realCEqOfDedekind (realDEqOfApprox hApprox))))
  (by dsimp only [proofOfEq, validOfTtEntails]; exact proofOfEq_extEq (X := ℝ_C) _ rfl)

private def roundLimModSqrt2Sq : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundNearInt (limModSqrt2 *c limModSqrt2)
    (nearNatExTop (limModSqrt2 *c limModSqrt2) (natNumT 2)
      (nearNatOfEq (limModSqrt2 *c limModSqrt2) (natNumT 2)
        (binCong realCMul limModSqrt2_eq_sqrt2C limModSqrt2_eq_sqrt2C ⟫ sqrt2C_sq)))

theorem modLimCEK_isPure :
    limModSqrt2.isPure = Bool.true ∧ roundLimModSqrt2Sq.isPure = Bool.true := by
  have ⟨_, _, _, _⟩ := modCauchyQDefs_isPure
  have _ := nonMonoMod_isPure; have _ := realCModRatLim_isPure
  have _ := @modCauchyQIntro_isPure; have _ := @realCModRatLimDyadicSpec_isPure
  have _ := @natMaxT_isPure; have ⟨_, _⟩ := @natMaxOrder_isPure
  have ⟨_, _⟩ := @natMaxHelpers_isPure; have ⟨_, _⟩ := @modAtHelpers_isPure
  have _ := @natLeSelfSuc_isPure; have _ := @natLeTrans_isPure; have _ := @natLeRefl_isPure
  have _ := @cauchyModulus_isPure; have _ := @cauchyAtRadiusUpper_isPure; have _ := @cauchyAtRadiusLower_isPure
  have _ := @ratPow2InvHalf_cong_isPure; have _ := @ratPow2InvAnti_isPure; have _ := @ratPow2InvLt_isPure
  have _ := @ratPow2InvWitness_isPure; have _ := @ratPow2InvWitnessSubst_isPure
  have _ := @ratAddLeMono_isPure; have _ := @ratAddLtMonoR_isPure; have _ := @ratNegLtIff_isPure
  have _ := @realCOfRatAdd_cong_isPure; have _ := @realCOfRatSub_cong_isPure
  have _ := @cauchyToDedekindLeIff_isPure; have _ := @cauchyToDedekindOfRat_isPure
  have _ := @realDLeElim_isPure; have _ := @realDLeElimU_isPure; have _ := @realDOfRatL_cong_isPure; have _ := @realDOfRatU_cong_isPure
  have _ := @inCenter_isPure; have _ := @inCenterSubst_isPure; have _ := @inCenterCong_isPure
  have _ := @realDEqOfApprox_isPure; have _ := @realCEqOfDedekind_isPure; have _ := @realCDistMono_isPure
  have _ := @iffValidFwd_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure
  have _ := @proofOfEq_isPure; have _ := @validOfTtEntails_isPure
  have _ := @nearNatOfEq_isPure; have _ := @nearNatExTop_isPure; have _ := @roundNearInt_isPure
  have _ := sqrt2C_isPure; have _ := sqrt2C_sq_isPure; have _ := sqrt2Seq_isPure; have _ := cauchyInc_isPure; have _ := cauchySeq_isPure
  have _ := realCProj_isPure; have _ := cauchyToDedekind_isPure; have _ := realCMul_isPure; have _ := realCOfRatMor_isPure
  have _ := realDOfRatMor_isPure; have _ := realDLeOp_isPure; have _ := ratPow2Inv_isPure; have _ := ratAdd_isPure; have _ := ratNeg_isPure
  have _ := ratZeroUniv_isPure; have _ := ratLtOp_isPure; have _ := realCLeOp_isPure
  exact ⟨by prove_pure, by prove_pure⟩

-- ============================================================
-- 3. Boundary & Square-Root Edge Regression Probes
-- ============================================================

private def zeroAsRat {Γ : Ob} : realCZeroT (Γ := Γ) ≅ realCOfRat ratZeroT :=
  Protop.Proof.ass realCOfRatMor ratZeroUniv (Mor.bang Γ)

private def oneAsRat {Γ : Ob} : realCOneT (Γ := Γ) ≅ realCOfRat ratOneT :=
  Protop.Proof.ass realCOfRatMor ratOneUniv (Mor.bang Γ)

private def zeroAsNat {Γ : Ob} : realCZeroT (Γ := Γ) ≅ realCOfNat natZeroT :=
  zeroAsRat ⟫ Proof.compCongR realCOfRatMor ratZero_eq_ratOfNatZero ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor natZeroT)

private def oneAsNat {Γ : Ob} : realCOneT (Γ := Γ) ≅ realCOfNat (natNumT 1) :=
  oneAsRat ⟫ Proof.compCongR realCOfRatMor ratOne_eq_ratOfNatOne ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 1))

private def roundEq (x : Ob.top ⟶ ℝ_C) (n : Nat)
    (h : x ≅ realCOfNat (natNumT n)) : Ob.top ⟶ Ob.nat :=
  roundNearInt x (nearNatExTop x (natNumT n) (nearNatOfEq x (natNumT n) h))

private def sqrtZeroRounded : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  roundEq (realCSqrtT realCZeroT) 0
    (proofOfEq (validOfTtEntails (realCSqrtZeroOfNonpos (realCLeRefl tt realCZeroT))) ⟫ zeroAsNat)

private def sqrtNegativeRounded : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  let q := ratNegT (ratOneT (Γ := Ob.top))
  let x := realCOfRat q
  let hQ : tt ⊢ₜ (q ≤ᵣ ratZeroT) :=
    predCong (ratLeCong (Protop.Proof.refl q) ratNegZero_cong)
      (iffValidFwd (ratNegLeIff ratZeroT ratOneT) (ratLeOfLt (ratZeroLtOne tt)))
  let hX : tt ⊢ₜ (x ≤c realCZeroT) :=
    predCong (realCLeCong (Protop.Proof.refl x) (Protop.Proof.sym zeroAsRat))
      (iffValidBwd (realCOfRatLeIff q ratZeroT) hQ)
  roundEq (realCSqrtT x) 0
    (proofOfEq (validOfTtEntails (realCSqrtZeroOfNonpos hX)) ⟫ zeroAsNat)

private def positiveUnit (k : Nat) :
    Valid (realCOfRat (ratPow2InvT (Γ := Ob.top) (natNumT k)) #c realCZeroT) :=
  validOfTtEntails (orIntro2Ctx
    (predCong (realCLtCong (Protop.Proof.sym zeroAsRat) (Protop.Proof.refl _))
      (iffValidBwd (realCOfRatLtIff ratZeroT (ratPow2InvT (natNumT k)))
        (ratPow2InvPos tt (natNumT k)))))

private def negativeUnit (k : Nat) :
    Valid (realCOfRat (ratNegT (ratPow2InvT (Γ := Ob.top) (natNumT k))) #c realCZeroT) :=
  let q := ratPow2InvT (Γ := Ob.top) (natNumT k)
  let hQ : tt ⊢ₜ (ratNegT q <ᵣ ratZeroT) :=
    predCong (ratLtCong (Protop.Proof.refl _) ratNegZero_cong)
      (iffValidFwd (ratNegLtIff ratZeroT q) (ratPow2InvPos tt (natNumT k)))
  validOfTtEntails (orIntro1Ctx
    (predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym zeroAsRat))
      (iffValidBwd (realCOfRatLtIff (ratNegT q) ratZeroT) hQ)))

private def invPositiveRounded (k : Nat) : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  let x := realCOfRat (ratPow2InvT (Γ := Ob.top) (natNumT k))
  roundEq (x *c realCInvT x (positiveUnit k)) 1
    (proofOfEq (validOfTtEntails (realCMulInvR tt x (positiveUnit k))) ⟫ oneAsNat)

private def invNegativeRounded (k : Nat) : Ob.top ⟶ Ob.nat := Mor.delay fun () =>
  let x := realCOfRat (ratNegT (ratPow2InvT (Γ := Ob.top) (natNumT k)))
  roundEq (x *c realCInvT x (negativeUnit k)) 1
    (proofOfEq (validOfTtEntails (realCMulInvR tt x (negativeUnit k))) ⟫ oneAsNat)

private def rootNumerator (num denExp k : Nat) (negative : Bool := false) : Ob.top ⟶ Ob.nat :=
  let q₀ := ratOfNat (Γ := Ob.top) (natNumT num) *ᵣ ratPow2InvT (natNumT denExp)
  let q := if negative then ratNegT q₀ else q₀
  ratFloorNatT (ratSqrtApprox q (natNumT k) *ᵣ ratOfNat (natPow2T (natNumT k)))

private def sqrtSeqNumerator (num denExp n : Nat) (negative : Bool := false) : Ob.top ⟶ Ob.nat :=
  let q₀ := ratOfNat (Γ := Ob.top) (natNumT num) *ᵣ ratPow2InvT (natNumT denExp)
  let q := if negative then ratNegT q₀ else q₀
  let s := realCOfRatSeqMor ∘ q
  ratFloorNatT (realCSqrtTerm s (natNumT n) *ᵣ ratOfNat (natPow2T (natNumT (n + 1))))

private def constantMod : Ob.top ⟶ NatMod := Mor.curry (natNumT 7)
private def decreasingMod : Ob.top ⟶ NatMod := Mor.curry (natNumT 9 -ₙ Mor.snd)
private def identityMod : Ob.top ⟶ NatMod := Mor.curry Mor.snd

-- Zero is in the square-law domain and no positivity/apartness premise is needed.
example : (tt (Γ := Ob.top)) ⊢ₜ
    ((realCSqrtT realCZeroT *c realCSqrtT realCZeroT) =ₜ realCZeroT) :=
  realCSqrtSq (realCLeRefl tt realCZeroT)
example : (tt (Γ := Ob.top)) ⊢ₜ
    ((realDSqrtT realDZeroT *d realDSqrtT realDZeroT) =ₜ realDZeroT) :=
  realDSqrtSq (realDLeRefl tt realDZeroT)
example : ratSqrtApproxMor.isPure = true := ratSqrtApproxMor_isPure
example : realCSqrtTermMor.isPure = true := realCSqrtTermMor_isPure

-- ============================================================
-- 4. Bounded CEK Execution Assertions
-- ============================================================

#eval (do
  let runCases (fuel : Nat) (cases : List (String × (Ob.top ⟶ Ob.nat) × Nat)) : IO Unit := do
    for (label, point, expected) in cases do
      match evalNatWithSteps fuel point with
      | .ok (actual, steps) =>
        if actual != expected then
          throw <| IO.userError s!"FAIL: {label}: got {actual}, expected {expected} ({steps} steps)"
        IO.println s!"PASS: {label}: {actual} ({steps} steps)"
      | .error err =>
        throw <| IO.userError s!"VM ERROR: {label}: {err}"
  runCases 4000000
    [ ("nonMonoMod(1) drops to 3", nonMonoModAt1, 3)
    , ("modMonotone(nonMonoMod)(1) lifts to 4", monModAt1, 4)
    , ("modMonotone(nonMonoMod)(3) = 5", monModAt3, 5)
    , ("roundNearInt (2 * (1/sqrt2C)^2) = 1", roundInvSqrt2SqX2, 1)
    , ("roundNearInt (6 * (1/(3/2))) = 4", roundInvThreeHalvesX6, 4)
    , ("roundNearInt (limModSqrt2^2) = 2", roundLimModSqrt2Sq, 2)
    ]
  runCases 12000000
    [ ("sqrt(0) total quotient path", sqrtZeroRounded, 0)
    , ("sqrt(-1) total quotient path", sqrtNegativeRounded, 0)
    , ("positive reciprocal 1/16 multiplied back", invPositiveRounded 4, 1)
    , ("negative reciprocal -1/16 multiplied back", invNegativeRounded 4, 1)
    , ("positive reciprocal 1/1024 multiplied back", invPositiveRounded 10, 1)
    , ("negative reciprocal -1/1024 multiplied back", invNegativeRounded 10, 1)
    , ("sqrt approx zero k=0", rootNumerator 0 0 0, 0)
    , ("sqrt approx negative k=4", rootNumerator 7 0 4 true, 0)
    , ("sqrt approx 1/64 k=2 below grid", rootNumerator 1 6 2, 0)
    , ("sqrt approx 1/64 k=3 exact grid", rootNumerator 1 6 3, 1)
    , ("sqrt approx 63/16 k=2 below square boundary", rootNumerator 63 4 2, 7)
    , ("sqrt approx 4 k=2 square boundary", rootNumerator 4 0 2, 8)
    , ("sqrt approx 65/16 k=2 above square boundary", rootNumerator 65 4 2, 8)
    , ("sqrt approx 2 k=6 irrational", rootNumerator 2 0 6, 90)
    , ("sqrt Cauchy term zero n=3", sqrtSeqNumerator 0 0 3, 0)
    , ("sqrt Cauchy term negative n=3", sqrtSeqNumerator 1 0 3 true, 0)
    , ("sqrt Cauchy term 2 n=5", sqrtSeqNumerator 2 0 5, 90)
    , ("prefix max constant index zero", modAt (modMonotone ∘ constantMod) natZeroT, 7)
    , ("prefix max constant index four", modAt (modMonotone ∘ constantMod) (natNumT 4), 7)
    , ("prefix max decreasing index four", modAt (modMonotone ∘ decreasingMod) (natNumT 4), 9)
    , ("prefix max increasing index four", modAt (modMonotone ∘ identityMod) (natNumT 4), 4)
    ]
  IO.println "Real algebra & boundary probes: 27 passed."
  : IO Unit)
