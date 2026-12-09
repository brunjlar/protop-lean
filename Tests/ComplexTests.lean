import Protop.Analysis.ComplexFTASolver
import Protop.Analysis.ComplexFTAFairSolver
import Protop.VM.Compile

set_option relaxedAutoImplicit false

open Protop Protop.Internal Protop.Analysis Protop.VM

-- ============================================================
-- 1. Pure Track A2 API & Purity Checks (Compile-Time)
-- ============================================================

-- RealSqrt.lean
example : realDSqrt.isPure = true := realDSqrt_isPure
example : realCSqrt.isPure = true := realCSqrt_isPure
example : (realDSqrt : ℝ_D ⟶ ℝ_D).isPure = true := realDSqrt_isPure
example : (realCSqrt : ℝ_C ⟶ ℝ_C).isPure = true := realCSqrt_isPure
example {Γ : Ob} (x : Γ ⟶ ℝ_C) (hx : x.isPure = true) :
    (cauchyToDedekindSqrt x).isPure = true :=
  cauchyToDedekindSqrt_isPure hx
example : realCSqrtTwo_eq_sqrt2C.isPure = true := realCSqrtTwo_eq_sqrt2C_isPure
example : realDSqrtLaws_isPure = realDSqrtLaws_isPure := rfl
example : realCSqrtLaws_isPure = realCSqrtLaws_isPure := rfl

-- Complex.lean
example : complexRingOps.isPure = true := complexRingOps_isPure
example : complexAbsMor.isPure = true := complexAbsMor_isPure
example : complexInv.isPure = true := complexInv_isPure
example : complexInvSpec.isPure = true := complexInvSpec_isPure
example : Valid ((complexUnitInc *ℂ complexInv) =ₜ complexOneT) := complexInvSpec
example : complexSlitSqrt.isPure = true := complexSlitSqrt_isPure
example : complexSlitSqrtSpec.isPure = true := complexSlitSqrtSpec_isPure
example : Valid ((complexSlitSqrt *ℂ complexSlitSqrt) =ₜ complexSlitInc) := complexSlitSqrtSpec

example {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ complexZeroT)) (hh : h.isPure = true) :
    (complexSqrtExistsOfApart h).isPure = true :=
  complexSqrtExistsOfApart_isPure hh

example {Γ : Ob} {θ : Pred Γ} {z : Γ ⟶ ℂ} {ε : Γ ⟶ ℝ_C}
    (hε : θ ⊢ₜ (realCZeroT <c ε)) (hz : z.isPure = true) (hhε : hε.isPure = true) :
    (complexSqrtApprox (z := z) hε).isPure = true :=
  complexSqrtApprox_isPure hz hhε

example {Γ : Ob} {b c : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))}
    (hb : b.isPure = true) (hc : c.isPure = true) (hh : h.isPure = true) :
    (complexQuadSlitRoot b c h).isPure = true :=
  complexQuadSlitRoot_isPure hb hc hh

example {Γ : Ob} (θ : Pred Γ) {b c : Γ ⟶ ℂ}
    {h : Valid (realCZeroT <c (complexAbs (complexQuadDisc b c) +c complexRe (complexQuadDisc b c)))}
    (hθ : θ.isPure = true) (hb : b.isPure = true) (hc : c.isPure = true) (hh : h.isPure = true) :
    (complexQuadSlitRootSpec θ b c h).isPure = true :=
  complexQuadSlitRootSpec_isPure hθ hb hc hh

example {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT))
    (hb : b.isPure = true) (hc : c.isPure = true) (hh : h.isPure = true) :
    (complexQuadExistsOfApart h).isPure = true :=
  complexQuadExistsOfApart_isPure hb hc hh

-- ComplexFTA.lean
example {Γ : Ob} {a : Γ ⟶ Ob.nat} (ha : a.isPure = true) :
    (rootOfUnityPow2 a).isPure = true :=
  rootOfUnityPow2_isPure ha

example {Γ : Ob} {m : Γ ⟶ Ob.nat} {z : Γ ⟶ ComplexSlit}
    (hm : m.isPure = true) (hz : z.isPure = true) :
    (complexSlitPow2Root m z).isPure = true :=
  complexSlitPow2Root_isPure hm hz

example {Γ : Ob} {θ : Pred Γ} (m : Γ ⟶ Ob.nat) {z : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (z #ℂ complexZeroT)) (hm : m.isPure = true) (hh : h.isPure = true) :
    (complexPow2RootExistsOfApart m h).isPure = true :=
  complexPow2RootExistsOfApart_isPure hm hh

example {Γ : Ob} {θ : Pred Γ} {k : Γ ⟶ Ob.nat} {w : Γ ⟶ ℂ}
    (hk : θ ⊢ₜ (natZeroT <ₙ k)) (hw : θ ⊢ₜ (w #ℂ complexZeroT))
    (hhk : hk.isPure = true) (hhw : hw.isPure = true) :
    (complexUnitDir hk hw).isPure = true :=
  complexUnitDir_isPure hhk hhw

example : polyEvalMor.isPure = true := polyEvalMor_isPure

example {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r z : Γ ⟶ ℂ)
    (hd : d.isPure = true) (hc : c.isPure = true) (hr : r.isPure = true) (hz : z.isPure = true) :
    (polyDivLinearSpec d c r z).isPure = true :=
  polyDivLinearSpec_isPure hd hc hr hz

example {Γ : Ob} {θ : Pred Γ} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (r z : Γ ⟶ ℂ)
    (hRoot : θ ⊢ₜ (polyEval (natSucT d) c r =ₜ complexZeroT))
    (hd : d.isPure = true) (hc : c.isPure = true) (hr : r.isPure = true)
    (hz : z.isPure = true) (hhR : hRoot.isPure = true) :
    (polyRootFactor d c r z hRoot).isPure = true :=
  polyRootFactor_isPure hd hc hr hz hhR

example {Γ : Ob} {θ : Pred Γ} {b c : Γ ⟶ ℂ}
    (h : θ ⊢ₜ (complexQuadDisc b c #ℂ complexZeroT))
    (hb : b.isPure = true) (hc : c.isPure = true) (hh : h.isPure = true) :
    (complexQuadFactorOfApart h).isPure = true :=
  complexQuadFactorOfApart_isPure hb hc hh

example : polyShiftMor.isPure = true := polyShiftMor_isPure

example {Γ : Ob} (d : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z w : Γ ⟶ ℂ)
    (hd : d.isPure = true) (hc : c.isPure = true) (hz : z.isPure = true) (hw : w.isPure = true) :
    (polyShiftSpec d c z w).isPure = true :=
  polyShiftSpec_isPure hd hc hz hw

example {Γ : Ob} {θ : Pred Γ} (d' k' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq) (δ : Γ ⟶ ℂ) (B : Γ ⟶ ℝ_C)
    (hk : θ ⊢ₜ (k' ≤ₙ d')) (hB : θ ⊢ₜ (realCZeroT ≤c B))
    (hTerms : θ ⊢ₜ forallₜ (X := Ob.nat) (((Mor.snd ≤ₙ (d' ∘ Mor.fst)) ∧ₜ ¬ₜ (Mor.snd =ₜ (k' ∘ Mor.fst))) ⇒ₜ
      ((complexAbs (cAt (cShift (q ∘ Mor.fst)) Mor.snd) *c realCPow (complexAbs (δ ∘ Mor.fst)) (natSucT Mor.snd)) ≤c (B ∘ Mor.fst))))
    (hd' : d'.isPure = true) (hk' : k'.isPure = true) (hq : q.isPure = true) (hδ : δ.isPure = true) (hBP : B.isPure = true)
    (hhk : hk.isPure = true) (hhB : hB.isPure = true) (hhT : hTerms.isPure = true) :
    (polyAbsSkipBound d' k' q δ B hk hB hTerms).isPure = true :=
  polyAbsSkipBound_isPure hd' hk' hq hδ hBP hhk hhB hhT

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (q : Γ ⟶ ComplexSeq)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (cAt q natZeroT)))
    (hLead : θ ⊢ₜ (realCZeroT <c complexAbs (cAt (cShift q) d')))
    (hd : d'.isPure = true) (hq : q.isPure = true)
    (hh0 : h0.isPure = true) (hhL : hLead.isPure = true) :
    (polyScanKneser d' q h0 hLead).isPure = true :=
  polyScanKneser_isPure hd hq hh0 hhL

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (z : Γ ⟶ ℂ)
    (h0 : θ ⊢ₜ (realCZeroT <c complexAbs (polyEval (natSucT d') c z)))
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hd : d'.isPure = true) (hc : c.isPure = true) (hz : z.isPure = true)
    (hh0 : h0.isPure = true) (hhL : hLead.isPure = true) :
    (complexPolyDescent d' c z h0 hLead).isPure = true :=
  complexPolyDescent_isPure hd hc hz hh0 hhL

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hε : θ ⊢ₜ (realCZeroT <c ε)) (N : Γ ⟶ Ob.nat)
    (hd : d'.isPure = true) (hc : c.isPure = true) (he : ε.isPure = true)
    (hhL : hLead.isPure = true) (hhE : hε.isPure = true) (hN : N.isPure = true) :
    (complexPolyDescentIter d' c ε hLead hε N).isPure = true :=
  complexPolyDescentIter_isPure hd hc he hhL hhE hN

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hε : θ ⊢ₜ (realCZeroT <c ε))
    (hd : d'.isPure = true) (hc : c.isPure = true) (he : ε.isPure = true)
    (hhL : hLead.isPure = true) (hhE : hε.isPure = true) :
    (complexFTA_approx d' c ε hLead hε).isPure = true :=
  complexFTA_approx_isPure hd hc he hhL hhE

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq) (ε : Γ ⟶ ℝ_C)
    (hMonic : θ ⊢ₜ (cAt c (natSucT d') =ₜ complexOneT))
    (hε : θ ⊢ₜ (realCZeroT <c ε))
    (hd : d'.isPure = true) (hc : c.isPure = true) (he : ε.isPure = true)
    (hhM : hMonic.isPure = true) (hhE : hε.isPure = true) :
    (complexFTA_approx_monic d' c ε hMonic hε).isPure = true :=
  complexFTA_approx_monic_isPure hd hc he hhM hhE

example {Γ : Ob} {θ : Pred Γ} (d' : Γ ⟶ Ob.nat) (c : Γ ⟶ ComplexSeq)
    (hLead : θ ⊢ₜ (cAt c (natSucT d') #ℂ complexZeroT))
    (hd : d'.isPure = true) (hc : c.isPure = true) (hhL : hLead.isPure = true) :
    (complexFTA_inf_zero d' c hLead).isPure = true :=
  complexFTA_inf_zero_isPure hd hc hhL

-- ============================================================
-- 2. Bounded Pure CEK VM Execution Tests
-- ============================================================

private theorem validOfTt_andIntro_extEq {Γ : Ob} {φ ψ : Pred Γ} (h1 : tt ⊢ₜ φ) (h2 : tt ⊢ₜ ψ) :
    (validOfTt (andIntro h1 h2)).extEq = false := by
  dsimp only [validOfTt, andIntro, andIntroValid]
  exact Protop.Proof.trans_extEq_of_right _ _ rfl
    (Protop.Proof.trans_extEq_of_right _ _ rfl
      (Protop.Proof.trans_extEq_of_right _ _ rfl
        (Protop.Proof.trans_extEq_of_left _ _ rfl
          (Proof.compCongL_extEq _ _ rfl
            (validCong_extEq_of_h _ _
              (Protop.Proof.trans_extEq_of_right _ _ rfl
                (Protop.Proof.trans_extEq_of_right _ _ rfl
                  (Protop.Proof.trans_extEq_of_left _ _ rfl
                    (Proof.compCongL_extEq _ _ rfl (Protop.Proof.chiComm_extEq _))))))))))

private def nearNatOfEq (x : Ob.top ⟶ ℝ_C) (k : Nat) (h : Unit → Valid (x =ₜ realCOfNat (natNumT k))) :
    Valid (existsₜ (nearNat (x ∘ Mor.fst) Mor.snd)) :=
  let m := natNumT (Γ := Ob.top) k
  let hNN : Valid (nearNat x m) := Protop.Proof.delayFalse (fun () =>
    let y := realCOfNat m
    let q := ratPow2InvT (natNumT (Γ := Ob.top) 2)
    let hq : tt ⊢ₜ (realCZeroT ≤c realCOfRat q) :=
      realCLeOfLt (predCong (realCLtCong (Protop.Proof.sym realCZero_eq_ofRat) (Protop.Proof.refl _))
        (iffValidBwd (realCOfRatLtIff ratZeroT q) (ratPow2InvPos tt (natNumT 2))))
    let h1 : tt ⊢ₜ (y ≤c (y +c realCOfRat q)) :=
      predCong (realCLeCong (rAddZeroR_cong realCRingOps y) (Protop.Proof.refl _))
        (realCAddLeMono (realCLeRefl tt y) hq)
    let h2 : tt ⊢ₜ ((y -c realCOfRat q) ≤c y) :=
      predCong (realCLeCong (rAddZeroR_cong realCRingOps (y -c realCOfRat q))
        (realCPoly2 y (realCOfRat q) (.add (.sub (.atom 0) (.atom 1)) (.atom 1)) (.atom 0) rfl))
        (realCAddLeMono (realCLeRefl tt (y -c realCOfRat q)) hq)
    let eqXY : x ≅ y := proofOfEq (h ())
    validOfTt (andIntro
      (predCong (realCLeCong (Protop.Proof.sym eqXY) (Protop.Proof.refl _)) h1)
      (predCong (realCLeCong (Protop.Proof.refl _) (Protop.Proof.sym eqXY)) h2)))
    (validOfTt_andIntro_extEq _ _)
  let eqS := nearNatSubst (Mor.pair Mor.id m) (x ∘ Mor.fst) Mor.snd ⟫
    nearNatCong (Protop.Proof.ass x Mor.fst _ ⟫ Proof.compCongR x (Protop.Proof.pair1 _ _) ⟫ Protop.Proof.rightId x)
      (Protop.Proof.pair2 (Mor.id (X := Ob.top)) m)
  existsIntroValid m (validCong (Protop.Proof.sym eqS) hNN)

private def realCNonnegOfNat (k : Nat) : (tt (Γ := Ob.top)) ⊢ₜ (realCZeroT ≤c realCOfNat (natNumT k)) :=
  predCong (realCLeCong realCOfNatZero_cong (Protop.Proof.refl _))
    (iffValidBwd (realCOfNatLeIff natZeroT (natNumT k)) (natZeroLe tt (natNumT k)))

private def realCOfNatSqEq (a : Nat) :
    (realCOfNat (Γ := Ob.top) (natNumT a) *c realCOfNat (natNumT a)) ≅ realCOfNat (natNumT (a * a)) :=
  realCOfNatMul_cong (natNumT a) (natNumT a) ⟫ Proof.compCongR realCOfNatMor (natNumMul_cong a a)

private def cNumAdd (a b : Nat) :
    (complexNumT (Γ := Ob.top) a +ℂ complexNumT (Γ := Ob.top) b) ≅ complexNumT (Γ := Ob.top) (a + b) :=
  Protop.Proof.sym (complexOfRealAdd (realCOfNat (natNumT a)) (realCOfNat (natNumT b))) ⟫
  Proof.compCongR complexOfRealMor (realCOfNatAdd_cong (natNumT a) (natNumT b) ⟫
    Proof.compCongR realCOfNatMor (natNumAdd_cong a b))

private def cNumMul (a b : Nat) :
    (complexNumT (Γ := Ob.top) a *ℂ complexNumT (Γ := Ob.top) b) ≅ complexNumT (Γ := Ob.top) (a * b) :=
  Protop.Proof.sym (complexOfRealMul (realCOfNat (natNumT a)) (realCOfNat (natNumT b))) ⟫
  Proof.compCongR complexOfRealMor (realCOfNatMul_cong (natNumT a) (natNumT b) ⟫
    Proof.compCongR realCOfNatMor (natNumMul_cong a b))

private def reOfNumEq {x : Ob.top ⟶ ℂ} {k : Nat} (p : x ≅ complexNumT (Γ := Ob.top) k) :
    Valid (complexRe x =ₜ realCOfNat (natNumT k)) :=
  validOfTt (entailsOfValid tt (eqOfProof (complexReCong p ⟫ complexReOfReal (realCOfNat (natNumT k)))))

private def p123 : Ob.top ⟶ ComplexSeq :=
  cCons (complexNumT 1) (cCons (complexNumT 2) (cCons (complexNumT 3) cZeroT))

private theorem p123_isPure : p123.isPure = Bool.true := by
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  dsimp only [p123, complexNumT, cZeroT]; prove_pure

-- Test 1: realCSqrt 4 = 2
private def xSqrt4 : Ob.top ⟶ ℝ_C := realCSqrtT (realCOfNat (natNumT 4))

private theorem xSqrt4_isPure : xSqrt4.isPure = Bool.true := by
  have _ := realCSqrt_isPure; have _ := realCOfNatMor_isPure
  dsimp only [xSqrt4, realCSqrtT]; prove_pure

private def mkTest1 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xSqrt4 (nearNatOfEq xSqrt4 2 (fun () =>
    let x2 := realCOfNat (Γ := Ob.top) (natNumT 2)
    let hSq : tt ⊢ₜ ((x2 *c x2) =ₜ realCOfNat (natNumT 4)) :=
      entailsOfValid tt (eqOfProof (realCOfNatSqEq 2))
    validOfTt (eqSymm (realCSqrtUnique (realCNonnegOfNat 2) hSq))))

-- Test 2: complexAbs (3 + 4i) = 5
private def xAbs34 : Ob.top ⟶ ℝ_C :=
  complexAbs (complexMk (realCOfNat (natNumT 3)) (realCOfNat (natNumT 4)))

private theorem xAbs34_isPure : xAbs34.isPure = Bool.true := by
  have _ := complexAbsMor_isPure; have _ := realCOfNatMor_isPure
  dsimp only [xAbs34, complexAbs, complexMk]; prove_pure

private def mkTest2 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xAbs34 (nearNatOfEq xAbs34 5 (fun () =>
    let x3 := realCOfNat (Γ := Ob.top) (natNumT 3)
    let x4 := realCOfNat (Γ := Ob.top) (natNumT 4)
    let x5 := realCOfNat (Γ := Ob.top) (natNumT 5)
    let z := complexMk x3 x4
    let eqN : complexNormSq z ≅ realCOfNat (natNumT 25) :=
      complexNormSqDef_cong z ⟫
      binCong realCAdd (binCong realCMul (complexReMk x3 x4) (complexReMk x3 x4) ⟫ realCOfNatSqEq 3)
                       (binCong realCMul (complexImMk x3 x4) (complexImMk x3 x4) ⟫ realCOfNatSqEq 4) ⟫
      realCOfNatAdd_cong (natNumT 9) (natNumT 16) ⟫ Proof.compCongR realCOfNatMor (natNumAdd_cong 9 16)
    let hSq : tt ⊢ₜ ((x5 *c x5) =ₜ complexNormSq z) :=
      entailsOfValid tt (eqOfProof (realCOfNatSqEq 5 ⟫ Protop.Proof.sym eqN))
    validOfTt (eqTrans (entailsOfValid tt (eqOfProof (complexAbsDef_cong z)))
      (eqSymm (realCSqrtUnique (realCNonnegOfNat 5) hSq)))))

-- Test 3: polyEval (1 + 2z + 3z²) at z = 2 = 17
private def xPolyEval : Ob.top ⟶ ℝ_C :=
  complexRe (polyEval (natNumT 2) p123 (complexNumT 2))

private theorem xPolyEval_isPure : xPolyEval.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := polyEvalMor_isPure; have _ := p123_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  dsimp only [xPolyEval, complexRe, polyEval, complexNumT]; prove_pure

private def mkTest3 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xPolyEval (nearNatOfEq xPolyEval 17 (fun () =>
    let eqP2 := polyEvalCong (natNumSucc_cong 1) (Protop.Proof.refl p123) (Protop.Proof.refl _) ⟫
      polyEvalCons (natNumT 1) (complexNumT 1) (cCons (complexNumT 2) (cCons (complexNumT 3) cZeroT)) (complexNumT 2)
    let eqP1 := polyEvalCong (natNumSucc_cong 0) (Protop.Proof.refl _) (Protop.Proof.refl _) ⟫
      polyEvalCons natZeroT (complexNumT 2) (cCons (complexNumT 3) cZeroT) (complexNumT 2)
    let eqP0 := polyEvalZero (cCons (complexNumT 3) cZeroT) (complexNumT 2) ⟫ cAtConsZero (complexNumT 3) cZeroT
    let eqFull := eqP2 ⟫ binCong complexAdd (Protop.Proof.refl _)
        (binCong complexMul (Protop.Proof.refl _) (eqP1 ⟫ binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _) eqP0))) ⟫
      binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _) (binCong complexAdd (Protop.Proof.refl _) (cNumMul 2 3) ⟫ cNumAdd 2 6)) ⟫
      binCong complexAdd (Protop.Proof.refl _) (cNumMul 2 8) ⟫ cNumAdd 1 16
    reOfNumEq eqFull))

-- Test 4: cAt (polyShift 2 (1 + 2z + 3z²) 1) 0 = 6
private def xPolyShift : Ob.top ⟶ ℝ_C :=
  complexRe (cAt (polyShift (natNumT 2) p123 (complexNumT 1)) natZeroT)

private theorem xPolyShift_isPure : xPolyShift.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := polyShiftMor_isPure; have _ := p123_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have _ := complexSeqOb_isPure
  dsimp only [xPolyShift, complexRe, cAt, polyShift, complexNumT, natZeroT]; prove_pure

private def mkTest4 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xPolyShift (nearNatOfEq xPolyShift 6 (fun () =>
    let eqP2 := polyEvalCong (natNumSucc_cong 1) (Protop.Proof.refl p123) (Protop.Proof.refl _) ⟫
      polyEvalCons (natNumT 1) (complexNumT 1) (cCons (complexNumT 2) (cCons (complexNumT 3) cZeroT)) (complexNumT 1)
    let eqP1 := polyEvalCong (natNumSucc_cong 0) (Protop.Proof.refl _) (Protop.Proof.refl _) ⟫
      polyEvalCons natZeroT (complexNumT 2) (cCons (complexNumT 3) cZeroT) (complexNumT 1)
    let eqP0 := polyEvalZero (cCons (complexNumT 3) cZeroT) (complexNumT 1) ⟫ cAtConsZero (complexNumT 3) cZeroT
    let eqFull := polyShiftZeroAt (natNumT 2) p123 (complexNumT 1) ⟫
      eqP2 ⟫ binCong complexAdd (Protop.Proof.refl _)
        (binCong complexMul (Protop.Proof.refl _) (eqP1 ⟫ binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _) eqP0))) ⟫
      binCong complexAdd (Protop.Proof.refl _) (binCong complexMul (Protop.Proof.refl _) (binCong complexAdd (Protop.Proof.refl _) (cNumMul 1 3) ⟫ cNumAdd 2 3)) ⟫
      binCong complexAdd (Protop.Proof.refl _) (cNumMul 1 5) ⟫ cNumAdd 1 5
    reOfNumEq eqFull))

-- Test 5: polyEval ((z - 2)(z - 3) / (z - 2)) at z = 5 = 2
private def qDiv3 : Ob.top ⟶ ComplexSeq :=
  cCons (complexNumT 6) (cCons (complexNegT (complexNumT 5)) (cCons (complexNumT 1) cZeroT))

private theorem qDiv3_isPure : qDiv3.isPure = Bool.true := by
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := cConsMor_isPure; have _ := cZeroMor_isPure
  dsimp only [qDiv3, complexNumT, cZeroT]; prove_pure

private def xPolyDiv : Ob.top ⟶ ℝ_C :=
  complexRe (polyEval (natNumT 1) (polyDivLinear (natNumT 1) qDiv3 (complexNumT 2)) (complexNumT 5))

private theorem xPolyDiv_isPure : xPolyDiv.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := polyEvalMor_isPure; have _ := qDiv3_isPure
  have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure; have _ := realCOfNatMor_isPure
  have h2 : (complexNumT (Γ := Ob.top) 2).isPure = Bool.true := by
    dsimp only [complexNumT, complexOfNat, complexOfReal]; prove_pure
  have _ := polyDivLinear_isPure (natNumT_isPure 1 Ob.top_isPure) qDiv3_isPure h2
  dsimp only [xPolyDiv, complexRe, polyEval, complexNumT]; prove_pure

private def mkTest5 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xPolyDiv (nearNatOfEq xPolyDiv 2 (fun () =>
    let qTail := cCons (complexNegT (complexNumT 5)) (cCons (complexNumT 1) cZeroT)
    let eqSh1 : cShift qDiv3 ≅ qTail := cShiftCons (complexNumT 6) qTail
    let eqSh2 : cShift qTail ≅ cCons (complexNumT 1) cZeroT := cShiftCons (complexNegT (complexNumT 5)) (cCons (complexNumT 1) cZeroT)
    let eqB0 : polyEval (natSucT natZeroT) (cShift qDiv3) (complexNumT 2) ≅ (complexNegT (complexNumT 5) +ℂ complexNumT 2) :=
      polyEvalCong (Protop.Proof.refl _) eqSh1 (Protop.Proof.refl _) ⟫
      polyEvalCons natZeroT (complexNegT (complexNumT 5)) (cCons (complexNumT 1) cZeroT) (complexNumT 2) ⟫
      binCong complexAdd (Protop.Proof.refl _)
        (binCong complexMul (Protop.Proof.refl _) (polyEvalZero (cCons (complexNumT 1) cZeroT) (complexNumT 2) ⟫ cAtConsZero (complexNumT 1) cZeroT) ⟫
         cNumMul 2 1)
    let eqDiv : polyDivLinear (natNumT 1) qDiv3 (complexNumT 2) ≅
        cCons (complexNegT (complexNumT 5) +ℂ complexNumT 2) (cCons (complexNumT 1) cZeroT) :=
      polyDivLinearCong (natNumSucc_cong 0) (Protop.Proof.refl qDiv3) (Protop.Proof.refl _) ⟫
      polyDivLinearSuc natZeroT qDiv3 (complexNumT 2) ⟫
      cConsCong eqB0 (polyDivLinearZero (cShift qDiv3) (complexNumT 2) ⟫ cShiftCong eqSh1 ⟫ eqSh2)
    let eqVal : polyEval (natNumT 1) (polyDivLinear (natNumT 1) qDiv3 (complexNumT 2)) (complexNumT 5) ≅
        ((complexNegT (complexNumT 5) +ℂ complexNumT 2) +ℂ complexNumT 5) :=
      polyEvalCong (natNumSucc_cong 0) eqDiv (Protop.Proof.refl _) ⟫
      polyEvalCons natZeroT (complexNegT (complexNumT 5) +ℂ complexNumT 2) (cCons (complexNumT 1) cZeroT) (complexNumT 5) ⟫
      binCong complexAdd (Protop.Proof.refl _)
        (binCong complexMul (Protop.Proof.refl _) (polyEvalZero (cCons (complexNumT 1) cZeroT) (complexNumT 5) ⟫ cAtConsZero (complexNumT 1) cZeroT) ⟫
         cNumMul 5 1)
    let eqDone := complexPoly2 (complexNumT 5) (complexNumT 2) (.add (.add (.neg (.atom 0)) (.atom 1)) (.atom 0)) (.atom 1) rfl
    let eqX : xPolyDiv ≅ realCOfNat (natNumT 2) :=
      complexReCong (eqVal ⟫ eqDone) ⟫ complexReOfReal (realCOfNat (natNumT 2))
    validOfTt (entailsOfValid tt (eqOfProof eqX))))

-- Test 6: Im((rootOfUnityPow2 1) * (rootOfUnityPow2 1)) = 1
private def xRootSqIm : Ob.top ⟶ ℝ_C :=
  let z1 := rootOfUnityPow2 (natNumT (Γ := Ob.top) 1)
  complexIm (z1 *ℂ z1)

private theorem xRootSqIm_isPure : xRootSqIm.isPure = Bool.true := by
  have _ := complexOb_isPure; have ⟨_, _, _, _⟩ := complexOps_isPure
  have _ := rootOfUnityPow2_isPure (natNumT_isPure 1 Ob.top_isPure)
  dsimp only [xRootSqIm, complexIm]; prove_pure

private def mkTest6 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xRootSqIm (nearNatOfEq xRootSqIm 1 (fun () =>
    let eqW : (rootOfUnityPow2 (natNumT (Γ := Ob.top) 1) *ℂ rootOfUnityPow2 (natNumT (Γ := Ob.top) 1)) ≅ complexIT :=
      binCong complexMul (Proof.compCongR rootOfUnityPow2Mor (natNumSucc_cong 0))
                         (Proof.compCongR rootOfUnityPow2Mor (natNumSucc_cong 0)) ⟫
      rootOfUnityPow2Suc natZeroT ⟫ rootOfUnityPow2Zero
    let eqX : xRootSqIm ≅ realCOfNat (natNumT 1) :=
      complexImCong eqW ⟫ complexImI ⟫ Protop.Proof.sym realCOfNatOne_cong
    validOfTt (entailsOfValid tt (eqOfProof eqX))))

-- Test 7: Re(complexQuadSlitRoot 0 (-1)) = 1
private def bQuad : Ob.top ⟶ ℂ := complexZeroT
private def cQuad : Ob.top ⟶ ℂ := complexNegT complexOneT
private def x4Quad : Ob.top ⟶ ℝ_C := (realCOneT +c realCOneT) +c (realCOneT +c realCOneT)

private def eqDiscQuad : complexQuadDisc bQuad cQuad ≅ complexOfReal x4Quad :=
  binCong complexAdd (binCong complexMul complexZero_eq_ofReal complexZero_eq_ofReal ⟫ Protop.Proof.sym (complexOfRealMul _ _))
    (Proof.compCongR complexNeg (binCong complexAdd
      (binCong complexAdd (Proof.compCongR complexNeg complexOne_eq_ofReal ⟫ Protop.Proof.sym (complexOfRealNeg _))
                          (Proof.compCongR complexNeg complexOne_eq_ofReal ⟫ Protop.Proof.sym (complexOfRealNeg _)) ⟫ Protop.Proof.sym (complexOfRealAdd _ _))
      (binCong complexAdd (Proof.compCongR complexNeg complexOne_eq_ofReal ⟫ Protop.Proof.sym (complexOfRealNeg _))
                          (Proof.compCongR complexNeg complexOne_eq_ofReal ⟫ Protop.Proof.sym (complexOfRealNeg _)) ⟫ Protop.Proof.sym (complexOfRealAdd _ _)) ⟫
      Protop.Proof.sym (complexOfRealAdd _ _)) ⟫ Protop.Proof.sym (complexOfRealNeg _)) ⟫
  Protop.Proof.sym (complexOfRealAdd _ _) ⟫ Proof.compCongR complexOfRealMor
    (realCPoly1 realCOneT (.sub (.mul .zero .zero) (.add (.add (.neg .one) (.neg .one)) (.add (.neg .one) (.neg .one))))
      (.add (.add .one .one) (.add .one .one)) rfl)

private def eq2Quad : (realCOneT (Γ := Ob.top) +c realCOneT) ≅ realCOfNat (natNumT 2) :=
  binCong realCAdd (Protop.Proof.sym realCOfNatOne_cong) (Protop.Proof.sym realCOfNatOne_cong) ⟫
  realCOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫
  Proof.compCongR realCOfNatMor (natNumAdd_cong 1 1)

private def eqX4QuadOfNat4 : x4Quad ≅ realCOfNat (natNumT 4) :=
  binCong realCAdd eq2Quad eq2Quad ⟫
  realCOfNatAdd_cong (natNumT 2) (natNumT 2) ⟫
  Proof.compCongR realCOfNatMor (natNumAdd_cong 2 2)

private def realCPosOfNatPos (k' : Nat) :
    (tt (Γ := Ob.top)) ⊢ₜ (realCZeroT <c realCOfNat (natNumT (k' + 1))) :=
  let hN : tt ⊢ₜ (natZeroT (Γ := Ob.top) <ₙ natNumT (k' + 1)) :=
    predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong k'))) (natZeroLtSuc tt (natNumT k'))
  let hR : tt ⊢ₜ (ratOfNat (natNumT (Γ := Ob.top) 0) <ᵣ ratOfNat (natNumT (k' + 1))) :=
    iffValidBwd (ratOfNatLtIff (natNumT 0) (natNumT (k' + 1))) hN
  predCong (realCLtCong
    (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 0)) ⟫ realCOfNatZero_cong)
    (Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT (k' + 1)))))
    (iffValidBwd (realCOfRatLtIff (ratOfNat (natNumT 0)) (ratOfNat (natNumT (k' + 1)))) hR)

private def hSlitQuad :
    Valid (realCZeroT <c (complexAbs (complexQuadDisc bQuad cQuad) +c complexRe (complexQuadDisc bQuad cQuad))) :=
  let eqRe4 : complexRe (complexQuadDisc bQuad cQuad) ≅ realCOfNat (natNumT 4) :=
    complexReCong eqDiscQuad ⟫ complexReOfReal x4Quad ⟫ eqX4QuadOfNat4
  let hRePos : Valid (realCZeroT <c complexRe (complexQuadDisc bQuad cQuad)) :=
    validOfTt (predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqRe4)) (realCPosOfNatPos 3))
  complexSlitOfRealPos (complexQuadDisc bQuad cQuad) hRePos

private theorem hSlitQuad_isPure : hSlitQuad.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := realCOb_isPure; have _ := realCAdd_isPure; have _ := realCMul_isPure
  have _ := realCNeg_isPure; have _ := realCZeroUniv_isPure; have _ := realCOneUniv_isPure; have _ := realCLtOp_isPure
  have _ := realCRingOps_isPure; have _ := realCOfNatMor_isPure; have _ := realCOfRatMor_isPure
  have ⟨_, _, _, _⟩ := complexOps_isPure; have ⟨_, _, _, _, _⟩ := complexConstEmbed_isPure
  have _ := @natZeroLtSuc_isPure; have _ := @ratOfNatLtIff_isPure; have _ := @realCOfRatLtIff_isPure
  have _ := @complexSlitOfRealPos_isPure; have _ := @iffValidBwd_isPure; have _ := @predCong_isPure; have _ := @validOfTt_isPure
  dsimp only [hSlitQuad, realCPosOfNatPos, complexRe, complexQuadDisc, bQuad, cQuad, x4Quad, eqDiscQuad, eqX4QuadOfNat4, eq2Quad]
  dsimp only [complexZeroT, complexOneT]
  prove_pure

private def xQuadRootRe : Ob.top ⟶ ℝ_C :=
  complexRe (complexQuadSlitRoot bQuad cQuad hSlitQuad)

private theorem xQuadRootRe_isPure : xQuadRootRe.isPure = Bool.true := by
  have _ := complexOb_isPure; have _ := complexConsts_isPure Ob.top_isPure
  have _ := complexOps_isPure.1
  have _ := complexQuadSlitRoot_isPure (complexConsts_isPure Ob.top_isPure).1
    (Mor.comp_isPure complexOps_isPure.1 (complexConsts_isPure Ob.top_isPure).2.1) hSlitQuad_isPure
  dsimp only [xQuadRootRe, complexRe, bQuad, cQuad]; prove_pure

private def myComplexReHalf {Γ : Ob} (z : Γ ⟶ ℂ) : complexRe (complexHalfT z) ≅ realCHalfT (complexRe z) :=
  Protop.Proof.sym (Protop.Proof.ass Mor.fst complexHalfMor z) ⟫
  Proof.compCongL (Protop.Proof.pair1 (realCHalfT Mor.fst) (realCHalfT Mor.snd)) z ⟫
  Protop.Proof.ass realCHalfMor Mor.fst z

private def myRealCHalfDouble {Γ : Ob} (x : Γ ⟶ ℝ_C) : realCHalfT (x +c x) ≅ x :=
  realCHalfCong (Protop.Proof.sym (complexReAdd (complexOfReal x) (complexOfReal x) ⟫ binCong realCAdd (complexReOfReal x) (complexReOfReal x))) ⟫
  Protop.Proof.sym (myComplexReHalf (complexOfReal x +ℂ complexOfReal x)) ⟫
  complexReCong (complexHalfDouble (complexOfReal x)) ⟫
  complexReOfReal x

private def mkTest7 (_ : Unit) : Ob.top ⟶ Ob.nat :=
  roundNearInt xQuadRootRe (nearNatOfEq xQuadRootRe 1 (fun () =>
    let disc := complexQuadDisc bQuad cQuad
    let s := complexSlitSqrtT disc hSlitQuad
    let h4Pos : tt ⊢ₜ (realCZeroT <c x4Quad) :=
      predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eqX4QuadOfNat4)) (realCPosOfNatPos 3)
    let h2Pos : tt ⊢ₜ (realCZeroT <c (realCOneT (Γ := Ob.top) +c realCOneT)) :=
      predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym eq2Quad)) (realCPosOfNatPos 1)
    let eqAbs4 : complexAbs disc ≅ x4Quad :=
      complexAbsCong eqDiscQuad ⟫ proofOfEq (validOfTt (complexAbsOfRealNonneg (realCLeOfLt h4Pos)))
    let eqRe4 : complexRe disc ≅ x4Quad := complexReCong eqDiscQuad ⟫ complexReOfReal x4Quad
    let eqHalf8 : realCHalfT (complexAbs disc +c complexRe disc) ≅ x4Quad :=
      realCHalfCong (binCong realCAdd eqAbs4 eqRe4) ⟫ myRealCHalfDouble x4Quad
    let eqSqrt4 : realCSqrtT x4Quad ≅ (realCOneT +c realCOneT) :=
      let x2 := realCOneT (Γ := Ob.top) +c realCOneT
      let hSq : tt ⊢ₜ ((x2 *c x2) =ₜ x4Quad) :=
        entailsOfValid tt (eqOfProof (realCPoly1 realCOneT (.mul (.add .one .one) (.add .one .one)) (.add (.add .one .one) (.add .one .one)) rfl))
      Protop.Proof.sym (proofOfEq (validOfTt (realCSqrtUnique (realCLeOfLt h2Pos) hSq)))
    let eqReS : complexRe s ≅ (realCOneT +c realCOneT) :=
      complexSlitSqrtRe disc hSlitQuad ⟫ Proof.compCongR realCSqrt eqHalf8 ⟫ eqSqrt4
    let eqReR : xQuadRootRe ≅ realCOneT :=
      myComplexReHalf (s -ℂ bQuad) ⟫
      realCHalfCong (complexReAdd s (complexNegT bQuad) ⟫ binCong realCAdd eqReS (complexReNeg bQuad ⟫ Proof.compCongR realCNeg complexReZero) ⟫
        realCPoly1 realCOneT (.add (.add .one .one) (.neg .zero)) (.add .one .one) rfl) ⟫
      myRealCHalfDouble realCOneT
    let eqX : xQuadRootRe ≅ realCOfNat (natNumT 1) := eqReR ⟫ Protop.Proof.sym realCOfNatOne_cong
    validOfTt (entailsOfValid tt (eqOfProof eqX))))

example :
    xSqrt4.isPure = true ∧ xAbs34.isPure = true ∧ xPolyEval.isPure = true ∧
    xPolyShift.isPure = true ∧ xPolyDiv.isPure = true ∧ xRootSqIm.isPure = true ∧
    xQuadRootRe.isPure = true :=
  ⟨ xSqrt4_isPure, xAbs34_isPure, xPolyEval_isPure
  , xPolyShift_isPure, xPolyDiv_isPure, xRootSqIm_isPure, xQuadRootRe_isPure ⟩

-- ============================================================
-- 3. Negative-Imaginary Slit Square Root & Certified FTA Solver
-- ============================================================

-- 3A. Negative-imaginary slit square root: slitSqrt(3 - 4i) = 2 - i
private def slit3_1 : Ob.top ⟶ ℝ_C := realCOneT
private def slit3_2 : Ob.top ⟶ ℝ_C := slit3_1 +c slit3_1
private def slit3_3 : Ob.top ⟶ ℝ_C := slit3_2 +c slit3_1
private def slit3_4 : Ob.top ⟶ ℝ_C := slit3_2 +c slit3_2
private def wSlit21 : Ob.top ⟶ ℂ := complexMk slit3_2 (realCNegT slit3_1)
private def zSlit34 : Ob.top ⟶ ℂ := complexMk slit3_3 (realCNegT slit3_4)

private def slitTwoPos : (tt (Γ := Ob.top)) ⊢ₜ (realCZeroT <c slit3_2) :=
  predCong (realCLtCong (rAddZeroL_cong realCRingOps realCZeroT) (Protop.Proof.refl _))
    (realCAddLtMono (realCZeroLtOne tt) (realCZeroLtOne tt))

private def slitThreePos : (tt (Γ := Ob.top)) ⊢ₜ (realCZeroT <c slit3_3) :=
  predCong (realCLtCong (rAddZeroL_cong realCRingOps realCZeroT) (Protop.Proof.refl _))
    (realCAddLtMono slitTwoPos (realCZeroLtOne tt))

private def hSlit34 : Valid (realCZeroT <c (complexAbs zSlit34 +c complexRe zSlit34)) :=
  complexSlitOfRealPos zSlit34 (validOfTt
    (predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexReMk slit3_3 (realCNegT slit3_4)))) slitThreePos))

private def sqrtSlit34 : Ob.top ⟶ ℂ := complexSlitSqrtT zSlit34 hSlit34

private def wSlit21Sq : (wSlit21 *ℂ wSlit21) ≅ zSlit34 :=
  complexProofOfReIm
    (complexReMul wSlit21 wSlit21 ⟫
      binCong realCAdd
        (binCong realCMul (complexReMk slit3_2 (realCNegT slit3_1)) (complexReMk slit3_2 (realCNegT slit3_1)))
        (Proof.compCongR realCNeg (binCong realCMul
          (complexImMk slit3_2 (realCNegT slit3_1)) (complexImMk slit3_2 (realCNegT slit3_1)))) ⟫
      realCPoly1 slit3_1
        (.sub (.mul (.add .one .one) (.add .one .one)) (.mul (.neg .one) (.neg .one)))
        (.add (.add .one .one) .one) rfl ⟫
      Protop.Proof.sym (complexReMk slit3_3 (realCNegT slit3_4)))
    (complexImMul wSlit21 wSlit21 ⟫
      binCong realCAdd
        (binCong realCMul (complexReMk slit3_2 (realCNegT slit3_1)) (complexImMk slit3_2 (realCNegT slit3_1)))
        (binCong realCMul (complexImMk slit3_2 (realCNegT slit3_1)) (complexReMk slit3_2 (realCNegT slit3_1))) ⟫
      realCPoly1 slit3_1
        (.add (.mul (.add .one .one) (.neg .one)) (.mul (.neg .one) (.add .one .one)))
        (.neg (.add (.add .one .one) (.add .one .one))) rfl ⟫
      Protop.Proof.sym (complexImMk slit3_3 (realCNegT slit3_4)))

private def sqrtSlit34Eq : sqrtSlit34 ≅ wSlit21 :=
  Protop.Proof.sym (proofOfEq (validOfTt (complexSlitSqrtUnique hSlit34
    (predCong (realCLtCong (Protop.Proof.refl _) (Protop.Proof.sym (complexReMk slit3_2 (realCNegT slit3_1)))) slitTwoPos)
    (entailsOfValid tt (eqOfProof wSlit21Sq)))))

private def slitTwoNat : slit3_2 ≅ realCOfNat (natNumT 2) :=
  binCong realCAdd (Protop.Proof.sym realCOfNatOne_cong) (Protop.Proof.sym realCOfNatOne_cong) ⟫
  binCong realCAdd (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 1))
    (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 1)) ⟫
  realCOfRatAdd_cong (ratOfNat (natNumT 1)) (ratOfNat (natNumT 1)) ⟫
  Proof.compCongR realCOfRatMor
    (ratOfNatAdd_cong (natNumT 1) (natNumT 1) ⟫ Proof.compCongR ratOfNatMor (natNumAdd_cong 1 1)) ⟫
  Protop.Proof.sym (Protop.Proof.ass realCOfRatMor ratOfNatMor (natNumT 2))

private def mkTestSlitRe (_ : Unit) : Ob.top ⟶ Ob.nat :=
  let reSqrt := complexRe sqrtSlit34
  roundNearInt reSqrt (nearNatOfEq reSqrt 2 (fun () =>
    eqOfProof (complexReCong sqrtSlit34Eq ⟫ complexReMk slit3_2 (realCNegT slit3_1) ⟫ slitTwoNat)))

private def mkTestSlitNegIm (_ : Unit) : Ob.top ⟶ Ob.nat :=
  let negImSqrt := realCNegT (complexIm sqrtSlit34)
  roundNearInt negImSqrt (nearNatOfEq negImSqrt 1 (fun () =>
    eqOfProof (Proof.compCongR realCNeg (complexImCong sqrtSlit34Eq ⟫ complexImMk slit3_2 (realCNegT slit3_1)) ⟫
      realCPoly1 slit3_1 (.neg (.neg .one)) .one rfl ⟫ Protop.Proof.sym realCOfNatOne_cong)))

-- Compile-time verification of `complexSlitSqrtSq` on `3 - 4i`
example : (tt (Γ := Ob.top)) ⊢ₜ ((sqrtSlit34 *ℂ sqrtSlit34) =ₜ zSlit34) :=
  complexSlitSqrtSq tt zSlit34 hSlit34

-- 3B. Certified dyadic solver `complexFTASolveDyadic` / `Rat` / `Cert`
private def intCSigned {Γ : Ob} (rxPos rxNeg ixPos ixNeg : Nat) : Γ ⟶ IntComplex :=
  intCMk
    (intPair (natNumT rxPos) (natNumT rxNeg))
    (intPair (natNumT ixPos) (natNumT ixNeg))

private theorem intCSigned_isPure {Γ : Ob} (rxPos rxNeg ixPos ixNeg : Nat) (hΓ : Γ.isPure = Bool.true) :
    (intCSigned (Γ := Γ) rxPos rxNeg ixPos ixNeg).isPure = Bool.true := by
  have _ := intOb_isPure; have _ := hΓ; prove_pure

private def packIntComplexMor : IntComplex ⟶ Ob.nat :=
  (((intPosGapT Mor.fst *ₙ natNumT 100 +ₙ intNegGapT Mor.fst) *ₙ natNumT 100 +ₙ
    intPosGapT Mor.snd) *ₙ natNumT 100 +ₙ intNegGapT Mor.snd)

private def packIntComplex (w : Ob.top ⟶ IntComplex) : Ob.top ⟶ Ob.nat :=
  packIntComplexMor ∘ w

private def encodePacked (rxPos rxNeg ixPos ixNeg : Nat) : Nat :=
  ((rxPos * 100 + rxNeg) * 100 + ixPos) * 100 + ixNeg

-- Polynomials
-- Deg 1: z - (3 + 4i) = -(3 + 4i) + z
private def cDeg1 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons (intCSigned 0 3 0 4) (icCons intCOneT icZeroT)

-- Deg 2: z^2 + 1
private def cDeg2 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons intCZeroT (icCons intCOneT icZeroT))

-- Deg 3: z^3 + 1
private def cDeg3 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons intCZeroT (icCons intCZeroT (icCons intCOneT icZeroT)))

private theorem cDeg3_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (cDeg3 (Γ := Γ)).isPure = Bool.true := by
  have ⟨_, hZero, hCons⟩ := icSeq_isPure
  have ⟨_, _, _, hIConst⟩ := intCTerms_isPure
  have ⟨_, _, _⟩ := hIConst hΓ
  have _ := intComplexOb_isPure
  dsimp only [cDeg3, icZeroT, icCons]; prove_pure

-- Deg 1 (half-integer root -1/2): 2z + 1
private def cLinHalf {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons (intCSigned 2 0 0 0) icZeroT)

-- Deg 4: z^4 + 1 (symmetric origin stagnation witness for axis-aligned descent)
private def cDeg4 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons intCZeroT (icCons intCZeroT (icCons intCZeroT (icCons intCOneT icZeroT))))

private theorem cDeg4_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (cDeg4 (Γ := Γ)).isPure = Bool.true := by
  have ⟨_, hZero, hCons⟩ := icSeq_isPure
  have ⟨_, _, _, hIConst⟩ := intCTerms_isPure
  have ⟨_, _, _⟩ := hIConst hΓ
  have _ := intComplexOb_isPure
  dsimp only [cDeg4, icZeroT, icCons]; prove_pure

-- Deg 8: z^8 + 1
private def cDeg8 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons intCZeroT (icCons intCZeroT (icCons intCZeroT
    (icCons intCZeroT (icCons intCZeroT (icCons intCZeroT (icCons intCZeroT (icCons intCOneT icZeroT))))))))

-- Executed `homPolyDescentStepMor` witness on `z^3 + 1` at `w0 = (4, 4)`, `S = 8`, `step0 = 4`
private def deg3Env : Ob.top ⟶ ((Ob.nat ×ₜ IntComplexSeq) ×ₜ (Ob.nat ×ₜ (Ob.nat ×ₜ Ob.nat))) :=
  Mor.pair (Mor.pair (natNumT 3) cDeg3) (Mor.pair (natPow2T (natNumT 3)) (Mor.pair (natNumT 1) (natNumT 16)))

private def deg3W0 : Ob.top ⟶ IntComplex := intCSigned 4 0 4 0
private def deg3Step1St : Ob.top ⟶ (IntComplex ×ₜ Ob.nat) :=
  homPolyDescentStepMor ∘ Mor.pair deg3Env (Mor.pair deg3W0 (natNumT 4))

private def deg3Step1W : Ob.top ⟶ Ob.nat := packIntComplex (Mor.fst ∘ deg3Step1St)
private def deg3L1Before : Ob.top ⟶ Ob.nat :=
  intCL1T (Mor.fst ∘ homPolyEval (natNumT 3) cDeg3 deg3W0 (natNumT 8))
private def deg3L1After : Ob.top ⟶ Ob.nat :=
  intCL1T (Mor.fst ∘ homPolyEval (natNumT 3) cDeg3 (Mor.fst ∘ deg3Step1St) (natNumT 8))

-- Full solver witnesses
private def deg1Dyadic : Ob.top ⟶ Ob.nat :=
  packIntComplex (complexFTASolveDyadic (natNumT 8) (natNumT 0) (natNumT 1) cDeg1 (intCSigned 0 0 0 0) (natNumT 4) (natNumT 1) (natNumT 16))
private def deg1Cert : Ob.top ⟶ Ob.nat :=
  complexFTASolveCert (natNumT 8) (natNumT 0) (natNumT 1) cDeg1 (intCSigned 0 0 0 0) (natNumT 4) (natNumT 1) (natNumT 16)

private def deg2Dyadic : Ob.top ⟶ Ob.nat :=
  packIntComplex (complexFTASolveDyadic (natNumT 8) (natNumT 3) (natNumT 2) cDeg2 (intCSigned 4 0 2 0) (natNumT 4) (natNumT 1) (natNumT 16))
private def deg2Cert : Ob.top ⟶ Ob.nat :=
  complexFTASolveCert (natNumT 8) (natNumT 3) (natNumT 2) cDeg2 (intCSigned 4 0 2 0) (natNumT 4) (natNumT 1) (natNumT 16)

private def deg3Dyadic : Ob.top ⟶ Ob.nat :=
  packIntComplex (complexFTASolveDyadic (natNumT 8) (natNumT 3) (natNumT 3) cDeg3 (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16))
private def deg3Cert : Ob.top ⟶ Ob.nat :=
  complexFTASolveCert (natNumT 8) (natNumT 3) (natNumT 3) cDeg3 (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)
private def deg3CertFuel0 : Ob.top ⟶ Ob.nat :=
  complexFTASolveCert (natNumT 0) (natNumT 3) (natNumT 3) cDeg3 (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)

-- Fair solver & local-descent stagnation witnesses
private def szudzikTestFst : Ob.top ⟶ Ob.nat :=
  Mor.fst ∘ szudzikUnpairT (szudzikPairT (natNumT 3) (natNumT 5))
private def szudzikTestSnd : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ szudzikUnpairT (szudzikPairT (natNumT 3) (natNumT 5))

private def deg4LocalStatus3 : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ complexFTASolveWithStatus (natNumT 16) (natNumT 3) (natNumT 4) cDeg4 (intCSigned 0 0 0 0) (natNumT 4) (natNumT 1) (natNumT 4)
private def deg4FairStatus : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ complexFTASolveFairWithStatus (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)
private def deg8FairStatus : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ complexFTASolveFairWithStatus (natNumT 64) (natNumT 8) cDeg8 (natNumT 1) (natNumT 4)
private def deg1FairCert : Ob.top ⟶ Ob.nat :=
  complexFTASolveFairCert (natNumT 64) (natNumT 1) cDeg1 (natNumT 1) (natNumT 16)
private def deg2FairCert : Ob.top ⟶ Ob.nat :=
  complexFTASolveFairCert (natNumT 64) (natNumT 2) cDeg2 (natNumT 1) (natNumT 16)
private def deg3FairCert : Ob.top ⟶ Ob.nat :=
  complexFTASolveFairCert (natNumT 64) (natNumT 3) cDeg3 (natNumT 1) (natNumT 16)
private def linHalfEnumCert : Ob.top ⟶ Ob.nat :=
  complexFTASolveEnumCert (natNumT 8) (natNumT 1) cLinHalf (natNumT 1) (natNumT 4)
private def linHalfEnumCert0 : Ob.top ⟶ Ob.nat :=
  complexFTASolveEnumCert (natNumT 0) (natNumT 1) cLinHalf (natNumT 1) (natNumT 4)

-- Forced-fallback regression (`p(z) = 512z + 1`, `eps = 1/4`, root at `(-1, 0)/512`)
private def cDeg1Fallback512 {Γ : Ob} : Γ ⟶ IntComplexSeq :=
  icCons intCOneT (icCons (intCSigned 512 0 0 0) icZeroT)
private def fallback512Encode : Ob.top ⟶ Ob.nat :=
  encodeDyadicT (natNumT 9) (intCSigned 0 1 0 0)
private def fallback512EnumPrec : Ob.top ⟶ Ob.nat :=
  Mor.fst ∘ enumDyadicT (natNumT 92)
private def fallback512EnumNegRe : Ob.top ⟶ Ob.nat :=
  intNegGapT (intCRe (Mor.snd ∘ enumDyadicT (natNumT 92)))
private def fallback512Status92 : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ complexFTASolveFairWithStatus (natNumT 92) (natNumT 1) cDeg1Fallback512 (natNumT 1) (natNumT 4)
private def fallback512Status93 : Ob.top ⟶ Ob.nat :=
  Mor.snd ∘ complexFTASolveFairWithStatus (natNumT 93) (natNumT 1) cDeg1Fallback512 (natNumT 1) (natNumT 4)

-- Compile-time soundness certificate & purity checks on `z^3 + 1`
section Deg3SoundCheck
private def deg3θ : Pred Ob.top :=
  complexFTASolveCert (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
    (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16) =ₜ natNumT 1

private theorem deg3θ_isPure : deg3θ.isPure = Bool.true := by
  have hΓ := Ob.top_isPure
  have _ := complexFTASolveCert_isPure
    (natNumT_isPure 8 hΓ) (natNumT_isPure 3 hΓ) (natNumT_isPure 3 hΓ)
    (cDeg3_isPure hΓ) (intCSigned_isPure 4 0 4 0 hΓ)
    (natNumT_isPure 4 hΓ) (natNumT_isPure 1 hΓ) (natNumT_isPure 16 hΓ)
  prove_pure

private def deg3DenPos : deg3θ ⊢ₜ (natZeroT <ₙ natNumT 16) :=
  predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 15)))
    (natZeroLtSuc deg3θ (natNumT 15))

private def deg3Sound :
    deg3θ ⊢ₜ (complexAbs (polyEval (natNumT 3) (complexSeqOfIntC cDeg3)
      (complexOfRatC (complexFTASolveRat (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
        (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16))))
      <c realCOfRat (ratPair (intOfNat (natNumT 1)) (natPredT (natNumT 16)))) :=
  complexFTASolveRat_sound (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
    (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)
    deg3DenPos (entailsRefl deg3θ)

example :
    (complexFTASolveRat (Γ := Ob.top) (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
      (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)).isPure = true ∧
    (complexFTASolveCert (Γ := Ob.top) (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
      (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)).isPure = true ∧
    deg3Sound.isPure = true := by
  have hΓ := Ob.top_isPure
  have h1 := natNumT_isPure 8 hΓ
  have h2 := natNumT_isPure 3 hΓ
  have h3 := natNumT_isPure 3 hΓ
  have h4 := cDeg3_isPure hΓ
  have h5 := intCSigned_isPure 4 0 4 0 hΓ
  have h6 := natNumT_isPure 4 hΓ
  have h7 := natNumT_isPure 1 hΓ
  have h8 := natNumT_isPure 16 hΓ
  have hDenPure : deg3DenPos.isPure = true := by
    have _ := deg3θ_isPure
    have _ := natNumSucc_cong_isPure 15 hΓ
    have _ := @natZeroLtSuc_isPure
    dsimp only [deg3DenPos]; prove_pure
  have hCertPure : (entailsRefl deg3θ).isPure = true :=
    entailsRefl_isPure deg3θ_isPure
  exact
    ⟨ complexFTASolveRat_isPure h1 h2 h3 h4 h5 h6 h7 h8
    , complexFTASolveCert_isPure h1 h2 h3 h4 h5 h6 h7 h8
    , complexFTASolveRat_sound_isPure h1 h2 h3 h4 h5 h6 h7 h8 hDenPure hCertPure ⟩
end Deg3SoundCheck

-- Compile-time checks for `complexFTASolveWithStatus_sound`, `complexFTASolveFair_sound`,
-- `complexFTASolveFairWithStatus_sound`, `complexFTASolveFair_complete`, and
-- `complexFTASolveFairWithStatus_complete` (plus their `_isPure` theorems).
section FairSolverChecks

private def deg3Statθ : Pred Ob.top :=
  (Mor.snd ∘ complexFTASolveWithStatus (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
    (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)) =ₜ natNumT 1

private theorem deg3Statθ_isPure : deg3Statθ.isPure = Bool.true := by
  have hΓ := Ob.top_isPure
  have _ := complexFTASolveWithStatus_isPure
    (natNumT_isPure 8 hΓ) (natNumT_isPure 3 hΓ) (natNumT_isPure 3 hΓ)
    (cDeg3_isPure hΓ) (intCSigned_isPure 4 0 4 0 hΓ)
    (natNumT_isPure 4 hΓ) (natNumT_isPure 1 hΓ) (natNumT_isPure 16 hΓ)
  have _ := ratComplexOb_isPure
  prove_pure

private def deg3StatDenPos : deg3Statθ ⊢ₜ (natZeroT <ₙ natNumT 16) :=
  predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 15)))
    (natZeroLtSuc deg3Statθ (natNumT 15))

private def deg3WithStatusSound :
    deg3Statθ ⊢ₜ (complexAbs (polyEval (natNumT 3) (complexSeqOfIntC cDeg3)
      (complexOfRatC (Mor.fst ∘ complexFTASolveWithStatus (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
        (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16))))
      <c realCOfRat (ratPair (intOfNat (natNumT 1)) (natPredT (natNumT 16)))) :=
  complexFTASolveWithStatus_sound (natNumT 8) (natNumT 3) (natNumT 3) cDeg3
    (intCSigned 4 0 4 0) (natNumT 4) (natNumT 1) (natNumT 16)
    deg3StatDenPos (entailsRefl deg3Statθ)

private def deg4Fairθ : Pred Ob.top :=
  complexFTASolveFairCert (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4) =ₜ natNumT 1

private theorem deg4Fairθ_isPure : deg4Fairθ.isPure = Bool.true := by
  have hΓ := Ob.top_isPure
  have _ := complexFTASolveFairCert_isPure
    (natNumT_isPure 64 hΓ) (natNumT_isPure 4 hΓ) (cDeg4_isPure hΓ)
    (natNumT_isPure 1 hΓ) (natNumT_isPure 4 hΓ)
  prove_pure

private def deg4DenPos (ψ : Pred Ob.top) : ψ ⊢ₜ (natZeroT <ₙ natNumT 4) :=
  predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 3)))
    (natZeroLtSuc ψ (natNumT 3))

private theorem deg4DenPos_isPure {ψ : Pred Ob.top} (hψ : ψ.isPure = Bool.true) :
    (deg4DenPos ψ).isPure = Bool.true := by
  have _ := hψ
  have _ := natNumSucc_cong_isPure 3 Ob.top_isPure
  have _ := @natZeroLtSuc_isPure
  dsimp only [deg4DenPos]; prove_pure

private def deg4FairSound :
    deg4Fairθ ⊢ₜ (complexAbs (polyEval (natNumT 4) (complexSeqOfIntC cDeg4)
      (complexOfRatC (complexFTASolveFair (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4))))
      <c realCOfRat (ratPair (intOfNat (natNumT 1)) (natPredT (natNumT 4)))) :=
  complexFTASolveFair_sound (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)
    (deg4DenPos deg4Fairθ) (entailsRefl deg4Fairθ)

private def deg4Statθ : Pred Ob.top :=
  (Mor.snd ∘ complexFTASolveFairWithStatus (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)) =ₜ natNumT 1

private theorem deg4Statθ_isPure : deg4Statθ.isPure = Bool.true := by
  have hΓ := Ob.top_isPure
  have _ := complexFTASolveFairWithStatus_isPure
    (natNumT_isPure 64 hΓ) (natNumT_isPure 4 hΓ) (cDeg4_isPure hΓ)
    (natNumT_isPure 1 hΓ) (natNumT_isPure 4 hΓ)
  have _ := ratComplexOb_isPure
  prove_pure

private def deg4FairWithStatusSound :
    deg4Statθ ⊢ₜ (complexAbs (polyEval (natNumT 4) (complexSeqOfIntC cDeg4)
      (complexOfRatC (Mor.fst ∘ complexFTASolveFairWithStatus (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4))))
      <c realCOfRat (ratPair (intOfNat (natNumT 1)) (natPredT (natNumT 4)))) :=
  complexFTASolveFairWithStatus_sound (natNumT 64) (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)
    (deg4DenPos deg4Statθ) (entailsRefl deg4Statθ)

private def complexIntCOne_cong {Γ : Ob} : complexOfIntC (intCOneT (Γ := Γ)) ≅ complexOneT :=
  complexProofOfReIm
    (complexReOfIntC intCOneT ⟫
     Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.pair1 _ _) ⟫
       Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intOneUniv (Mor.bang Γ))) ⟫
     Protop.Proof.sym realCOne_eq_ofRat ⟫ Protop.Proof.sym complexReOne)
    (complexImOfIntC intCOneT ⟫
     Proof.compCongR realCOfRatMor (Proof.compCongR ratOfIntMor (Protop.Proof.pair2 _ _) ⟫
       Protop.Proof.sym (Protop.Proof.ass ratOfIntMor intZeroUniv (Mor.bang Γ))) ⟫
     Protop.Proof.sym realCZero_eq_ofRat ⟫ Protop.Proof.sym complexImOne)

private theorem complexIntCOne_cong_isPure {Γ : Ob} (hΓ : Γ.isPure = Bool.true) :
    (complexIntCOne_cong (Γ := Γ)).isPure = Bool.true := by
  have _ := hΓ
  have ⟨_, _, _, hIConst⟩ := intCTerms_isPure; have ⟨_, _, _⟩ := hIConst hΓ
  have _ := complexOfIntCMor_isPure; have _ := realCOfRatMor_isPure; have _ := ratOfIntMor_isPure
  have _ := intOneUniv_isPure; have _ := intZeroUniv_isPure; have _ := ratOneUniv_isPure; have _ := ratZeroUniv_isPure
  have _ := realCOneUniv_isPure; have _ := realCZeroUniv_isPure; have ⟨_, hCO, _⟩ := complexConsts_isPure hΓ
  have _ := @realCOne_eq_ofRat_isPure; have _ := @realCZero_eq_ofRat_isPure
  dsimp only [complexIntCOne_cong, complexProofOfReIm]; prove_pure

private def deg4Lead :
    (tt (Γ := Ob.top)) ⊢ₜ (cAt (complexSeqOfIntC cDeg4) (natNumT 4) #ℂ complexZeroT) :=
  let ic4 := icAtCong (Protop.Proof.refl cDeg4) (natNumSucc_cong 3) ⟫
    icAtConsSuc intCOneT _ (natNumT 3) ⟫
    icAtCong (Protop.Proof.refl _) (natNumSucc_cong 2) ⟫
    icAtConsSuc intCZeroT _ (natNumT 2) ⟫
    icAtCong (Protop.Proof.refl _) (natNumSucc_cong 1) ⟫
    icAtConsSuc intCZeroT _ (natNumT 1) ⟫
    icAtCong (Protop.Proof.refl _) (natNumSucc_cong 0) ⟫
    icAtConsSuc intCZeroT _ natZeroT ⟫
    icAtConsZero intCOneT icZeroT
  let eqLead : cAt (complexSeqOfIntC cDeg4) (natNumT 4) ≅ complexOneT :=
    complexSeqOfIntCAt_cong cDeg4 (natNumT 4) ⟫ complexOfIntCCong ic4 ⟫ complexIntCOne_cong
  predCong (complexApartCong (Protop.Proof.sym eqLead) (Protop.Proof.refl _)) (complexOneApartZero tt)

private theorem deg4Lead_isPure : deg4Lead.isPure = Bool.true := by
  have hΓ := Ob.top_isPure
  have _ := cDeg4_isPure hΓ; have _ := complexSeqOfIntCMor_isPure; have _ := complexOfIntCMor_isPure
  have ⟨_, _, _, hIConst⟩ := intCTerms_isPure; have ⟨_, _, _⟩ := hIConst hΓ
  have ⟨_, hIZ, hIC⟩ := icSeq_isPure; have _ := hIZ; have _ := hIC
  have ⟨_, _, _⟩ := complexConsts_isPure hΓ
  have ⟨_, _, _, hCZ, hCS⟩ := icSeqLaws_isPure; have _ := @hCZ; have _ := @hCS
  have _ := natNumSucc_cong_isPure 3 hΓ; have _ := natNumSucc_cong_isPure 2 hΓ
  have _ := natNumSucc_cong_isPure 1 hΓ; have _ := natNumSucc_cong_isPure 0 hΓ
  have ⟨hICAt, _, _, _⟩ := complexSeqOfIntCLaws_isPure; have _ := @hICAt
  have _ := complexIntCOne_cong_isPure hΓ; have _ := @complexOneApartZero_isPure
  dsimp only [deg4Lead]; prove_pure

private def deg4NumPos : (tt (Γ := Ob.top)) ⊢ₜ (natZeroT <ₙ natNumT 1) :=
  predCong (natLtCong (Protop.Proof.refl _) (Protop.Proof.sym (natNumSucc_cong 0)))
    (natZeroLtSuc tt (natNumT 0))

private def deg4Complete :
    (tt (Γ := Ob.top)) ⊢ₜ existsₜ (X := Ob.nat)
      (complexFTASolveFairCert Mor.snd (natNumT 4 ∘ Mor.fst) (cDeg4 ∘ Mor.fst)
        (natNumT 1 ∘ Mor.fst) (natNumT 4 ∘ Mor.fst) =ₜ natNumT 1) :=
  complexFTASolveFair_complete (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)
    (deg4DenPos tt) deg4Lead deg4NumPos (deg4DenPos tt)

private def deg4StatComplete :
    (tt (Γ := Ob.top)) ⊢ₜ existsₜ (X := Ob.nat)
      ((Mor.snd ∘ complexFTASolveFairWithStatus Mor.snd (natNumT 4 ∘ Mor.fst) (cDeg4 ∘ Mor.fst)
        (natNumT 1 ∘ Mor.fst) (natNumT 4 ∘ Mor.fst)) =ₜ natNumT 1) :=
  complexFTASolveFairWithStatus_complete (natNumT 4) cDeg4 (natNumT 1) (natNumT 4)
    (deg4DenPos tt) deg4Lead deg4NumPos (deg4DenPos tt)

example :
    deg3WithStatusSound.isPure = true ∧
    deg4FairSound.isPure = true ∧
    deg4FairWithStatusSound.isPure = true ∧
    deg4Complete.isPure = true ∧
    deg4StatComplete.isPure = true := by
  have hΓ := Ob.top_isPure
  have h64 := natNumT_isPure 64 hΓ; have h8 := natNumT_isPure 8 hΓ
  have h4 := natNumT_isPure 4 hΓ; have h3 := natNumT_isPure 3 hΓ
  have h1 := natNumT_isPure 1 hΓ; have h16 := natNumT_isPure 16 hΓ
  have hc3 := cDeg3_isPure hΓ; have hc4 := cDeg4_isPure hΓ
  have hw0 := intCSigned_isPure 4 0 4 0 hΓ
  have hDeg3Den : deg3StatDenPos.isPure = true := by
    have _ := deg3Statθ_isPure; have _ := natNumSucc_cong_isPure 15 hΓ; have _ := @natZeroLtSuc_isPure
    dsimp only [deg3StatDenPos]; prove_pure
  have hDeg4DenF := deg4DenPos_isPure deg4Fairθ_isPure
  have hDeg4DenS := deg4DenPos_isPure deg4Statθ_isPure
  have hDeg4DenT := deg4DenPos_isPure (tt_isPure hΓ)
  have hDeg4Num : deg4NumPos.isPure = true := by
    have _ := natNumSucc_cong_isPure 0 hΓ
    have _ := @natZeroLtSuc_isPure
    dsimp only [deg4NumPos]; prove_pure
  exact
    ⟨ complexFTASolveWithStatus_sound_isPure h8 h3 h3 hc3 hw0 h4 h1 h16 hDeg3Den (entailsRefl_isPure deg3Statθ_isPure)
    , complexFTASolveFair_sound_isPure h64 h4 hc4 h1 h4 hDeg4DenF (entailsRefl_isPure deg4Fairθ_isPure)
    , complexFTASolveFairWithStatus_sound_isPure h64 h4 hc4 h1 h4 hDeg4DenS (entailsRefl_isPure deg4Statθ_isPure)
    , complexFTASolveFair_complete_isPure h4 hc4 h1 h4 hDeg4DenT deg4Lead_isPure hDeg4Num hDeg4DenT
    , complexFTASolveFairWithStatus_complete_isPure h4 hc4 h1 h4 hDeg4DenT deg4Lead_isPure hDeg4Num hDeg4DenT ⟩

end FairSolverChecks

private def checkVM (label : String) (fuel : Nat) (mkPt : Unit → (Ob.top ⟶ Ob.nat)) (expected : Nat) : IO Unit := do
  match evalNatWithSteps fuel (mkPt ()) with
  | .ok (actual, steps) =>
    if actual != expected then
      throw <| IO.userError s!"[FAIL] {label}: expected {expected}, got {actual} ({steps} CEK steps)"
    IO.println s!"[PASS] {label} = {actual} ({steps} CEK steps)"
  | .error err =>
    throw <| IO.userError s!"[FAIL] {label}: VM error ({err})"

#eval (do
  checkVM "realCSqrt 4" 2000000 mkTest1 2
  checkVM "complexAbs (3 + 4i)" 2000000 mkTest2 5
  checkVM "polyEval (1 + 2z + 3z²) at z = 2" 2000000 mkTest3 17
  checkVM "cAt (polyShift 2 (1 + 2z + 3z²) 1) 0" 2000000 mkTest4 6
  checkVM "polyEval ((z - 2)(z - 3)/(z - 2)) at z = 5" 2000000 mkTest5 2
  checkVM "Im((rootOfUnityPow2 1)^2)" 10000000 mkTest6 1
  checkVM "Re(complexQuadSlitRoot 0 (-1))" 15000000 mkTest7 1
  checkVM "Re(slitSqrt(3 - 4i))" 10000000 mkTestSlitRe 2
  checkVM "-Im(slitSqrt(3 - 4i))" 10000000 mkTestSlitNegIm 1
  checkVM "homPolyDescentStep(z^3 + 1, (4,4)) next w" 5000000 (fun () => deg3Step1W) (encodePacked 4 0 8 0)
  checkVM "homPolyDescentStep(z^3 + 1, (4,4)) L1 before" 5000000 (fun () => deg3L1Before) 512
  checkVM "homPolyDescentStep(z^3 + 1, (4,4)) L1 after (< 512)" 5000000 (fun () => deg3L1After) 320
  checkVM "complexFTASolveDyadic deg 1 (z - (3 + 4i))" 5000000 (fun () => deg1Dyadic) (encodePacked 3 0 4 0)
  checkVM "complexFTASolveCert deg 1 (z - (3 + 4i))" 5000000 (fun () => deg1Cert) 1
  checkVM "complexFTASolveDyadic deg 2 (z^2 + 1)" 5000000 (fun () => deg2Dyadic) (encodePacked 0 0 8 0)
  checkVM "complexFTASolveCert deg 2 (z^2 + 1)" 5000000 (fun () => deg2Cert) 1
  checkVM "complexFTASolveDyadic deg 3 (z^3 + 1)" 5000000 (fun () => deg3Dyadic) (encodePacked 4 0 7 0)
  checkVM "complexFTASolveCert deg 3 (z^3 + 1)" 5000000 (fun () => deg3Cert) 1
  checkVM "complexFTASolveCert deg 3 fuel=0 separation" 5000000 (fun () => deg3CertFuel0) 0
  checkVM "szudzikUnpair(szudzikPair 3 5).fst" 2000000 (fun () => szudzikTestFst) 3
  checkVM "szudzikUnpair(szudzikPair 3 5).snd" 2000000 (fun () => szudzikTestSnd) 5
  checkVM "complexFTASolveWithStatus z^4+1 from 0 (prec=3) stagnates (status=0)" 10000000 (fun () => deg4LocalStatus3) 0
  checkVM "complexFTASolveFairWithStatus z^4+1 certifies (status=1)" 15000000 (fun () => deg4FairStatus) 1
  checkVM "complexFTASolveFairWithStatus z^8+1 certifies (status=1)" 20000000 (fun () => deg8FairStatus) 1
  checkVM "complexFTASolveFairCert deg 1 (z - (3 + 4i))" 10000000 (fun () => deg1FairCert) 1
  checkVM "complexFTASolveFairCert deg 2 (z^2 + 1)" 10000000 (fun () => deg2FairCert) 1
  checkVM "complexFTASolveFairCert deg 3 (z^3 + 1)" 10000000 (fun () => deg3FairCert) 1
  checkVM "complexFTASolveEnumCert 2z+1 (budget=8) certifies (status=1)" 15000000 (fun () => linHalfEnumCert) 1
  checkVM "complexFTASolveEnumCert 2z+1 (budget=0) separation" 5000000 (fun () => linHalfEnumCert0) 0
  checkVM "fallback512 encode (prec=9, w=(-1,0))" 1000000 (fun () => fallback512Encode) 92
  checkVM "fallback512 enum index 92 precision" 1000000 (fun () => fallback512EnumPrec) 9
  checkVM "fallback512 enum index 92 negative real coord" 1000000 (fun () => fallback512EnumNegRe) 1
  checkVM "512z+1 hybrid forced fallback before witness (budget=92)" 40000000 (fun () => fallback512Status92) 0
  checkVM "512z+1 hybrid forced fallback reaches witness (budget=93)" 40000000 (fun () => fallback512Status93) 1
  IO.println "Track A2 complex, slit-sqrt, local & complete fair FTA solver tests passed."
  : IO Unit)
