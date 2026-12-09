import Protop

set_option relaxedAutoImplicit false

open Protop
open Protop.Canonicity
open Protop.Internal
open Protop.FreeTopos

-- ============================================================
-- 1. Shape Equations & Generic Point Equivalence
-- ============================================================

example : representation topPure = terminalPresentation :=
  representation_top

example : representation natPure = natPresentation :=
  representation_nat

example : representation omegaPure = omegaPresentation :=
  representation_omega

example : representation (expPure natPure natPure) = expPresentation natPure natPure :=
  representation_exp natPure natPure

private def fstNatProd : PureMor (prodPure natPure natPure).1 natPure.1 :=
  ⟨Mor.fst, Mor.fst_isPure Ob.nat_isPure Ob.nat_isPure⟩

private def sndNatProd : PureMor (prodPure natPure natPure).1 natPure.1 :=
  ⟨Mor.snd, Mor.snd_isPure Ob.nat_isPure Ob.nat_isPure⟩

example :
    representation (fibPure fstNatProd sndNatProd) =
      pullbackPresentation (pullback_of_rep_isPullback fstNatProd sndNatProd)
        (representation (prodPure natPure natPure))
        (representation (prodPure natPure natPure)) :=
  representation_fib fstNatProd sndNatProd

example (q : Quotient (representation topPure).setoid) :
    (pointRepresentationEquiv topPure).invFun ((pointRepresentationEquiv topPure).toFun q) = q :=
  (pointRepresentationEquiv topPure).left_inv q

example (p : Point natPure) :
    (pointRepresentationEquiv natPure).toFun ((pointRepresentationEquiv natPure).invFun p) = p :=
  (pointRepresentationEquiv natPure).right_inv p

example (q : Quotient (representation natPure).setoid) :
    (pointRepresentationEquiv natPure).invFun ((pointRepresentationEquiv natPure).toFun q) = q :=
  (pointRepresentationEquiv natPure).left_inv q

example (p : Point omegaPure) :
    (pointRepresentationEquiv omegaPure).toFun ((pointRepresentationEquiv omegaPure).invFun p) = p :=
  (pointRepresentationEquiv omegaPure).right_inv p

-- ============================================================
-- 2. Noncore Pure ℕ Point (`predViaOmega 41`)
-- ============================================================

private theorem sucMono_isPure : Protop.Examples.sucMono.isPure = true := by
  prove_pure

private theorem posProof_isPure (n : Nat) : (Protop.Examples.posProof n).isPure = true := by
  have _ := sucMono_isPure
  prove_pure

private theorem predViaOmega_isPure (n : Nat) :
    (Protop.Examples.predViaOmega n).isPure = true :=
  Mor.omegaOf_isPure Mor.suc_isPure sucMono_isPure (Mor.numeral_isPure (n + 1)) (posProof_isPure n)

example : isCoreReadbackMor (Protop.Examples.predViaOmega 41).raw = false :=
  rfl

private def pred41Pure : PureMor Ob.top Ob.nat :=
  ⟨Protop.Examples.predViaOmega 41, predViaOmega_isPure 41⟩

example :
    natPresentation.decode (41 : Nat) =
      Quotient.mk (pureMorSetoid Ob.top Ob.nat) pred41Pure :=
  natPresentation_decode_of_evalNat (pt := pred41Pure) Protop.Examples.eval_pred_omega

example :
    (pointRepresentationEquiv natPure).toFun
        (Quotient.mk (representation natPure).setoid (representation_nat.symm ▸ (41 : Nat))) =
      Quotient.mk (pureMorSetoid Ob.top Ob.nat) pred41Pure := by
  have hDec : natPresentation.decode (41 : Nat) =
      Quotient.mk (pureMorSetoid Ob.top Ob.nat) pred41Pure :=
    natPresentation_decode_of_evalNat (pt := pred41Pure) Protop.Examples.eval_pred_omega
  dsimp only [pointRepresentationEquiv, PointPresentation.equiv]
  rw [PointPresentation.toPoint_mk]
  simpa [representation_nat] using hDec

example :
    ∃ r : (representation natPure).Rep,
      (representation natPure).decode r =
        Quotient.mk (pureMorSetoid Ob.top Ob.nat) pred41Pure :=
  pointRepresentation_covers natPure pred41Pure

-- ============================================================
-- 3. Noncore Open Exponential Body (No Open Normalization)
-- ============================================================

private def openNoncoreEndo : Ob.nat ⟶ Ob.nat :=
  Mor.omegaOf Protop.Examples.sucMono Mor.suc (Proof.chiComm Protop.Examples.sucMono)

private theorem openNoncoreEndo_isPure : openNoncoreEndo.isPure = true := by
  have _ := sucMono_isPure
  prove_pure

private def openNoncorePure : PureMor natPure.1 natPure.1 :=
  ⟨openNoncoreEndo, openNoncoreEndo_isPure⟩

example : isCoreReadbackMor (expDecodeMor openNoncorePure).1.raw = false :=
  rfl

example :
    PureEq (expEncodeMor (expDecodeMor openNoncorePure)).1 openNoncorePure.1 :=
  exp_beta_pure openNoncorePure

example :
    PureEq (expDecodeMor (expEncodeMor (expDecodeMor openNoncorePure))).1
      (expDecodeMor openNoncorePure).1 :=
  exp_eta_pure (expDecodeMor openNoncorePure)

example :
    ∃ r : (representation (expPure natPure natPure)).Rep,
      (representation (expPure natPure natPure)).decode r =
        Quotient.mk (pureMorSetoid Ob.top (expPure natPure natPure).1)
          (expDecodeMor openNoncorePure) :=
  pointRepresentation_covers (expPure natPure natPure) (expDecodeMor openNoncorePure)

-- ============================================================
-- 4. Subterminal Representation & `Ω` Tests
-- ============================================================

private def subtermTop : SubterminalRep where
  obj := topPure
  mono := fun {Z} a b _ => by
    rcases terminal_isTerminal Z with ⟨_, ht⟩
    exact (ht a).trans (ht b).symm

private def subtermTrueFiber : SubterminalRep :=
  truthFiberRep ⟨Mor.true, Mor.true_isPure⟩

private def subtermFalseFiber : SubterminalRep :=
  truthFiberRep ⟨Protop.Internal.ff, Protop.Internal.ff_isPure Ob.top_isPure⟩

example : subtermTop.obj.1.raw ≠ subtermTrueFiber.obj.1.raw := by
  intro h
  cases h

private def topToTrueFiberPure :
    PureMor topPure.1 (truthFiberObj ⟨Mor.true, Mor.true_isPure⟩).1 :=
  ⟨Mor.fib Mor.true Mor.true Mor.id Mor.id (Proof.refl _),
    Mor.fib_isPure Mor.true_isPure Mor.true_isPure
      (Mor.id_isPure Ob.top_isPure) (Mor.id_isPure Ob.top_isPure)
      (Proof.refl_isPure (Mor.comp_isPure Mor.true_isPure (Mor.id_isPure Ob.top_isPure)))⟩

private theorem subtermTop_rel_trueFiber : SubterminalRel subtermTop subtermTrueFiber := by
  let hom : pureCat.Hom topPure (truthFiberObj ⟨Mor.true, Mor.true_isPure⟩) :=
    Quotient.mk (pureMorSetoid _ _) topToTrueFiberPure
  let inv : pureCat.Hom (truthFiberObj ⟨Mor.true, Mor.true_isPure⟩) topPure :=
    bangPure (truthFiberObj ⟨Mor.true, Mor.true_isPure⟩)
  let e : Iso (C := pureCat) subtermTop.obj subtermTrueFiber.obj :=
    { hom := hom
      inv := inv
      hom_inv := by
        rcases terminal_isTerminal topPure with ⟨_, ht⟩
        exact (ht _).trans (ht _).symm
      inv_hom :=
        (subterminal_iff_parallel_eq _).mp subtermTrueFiber.mono _ _ }
  refine ⟨e, ?_⟩
  rcases terminal_isTerminal topPure with ⟨_, ht⟩
  exact (ht _).trans (ht _).symm

example : omegaPresentation.decode subtermTop = omegaPresentation.decode subtermTrueFiber :=
  (omegaPresentation.decode_eq_iff subtermTop subtermTrueFiber).mpr subtermTop_rel_trueFiber

example :
    SubterminalRel subtermTop
      (truthFiberRep ⟨Mor.true, Mor.true_isPure⟩) := by
  refine truthFiber_subterminalChar_rel subtermTop ⟨Mor.true, Mor.true_isPure⟩ ?_
  calc
    Quotient.mk (pureMorSetoid Ob.top Ob.omega) ⟨Mor.true, Mor.true_isPure⟩
      = omegaPresentation.decode subtermTrueFiber := (subterminalChar_truthFiber ⟨Mor.true, Mor.true_isPure⟩).symm
    _ = omegaPresentation.decode subtermTop :=
        ((omegaPresentation.decode_eq_iff subtermTop subtermTrueFiber).mpr subtermTop_rel_trueFiber).symm

example : ¬ SubterminalRel subtermTrueFiber subtermFalseFiber := by
  intro hRel
  have hEq :
      omegaPresentation.decode subtermTrueFiber = omegaPresentation.decode subtermFalseFiber :=
    (omegaPresentation.decode_eq_iff subtermTrueFiber subtermFalseFiber).mpr hRel
  dsimp only [omegaPresentation, subtermTrueFiber, subtermFalseFiber] at hEq
  rw [subterminalChar_truthFiber, subterminalChar_truthFiber] at hEq
  rcases Quotient.exact hEq with ⟨pTF, _⟩
  have hValidFF : Valid (Protop.Internal.ff (Γ := Ob.top)) :=
    Proof.sym pTF ⟫ Proof.sym (Proof.rightId Mor.true) ⟫
      Proof.cong (Proof.refl Mor.true) (Proof.term (Mor.id (X := Ob.top)) (Mor.bang Ob.top))
  have hValidZeroOne : Valid ((Mor.numeral 0) =ₜ (Mor.numeral 1)) :=
    validOfEntails hValidFF (Protop.Internal.ffElim ((Mor.numeral 0) =ₜ (Mor.numeral 1)))
  exact Protop.Eff.consistent ⟨proofOfEq hValidZeroOne⟩

example : ¬ IsMono (C := pureCat) (bangPure natPure) :=
  natPure_not_subterminal

-- ============================================================
-- 5. Nested Pullback Containing Both an Exponential and `Ω`
-- ============================================================

private abbrev EndNatPure : PureOb := expPure natPure natPure

private def bangEndNat : PureMor EndNatPure.1 topPure.1 :=
  ⟨Mor.bang EndNatPure.1, Mor.bang_isPure EndNatPure.2⟩

private def bangOmega : PureMor omegaPure.1 topPure.1 :=
  ⟨Mor.bang omegaPure.1, Mor.bang_isPure omegaPure.2⟩

private abbrev ExpOmegaProdPure : PureOb :=
  fibPure (S := topPure) bangEndNat bangOmega

private def nestedEvalAtZeroMor : PureMor ExpOmegaProdPure.1 natPure.1 :=
  ⟨Mor.eval ∘ Mor.pair (Mor.pi1 bangEndNat.1 bangOmega.1) (Mor.zero ∘ Mor.bang ExpOmegaProdPure.1),
    Mor.comp_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure)
      (Mor.pair_isPure (Mor.pi1_isPure bangEndNat.2 bangOmega.2)
        (Mor.comp_isPure Mor.zero_isPure (Mor.bang_isPure ExpOmegaProdPure.2)))⟩

private def idNatPure : PureMor natPure.1 natPure.1 :=
  ⟨Mor.id, Mor.id_isPure Ob.nat_isPure⟩

private abbrev NestedPullbackPure : PureOb :=
  fibPure nestedEvalAtZeroMor idNatPure

private theorem nestedEvalAtZero_compat
    {u : PureMor natPure.1 natPure.1} (rΩ : SubterminalRep)
    {n : Nat}
    (hu : (u.1 ∘ Mor.zero) ≅ Mor.numeral n) (hup : hu.isPure = true) :
    let hpbProd := pullback_of_rep_isPullback bangEndNat bangOmega
    let PProd : PointPresentation ExpOmegaProdPure :=
      pullbackPresentation hpbProd (expPresentation natPure natPure) omegaPresentation
    let hCompat :
        pureCat.comp (Quotient.mk (pureMorSetoid EndNatPure.1 topPure.1) bangEndNat)
            ((expPresentation natPure natPure).decode u) =
          pureCat.comp (Quotient.mk (pureMorSetoid omegaPure.1 topPure.1) bangOmega)
            (omegaPresentation.decode rΩ) := by
      rcases terminal_isTerminal topPure with ⟨_, ht⟩
      exact (ht _).trans (ht _).symm
    let rProd : PProd.Rep := ⟨u, rΩ, hCompat⟩
    pureCat.comp (Quotient.mk (pureMorSetoid ExpOmegaProdPure.1 natPure.1) nestedEvalAtZeroMor)
        (PProd.decode rProd) =
      pureCat.comp (Quotient.mk (pureMorSetoid natPure.1 natPure.1) idNatPure)
        (natPresentation.decode n) := by
  intro hpbProd PProd hCompat rProd
  have hProj1 :
      pureCat.comp (pi1Pure bangEndNat bangOmega) (PProd.decode rProd) = expDecode u :=
    pullbackDecode_proj1 hpbProd (expPresentation natPure natPure) omegaPresentation rProd
  rcases Quotient.exists_rep (PProd.decode rProd) with ⟨pRaw, hpRaw⟩
  rw [← hpRaw] at hProj1 ⊢
  dsimp only [pi1Pure, expDecode, expDecodeMor, pureCat] at hProj1 ⊢
  rw [pureComp_mk] at hProj1
  rcases Quotient.exact hProj1 with ⟨p1Eq, hp1Eq⟩
  let uBody := u.1 ∘ Mor.snd (X := Ob.top) (Y := Ob.nat)
  let zeroT := Mor.zero
  let p1Id : (Mor.pi1 bangEndNat.1 bangOmega.1 ∘ pRaw.1) ≅ (Mor.curry uBody ∘ Mor.id) :=
    p1Eq ⟫ Proof.sym (Proof.rightId (Mor.curry uBody))
  have hp1Id : p1Id.isPure = true :=
    Proof.trans_isPure hp1Eq
      (Proof.sym_isPure (Proof.rightId_isPure (Mor.curry_isPure (Mor.comp_isPure u.2 (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure)))))
  let pBang : (Mor.bang ExpOmegaProdPure.1 ∘ pRaw.1) ≅ Mor.id (X := Ob.top) :=
    Proof.term _ _
  have hpBang : pBang.isPure = true :=
    Proof.term_isPure (Mor.comp_isPure (Mor.bang_isPure ExpOmegaProdPure.2) pRaw.2)
      (Mor.id_isPure Ob.top_isPure)
  let pZero : (zeroT ∘ (Mor.bang ExpOmegaProdPure.1 ∘ pRaw.1)) ≅ zeroT :=
    Internal.Proof.compCongR zeroT pBang ⟫ Proof.rightId zeroT
  have hpZero : pZero.isPure = true :=
    Proof.trans_isPure (Internal.Proof.compCongR_isPure Mor.zero_isPure hpBang)
      (Proof.rightId_isPure Mor.zero_isPure)
  let pPair :
      (Mor.pair (Mor.pi1 bangEndNat.1 bangOmega.1) (zeroT ∘ Mor.bang ExpOmegaProdPure.1) ∘ pRaw.1) ≅
        Mor.pair (Mor.curry uBody ∘ Mor.id) zeroT :=
    Proof.pairComp (Mor.pi1 bangEndNat.1 bangOmega.1) (zeroT ∘ Mor.bang ExpOmegaProdPure.1) pRaw.1 ⟫
    Proof.pairCong (Proof.refl _) (Proof.ass zeroT (Mor.bang ExpOmegaProdPure.1) pRaw.1) ⟫
    Proof.pairCong p1Id pZero
  have hpPair : pPair.isPure = true :=
    Proof.trans_isPure
      (Proof.pairComp_isPure (Mor.pi1_isPure bangEndNat.2 bangOmega.2)
        (Mor.comp_isPure Mor.zero_isPure (Mor.bang_isPure ExpOmegaProdPure.2)) pRaw.2)
      (Proof.trans_isPure
        (Proof.pairCong_isPure
          (Proof.refl_isPure (Mor.comp_isPure (Mor.pi1_isPure bangEndNat.2 bangOmega.2) pRaw.2))
          (Proof.ass_isPure Mor.zero_isPure (Mor.bang_isPure ExpOmegaProdPure.2) pRaw.2))
        (Proof.pairCong_isPure hp1Id hpZero))
  let pBeta :
      (Mor.eval ∘ Mor.pair (Mor.curry uBody ∘ Mor.id) zeroT) ≅
        (uBody ∘ Mor.pair (Mor.id (X := Ob.top)) zeroT) :=
    Proof.betaExp uBody (Mor.id (X := Ob.top)) zeroT
  have hpBeta : pBeta.isPure = true :=
    Proof.betaExp_isPure (Mor.comp_isPure u.2 (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure))
      (Mor.id_isPure Ob.top_isPure) Mor.zero_isPure
  let pSnd :
      (uBody ∘ Mor.pair (Mor.id (X := Ob.top)) zeroT) ≅ (u.1 ∘ zeroT) :=
    Proof.ass u.1 (Mor.snd (X := Ob.top) (Y := Ob.nat))
      (Mor.pair (Mor.id (X := Ob.top)) zeroT) ⟫
    Internal.Proof.compCongR u.1
      (Proof.pair2 (Mor.id (X := Ob.top)) zeroT)
  have hpSnd : pSnd.isPure = true :=
    Proof.trans_isPure
      (Proof.ass_isPure u.2 (Mor.snd_isPure Ob.top_isPure Ob.nat_isPure)
        (Mor.pair_isPure (Mor.id_isPure Ob.top_isPure) Mor.zero_isPure))
      (Internal.Proof.compCongR_isPure u.2
        (Proof.pair2_isPure (Mor.id_isPure Ob.top_isPure) Mor.zero_isPure))
  let pAll :
      (nestedEvalAtZeroMor.1 ∘ pRaw.1) ≅ (idNatPure.1 ∘ Mor.numeral n) :=
    Proof.ass Mor.eval _ pRaw.1 ⟫
    Internal.Proof.compCongR Mor.eval pPair ⟫
    pBeta ⟫
    pSnd ⟫
    hu ⟫
    Proof.sym (Proof.leftId (Mor.numeral n))
  have hpAll : pAll.isPure = true :=
    Proof.trans_isPure
      (Proof.ass_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure)
        (Mor.pair_isPure (Mor.pi1_isPure bangEndNat.2 bangOmega.2)
          (Mor.comp_isPure Mor.zero_isPure (Mor.bang_isPure ExpOmegaProdPure.2)))
        pRaw.2)
      (Proof.trans_isPure
        (Internal.Proof.compCongR_isPure (Mor.eval_isPure Ob.nat_isPure Ob.nat_isPure) hpPair)
        (Proof.trans_isPure hpBeta
          (Proof.trans_isPure hpSnd
            (Proof.trans_isPure hup
              (Proof.sym_isPure (Proof.leftId_isPure (Mor.numeral_isPure n)))))))
  dsimp only [natPresentation]
  change Quotient.mk (pureMorSetoid topPure.1 natPure.1) ⟨nestedEvalAtZeroMor.1 ∘ pRaw.1, _⟩ =
    pureComp (Quotient.mk (pureMorSetoid natPure.1 natPure.1) idNatPure)
      (Quotient.mk (pureMorSetoid topPure.1 natPure.1) ⟨Mor.numeral n, Mor.numeral_isPure n⟩)
  rw [pureComp_mk]
  exact Quotient.sound ⟨pAll, hpAll⟩

private theorem ExpOmegaProd_presentation_eq :
    representation ExpOmegaProdPure =
      pullbackPresentation (pullback_of_rep_isPullback bangEndNat bangOmega)
        (expPresentation natPure natPure) omegaPresentation := by
  rw [representation_fib bangEndNat bangOmega, representation_exp natPure natPure, representation_omega]

private noncomputable def nestedPullbackPresentation :
    PointPresentation NestedPullbackPure :=
  pullbackPresentation (pullback_of_rep_isPullback nestedEvalAtZeroMor idNatPure)
    (pullbackPresentation (pullback_of_rep_isPullback bangEndNat bangOmega)
      (expPresentation natPure natPure) omegaPresentation)
    natPresentation

example :
    representation NestedPullbackPure = nestedPullbackPresentation := by
  rw [representation_fib nestedEvalAtZeroMor idNatPure,
    ExpOmegaProd_presentation_eq, representation_nat]
  rfl

private def sucNatPure : PureMor Ob.nat Ob.nat := ⟨Mor.suc, Mor.suc_isPure⟩

private theorem prodCompatBang (u : PureMor Ob.nat Ob.nat) (rΩ : SubterminalRep) :
    pureCat.comp (Quotient.mk (pureMorSetoid EndNatPure.1 topPure.1) bangEndNat)
        ((expPresentation natPure natPure).decode u) =
      pureCat.comp (Quotient.mk (pureMorSetoid omegaPure.1 topPure.1) bangOmega)
        (omegaPresentation.decode rΩ) := by
  rcases terminal_isTerminal topPure with ⟨_, ht⟩
  exact (ht _).trans (ht _).symm

private theorem nestedSucTrue_compat1 :
    pureCat.comp (Quotient.mk (pureMorSetoid ExpOmegaProdPure.1 natPure.1) nestedEvalAtZeroMor)
        ((pullbackPresentation (pullback_of_rep_isPullback bangEndNat bangOmega)
          (expPresentation natPure natPure) omegaPresentation).decode
          ⟨sucNatPure, subtermTrueFiber, prodCompatBang sucNatPure subtermTrueFiber⟩) =
      pureCat.comp (Quotient.mk (pureMorSetoid natPure.1 natPure.1) idNatPure)
        (natPresentation.decode (1 : Nat)) :=
  nestedEvalAtZero_compat subtermTrueFiber (Proof.refl (Mor.suc ∘ Mor.zero))
    (Proof.refl_isPure (Mor.comp_isPure Mor.suc_isPure Mor.zero_isPure))

private theorem nestedSucTop_compat :
    pureCat.comp (Quotient.mk (pureMorSetoid ExpOmegaProdPure.1 natPure.1) nestedEvalAtZeroMor)
        ((pullbackPresentation (pullback_of_rep_isPullback bangEndNat bangOmega)
          (expPresentation natPure natPure) omegaPresentation).decode
          ⟨sucNatPure, subtermTop, prodCompatBang sucNatPure subtermTop⟩) =
      pureCat.comp (Quotient.mk (pureMorSetoid natPure.1 natPure.1) idNatPure)
        (natPresentation.decode (1 : Nat)) :=
  nestedEvalAtZero_compat subtermTop (Proof.refl (Mor.suc ∘ Mor.zero))
    (Proof.refl_isPure (Mor.comp_isPure Mor.suc_isPure Mor.zero_isPure))

private noncomputable def nestedRepSucTrue1 : nestedPullbackPresentation.Rep :=
  ⟨⟨sucNatPure, subtermTrueFiber, prodCompatBang sucNatPure subtermTrueFiber⟩, (1 : Nat), nestedSucTrue_compat1⟩

private noncomputable def nestedRepSucTrue2 : nestedPullbackPresentation.Rep :=
  ⟨⟨sucNatPure, subtermTrueFiber, Eq.mpr rfl (prodCompatBang sucNatPure subtermTrueFiber)⟩,
    (1 : Nat), Eq.mpr rfl nestedSucTrue_compat1⟩

private noncomputable def nestedRepSucTop : nestedPullbackPresentation.Rep :=
  ⟨⟨sucNatPure, subtermTop, prodCompatBang sucNatPure subtermTop⟩, (1 : Nat), nestedSucTop_compat⟩

-- Compatibility witness irrelevance in `nestedPullbackPresentation`:
example : nestedPullbackPresentation.setoid.r nestedRepSucTrue1 nestedRepSucTrue2 :=
  ⟨⟨pureEq_refl _ sucNatPure.2, SubterminalRep.setoid.iseqv.refl subtermTrueFiber⟩, rfl⟩

example :
    Quotient.mk nestedPullbackPresentation.setoid nestedRepSucTrue1 =
      Quotient.mk nestedPullbackPresentation.setoid nestedRepSucTrue2 :=
  Quotient.sound ⟨⟨pureEq_refl _ sucNatPure.2, SubterminalRep.setoid.iseqv.refl subtermTrueFiber⟩, rfl⟩

example :
    nestedPullbackPresentation.decode nestedRepSucTrue1 =
      nestedPullbackPresentation.decode nestedRepSucTrue2 :=
  (nestedPullbackPresentation.decode_eq_iff nestedRepSucTrue1 nestedRepSucTrue2).mpr
    ⟨⟨pureEq_refl _ sucNatPure.2, SubterminalRep.setoid.iseqv.refl subtermTrueFiber⟩, rfl⟩

-- Subterminal iso propagates across the nested pullback component relation (`decode_eq_iff`):
example :
    nestedPullbackPresentation.decode nestedRepSucTrue1 =
      nestedPullbackPresentation.decode nestedRepSucTop :=
  (nestedPullbackPresentation.decode_eq_iff nestedRepSucTrue1 nestedRepSucTop).mpr
    ⟨⟨pureEq_refl _ sucNatPure.2, SubterminalRep.setoid.iseqv.symm subtermTop_rel_trueFiber⟩, rfl⟩

-- Negative equality reflection check via `id(0) = 0 ≠ 1`:
private theorem nestedIdTrue_compat :
    pureCat.comp (Quotient.mk (pureMorSetoid ExpOmegaProdPure.1 natPure.1) nestedEvalAtZeroMor)
        ((pullbackPresentation (pullback_of_rep_isPullback bangEndNat bangOmega)
          (expPresentation natPure natPure) omegaPresentation).decode
          ⟨idNatPure, subtermTrueFiber, prodCompatBang idNatPure subtermTrueFiber⟩) =
      pureCat.comp (Quotient.mk (pureMorSetoid natPure.1 natPure.1) idNatPure)
        (natPresentation.decode (0 : Nat)) :=
  nestedEvalAtZero_compat subtermTrueFiber (Proof.leftId Mor.zero) (Proof.leftId_isPure Mor.zero_isPure)

private noncomputable def nestedRepIdTrue : nestedPullbackPresentation.Rep :=
  ⟨⟨idNatPure, subtermTrueFiber, prodCompatBang idNatPure subtermTrueFiber⟩, (0 : Nat), nestedIdTrue_compat⟩

example :
    nestedPullbackPresentation.decode nestedRepSucTrue1 ≠
      nestedPullbackPresentation.decode nestedRepIdTrue := by
  intro hEq
  have hRel := (nestedPullbackPresentation.decode_eq_iff nestedRepSucTrue1 nestedRepIdTrue).mp hEq
  dsimp only [nestedPullbackPresentation, pullbackPresentation, natPresentation] at hRel
  exact Nat.succ_ne_zero 0 hRel.2

-- ============================================================
-- 6. Derived Product & Tagged-Sum Presentations
-- ============================================================

example (q : Quotient (prodPresentation (representation natPure) (representation omegaPure)).setoid) :
    (prodRepEquivPullback natPure omegaPure).invFun
        ((prodRepEquivPullback natPure omegaPure).toFun q) = q :=
  (prodRepEquivPullback natPure omegaPure).left_inv q

example (q : Quotient (representation (prodPure natPure omegaPure)).setoid) :
    (prodRepEquivPullback natPure omegaPure).toFun
        ((prodRepEquivPullback natPure omegaPure).invFun q) = q :=
  (prodRepEquivPullback natPure omegaPure).right_inv q

private noncomputable def natSumOmegaPres : PointPresentation (coprodPure natPure omegaPure) :=
  coprodPresentation natPresentation omegaPresentation

example : ¬ natSumOmegaPres.setoid.r (.inl (0 : Nat)) (.inr subtermTop) := by
  intro h
  cases h

example :
    natSumOmegaPres.decode (.inl (7 : Nat)) ≠ natSumOmegaPres.decode (.inr subtermTop) := by
  intro hEq
  have hRel := (natSumOmegaPres.decode_eq_iff (.inl (7 : Nat)) (.inr subtermTop)).mp hEq
  cases hRel

example (p : Point (coprodPure natPure omegaPure)) :
    ∃ r : natSumOmegaPres.Rep, natSumOmegaPres.decode r = p :=
  natSumOmegaPres.covers p

-- ============================================================
-- 7. Executable Five-Shape Point Readback & Representation Bridge
-- ============================================================

example : ExecPointRep topPure = Unit := execPointRep_top
example : ExecPointRep natPure = Nat := execPointRep_nat
example : ExecPointRep omegaPure = ExecSubterminalRep := execPointRep_omega
example (Y X : PureOb) : ExecPointRep (expPure Y X) = ExecExpRep X.1.raw Y.1.raw :=
  execPointRep_exp Y X
example {X Y S : PureOb} (f : PureMor X.1 S.1) (g : PureMor Y.1 S.1) :
    ExecPointRep (fibPure f g) =
      ExecPullbackRep X.1.wf Y.1.wf S.1.wf f.1.wf g.1.wf X.2 Y.2 S.2 f.2 g.2
        (execPointSpec X.1.raw X.1.wf X.2) (execPointSpec Y.1.raw Y.1.wf Y.2) :=
  execPointRep_fib f g

example (X : PureOb) {pt : Ob.top ⟶ X.1} (h : pt.isPure = false)
    (fuel vmFuel : Nat) :
    readbackPoint X pt fuel vmFuel = .error .impureTerm :=
  readbackPoint_impure X h fuel vmFuel

example (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel vmFuel : Nat} {res : PointReadback X pt}
    (h : readbackPoint X pt fuel vmFuel = .ok res) :
    PureEq pt res.rep.decode.1 :=
  readbackPoint_pureEq X h

example (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel vmFuel : Nat} {res : PointReadback X pt}
    (h : readbackPoint X pt fuel vmFuel = .ok res) :
    verifyPureProof Ob.top.raw X.1.raw pt.raw res.rep.decode.1.raw res.rawProof =
      some ⟨⟨res.hRaw ▸ res.proof.wf, res.hRaw ▸ res.hPure⟩⟩ :=
  readbackPoint_verifyPureProof X h

example (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel₁ fuel₂ vmFuel : Nat}
    (hle : fuel₁ ≤ fuel₂) {r : Except ReadbackError (PointReadback X pt)}
    (hr : r ≠ .error .outOfFuel) (h : readbackPoint X pt fuel₁ vmFuel = r) :
    readbackPoint X pt fuel₂ vmFuel = r :=
  readbackPoint_nonFuel_mono X hle hr h

example (X : PureOb) {pt : Ob.top ⟶ X.1} {fuel₁ fuel₂ vmFuel : Nat}
    (hle : fuel₁ ≤ fuel₂) {res : PointReadback X pt}
    (h : readbackPoint X pt fuel₁ vmFuel = .ok res) :
    readbackPoint X pt fuel₂ vmFuel = .ok res :=
  readbackPoint_fuel_mono X hle h

example (X : PureOb) {pt : Ob.top ⟶ X.1} {startFuel r₁ r₂ : Nat}
    {res : PointReadback X pt} (hle : r₁ ≤ r₂)
    (h : readbackPointAuto X pt startFuel r₁ = .ok res) :
    readbackPointAuto X pt startFuel r₂ = .ok res :=
  readbackPointAuto_rounds_mono X hle h

example (X : PureOb) (pt : Ob.top ⟶ X.1) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackPoint X pt fuel 0 = .ok res :=
  readbackPoint_terminates X pt hPure

example (X : PureOb) (pt : Ob.top ⟶ X.1) (hPure : pt.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : readbackPoint X pt fuel 0 = .error e) : e = .outOfFuel :=
  readbackPoint_no_nonfuel_error X pt hPure hErr

example (X : PureOb) (pt : Ob.top ⟶ X.1) (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackPointAuto X pt startFuel maxRounds = .ok res :=
  readbackPointAuto_terminates X pt hPure startFuel

example (X : PureOb) (a : ExecPointRep X) :
    (representation X).decode a.toRep = Quotient.mk (pureMorSetoid Ob.top X.1) a.decode :=
  execPointRep_decode_bridge X a

example (X : PureOb) (pt : PureMor Ob.top X.1) {fuel vmFuel : Nat}
    {res : PointReadback X pt.1} (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (representation X).decode res.rep.toRep = Quotient.mk (pureMorSetoid Ob.top X.1) pt :=
  readbackPoint_represents X pt h

example (X : PureOb) (pt : PureMor Ob.top X.1) {fuel vmFuel : Nat}
    {res : PointReadback X pt.1} (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (pointRepresentationEquiv X).toFun (Quotient.mk (representation X).setoid res.rep.toRep) =
      Quotient.mk (pureMorSetoid Ob.top X.1) pt :=
  readbackPoint_equiv_symm X pt h

example (X : PureOb) (pt : PureMor Ob.top X.1) {fuel vmFuel : Nat}
    {res : PointReadback X pt.1} (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (pointRepresentationEquiv X).invFun (Quotient.mk (pureMorSetoid Ob.top X.1) pt) =
      Quotient.mk (representation X).setoid res.rep.toRep :=
  readbackPoint_equiv_inv X pt h

private def impureNatPtRep : Ob.top ⟶ natPure.1 :=
  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Protop.Internal.Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  let f := Mor.im (Protop.AC.secProj idTN)
  let lift : Ob.top ⟶ Ob.fib f Mor.true :=
    Mor.fib f Mor.true Mor.id (Mor.bang Ob.top) (Proof.rightId f ⟫ Protop.AC.Proof.acNat idTN hSurj)
  Mor.zero ∘ Mor.pi1 f Mor.true ∘ lift

private def checkPointCert (label : String) (X : PureOb)
    (pt : Ob.top ⟶ X.1) (badRhs : Ob.top ⟶ X.1) (res : PointReadback X pt) : IO Unit := do
  match rawProofToDag res.rawProof with
  | none => throw (IO.userError s!"{label}: rawProofToDag failed")
  | some cert =>
    if (verifyDagCertEndpointsWf pt.wf res.rep.decode.1.wf cert).isNone then
      throw (IO.userError s!"{label}: verifyDagCertEndpointsWf failed")
    if (certifyDagCert pt res.rep.decode.1 cert).isNone then
      throw (IO.userError s!"{label}: certifyDagCert failed")
    if (verifyDagCertEndpointsWf pt.wf badRhs.wf cert).isSome then
      throw (IO.userError s!"{label}: wrong RHS accepted")

-- Mixed higher-order point using `imDescParamBeta` in its Nat component
private def betaNatPoint : Ob.top ⟶ Ob.nat :=
  let pr : Ob.nat ⟶ Ob.nat := Mor.id ∘ Mor.id
  let P : Ob := Ob.top
  let K : Ob := Ob.fib pr pr
  let close : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) := Mor.curry (Mor.true ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let f : (P ×ₜ Ob.nat) ⟶ (Ob.omega ^ₜ Ob.nat) := close ∘ Mor.bang (P ×ₜ Ob.nat)
  let m₁ : (P ×ₜ K) ⟶ (P ×ₜ Ob.nat) :=
    Mor.fib (Mor.bang P) (Mor.bang Ob.nat)
      (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang K))
      (Mor.pi1 pr pr ∘ Mor.pi2 (Mor.bang P) (Mor.bang K))
      (Proof.term _ _)
  let m₂ : (P ×ₜ K) ⟶ (P ×ₜ Ob.nat) :=
    Mor.fib (Mor.bang P) (Mor.bang Ob.nat)
      (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang K))
      (Mor.pi2 pr pr ∘ Mor.pi2 (Mor.bang P) (Mor.bang K))
      (Proof.term _ _)
  let hResp : (f ∘ m₁) ≅ (f ∘ m₂) :=
    Proof.ass close (Mor.bang (P ×ₜ Ob.nat)) m₁ ⟫
    Proof.compCongR close (Proof.term _ _) ⟫
    Proof.sym (Proof.ass close (Mor.bang (P ×ₜ Ob.nat)) m₂)
  let imMap : (P ×ₜ Ob.nat) ⟶ (P ×ₜ Ob.fib (Mor.im pr) Mor.true) :=
    Mor.fib (Mor.bang P) (Mor.bang (Ob.fib (Mor.im pr) Mor.true))
      (Mor.id ∘ Mor.pi1 (Mor.bang P) (Mor.bang Ob.nat))
      (Mor.fib (Mor.im pr) Mor.true pr (Mor.bang Ob.nat) (Proof.imIntro pr) ∘
        Mor.pi2 (Mor.bang P) (Mor.bang Ob.nat))
      (Proof.term _ _)
  let input : Ob.top ⟶ (P ×ₜ Ob.nat) := Mor.pair Mor.id (Mor.numeral 7)
  let betaEq : ((Mor.imDescParam pr f hResp ∘ imMap) ∘ input) ≅ (f ∘ input) :=
    Proof.compCongL (Proof.imDescParamBeta pr f hResp) input
  let app (x : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat)) : Ob.top ⟶ Ob.omega :=
    Mor.eval ∘ Mor.pair x (Mor.numeral 5)
  let rightClose : (f ∘ input) ≅ (close ∘ Mor.id) :=
    Proof.ass close (Mor.bang (P ×ₜ Ob.nat)) input ⟫ Proof.compCongR close (Proof.term _ _)
  let appTrue : app (f ∘ input) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.compCongR Mor.eval (Proof.pairCong rightClose (Proof.refl (Mor.numeral 5))) ⟫
    Proof.betaExp (Mor.true ∘ Mor.bang (Ob.top ×ₜ Ob.nat)) Mor.id (Mor.numeral 5) ⟫
    Proof.ass Mor.true (Mor.bang (Ob.top ×ₜ Ob.nat)) (Mor.pair Mor.id (Mor.numeral 5)) ⟫
    Proof.compCongR Mor.true (Proof.term _ _)
  let truthLoop : (Mor.true ∘ Mor.bang Ob.top) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
    Proof.sym appTrue ⟫
    Proof.compCongR Mor.eval (Proof.pairCong (Proof.sym betaEq) (Proof.refl (Mor.numeral 5))) ⟫
    Proof.compCongR Mor.eval (Proof.pairCong betaEq (Proof.refl (Mor.numeral 5))) ⟫
    appTrue
  Mor.omegaOf Protop.Examples.sucMono (Mor.numeral 42) (Protop.Examples.posProof 41 ⟫ truthLoop)

#eval (do
  match Protop.VM.evalNat 100000 (Protop.Examples.predViaOmega 41) with
  | .ok 41 => pure ()
  | res => throw (IO.userError s!"unexpected predViaOmega 41 result: {repr res}")

  -- 1. Terminal `1`
  let ptTop : Ob.top ⟶ topPure.1 := Mor.id (X := Ob.top)
  match readbackPoint topPure ptTop defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint topPure failed: {repr e}")
  | .ok r =>
    let _ : Unit := r.rep
    if (verifyPureProof Ob.top.raw topPure.1.raw ptTop.raw r.rep.decode.1.raw r.rawProof).isNone then
      throw (IO.userError "readbackPoint topPure: verifyPureProof failed")

  -- 2. Noncore `ℕ`
  let ptNat : Ob.top ⟶ natPure.1 := Protop.Examples.predViaOmega 41
  match readbackPoint natPure ptNat defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint natPure failed: {repr e}")
  | .ok r =>
    let v : Nat := r.rep
    if v != 41 then throw (IO.userError s!"readbackPoint natPure: expected 41, got {v}")
    checkPointCert "readbackPoint natPure" natPure ptNat (Mor.numeral 42) r

  -- 3. Nested pullback containing `ℕ`
  let fibNN := fibPure sndNatProd fstNatProd
  let ptA : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair (Protop.Examples.addPt 17 25) (Mor.numeral 1)
  let ptB : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair (Mor.numeral 1) (Mor.suc ∘ Protop.Examples.predViaOmega 41)
  let compatAB : (sndNatProd.1 ∘ ptA) ≅ (fstNatProd.1 ∘ ptB) :=
    Proof.pair2 (Protop.Examples.addPt 17 25) (Mor.numeral 1) ⟫
    Proof.sym (Proof.pair1 (Mor.numeral 1) (Mor.suc ∘ Protop.Examples.predViaOmega 41))
  let ptFib : Ob.top ⟶ fibNN.1 := Mor.fib sndNatProd.1 fstNatProd.1 ptA ptB compatAB
  let badFib : Ob.top ⟶ fibNN.1 :=
    Mor.fib sndNatProd.1 fstNatProd.1 (Mor.pair (Mor.numeral 0) (Mor.numeral 0))
      (Mor.pair (Mor.numeral 0) (Mor.numeral 0))
      (Proof.pair2 (Mor.numeral 0) (Mor.numeral 0) ⟫ Proof.sym (Proof.pair1 (Mor.numeral 0) (Mor.numeral 0)))
  match readbackPoint fibNN ptFib defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint fibNN failed: {repr e}")
  | .ok r =>
    let p1 : Nat × Nat := (r.rep.fst.fst, r.rep.fst.snd)
    let p2 : Nat × Nat := (r.rep.snd.fst, r.rep.snd.snd)
    if (p1, p2) != ((42, 1), (1, 42)) then
      throw (IO.userError s!"readbackPoint fibNN components mismatch: {(p1, p2)}")
    let c := r.rep.compat
    if (verifyPureProof Ob.top.raw Ob.nat.raw
        (.comp .top (Ob.nat ×ₜ Ob.nat).raw .nat sndNatProd.1.raw
          ((execPointSpec (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).wf (Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure)).decodeRaw r.rep.fst))
        (.comp .top (Ob.nat ×ₜ Ob.nat).raw .nat fstNatProd.1.raw
          ((execPointSpec (Ob.nat ×ₜ Ob.nat).raw (Ob.nat ×ₜ Ob.nat).wf (Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure)).decodeRaw r.rep.snd))
        c.raw).isNone then
      throw (IO.userError "readbackPoint fibNN: verifyPureProof on compat failed")
    checkPointCert "readbackPoint fibNN" fibNN ptFib badFib r

  -- 4. Exponential `ℕ^ℕ`
  let expNN := expPure natPure natPure
  let ptExp : Ob.top ⟶ expNN.1 := Mor.id ∘ Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))
  let badExp : Ob.top ⟶ expNN.1 := Mor.curry (Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  match readbackPoint expNN ptExp defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint expNN failed: {repr e}")
  | .ok r => checkPointCert "readbackPoint expNN" expNN ptExp badExp r

  -- 5. Nontrivial `Ω` truth fiber
  let ptOmega : Ob.top ⟶ omegaPure.1 := Mor.chi Protop.Examples.sucMono ∘ Mor.numeral 42
  let badOmega : Ob.top ⟶ omegaPure.1 := Mor.true ∘ Mor.bang Ob.top
  match readbackPoint omegaPure ptOmega defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint omegaPure failed: {repr e}")
  | .ok r =>
    let m : ExecSubterminalRep := r.rep
    if (verifyPureProof (.fib m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw)) m.objRaw
        (.pi1 m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw))
        (.pi2 m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw))
        m.monoRaw).isNone then
      throw (IO.userError "readbackPoint omegaPure: subterminal mono proof rejected")
    checkPointCert "readbackPoint omegaPure" omegaPure ptOmega badOmega r

  -- 6. Mixed object (`ℕ ×ₜ Ω^ℕ`) using higher-order `imDescParamBeta` in its `ℕ` component
  let mixedOb := prodPure natPure (expPure omegaPure natPure)
  let expTrue : Ob.top ⟶ (Ob.omega ^ₜ Ob.nat) := Mor.curry (Mor.true ∘ Mor.bang (Ob.top ×ₜ Ob.nat))
  let ptMixed : Ob.top ⟶ mixedOb.1 := Mor.pair betaNatPoint expTrue
  let badMixed : Ob.top ⟶ mixedOb.1 := Mor.pair (Mor.numeral 42) expTrue
  match readbackPoint mixedOb ptMixed defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackPoint mixedOb failed: {repr e}")
  | .ok r =>
    let v : Nat := r.rep.fst
    if v != 41 then
      throw (IO.userError s!"readbackPoint mixedOb expected fst=41, got {v}")
    checkPointCert "readbackPoint mixedOb" mixedOb ptMixed badMixed r
  match readbackPointAuto mixedOb ptMixed 1 20 with
  | .error e => throw (IO.userError s!"readbackPointAuto mixedOb failed: {repr e}")
  | .ok rA =>
    let vA : Nat := rA.rep.fst
    if vA != 41 then
      throw (IO.userError s!"readbackPointAuto mixedOb expected fst=41, got {vA}")

  -- 7. Impure rejection
  match readbackPoint natPure impureNatPtRep defaultReadbackFuel 0 with
  | .error .impureTerm => pure ()
  | .error e => throw (IO.userError s!"readbackPoint impure expected .impureTerm, got {repr e}")
  | .ok _ => throw (IO.userError "readbackPoint impure unexpectedly succeeded")
  match readbackPointAuto natPure impureNatPtRep 64 24 with
  | .error .impureTerm => pure ()
  | .error e => throw (IO.userError s!"readbackPointAuto impure expected .impureTerm, got {repr e}")
  | .ok _ => throw (IO.userError "readbackPointAuto impure unexpectedly succeeded")

  IO.println "Uniform representation theorem & five-shape point readback tests passed."
  : IO Unit)

-- ============================================================
-- 8. Pullback Over Ω with Exponential Component Regression
-- ============================================================

namespace OmegaExpPullbackRegression

private def E : Ob := Ob.nat ^ₜ Ob.nat

private theorem ePure : E.isPure = true :=
  Ob.exp_isPure Ob.nat_isPure Ob.nat_isPure

private def idE : E ⟶ E := Mor.id

private theorem idEPure : idE.isPure = true := Mor.id_isPure ePure

private def idEMono : Mor.pi1 idE idE ≅ Mor.pi2 idE idE :=
  Proof.sym (Proof.leftId (Mor.pi1 idE idE)) ⟫
  Proof.pi1Pi2 idE idE ⟫
  Proof.leftId (Mor.pi2 idE idE)

private theorem idEMonoPure : idEMono.isPure = true :=
  Proof.trans_isPure
    (Proof.sym_isPure (Proof.leftId_isPure (Mor.pi1_isPure idEPure idEPure)))
    (Proof.trans_isPure (Proof.pi1Pi2_isPure idEPure idEPure)
      (Proof.leftId_isPure (Mor.pi2_isPure idEPure idEPure)))

private def classifyE : E ⟶ Ob.omega := Mor.chi idEMono

private theorem classifyEPure : classifyE.isPure = true :=
  Mor.chi_isPure idEPure idEMonoPure

private def F : PureOb :=
  ⟨Ob.fib classifyE Mor.true, Ob.fib_isPure classifyEPure Mor.true_isPure⟩

private def compatible (p : Ob.top ⟶ E) :
    (classifyE ∘ p) ≅ (Mor.true ∘ Mor.bang Ob.top) :=
  Proof.compCongL (Proof.sym (Proof.rightId classifyE)) p ⟫
  Proof.compCongL (Proof.chiComm idEMono) p ⟫
  Proof.ass Mor.true (Mor.bang E) p ⟫
  Proof.compCongR Mor.true (Proof.term _ _)

private def sucClosure : Ob.top ⟶ E :=
  Mor.id ∘ Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))

private def zeroClosure : Ob.top ⟶ E :=
  Mor.curry (Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))

private def input : Ob.top ⟶ F.1 :=
  Mor.fib classifyE Mor.true sucClosure (Mor.bang Ob.top) (compatible sucClosure)

private def badPoint : Ob.top ⟶ F.1 :=
  Mor.fib classifyE Mor.true zeroClosure (Mor.bang Ob.top) (compatible zeroClosure)

def run : IO Unit := do
  if !input.isPure then
    throw (IO.userError "OmegaExpPullbackRegression: original input unexpectedly impure")
  match readbackPointAuto F input 64 24 with
  | .error e => throw (IO.userError s!"OmegaExpPullbackRegression failed: {repr e}")
  | .ok r =>
    if !rawProofEq r.proof.raw r.rawProof then
      throw (IO.userError "OmegaExpPullbackRegression: raw and typed point certificates differ")
    if !r.proof.isPure || !r.rawProof.isPure then
      throw (IO.userError "OmegaExpPullbackRegression: point certificate is not pure")
    if (verifyPureProof Ob.top.raw F.1.raw input.raw r.rep.decode.1.raw r.rawProof).isNone then
      throw (IO.userError "OmegaExpPullbackRegression: exact original-input raw certificate rejected")
    if (verifyPureProof Ob.top.raw F.1.raw badPoint.raw r.rep.decode.1.raw r.rawProof).isSome then
      throw (IO.userError "OmegaExpPullbackRegression: raw certificate accepted wrong original input")
    if (verifyPureProof Ob.top.raw F.1.raw input.raw badPoint.raw r.rawProof).isSome then
      throw (IO.userError "OmegaExpPullbackRegression: raw certificate accepted wrong decoded endpoint")
    match rawProofToDag r.rawProof with
    | none => throw (IO.userError "OmegaExpPullbackRegression: DAG conversion failed")
    | some cert =>
      if (certifyDagCert input r.rep.decode.1 cert).isNone then
        throw (IO.userError "OmegaExpPullbackRegression: typed DAG certificate rejected")
      if (verifyDagCertEndpointsWf badPoint.wf r.rep.decode.1.wf cert).isSome then
        throw (IO.userError "OmegaExpPullbackRegression: DAG cert accepted wrong LHS")
      if (verifyDagCertEndpointsWf input.wf badPoint.wf cert).isSome then
        throw (IO.userError "OmegaExpPullbackRegression: DAG cert accepted wrong RHS")
    let repExp : Ob.top ⟶ E :=
      Mor.ofRaw r.rep.fst.decodeRaw
        (ExecExpRep.decodeWf Ob.nat.wf Ob.nat.wf r.rep.fst)
    let lhsCompat : Ob.top ⟶ Ob.omega := classifyE ∘ repExp
    let rhsCompat : Ob.top ⟶ Ob.omega := Mor.true ∘ Mor.bang Ob.top
    if (verifyPureProof Ob.top.raw Ob.omega.raw lhsCompat.raw rhsCompat.raw r.rep.compat.raw).isNone then
      throw (IO.userError "OmegaExpPullbackRegression: Omega compatibility certificate rejected")
    let badCompat : Ob.top ⟶ Ob.omega := classifyE ∘ zeroClosure
    if (verifyPureProof Ob.top.raw Ob.omega.raw badCompat.raw rhsCompat.raw r.rep.compat.raw).isSome then
      throw (IO.userError "OmegaExpPullbackRegression: compatibility cert accepted wrong component")
    let decodedExp : Ob.top ⟶ E := Mor.pi1 classifyE Mor.true ∘ r.rep.decode.1
    let decodedApp : Ob.top ⟶ Ob.nat := Mor.eval ∘ Mor.pair decodedExp (Mor.numeral 41)
    match readbackNatAuto decodedApp 0 20 with
    | .error e => throw (IO.userError s!"OmegaExpPullbackRegression: reapplication failed: {repr e}")
    | .ok n =>
      if n.val != 42 then
        throw (IO.userError s!"OmegaExpPullbackRegression: expected 42, got {n.val}")
      if (verifyPureProof Ob.top.raw Ob.nat.raw decodedApp.raw (Mor.numeral 42).raw n.rawProof).isNone then
        throw (IO.userError "OmegaExpPullbackRegression: reapplication certificate rejected")
  IO.println "OmegaExpPullbackRegression passed."

#eval run

end OmegaExpPullbackRegression

-- ============================================================
-- 9. Derived Readback & Bridge Checks (`X ×ₜ Y`, `X +ₜ Y`)
-- ============================================================

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1)) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackProdPoint X Y pt fuel 0 = .ok res :=
  readbackProdPoint_terminates X Y pt hPure

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1)) (hPure : pt.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : readbackProdPoint X Y pt fuel 0 = .error e) : e = .outOfFuel :=
  readbackProdPoint_no_nonfuel_error X Y pt hPure hErr

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1)) (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackProdPointAuto X Y pt startFuel maxRounds = .ok res :=
  readbackProdPointAuto_terminates X Y pt hPure startFuel

example (X Y : PureOb) (pt : PureMor Ob.top (X.1 ×ₜ Y.1)) {fuel vmFuel : Nat}
    {res : ProdPointReadback X Y pt.1} (h : readbackProdPoint X Y pt.1 fuel vmFuel = .ok res) :
    (prodPresentation (representation X) (representation Y)).decode res.toProductRep =
      Quotient.mk (pureMorSetoid Ob.top (X.1 ×ₜ Y.1)) pt :=
  readbackProdPoint_represents X Y pt h

example (X Y : PureOb) (pt : PureMor Ob.top (X.1 ×ₜ Y.1)) {fuel vmFuel : Nat}
    {res : ProdPointReadback X Y pt.1} (h : readbackProdPoint X Y pt.1 fuel vmFuel = .ok res) :
    (prodPresentation (representation X) (representation Y)).equiv.invFun
        (Quotient.mk (pureMorSetoid Ob.top (X.1 ×ₜ Y.1)) pt) =
      Quotient.mk (ProductRep.setoid (representation X) (representation Y)) res.toProductRep :=
  readbackProdPoint_equiv_inv X Y pt h

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hPure : pt.isPure = true) :
    ∃ fuel res, readbackCoprod X Y pt fuel 0 = .ok res :=
  readbackCoprod_terminates X Y pt hPure

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hPure : pt.isPure = true)
    {fuel : Nat} {e : ReadbackError}
    (hErr : readbackCoprod X Y pt fuel 0 = .error e) : e = .outOfFuel :=
  readbackCoprod_no_nonfuel_error X Y pt hPure hErr

example (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1)) (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackCoprodAuto X Y pt startFuel maxRounds = .ok res :=
  readbackCoprodAuto_terminates X Y pt hPure startFuel

example (X Y : PureOb) (pt : PureMor Ob.top (X.1 +ₜ Y.1)) {fuel vmFuel : Nat}
    {res : CoprodReadback X Y pt.1} (h : readbackCoprod X Y pt.1 fuel vmFuel = .ok res) :
    (coprodPresentation (representation X) (representation Y)).decode res.toCoprodRep =
      Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt :=
  readbackCoprod_represents X Y pt h

example (X Y : PureOb) (pt : PureMor Ob.top (X.1 +ₜ Y.1)) {fuel vmFuel : Nat}
    {res : CoprodReadback X Y pt.1} (h : readbackCoprod X Y pt.1 fuel vmFuel = .ok res) :
    (coprodPresentation (representation X) (representation Y)).equiv.invFun
        (Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt) =
      Quotient.mk (CoprodRep.setoid (representation X) (representation Y)) res.toCoprodRep :=
  readbackCoprod_equiv_inv X Y pt h

private def verifyMorCert {A B : Ob} (label : String)
    (pt dec badRhs : A ⟶ B) (rawP : RawProof) (_typedP : pt ≅ dec) : IO Unit := do
  if !fastPureProof false false rawP then
    throw (IO.userError s!"{label}: proof is not pure")
  match rawProofToDag rawP with
  | none => throw (IO.userError s!"{label}: rawProofToDag failed")
  | some cert =>
    let st := dagCertStats cert
    if !(st.obEntries > 0 && st.morEntries > 0 && st.proofEntries > 0) then
      throw (IO.userError s!"{label}: unexpected empty DAG stats")
    if (certifyDagCert pt dec cert).isNone then
      throw (IO.userError s!"{label}: certifyDagCert failed")
    if (verifyDagCertEndpointsWf pt.wf badRhs.wf cert).isSome then
      throw (IO.userError s!"{label}: DAG cert accepted wrong RHS")
    if (verifyDagCertEndpointsWf badRhs.wf dec.wf cert).isSome then
      throw (IO.userError s!"{label}: DAG cert accepted wrong LHS")

#eval (do
  let expNN := expPure natPure natPure
  let sucExp : Ob.top ⟶ expNN.1 := Mor.id ∘ Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))
  let zeroExp : Ob.top ⟶ expNN.1 := Mor.curry (Mor.zero ∘ Mor.bang (Ob.top ×ₜ Ob.nat))

  -- 1. General binary product: `ℕ ×ₜ (ℕ^ℕ)`
  let prodNE : Ob.top ⟶ (natPure.1 ×ₜ expNN.1) := Mor.pair (Protop.Examples.predViaOmega 41) sucExp
  let badProd : Ob.top ⟶ (natPure.1 ×ₜ expNN.1) := Mor.pair (Mor.numeral 0) zeroExp
  match readbackProdPoint natPure expNN prodNE defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackProdPoint failed: {repr e}")
  | .ok r =>
    let n : Nat := r.fst
    if n != 41 then throw (IO.userError s!"readbackProdPoint expected fst=41, got {n}")
    verifyMorCert "readbackProdPoint" prodNE r.decode.1 badProd r.rawProof r.proof
    let app : Ob.top ⟶ Ob.nat := Mor.eval ∘ Mor.pair r.snd.decode.1 (Mor.numeral 41)
    match readbackNatAuto app 0 20 with
    | .error e => throw (IO.userError s!"readbackProdPoint exp reapplication failed: {repr e}")
    | .ok res => if res.val != 42 then throw (IO.userError s!"expected 42, got {res.val}")
  match readbackProdPointAuto natPure expNN prodNE 64 24 with
  | .error e => throw (IO.userError s!"readbackProdPointAuto failed: {repr e}")
  | .ok r =>
    let n : Nat := r.fst
    if n != 41 then throw (IO.userError s!"readbackProdPointAuto expected fst=41, got {n}")
    verifyMorCert "readbackProdPointAuto" prodNE r.decode.1 badProd r.rawProof r.proof

  -- 2. Tagged coproduct: `ℕ +ₜ ℕ`
  let inlAdd : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
    inl (X := Ob.nat) (Y := Ob.nat) ∘ Protop.Examples.addPt 17 25
  let inrPred : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
    inr (X := Ob.nat) (Y := Ob.nat) ∘ Protop.Examples.predViaOmega 41
  let badSum : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
    inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 0
  match readbackCoprod natPure natPure inlAdd defaultReadbackFuel 0 with
  | .error e => throw (IO.userError s!"readbackCoprod inl failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl lv =>
      let v : Nat := lv
      if v != 42 then throw (IO.userError s!"readbackCoprod inl expected 42, got {v}")
    | .inr _ => throw (IO.userError "readbackCoprod inl returned .inr")
    verifyMorCert "readbackCoprod inl" inlAdd r.decode.1 badSum r.rawProof r.proof
  match readbackCoprodAuto natPure natPure inrPred 64 24 with
  | .error e => throw (IO.userError s!"readbackCoprodAuto inr failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl _ => throw (IO.userError "readbackCoprodAuto inr returned .inl")
    | .inr rv =>
      let v : Nat := rv
      if v != 41 then throw (IO.userError s!"readbackCoprodAuto inr expected 41, got {v}")
    verifyMorCert "readbackCoprodAuto inr" inrPred r.decode.1 badSum r.rawProof r.proof

  -- 3. Higher-order / subterminal coproduct: `(ℕ^ℕ) +ₜ Ω`
  let inlExp : Ob.top ⟶ (expNN.1 +ₜ Ob.omega) :=
    inl (X := expNN.1) (Y := Ob.omega) ∘ sucExp
  let inrTrue : Ob.top ⟶ (expNN.1 +ₜ Ob.omega) :=
    inr (X := expNN.1) (Y := Ob.omega) ∘ Mor.true
  let badExpOmega : Ob.top ⟶ (expNN.1 +ₜ Ob.omega) :=
    inl (X := expNN.1) (Y := Ob.omega) ∘ zeroExp
  match readbackCoprodAuto expNN omegaPure inlExp 64 24 with
  | .error e => throw (IO.userError s!"readbackCoprodAuto (exp + omega) inl failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl le =>
      verifyMorCert "readbackCoprodAuto (exp + omega) inl" inlExp r.decode.1 badExpOmega r.rawProof r.proof
      let app : Ob.top ⟶ Ob.nat := Mor.eval ∘ Mor.pair le.decode.1 (Mor.numeral 41)
      match readbackNatAuto app 0 20 with
      | .error e => throw (IO.userError s!"coprod exp reapplication failed: {repr e}")
      | .ok res => if res.val != 42 then throw (IO.userError s!"expected 42, got {res.val}")
    | .inr _ => throw (IO.userError "readbackCoprodAuto (exp + omega) inl returned .inr")
  match readbackCoprodAuto expNN omegaPure inrTrue 64 24 with
  | .error e => throw (IO.userError s!"readbackCoprodAuto (exp + omega) inr failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl _ => throw (IO.userError "readbackCoprodAuto (exp + omega) inr returned .inl")
    | .inr ro =>
      let m : ExecSubterminalRep := ro
      if (verifyPureProof (.fib m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw)) m.objRaw
          (.pi1 m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw))
          (.pi2 m.objRaw m.objRaw .top (.bang m.objRaw) (.bang m.objRaw))
          m.monoRaw).isNone then
        throw (IO.userError "readbackCoprodAuto (exp + omega) inr: monoProof rejected")
      verifyMorCert "readbackCoprodAuto (exp + omega) inr" inrTrue r.decode.1 badExpOmega r.rawProof r.proof

  -- 4. Nested coproduct: `(1 +ₜ ℕ) +ₜ ℕ`
  let topSumNat := sumPureOb topPure natPure
  let inlInr7 : Ob.top ⟶ (topSumNat.1 +ₜ Ob.nat) :=
    inl (X := topSumNat.1) (Y := Ob.nat) ∘ (inr (X := Ob.top) (Y := Ob.nat) ∘ Mor.numeral 7)
  let inr9 : Ob.top ⟶ (topSumNat.1 +ₜ Ob.nat) :=
    inr (X := topSumNat.1) (Y := Ob.nat) ∘ Mor.numeral 9
  match readbackCoprodAuto topSumNat natPure inlInr7 64 24 with
  | .error e => throw (IO.userError s!"nested coprod inl∘inr failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inr _ => throw (IO.userError "nested coprod inl∘inr returned outer .inr")
    | .inl inner =>
      verifyMorCert "nested coprod outer inl" inlInr7 r.decode.1 inr9 r.rawProof r.proof
      match readbackCoprodAuto topPure natPure inner.decode.1 64 24 with
      | .error e => throw (IO.userError s!"nested coprod inner readback failed: {repr e}")
      | .ok rIn =>
        match rIn.toSum with
        | .inl _ => throw (IO.userError "nested coprod inner returned .inl")
        | .inr rv =>
          let v : Nat := rv
          if v != 7 then throw (IO.userError s!"nested coprod expected 7, got {v}")
  match readbackCoprodAuto topSumNat natPure inr9 64 24 with
  | .error e => throw (IO.userError s!"nested coprod inr 9 failed: {repr e}")
  | .ok r =>
    match r.toSum with
    | .inl _ => throw (IO.userError "nested coprod inr 9 returned .inl")
    | .inr rv =>
      let v : Nat := rv
      if v != 9 then throw (IO.userError s!"nested coprod expected 9, got {v}")
    verifyMorCert "nested coprod outer inr" inr9 r.decode.1 inlInr7 r.rawProof r.proof

  -- 5. Impure `acNat` rejection on product & coproduct readers
  let impureProd : Ob.top ⟶ (natPure.1 ×ₜ natPure.1) := Mor.pair (Mor.numeral 0) impureNatPtRep
  let impureSum : Ob.top ⟶ (natPure.1 +ₜ natPure.1) :=
    inl (X := Ob.nat) (Y := Ob.nat) ∘ impureNatPtRep
  match readbackProdPoint natPure natPure impureProd defaultReadbackFuel 0 with
  | .error .impureTerm => pure ()
  | .error e => throw (IO.userError s!"impure prod expected .impureTerm, got {repr e}")
  | .ok _ => throw (IO.userError "impure prod unexpectedly succeeded")
  match readbackCoprod natPure natPure impureSum defaultReadbackFuel 0 with
  | .error .impureTerm => pure ()
  | .error e => throw (IO.userError s!"impure coprod expected .impureTerm, got {repr e}")
  | .ok _ => throw (IO.userError "impure coprod unexpectedly succeeded")

  IO.println "Derived product & coproduct readback + bridge tests passed."
  : IO Unit)

-- ============================================================
-- 10. Universal Coproduct Fallback Regression (`nonCanonicalLeft` & `nonCanonicalRight`)
-- ============================================================

namespace DerivedFallbackRegression

private def altSingleton : Ob.nat ⟶ (Ob.omega ^ₜ Ob.nat) :=
  Mor.curry (eqOp Ob.nat ∘ Mor.id)

private def altSingletonEq : altSingleton ≅ singleton Ob.nat :=
  Protop.Internal.Proof.curryCong (Protop.Proof.rightId (eqOp Ob.nat))

private def nonCanonicalLeft (n : Nat) : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
  let x := Mor.numeral n
  let oldSigma := Mor.pair (singleton Ob.nat ∘ x) (emptySet Ob.nat ∘ Mor.bang Ob.top)
  let newSigma := Mor.pair (altSingleton ∘ x) (emptySet Ob.nat ∘ Mor.bang Ob.top)
  let pSigma : newSigma ≅ oldSigma :=
    Protop.Proof.pairCong
      (Protop.Internal.Proof.compCongL altSingletonEq x)
      (Protop.Proof.refl _)
  let hOld : Valid (isCoprod Ob.nat Ob.nat ∘ oldSigma) :=
    validCong
      (Protop.Proof.sym (orSubst oldSigma (isLeft Ob.nat Ob.nat) (isRight Ob.nat Ob.nat)))
      (orIntro1Valid (isLeftIntroValid x))
  compLift (isCoprod Ob.nat Ob.nat) newSigma
    (Protop.Internal.Proof.compCongR (isCoprod Ob.nat Ob.nat) pSigma ⟫ hOld)

private def nonCanonicalRight (n : Nat) : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
  let x := Mor.numeral n
  let oldSigma := Mor.pair (emptySet Ob.nat ∘ Mor.bang Ob.top) (singleton Ob.nat ∘ x)
  let newSigma := Mor.pair (emptySet Ob.nat ∘ Mor.bang Ob.top) (altSingleton ∘ x)
  let pSigma : newSigma ≅ oldSigma :=
    Protop.Proof.pairCong
      (Protop.Proof.refl _)
      (Protop.Internal.Proof.compCongL altSingletonEq x)
  let hOld : Valid (isCoprod Ob.nat Ob.nat ∘ oldSigma) :=
    validCong
      (Protop.Proof.sym (orSubst oldSigma (isLeft Ob.nat Ob.nat) (isRight Ob.nat Ob.nat)))
      (orIntro2Valid (isRightIntroValid x))
  compLift (isCoprod Ob.nat Ob.nat) newSigma
    (Protop.Internal.Proof.compCongR (isCoprod Ob.nat Ob.nat) pSigma ⟫ hOld)

private def checkFallbackCert (label : String)
    (pt bad : Ob.top ⟶ (Ob.nat +ₜ Ob.nat))
    (expected : Sum Nat Nat) (r : CoprodReadback natPure natPure pt) : IO Unit := do
  match expected, r.toSum with
  | .inl want, .inl lv =>
    let got : Nat := lv
    if got != want then
      throw (IO.userError s!"{label}: expected left {want}, got {got}")
  | .inr want, .inr rv =>
    let got : Nat := rv
    if got != want then
      throw (IO.userError s!"{label}: expected right {want}, got {got}")
  | _, _ =>
    throw (IO.userError s!"{label}: decoded wrong coproduct branch")
  if !fastPureProof false false r.rawProof then
    throw (IO.userError s!"{label}: fallback certificate unexpectedly impure")
  let cert ← match rawProofToDag r.rawProof with
    | none => throw (IO.userError s!"{label}: fallback certificate DAG conversion failed")
    | some cert => pure cert
  if (certifyDagCert pt r.decode.1 cert).isNone then
    throw (IO.userError s!"{label}: fallback certificate rejected for actual endpoints")
  if (verifyDagCertEndpointsWf pt.wf bad.wf cert).isSome then
    throw (IO.userError s!"{label}: fallback certificate accepted wrong RHS")
  if (verifyDagCertEndpointsWf bad.wf r.decode.1.wf cert).isSome then
    throw (IO.userError s!"{label}: fallback certificate accepted wrong LHS")

private def verifyFallbackCase (label : String)
    (pt bad : Ob.top ⟶ (Ob.nat +ₜ Ob.nat)) (expected : Sum Nat Nat) : IO Unit := do
  let hp ← match checkPureMorFast pt.raw pt.wf with
    | none => throw (IO.userError s!"{label}: noncanonical fixture unexpectedly impure")
    | some hp => pure hp
  let nr ← match evalNorm defaultReadbackFuel 0 pt.raw pt.wf hp.down NormVal.top with
    | .error e => throw (IO.userError s!"{label}: initial normalization failed: {repr e}")
    | .ok nr => pure nr
  if (tryFastCoprod natPure natPure pt hp.down nr).isSome then
    throw (IO.userError s!"{label}: fixture did not force universal fallback")
  let r ← match readbackCoprod natPure natPure pt defaultReadbackFuel 0 with
    | .error e => throw (IO.userError s!"{label}: readbackCoprod failed: {repr e}")
    | .ok r => pure r
  checkFallbackCert s!"{label} (readbackCoprod)" pt bad expected r
  let rAuto ← match readbackCoprodAuto natPure natPure pt 64 24 with
    | .error e => throw (IO.userError s!"{label}: readbackCoprodAuto failed: {repr e}")
    | .ok rAuto => pure rAuto
  checkFallbackCert s!"{label} (readbackCoprodAuto)" pt bad expected rAuto

def run : IO Unit := do
  let badLeft : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
    inr (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 0
  let badRight : Ob.top ⟶ (Ob.nat +ₜ Ob.nat) :=
    inl (X := Ob.nat) (Y := Ob.nat) ∘ Mor.numeral 0
  verifyFallbackCase "nonCanonicalLeft 3" (nonCanonicalLeft 3) badLeft (.inl 3)
  verifyFallbackCase "nonCanonicalRight 5" (nonCanonicalRight 5) badRight (.inr 5)
  IO.println "DerivedFallbackRegression passed."

#eval run

end DerivedFallbackRegression

-- ============================================================
-- 11. FastChecks Purity, Precondition & Complete Equality Regression
-- ============================================================

namespace FastHelperRegression

private def require (condition : Bool) (message : String) : IO Unit := do
  if !condition then throw (IO.userError message)

private def checkMor {A B : Ob} (label : String) (m : A ⟶ B) : IO Unit := do
  require (fastPureMor m.raw == m.isPure) s!"{label}: fast/old morphism purity disagree"
  require ((checkPureMorFast m.raw m.wf).isSome == m.isPure)
    s!"{label}: certified purity wrapper disagrees"

private def checkProof {A B : Ob} {f g : A ⟶ B} (label : String) (p : f ≅ g) : IO Unit := do
  for l in [false, true] do
    for r in [false, true] do
      if (!l || f.isPure) && (!r || g.isPure) then
        require (fastPureProof l r p.raw == p.isPure)
          s!"{label}: fast/old proof purity disagree for flags {l}/{r}"

def run : IO Unit := do
  let z : Ob.top ⟶ Ob.nat := Mor.zero
  let zId : Ob.top ⟶ Ob.nat := Mor.id ∘ z
  let one : Ob.top ⟶ Ob.nat := Mor.suc ∘ z
  checkMor "zero" z
  checkMor "identity composition" zId
  checkMor "successor" one
  checkMor "impure Nat point" impureNatPtRep
  checkMor "impure under pair" (Mor.pair z impureNatPtRep)
  checkProof "refl pure" (Proof.refl z)
  checkProof "leftId pure" (Proof.leftId z)
  checkProof "pure composite derivation" (Proof.leftId z ⟫ Proof.sym (Proof.leftId z))
  checkProof "refl impure" (Proof.refl impureNatPtRep)

  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Protop.Internal.Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  let ac := Protop.AC.Proof.acNat idTN hSurj
  require (Mor.im (Protop.AC.secProj idTN)).isPure "AC endpoint unexpectedly impure"
  require (Mor.true ∘ Mor.bang Ob.top).isPure "truth endpoint unexpectedly impure"
  require (!ac.isPure) "AC proof unexpectedly pure"
  checkProof "AC leaf with pure endpoints" ac
  checkProof "AC hidden by trans/sym with pure endpoints" (ac ⟫ Proof.sym ac)
  require (!(fastPureProof true true ac.raw)) "endpoint flags hid an AC leaf"
  require (!(fastPureProof true true (ac ⟫ Proof.sym ac).raw))
    "endpoint flags hid a nested AC leaf"

  -- Endpoint flag precondition: `true true` skips endpoint checks on `.refl`, so callers must pass `false false`
  -- unless endpoints were separately certified.
  require (fastPureProof true true (Proof.refl impureNatPtRep).raw)
    "documented flag-precondition example changed"
  require (!(fastPureProof false false (Proof.refl impureNatPtRep).raw))
    "unhinted impure refl accepted"

  -- Complete annotation-skipping exact-syntax equality (`[]`) over both pure and impure `Wf*` syntax.
  require ((eqMor? z.raw zId.raw).isNone) "negative raw equality fixture collapsed"
  require ((fastEqMor z.wf z.wf).isSome) "pure reflexivity missed"
  require ((fastEqMor z.wf zId.wf).isNone) "categorical equality confused with raw equality"
  require ((fastEqMor z.wf one.wf).isNone) "different numerals compared equal"
  require ((fastEqOb Ob.nat.wf Ob.nat.wf).isSome) "pure object reflexivity missed"
  require ((fastEqOb Ob.nat.wf Ob.top.wf).isNone) "different pure objects compared equal"
  require ((eqMor? impureNatPtRep.raw impureNatPtRep.raw).isSome)
    "old exact equality missed impure reflexivity"
  require ((fastEqMor impureNatPtRep.wf impureNatPtRep.wf).isSome)
    "complete fastEqMor missed impure reflexivity"
  require ((wfEqMor? impureNatPtRep.wf impureNatPtRep.wf).isSome)
    "complete wfEqMor? missed impure reflexivity"
  let impureObj := Ob.fib impureNatPtRep z
  require (!impureObj.isPure) "impure object fixture unexpectedly pure"
  require (fastPureOb impureObj.raw == impureObj.isPure) "fast object purity mismatch"
  require ((fastEqOb impureObj.wf impureObj.wf).isSome)
    "complete fastEqOb missed impure object reflexivity"
  require ((wfEqOb? impureObj.wf impureObj.wf).isSome)
    "complete wfEqOb? missed impure object reflexivity"
  require ((fastEqOb impureObj.wf Ob.nat.wf).isNone)
    "distinct impure vs. pure objects compared equal"
  require ((wfEqProof? (Proof.refl impureNatPtRep).wf (Proof.refl impureNatPtRep).wf).isSome)
    "complete wfEqProof? missed impure proof reflexivity"
  IO.println "FastHelperRegression passed."

#eval run

end FastHelperRegression

-- ============================================================
-- 12. Higher-Order Universal Coproduct Fallback Regression (`(ℕ^ℕ) +ₜ Ω`)
-- ============================================================

namespace HigherOrderFallbackRegression

private def expP : PureOb :=
  ⟨Ob.nat ^ₜ Ob.nat, Ob.exp_isPure Ob.nat_isPure Ob.nat_isPure⟩

private def omegaP : PureOb := ⟨Ob.omega, Ob.omega_isPure⟩

private def altSingleton (X : Ob) : X ⟶ (Ob.omega ^ₜ X) :=
  Mor.curry (eqOp X ∘ Mor.id)

private def altSingletonEq (X : Ob) : altSingleton X ≅ singleton X :=
  Protop.Internal.Proof.curryCong (Protop.Proof.rightId (eqOp X))

private def nonCanonicalLeft {X Y : Ob} (x : Ob.top ⟶ X) : Ob.top ⟶ (X +ₜ Y) :=
  let oldSigma := Mor.pair (singleton X ∘ x) (emptySet Y ∘ Mor.bang Ob.top)
  let newSigma := Mor.pair (altSingleton X ∘ x) (emptySet Y ∘ Mor.bang Ob.top)
  let pSigma : newSigma ≅ oldSigma :=
    Protop.Proof.pairCong
      (Protop.Internal.Proof.compCongL (altSingletonEq X) x)
      (Protop.Proof.refl _)
  let hOld : Protop.Internal.Valid (isCoprod X Y ∘ oldSigma) :=
    validCong
      (Protop.Proof.sym (orSubst oldSigma (isLeft X Y) (isRight X Y)))
      (orIntro1Valid (isLeftIntroValid x))
  compLift (isCoprod X Y) newSigma
    (Protop.Internal.Proof.compCongR (isCoprod X Y) pSigma ⟫ hOld)

def run : IO Unit := do
  let sucExp : Ob.top ⟶ expP.1 :=
    Mor.id ∘ Mor.curry (Mor.suc ∘ Mor.snd (X := Ob.top) (Y := Ob.nat))
  let pt : Ob.top ⟶ (expP.1 +ₜ omegaP.1) := nonCanonicalLeft sucExp
  let hp ← match checkPureMorFast pt.raw pt.wf with
    | none => throw (IO.userError "HigherOrderFallbackRegression: fixture unexpectedly impure")
    | some hp => pure hp
  let nr ← match evalNorm defaultReadbackFuel 0 pt.raw pt.wf hp.down NormVal.top with
    | .error e => throw (IO.userError s!"HigherOrderFallbackRegression: initial normalization failed: {repr e}")
    | .ok nr => pure nr
  if (tryFastCoprod expP omegaP pt hp.down nr).isSome then
    throw (IO.userError "HigherOrderFallbackRegression: fixture did not force universal fallback")
  let r ← match readbackCoprod expP omegaP pt defaultReadbackFuel 0 with
    | .error e => throw (IO.userError s!"HigherOrderFallbackRegression: readbackCoprod failed: {repr e}")
    | .ok r => pure r
  let payload ← match r.toSum with
    | .inl payload => pure payload
    | .inr _ => throw (IO.userError "HigherOrderFallbackRegression: decoded wrong coproduct branch")
  if !fastPureProof false false r.rawProof then
    throw (IO.userError "HigherOrderFallbackRegression: fallback certificate is impure")
  let cert ← match rawProofToDag r.rawProof with
    | none => throw (IO.userError "HigherOrderFallbackRegression: DAG conversion failed")
    | some cert => pure cert
  if (certifyDagCert pt r.decode.1 cert).isNone then
    throw (IO.userError "HigherOrderFallbackRegression: exact sum certificate rejected")
  let bad : Ob.top ⟶ (expP.1 +ₜ omegaP.1) :=
    inr (X := expP.1) (Y := omegaP.1) ∘ Mor.true
  if (verifyDagCertEndpointsWf pt.wf bad.wf cert).isSome then
    throw (IO.userError "HigherOrderFallbackRegression: sum certificate accepted wrong RHS")
  if (verifyDagCertEndpointsWf bad.wf r.decode.1.wf cert).isSome then
    throw (IO.userError "HigherOrderFallbackRegression: sum certificate accepted wrong LHS")
  let app : Ob.top ⟶ Ob.nat := Mor.eval ∘ Mor.pair payload.decode.1 (Mor.numeral 41)
  let a ← match readbackNatAuto app 0 20 with
    | .error e => throw (IO.userError s!"HigherOrderFallbackRegression: payload application failed: {repr e}")
    | .ok a => pure a
  if a.val != 42 then
    throw (IO.userError s!"HigherOrderFallbackRegression: decoded payload returned {a.val}, expected 42")
  let appCert ← match rawProofToDag a.rawProof with
    | none => throw (IO.userError "HigherOrderFallbackRegression: application DAG conversion failed")
    | some c => pure c
  if (certifyDagCert app (Mor.numeral 42) appCert).isNone then
    throw (IO.userError "HigherOrderFallbackRegression: application certificate rejected")
  IO.println "HigherOrderFallbackRegression passed."

#eval run

end HigherOrderFallbackRegression

-- ============================================================
-- 13. Flag-Contract, Extended FastChecks & checkPureMorFast Bridge Regression
-- ============================================================

namespace FlagContractAndFastChecksRegression

private def require (condition : Bool) (message : String) : IO Unit := do
  if !condition then throw (IO.userError message)

example : checkPureMorFast (Mor.zero : Ob.top ⟶ Ob.nat).raw (Mor.zero : Ob.top ⟶ Ob.nat).wf =
    checkPureMor (Mor.zero : Ob.top ⟶ Ob.nat).raw :=
  checkPureMorFast_eq_checkPureMor _

example : checkPureMorFast impureNatPtRep.raw impureNatPtRep.wf = checkPureMor impureNatPtRep.raw :=
  checkPureMorFast_eq_checkPureMor _

private def sharedProof : Nat → RawProof
  | 0 => .refl .top .nat .zero
  | n + 1 =>
    let p := sharedProof n
    .trans .top .nat .zero .zero .zero p p

private def sharedMor : Nat → (Ob.nat ⟶ Ob.nat)
  | 0 => Mor.id
  | n + 1 =>
    let f := sharedMor n
    f ∘ f

def run : IO Unit := do
  -- Flag contract distinction: endpoint purity ≠ endpoint raw equality
  let zero : Ob.top ⟶ Ob.nat := Mor.zero
  let one : Ob.top ⟶ Ob.nat := Mor.numeral 1
  let p := Proof.refl zero
  let q := Proof.refl one
  require (zero.isPure && one.isPure) "flag-contract fixture endpoints must both be pure"
  require ((eqMor? zero.raw one.raw).isNone) "flag-contract fixture endpoints must be raw-distinct"
  require (skelProofEq true true p.raw q.raw) "endpoint-equality flag demonstration changed"
  require (!(skelProofEq false false p.raw q.raw))
    "unhinted skeleton comparison accepted different pure proofs"
  require ((wfEqProof? p.wf q.wf).isNone)
    "certified wfEqProof? accepted different pure proofs"

  -- Deep shared pure DAG across all 4 flag pairs (and depth-128 shared pure morphism DAG)
  let shared128 := sharedProof 128
  for l in [false, true] do
    for r in [false, true] do
      require (fastPureProof l r shared128) s!"shared depth-128 pure DAG rejected under flags {l}/{r}"
  let m128 := sharedMor 128
  require (fastPureMor m128.raw) "shared depth-128 pure morphism DAG rejected"
  require ((checkPureMorFast m128.raw m128.wf).isSome)
    "checkPureMorFast rejected shared depth-128 pure morphism DAG"

  -- Proof-bearing `Mor.fib`, codomain mismatch (`wfEqMorFull?`), and derivation-order distinction
  let bangN := Mor.bang Ob.nat
  let compat := Proof.refl (bangN ∘ zero)
  let fibA := Mor.fib bangN bangN zero zero compat
  let fibB := Mor.fib bangN bangN zero zero (compat ⟫ compat)
  require ((eqMor? fibA.raw fibB.raw).isNone) "proof-bearing arrow negative fixture collapsed"
  require ((wfEqMor? fibA.wf fibB.wf).isNone) "wfEqMor? discarded different compatibility proofs"
  require ((fastEqMor fibA.wf fibB.wf).isNone) "fastEqMor discarded proof-bearing syntax"
  require ((wfEqMorFull? zero.wf Mor.true.wf).isNone) "wfEqMorFull? compared distinct codomains equal"

  let pr := Proof.refl zero
  let ps := Proof.sym pr
  let pq := pr ⟫ ps
  let qp := ps ⟫ pr
  require ((eqProof? pq.raw qp.raw).isNone) "derivation-order negative fixture collapsed"
  require ((wfEqProof? pq.wf qp.wf).isNone) "wfEqProof? discarded derivation order"
  for l in [false, true] do
    for r in [false, true] do
      require (!(skelProofEq l r pq.raw qp.raw))
        s!"valid endpoint flags hid different derivation syntax {l}/{r}"

  -- Impure reflexivity vs distinct derivation syntax, plus runtime `checkPureMorFast` / `checkPureMor` agreement
  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Protop.Internal.Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  let ac := Protop.AC.Proof.acNat idTN hSurj
  let acAgain := Proof.sym (Proof.sym ac)
  require ((wfEqProof? ac.wf ac.wf).isSome) "complete equality missed AC proof reflexivity"
  require ((eqProof? ac.raw acAgain.raw).isNone) "impure proof negative fixture collapsed"
  require ((wfEqProof? ac.wf acAgain.wf).isNone) "impure proof equality ignored derivation syntax"
  require ((checkPureMorFast zero.raw zero.wf).isSome == (checkPureMor zero.raw).isSome)
    "checkPureMorFast/checkPureMor disagreed on zero"
  require ((checkPureMorFast impureNatPtRep.raw impureNatPtRep.wf).isSome ==
      (checkPureMor impureNatPtRep.raw).isSome)
    "checkPureMorFast/checkPureMor disagreed on impureNatPtRep"
  IO.println "FlagContractAndFastChecksRegression passed."

#eval run

end FlagContractAndFastChecksRegression

-- ============================================================
-- 14. Kernel Reduction vs. Compiled Purity Consistency Regression
-- ============================================================

namespace KernelRuntimePurityRegression

-- Small raw fixtures deliberately keep ordinary kernel normalization bounded.
-- The malformed AC-containing fixture below tests raw traversal/dispatch only;
-- it is not asserted to be a well-formed Protop derivation.
private def pureMor : RawMor :=
  .comp .top .nat .nat .suc .zero

private theorem pureMorWf : WfMor pureMor .top .nat :=
  .comp .suc .zero

private def pureProof : RawProof :=
  .trans .top .nat pureMor pureMor pureMor
    (.refl .top .nat pureMor)
    (.sym .top .nat pureMor pureMor (.refl .top .nat pureMor))

private def rawAC : RawProof :=
  .acNat .top .top (.id .top) (.refl .top .top (.id .top))

private def rawImpureMor : RawMor :=
  .fib .top .top .top .top (.id .top) (.id .top)
    (.id .top) (.id .top) rawAC

private def rawImpureOb : RawOb :=
  .fib .top .top .top rawImpureMor (.id .top)

def allChecks : Bool :=
  fastPureOb .top &&
  fastPureOb (.exp .nat .top) &&
  fastPureOb (.fib .nat .nat .top (.bang .nat) (.bang .nat)) &&
  fastPureMor pureMor &&
  (checkPureMorFast pureMor pureMorWf).isSome &&
  fastPureProof false false pureProof &&
  fastPureProof false true pureProof &&
  fastPureProof true false pureProof &&
  fastPureProof true true pureProof &&
  !fastPureProof false false rawAC &&
  !fastPureProof true true rawAC &&
  !fastPureMor rawImpureMor &&
  !fastPureOb rawImpureOb

section
  set_option maxRecDepth 8000
  -- `#reduce` uses the logical `withPtrAddr` definition (continuation at zero).
  -- Expected output is checked via `#guard_msgs`, without `native_decide`.
  /-- info: true -/
  #guard_msgs in
  #reduce allChecks
end

-- `#eval` uses compiled safe pointer primitives and runtime worklist dispatch.
#eval (do
  if !allChecks then
    throw (IO.userError "KernelRuntimePurityRegression: kernel/runtime purity consistency check failed")
  IO.println "KernelRuntimePurityRegression passed."
  : IO Unit)

end KernelRuntimePurityRegression

-- ============================================================
-- 15. Public Readback Entry-Point Shared-DAG Guard & AC Rejection Regression
-- ============================================================

namespace PublicReaderGuardRegression

-- Each level retains the same child twice, so heap size stays tiny while tree unfolding is exponential.
private def sharedIdentity : Nat → (Ob.nat ⟶ Ob.nat)
  | 0 => Mor.id
  | n + 1 =>
    let m := sharedIdentity n
    m ∘ m

private def natP : PureOb := ⟨Ob.nat, Ob.nat_isPure⟩

private def pairP : PureOb :=
  ⟨Ob.nat ×ₜ Ob.nat, Ob.prod_isPure Ob.nat_isPure Ob.nat_isPure⟩

private def impureNatPoint : Ob.top ⟶ Ob.nat :=
  let idTN := Mor.id (X := Ob.top ×ₜ Ob.nat)
  let hSurj : Protop.Internal.Valid (Mor.im idTN) :=
    Proof.sym (Proof.rightId (Mor.im idTN)) ⟫ Proof.imIntro idTN
  let f := Mor.im (Protop.AC.secProj idTN)
  let lift : Ob.top ⟶ Ob.fib f Mor.true :=
    Mor.fib f Mor.true Mor.id (Mor.bang Ob.top)
      (Proof.rightId f ⟫ Protop.AC.Proof.acNat idTN hSurj)
  Mor.zero ∘ Mor.pi1 f Mor.true ∘ lift

private def expectError {α : Type} (label : String)
    (expected : ReadbackError) (result : Except ReadbackError α) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"PublicReaderGuardRegression ({label}): unexpectedly succeeded")
  | .error e =>
    if !(e == expected) then
      throw (IO.userError s!"PublicReaderGuardRegression ({label}): expected {repr expected}, got {repr e}")

private def componentStop (a : Ob.top ⟶ Ob.nat) :
    Except ReadbackError (CompReadback a) :=
  .error (.unsupportedMorph "component callback reached")

def run : IO Unit := do
  let m := sharedIdentity 128
  let pt : Ob.top ⟶ Ob.nat := m ∘ Mor.zero
  let pair : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair pt pt
  expectError "readbackNat shared input" .outOfFuel (readbackNat pt 0 0)
  expectError "readbackNatPair shared input" .outOfFuel (readbackNatPair pair 0 0)
  expectError "readbackPoint Nat shared input" .outOfFuel (readbackPoint natP pt 0 0)
  expectError "readbackPoint product shared input" .outOfFuel (readbackPoint pairP pair 0 0)
  expectError "readbackProd shared input" (.unsupportedMorph "component callback reached")
    (readbackProd pair componentStop componentStop)

  let imp : Ob.top ⟶ Ob.nat := m ∘ impureNatPoint
  let impPair : Ob.top ⟶ (Ob.nat ×ₜ Ob.nat) := Mor.pair pt imp
  expectError "readbackNat AC rejection" .impureTerm (readbackNat imp 0 0)
  expectError "readbackNatPair AC rejection" .impureTerm (readbackNatPair impPair 0 0)
  expectError "readbackPoint Nat AC rejection" .impureTerm (readbackPoint natP imp 0 0)
  expectError "readbackPoint product AC rejection" .impureTerm (readbackPoint pairP impPair 0 0)
  expectError "readbackProd AC rejection before callback" .impureTerm
    (readbackProd impPair componentStop componentStop)

  -- Shallow positive control confirms crossing the fast guard preserves normal readback.
  let small : Ob.top ⟶ Ob.nat := sharedIdentity 4 ∘ Mor.numeral 7
  match readbackNat small 128 0 with
  | .error e => throw (IO.userError s!"PublicReaderGuardRegression: small positive control failed: {repr e}")
  | .ok r =>
    if r.val != 7 then
      throw (IO.userError "PublicReaderGuardRegression: small positive control returned wrong numeral")
  IO.println "PublicReaderGuardRegression passed."

#eval run

end PublicReaderGuardRegression
