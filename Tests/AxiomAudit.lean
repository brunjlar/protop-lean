import Lean
import Protop

set_option relaxedAutoImplicit false

open Lean

-- ============================================================
-- 1. Fail-Closed Transitive Axiom Audit
-- ============================================================

private def standardFoundationalAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def zeroAxiomDecls : List Name :=
  [ ``Protop.VM.compileMor
  , ``Protop.VM.compileProof
  , ``Protop.VM.compileMor_eq
  , ``Protop.VM.compileProof_eq
  , ``Protop.VM.compileMor_isClosed
  , ``Protop.VM.compileProof_isClosed
  , ``Protop.Mor.delayOther
  , ``Protop.Proof.delayFalse
  , ``Protop.Proof.imElimParam
  , ``Protop.Proof.diagElim
  , ``Protop.Mor.imDescParam
  , ``Protop.Proof.imDescParamBeta
  , ``Protop.AC.acNatLogicValid
  , ``Protop.Internal.existsₜ
  , ``Protop.Internal.proofOfEq
  , ``Protop.Analysis.natDivModSpec
  , ``Protop.Analysis.isqrtSpec
  , ``Protop.Analysis.sqrt2C_sq
  , ``Protop.Analysis.sqrt2C_sq_isPure
  , ``Protop.Analysis.dedekindToCauchy
  , ``Protop.Analysis.cauchyToDedekind_dedekindToCauchy
  , ``Protop.Analysis.dedekindToCauchy_cauchyToDedekind
  , ``Protop.Analysis.sqrt2D_sq
  , ``Protop.Analysis.realDLimSpec
  , ``Protop.Analysis.realCLimSpec
  , ``Protop.Analysis.Examples.exFloor10Sqrt2C_isPure
  , ``Protop.Analysis.Examples.exRoundSqrt2CSq_isPure
  , ``Protop.Analysis.Examples.exRound10Sqrt2C_isPure
  , ``Protop.Analysis.Examples.exRoundSqrt2DSq_not_pure
  , ``Protop.Analysis.Examples.exRound10Sqrt2D_not_pure
  , ``Protop.Canonicity.Mor.ofPureRawTyped
  , ``Protop.Canonicity.Proof.ofPureRawTyped
  , ``Protop.Analysis.realDRingOps
  , ``Protop.Analysis.realDRingOps_isPure
  , ``Protop.Analysis.realCRingOps
  , ``Protop.Analysis.realCRingOps_isPure
  , ``Protop.Analysis.realDInv
  , ``Protop.Analysis.realDInv_isPure
  , ``Protop.Analysis.realDInvSpec
  , ``Protop.Analysis.realDInvSpec_isPure
  , ``Protop.Analysis.realCInv
  , ``Protop.Analysis.realCInv_isPure
  , ``Protop.Analysis.realCInvSpec
  , ``Protop.Analysis.realCInvSpec_isPure
  , ``Protop.Analysis.cauchyToDedekindInv
  , ``Protop.Analysis.cauchyToDedekindInv_isPure
  , ``Protop.Analysis.modMonotone
  , ``Protop.Analysis.modMonotone_isPure
  , ``Protop.Analysis.realDModLim
  , ``Protop.Analysis.realDModLim_isPure
  , ``Protop.Analysis.realDModLimSpec
  , ``Protop.Analysis.realDModLimSpec_isPure
  , ``Protop.Analysis.realCModRatLim
  , ``Protop.Analysis.realCModRatLim_isPure
  , ``Protop.Analysis.realCModRatLimSpec
  , ``Protop.Analysis.realCModRatLimSpec_isPure
  , ``Protop.Canonicity.checkWfOb
  , ``Protop.Canonicity.inferWfMor
  , ``Protop.Canonicity.inferWfProof
  , ``Protop.Canonicity.verifyPureProof
  , ``Protop.Canonicity.certifyPureProof
  , ``Protop.Canonicity.checkWfOb_complete
  , ``Protop.Canonicity.inferWfMor_complete
  , ``Protop.Canonicity.inferWfProof_complete
  , ``Protop.Canonicity.verifyPureProof_complete
  , ``Protop.Canonicity.certifyPureProof_complete
  , ``Protop.Canonicity.rawProofNodeCount
  , ``Protop.Canonicity.evalNorm
  , ``Protop.Canonicity.readbackNatPure
  , ``Protop.Canonicity.readbackNat
  , ``Protop.Canonicity.readbackProd
  , ``Protop.Canonicity.readbackNatPair
  , ``Protop.Canonicity.readbackNatCoprod
  , ``Protop.Canonicity.readbackNat_pureEq
  , ``Protop.Canonicity.readbackNat_impure
  , ``Protop.Canonicity.readbackNat_verifyPureProof
  -- Track A2: real square root, internal complex numbers & constructive approximate FTA
  , ``Protop.Analysis.realDSqrt
  , ``Protop.Analysis.realDSqrt_isPure
  , ``Protop.Analysis.realCSqrt
  , ``Protop.Analysis.realCSqrt_isPure
  , ``Protop.Analysis.cauchyToDedekindSqrt
  , ``Protop.Analysis.cauchyToDedekindSqrt_isPure
  , ``Protop.Analysis.realCSqrtTwo_eq_sqrt2C
  , ``Protop.Analysis.realCSqrtTwo_eq_sqrt2C_isPure
  , ``Protop.Analysis.complexRingOps
  , ``Protop.Analysis.complexRingOps_isPure
  , ``Protop.Analysis.complexAbsMor
  , ``Protop.Analysis.complexAbsMor_isPure
  , ``Protop.Analysis.complexInv
  , ``Protop.Analysis.complexInv_isPure
  , ``Protop.Analysis.complexInvSpec
  , ``Protop.Analysis.complexInvSpec_isPure
  , ``Protop.Analysis.complexSlitSqrt
  , ``Protop.Analysis.complexSlitSqrt_isPure
  , ``Protop.Analysis.complexSlitSqrtSpec
  , ``Protop.Analysis.complexSlitSqrtSpec_isPure
  , ``Protop.Analysis.complexSqrtExistsOfApart
  , ``Protop.Analysis.complexSqrtExistsOfApart_isPure
  , ``Protop.Analysis.complexSqrtApprox
  , ``Protop.Analysis.complexSqrtApprox_isPure
  , ``Protop.Analysis.complexQuadSlitRoot
  , ``Protop.Analysis.complexQuadSlitRoot_isPure
  , ``Protop.Analysis.complexQuadSlitRootSpec
  , ``Protop.Analysis.complexQuadSlitRootSpec_isPure
  , ``Protop.Analysis.complexQuadExistsOfApart
  , ``Protop.Analysis.complexQuadExistsOfApart_isPure
  , ``Protop.Analysis.rootOfUnityPow2
  , ``Protop.Analysis.rootOfUnityPow2_isPure
  , ``Protop.Analysis.complexSlitPow2Root
  , ``Protop.Analysis.complexSlitPow2Root_isPure
  , ``Protop.Analysis.complexPow2RootExistsOfApart
  , ``Protop.Analysis.complexPow2RootExistsOfApart_isPure
  , ``Protop.Analysis.complexUnitDir
  , ``Protop.Analysis.complexUnitDir_isPure
  , ``Protop.Analysis.polyEvalMor
  , ``Protop.Analysis.polyEvalMor_isPure
  , ``Protop.Analysis.polyDivLinearSpec
  , ``Protop.Analysis.polyDivLinearSpec_isPure
  , ``Protop.Analysis.polyRootFactor
  , ``Protop.Analysis.polyRootFactor_isPure
  , ``Protop.Analysis.complexQuadFactorOfApart
  , ``Protop.Analysis.complexQuadFactorOfApart_isPure
  , ``Protop.Analysis.polyShiftSpec
  , ``Protop.Analysis.polyShiftSpec_isPure
  , ``Protop.Analysis.polyScanKneser
  , ``Protop.Analysis.polyScanKneser_isPure
  , ``Protop.Analysis.complexPolyDescent
  , ``Protop.Analysis.complexPolyDescent_isPure
  , ``Protop.Analysis.complexPolyDescentIter
  , ``Protop.Analysis.complexPolyDescentIter_isPure
  , ``Protop.Analysis.complexFTA_approx
  , ``Protop.Analysis.complexFTA_approx_isPure
  , ``Protop.Analysis.complexFTA_approx_monic
  , ``Protop.Analysis.complexFTA_approx_monic_isPure
  , ``Protop.Analysis.complexFTA_inf_zero
  , ``Protop.Analysis.complexFTA_inf_zero_isPure
  -- Zero-axiom VM, DAG proof verifier/converter, & core completeness
  , ``Protop.VM.lookupEnv
  , ``Protop.VM.step
  , ``Protop.VM.runLoop
  , ``Protop.VM.runFuel
  , ``Protop.VM.evalNatWithSteps
  , ``Protop.VM.evalNat
  , ``Protop.Canonicity.verifyDagCert
  , ``Protop.Canonicity.verifyDagCertEndpoints
  , ``Protop.Canonicity.verifyDagCertEndpointsWf
  , ``Protop.Canonicity.certifyDagCert
  , ``Protop.Canonicity.rawProofToDag
  , ``Protop.Canonicity.dagCertStats
  , ``Protop.Canonicity.rawProofTotalNodeCount
  , ``Protop.Canonicity.isCoreReadbackMor
  , ``Protop.Canonicity.evalNorm_core_no_unsupported
  , ``Protop.Canonicity.readbackNat_core_no_unsupported
  -- Stage 2: boundary contracts, direct Cauchy order primitives, & pure certified FTA solver
  , ``Protop.Analysis.modMonotoneMono
  , ``Protop.Analysis.ratSqrtApproxBounds
  , ``Protop.Analysis.realDSqrtZeroOfNonpos
  , ``Protop.Analysis.realDSqrtSq
  , ``Protop.Analysis.realDSqrtUnique
  , ``Protop.Analysis.realDSqrtLaws_isPure
  , ``Protop.Analysis.realCSqrtZeroOfNonpos
  , ``Protop.Analysis.realCSqrtSq
  , ``Protop.Analysis.realCSqrtUnique
  , ``Protop.Analysis.realCSqrtLaws_isPure
  , ``Protop.Analysis.realCAddLtMonoRUniv
  , ``Protop.Analysis.realCAddLtMonoRUniv_isPure
  , ``Protop.Analysis.realCLtLocatedUniv
  , ``Protop.Analysis.realCLtLocatedUniv_isPure
  , ``Protop.Analysis.realCAddLtMonoR
  , ``Protop.Analysis.realCSubPosIff
  , ``Protop.Analysis.realCLtLocated
  , ``Protop.Analysis.realCLtLocated_isPure
  , ``Protop.Analysis.condObj
  , ``Protop.Analysis.condObj_isPure
  , ``Protop.Analysis.intNormT
  , ``Protop.Analysis.intNormT_isPure
  , ``Protop.Analysis.intNormEq
  , ``Protop.Analysis.intNormEq_isPure
  , ``Protop.Analysis.ratCOfDyadic
  , ``Protop.Analysis.ratCOfDyadic_isPure
  , ``Protop.Analysis.complexOfRatCMor
  , ``Protop.Analysis.complexOfRatCMor_isPure
  , ``Protop.Analysis.complexOfIntCMor
  , ``Protop.Analysis.complexOfIntCMor_isPure
  , ``Protop.Analysis.complexSeqOfIntCMor
  , ``Protop.Analysis.complexSeqOfIntCMor_isPure
  , ``Protop.Analysis.homPolyEvalMor
  , ``Protop.Analysis.homPolyEvalMor_isPure
  , ``Protop.Analysis.homPolyEval_spec
  , ``Protop.Analysis.homPolyEval_spec_isPure
  , ``Protop.Analysis.homIsSmall
  , ``Protop.Analysis.homIsSmall_isPure
  , ``Protop.Analysis.homIsSmall_sound
  , ``Protop.Analysis.homIsSmall_sound_isPure
  , ``Protop.Analysis.homPolyDescentStepMor
  , ``Protop.Analysis.homPolyDescentStepMor_isPure
  , ``Protop.Analysis.complexFTASolveDyadic
  , ``Protop.Analysis.complexFTASolveDyadic_isPure
  , ``Protop.Analysis.complexFTASolveRat
  , ``Protop.Analysis.complexFTASolveRat_isPure
  , ``Protop.Analysis.complexFTASolveCert
  , ``Protop.Analysis.complexFTASolveCert_isPure
  , ``Protop.Analysis.complexFTASolveRat_sound
  , ``Protop.Analysis.complexFTASolveRat_sound_isPure
  , ``Protop.FreeTopos.imageLift
  , ``Protop.FreeTopos.imageParamMap
  , ``Protop.FreeTopos.imageLift_isPure
  , ``Protop.FreeTopos.imageParamMap_isPure
  , ``Protop.FreeTopos.imageParamMap_cancel
  , ``Protop.FreeTopos.imageParamMap_cancel_isPure
  , ``Protop.FreeTopos.imDescParam_unique
  , ``Protop.FreeTopos.imDescParam_unique_isPure
  , ``Protop.FreeTopos.imDescParam_witnessIndependent
  , ``Protop.FreeTopos.imDescParam_witnessIndependent_isPure
  , ``Protop.FreeTopos.fib_witnessIndependent
  , ``Protop.FreeTopos.fib_witnessIndependent_isPure
  , ``Protop.FreeTopos.chi_witnessIndependent
  , ``Protop.FreeTopos.chi_witnessIndependent_isPure
  , ``Protop.FreeTopos.omegaOf_witnessIndependent
  , ``Protop.FreeTopos.omegaOf_witnessIndependent_isPure
  , ``Protop.FreeTopos.imImpred
  , ``Protop.FreeTopos.imImpred_isPure
  , ``Protop.FreeTopos.im_entails_imImpred
  , ``Protop.FreeTopos.im_entails_imImpred_isPure
  , ``Protop.FreeTopos.imImpred_entails_im
  , ``Protop.FreeTopos.imImpred_entails_im_isPure
  , ``Protop.FreeTopos.im_eq_impredicative
  , ``Protop.FreeTopos.im_eq_impredicative_isPure
  , ``Protop.Canonicity.evalObsEq_fuel_mono
  , ``Protop.Canonicity.evalNorm_fuel_mono
  , ``Protop.Canonicity.evalNorm_nonFuel_mono
  , ``Protop.Canonicity.readbackNat_fuel_mono
  , ``Protop.Canonicity.readbackNat_nonFuel_mono
  , ``Protop.Canonicity.readbackNatPair_fuel_mono
  , ``Protop.Canonicity.runDoublingFuel
  , ``Protop.Canonicity.runDoublingFuel_mono
  , ``Protop.Canonicity.runDoublingFuel_reaches
  , ``Protop.Canonicity.readbackNatAuto
  , ``Protop.Canonicity.readbackNatPairAuto
  , ``Protop.Canonicity.evalNorm_core_terminates
  , ``Protop.Canonicity.readbackNat_core_terminates
  , ``Protop.Canonicity.ExecSubterminalRep.decodeRaw
  , ``Protop.Canonicity.execPointSpec
  , ``Protop.Canonicity.ExecPointRep.decode
  , ``Protop.Canonicity.expEtaProof
  , ``Protop.Canonicity.truthFiberBangMono
  , ``Protop.Canonicity.truthFiberChiRecover
  , ``Protop.Canonicity.quoteNormValRaw
  , ``Protop.Canonicity.readbackPointPure
  , ``Protop.Canonicity.readbackPoint
  , ``Protop.Canonicity.readbackPointAuto
  , ``Protop.Canonicity.readbackPoint_impure
  , ``Protop.Canonicity.readbackPoint_pureEq
  , ``Protop.Canonicity.readbackPoint_verifyPureProof
  , ``Protop.Canonicity.readbackPoint_nonFuel_mono
  , ``Protop.Canonicity.readbackPoint_fuel_mono
  , ``Protop.Canonicity.readbackPointAuto_rounds_mono
  , ``Protop.Canonicity.DagBuilder.empty
  , ``Protop.Canonicity.DagBuilder.size
  , ``Protop.Canonicity.DagBuilder.toDagCert
  , ``Protop.Canonicity.DagBuilder.toEndpointSpec
  , ``Protop.Canonicity.verifyEndpointDag
  , ``Protop.Canonicity.verifyDagCertPrefix
  , ``Protop.Canonicity.verifyDagCertPrefix_implies_endpoint_valid
  , ``Protop.Canonicity.verifyDagCertPrefix_spec_eq
  , ``Protop.Canonicity.verifyDagCertPrefixFor
  , ``Protop.Canonicity.verifyDagCertAgainstDag
  , ``Protop.Canonicity.verifyDagCertAgainstDag_implies_endpoint_valid
  , ``Protop.Canonicity.verifyDagCertAgainstDag_spec_eq
  , ``Protop.Canonicity.verifyDagCertAgainstDagFor
  , ``Protop.Analysis.complexFTASolveWithStatus
  , ``Protop.Analysis.complexFTASolveWithStatus_isPure
  , ``Protop.Analysis.complexFTASolveWithStatus_sound
  , ``Protop.Analysis.complexFTASolveWithStatus_sound_isPure
  , ``Protop.Analysis.szudzikPairMor
  , ``Protop.Analysis.szudzikPairMor_isPure
  , ``Protop.Analysis.szudzikUnpairMor
  , ``Protop.Analysis.szudzikUnpairMor_isPure
  , ``Protop.Analysis.szudzikUnpair_pair
  , ``Protop.Analysis.szudzikUnpair_pair_isPure
  , ``Protop.Analysis.intToNatMor
  , ``Protop.Analysis.intToNatMor_isPure
  , ``Protop.Analysis.natToIntMor
  , ``Protop.Analysis.natToIntMor_isPure
  , ``Protop.Analysis.natToInt_intToNat
  , ``Protop.Analysis.natToInt_intToNat_isPure
  , ``Protop.Analysis.encodeDyadicMor
  , ``Protop.Analysis.encodeDyadicMor_isPure
  , ``Protop.Analysis.enumDyadicMor
  , ``Protop.Analysis.enumDyadicMor_isPure
  , ``Protop.Analysis.enumDyadic_encodeDyadic
  , ``Protop.Analysis.enumDyadic_encodeDyadic_isPure
  , ``Protop.Analysis.evalCandSmallMor
  , ``Protop.Analysis.evalCandSmallMor_isPure
  , ``Protop.Analysis.fairEnumStepMor
  , ``Protop.Analysis.fairEnumStepMor_isPure
  , ``Protop.Analysis.fairEnumLoopCurried
  , ``Protop.Analysis.fairEnumLoopCurried_isPure
  , ``Protop.Analysis.complexFTASolveEnumDyadic
  , ``Protop.Analysis.complexFTASolveEnumDyadic_isPure
  , ``Protop.Analysis.complexFTASolveEnumCert
  , ``Protop.Analysis.complexFTASolveEnumCert_isPure
  , ``Protop.Analysis.complexFTASolveFairDyadic
  , ``Protop.Analysis.complexFTASolveFairDyadic_isPure
  , ``Protop.Analysis.complexFTASolveFair
  , ``Protop.Analysis.complexFTASolveFair_isPure
  , ``Protop.Analysis.complexFTASolveFairCert
  , ``Protop.Analysis.complexFTASolveFairCert_isPure
  , ``Protop.Analysis.complexFTASolveFairWithStatus
  , ``Protop.Analysis.complexFTASolveFairWithStatus_isPure
  , ``Protop.Analysis.complexFTASolveFair_sound
  , ``Protop.Analysis.complexFTASolveFair_sound_isPure
  , ``Protop.Analysis.complexFTASolveFairWithStatus_sound
  , ``Protop.Analysis.complexFTASolveFairWithStatus_sound_isPure
  , ``Protop.Analysis.realCApproxInt
  , ``Protop.Analysis.realCApproxInt_isPure
  , ``Protop.Analysis.complexDyadicApprox
  , ``Protop.Analysis.complexDyadicApprox_isPure
  , ``Protop.Analysis.homIsSmall_of_complexAbs_lt_half
  , ``Protop.Analysis.homIsSmall_of_complexAbs_lt_half_isPure
  , ``Protop.Analysis.complexFTASolveFair_complete
  , ``Protop.Analysis.complexFTASolveFair_complete_isPure
  , ``Protop.Analysis.complexFTASolveFairWithStatus_complete
  , ``Protop.Analysis.complexFTASolveFairWithStatus_complete_isPure
  , ``Protop.Canonicity.expDecodeMor
  , ``Protop.Canonicity.expEncodeMor
  , ``Protop.Canonicity.exp_beta_pure
  , ``Protop.Canonicity.exp_eta_pure
  , ``Protop.Canonicity.truthFiberObj
  , ``Protop.Canonicity.inlMono_isPure
  , ``Protop.Canonicity.inrMono_isPure
  , ``Protop.Internal.memSingleton_isPure
  , ``Protop.Internal.memEmptySet_isPure
  , ``Protop.Internal.singletonNeEmpty_isPure
  , ``Protop.Internal.compIncInl_isPure
  , ``Protop.Internal.compIncInr_isPure
  , ``Protop.Internal.inlNeInr_isPure
  , ``Protop.Internal.eqInlNeInr_isPure
  , ``Protop.Internal.coprodInd_isPure
  , ``Protop.Internal.copair1_isPure
  , ``Protop.Internal.copair2_isPure
  , ``Protop.Canonicity.ProdPointReadback
  , ``Protop.Canonicity.readbackProdPoint
  , ``Protop.Canonicity.readbackProdPointAuto
  , ``Protop.Canonicity.readbackProdPoint_impure
  , ``Protop.Canonicity.readbackProdPoint_pureEq
  , ``Protop.Canonicity.readbackProdPoint_verifyPureProof
  , ``Protop.Canonicity.readbackProdPoint_nonFuel_mono
  , ``Protop.Canonicity.readbackProdPoint_fuel_mono
  , ``Protop.Canonicity.readbackProdPointAuto_rounds_mono
  , ``Protop.Canonicity.CoprodReadback
  , ``Protop.Canonicity.coprodTag
  , ``Protop.Canonicity.coprodTag_isPure
  , ``Protop.Canonicity.coprodTagInl
  , ``Protop.Canonicity.coprodTagInl_isPure
  , ``Protop.Canonicity.coprodTagInr
  , ``Protop.Canonicity.coprodTagInr_isPure
  , ``Protop.Canonicity.coprodChiInlEqTagZero
  , ``Protop.Canonicity.coprodChiInlEqTagZero_isPure
  , ``Protop.Canonicity.coprodChiInrEqTagNonZero
  , ``Protop.Canonicity.coprodChiInrEqTagNonZero_isPure
  , ``Protop.Canonicity.coprodLeftProof
  , ``Protop.Canonicity.coprodLeftProof_isPure
  , ``Protop.Canonicity.coprodRightProof
  , ``Protop.Canonicity.coprodRightProof_isPure
  , ``Protop.Canonicity.readbackCoprod
  , ``Protop.Canonicity.readbackCoprodAuto
  , ``Protop.Canonicity.readbackCoprod_impure
  , ``Protop.Canonicity.readbackCoprod_pureEq
  , ``Protop.Canonicity.readbackCoprod_verifyPureProof
  , ``Protop.Canonicity.readbackCoprod_nonFuel_mono
  , ``Protop.Canonicity.readbackCoprod_fuel_mono
  , ``Protop.Canonicity.readbackCoprodAuto_rounds_mono
  , ``Protop.Canonicity.fastPureOb
  , ``Protop.Canonicity.fastPureMor
  , ``Protop.Canonicity.fastPureProof
  , ``Protop.Canonicity.fastPureOb_spec
  , ``Protop.Canonicity.fastPureMor_spec
  , ``Protop.Canonicity.fastPureProof_spec
  , ``Protop.Canonicity.fastPureMor_eq_isPure
  , ``Protop.Canonicity.checkPureMorFastAux
  , ``Protop.Canonicity.checkPureMorFast
  , ``Protop.Canonicity.checkPureMorFast_true
  , ``Protop.Canonicity.checkPureMorFast_false
  , ``Protop.Canonicity.checkPureMor_true
  , ``Protop.Canonicity.checkPureMor_false
  , ``Protop.Canonicity.checkPureMorFast_eq_checkPureMor
  , ``Protop.Canonicity.skelObEq
  , ``Protop.Canonicity.skelMorEq
  , ``Protop.Canonicity.skelProofEq
  , ``Protop.Canonicity.skelObEq_refl
  , ``Protop.Canonicity.skelMorEq_refl
  , ``Protop.Canonicity.skelProofEq_refl
  , ``Protop.Canonicity.skelObEq_sound
  , ``Protop.Canonicity.skelMorEq_sound
  , ``Protop.Canonicity.skelProofEq_sound
  , ``Protop.Canonicity.wfEqOb?
  , ``Protop.Canonicity.wfEqOb?_self
  , ``Protop.Canonicity.wfEqOb?_eq
  , ``Protop.Canonicity.wfEqMorFull?
  , ``Protop.Canonicity.wfEqMorFull?_self
  , ``Protop.Canonicity.wfEqMorFull?_eq_isSome
  , ``Protop.Canonicity.wfEqMor?
  , ``Protop.Canonicity.wfEqMor?_self
  , ``Protop.Canonicity.wfEqMor?_eq
  , ``Protop.Canonicity.wfEqProof?
  , ``Protop.Canonicity.wfEqProof?_self
  , ``Protop.Canonicity.wfEqProof?_eq_isSome
  , ``Protop.Canonicity.fastEqMor
  , ``Protop.Canonicity.fastEqOb
  , ``Protop.Canonicity.fastEqMor_eq
  , ``Protop.Canonicity.fastEqOb_eq
  ]

private def standardAxiomDecls : List Name :=
  [ ``Protop.Eff.Steps.of_stripState
  , ``Protop.Eff.EvalClosedApp.to_evalNat
  , ``Protop.Eff.natSqrtVal_spec
  , ``Protop.Eff.wfMor_sound
  , ``Protop.Eff.wfProof_sound
  , ``Protop.Eff.soundMor
  , ``Protop.Eff.soundProof
  , ``Protop.Eff.adequacy_nat
  , ``Protop.Eff.adequacy
  , ``Protop.Eff.eval_eq_of_proof
  , ``Protop.Eff.numeral_injective
  , ``Protop.Eff.consistent
  , ``Protop.Eff.soundProof_acNat
  , ``Protop.Canonicity.pure_canonicity_nat
  , ``Protop.Canonicity.pure_canonicity_nat_eq_sem
  , ``Protop.Canonicity.pure_eval_reflects
  , ``Protop.Canonicity.pureReadbackNat
  , ``Protop.Canonicity.pureHomTopNatEquiv
  , ``Protop.Canonicity.pure_im_existence
  , ``Protop.Canonicity.pure_exists_witness
  , ``Protop.Canonicity.pureEq_iff_same_successful_outputs
  , ``Protop.Canonicity.pure_canonicity_nat_pair
  , ``Protop.Canonicity.pure_disjunction
  , ``Protop.Canonicity.pure_canonicity_prod
  , ``Protop.Canonicity.pure_canonicity_coprod
  , ``Protop.Canonicity.pure_canonicity_nat_coprod
  , ``Protop.Canonicity.pure_coprod_disjoint
  , ``Protop.Canonicity.readbackNat_eq_sem
  , ``Protop.Canonicity.readbackNat_eq_evalNat
  , ``Protop.Canonicity.readbackNatPair_eq_sem
  , ``Protop.FreeTopos.pureToposWithNNO
  , ``Protop.FreeTopos.imageParamMap_isEpi
  , ``Protop.FreeTopos.im_eq_impredicative_hom
  , ``Protop.FreeTopos.StdTopos.ofToposWithNNO
  , ``Protop.FreeTopos.interpretFunctorOfTopos
  , ``Protop.FreeTopos.canonicalNatIso
  , ``Protop.FreeTopos.canonicalNatIso_unique
  , ``Protop.FreeTopos.pureCat_isBiInitial
  , ``Protop.Canonicity.PointPresentation.toPoint
  , ``Protop.Canonicity.PointPresentation.toPoint_injective
  , ``Protop.Canonicity.PointPresentation.toPoint_surjective
  , ``Protop.Canonicity.PointPresentation.equiv
  , ``Protop.Canonicity.PointPresentation.covers_mor
  , ``Protop.Canonicity.terminalPresentation
  , ``Protop.Canonicity.natPresentation
  , ``Protop.Canonicity.natPresentation_decode_of_evalNat
  , ``Protop.Canonicity.expPresentation
  , ``Protop.Canonicity.subterminal_iff_parallel_eq
  , ``Protop.Canonicity.natPure_not_subterminal
  , ``Protop.Canonicity.subterminalChar_truthFiber
  , ``Protop.Canonicity.truthFiber_subterminalChar_rel
  , ``Protop.Canonicity.subterminalChar_eq_iff
  , ``Protop.Canonicity.omegaPresentation
  , ``Protop.Canonicity.pullbackPresentation
  , ``Protop.Canonicity.representation
  , ``Protop.Canonicity.pointRepresentationEquiv
  , ``Protop.Canonicity.pointRepresentation_covers
  , ``Protop.Canonicity.representation_top
  , ``Protop.Canonicity.representation_nat
  , ``Protop.Canonicity.representation_omega
  , ``Protop.Canonicity.representation_exp
  , ``Protop.Canonicity.representation_fib
  , ``Protop.Canonicity.prodPresentation
  , ``Protop.Canonicity.prodRepEquivPullback
  , ``Protop.Canonicity.coprodPresentation
  , ``Protop.Canonicity.evalNorm_terminates
  , ``Protop.Canonicity.readbackNat_terminates
  , ``Protop.Canonicity.readbackNatPair_terminates
  , ``Protop.Canonicity.evalNorm_no_nonfuel_error
  , ``Protop.Canonicity.readbackNat_no_nonfuel_error
  , ``Protop.Canonicity.readbackNatPair_no_nonfuel_error
  , ``Protop.Canonicity.readbackNatAuto_terminates
  , ``Protop.Canonicity.readbackNatPairAuto_terminates
  , ``Protop.Canonicity.readbackPoint_terminates
  , ``Protop.Canonicity.readbackPoint_no_nonfuel_error
  , ``Protop.Canonicity.readbackPointAuto_terminates
  , ``Protop.Canonicity.ExecPointRep.toRep
  , ``Protop.Canonicity.execPointRep_decode_bridge
  , ``Protop.Canonicity.readbackPoint_represents
  , ``Protop.Canonicity.readbackPoint_equiv_symm
  , ``Protop.Canonicity.readbackPoint_equiv_inv
  , ``Protop.Canonicity.readbackProdPoint_terminates
  , ``Protop.Canonicity.readbackProdPoint_no_nonfuel_error
  , ``Protop.Canonicity.readbackProdPointAuto_terminates
  , ``Protop.Canonicity.ProdPointReadback.toProductRep
  , ``Protop.Canonicity.readbackProdPoint_represents
  , ``Protop.Canonicity.readbackProdPoint_equiv_inv
  , ``Protop.Canonicity.readbackCoprod_terminates
  , ``Protop.Canonicity.readbackCoprod_no_nonfuel_error
  , ``Protop.Canonicity.readbackCoprodAuto_terminates
  , ``Protop.Canonicity.CoprodReadback.toCoprodRep
  , ``Protop.Canonicity.readbackCoprod_represents
  , ``Protop.Canonicity.readbackCoprod_equiv_inv
  ]

private def auditDecl (decl : Name) (allowed : List Name) : MetaM Unit := do
  let env ← getEnv
  unless env.contains decl do
    throwError "axiom audit error: unknown declaration `{decl}`"
  let axioms ← collectAxioms decl
  let disallowed := axioms.filter fun ax => !allowed.contains ax
  unless disallowed.isEmpty do
    throwError "axiom audit error for `{decl}`: disallowed axioms {disallowed.toList}"

#eval (do
  for d in zeroAxiomDecls do
    auditDecl d []
  for d in standardAxiomDecls do
    auditDecl d standardFoundationalAxioms
  IO.println s!"Axiom audit passed: {zeroAxiomDecls.length} zero-axiom declarations, {standardAxiomDecls.length} standard-axiom declarations."
  : MetaM Unit)

-- ============================================================
-- 2. Explicit Pure vs. AC_ℕ Object-Language Separation
-- ============================================================

-- Lean host-axiom freedom (`collectAxioms = []`) is distinct from Protop's
-- pure elementary-topos fragment (`isPure = true`). These compile-time checks
-- enforce the separation explicitly.
example : Protop.Analysis.sqrt2C_sq.isPure = true :=
  Protop.Analysis.sqrt2C_sq_isPure

example : Protop.Analysis.Examples.exFloor10Sqrt2C.isPure = true :=
  Protop.Analysis.Examples.exFloor10Sqrt2C_isPure

example : Protop.Analysis.Examples.exRoundSqrt2CSq.isPure = true :=
  Protop.Analysis.Examples.exRoundSqrt2CSq_isPure

example : Protop.Analysis.Examples.exRound10Sqrt2C.isPure = true :=
  Protop.Analysis.Examples.exRound10Sqrt2C_isPure

example : Protop.Analysis.Examples.exRoundSqrt2DSq.isPure = false :=
  Protop.Analysis.Examples.exRoundSqrt2DSq_not_pure

example : Protop.Analysis.Examples.exRound10Sqrt2D.isPure = false :=
  Protop.Analysis.Examples.exRound10Sqrt2D_not_pure

example : Protop.Analysis.realDRingOps.isPure = true :=
  Protop.Analysis.realDRingOps_isPure

example : Protop.Analysis.realCRingOps.isPure = true :=
  Protop.Analysis.realCRingOps_isPure

example : Protop.Analysis.realDInv.isPure = true :=
  Protop.Analysis.realDInv_isPure

example : Protop.Analysis.realDInvSpec.isPure = true :=
  Protop.Analysis.realDInvSpec_isPure

example : Protop.Analysis.realCInv.isPure = true :=
  Protop.Analysis.realCInv_isPure

example : Protop.Analysis.realCInvSpec.isPure = true :=
  Protop.Analysis.realCInvSpec_isPure

example : Protop.Analysis.modMonotone.isPure = true :=
  Protop.Analysis.modMonotone_isPure

example : Protop.Analysis.realDModLim.isPure = true :=
  Protop.Analysis.realDModLim_isPure

example : Protop.Analysis.realDModLimSpec.isPure = true :=
  Protop.Analysis.realDModLimSpec_isPure

example : Protop.Analysis.realCModRatLim.isPure = true :=
  Protop.Analysis.realCModRatLim_isPure

example : Protop.Analysis.realCModRatLimSpec.isPure = true :=
  Protop.Analysis.realCModRatLimSpec_isPure

example : Protop.Analysis.realDSqrt.isPure = true :=
  Protop.Analysis.realDSqrt_isPure

example : Protop.Analysis.realCSqrt.isPure = true :=
  Protop.Analysis.realCSqrt_isPure

example : Protop.Analysis.complexRingOps.isPure = true :=
  Protop.Analysis.complexRingOps_isPure

example : Protop.Analysis.complexAbsMor.isPure = true :=
  Protop.Analysis.complexAbsMor_isPure

example : Protop.Analysis.complexInv.isPure = true :=
  Protop.Analysis.complexInv_isPure

example : Protop.Analysis.complexInvSpec.isPure = true :=
  Protop.Analysis.complexInvSpec_isPure

example : Protop.Analysis.complexSlitSqrt.isPure = true :=
  Protop.Analysis.complexSlitSqrt_isPure

example : Protop.Analysis.complexSlitSqrtSpec.isPure = true :=
  Protop.Analysis.complexSlitSqrtSpec_isPure

example : Protop.Analysis.polyEvalMor.isPure = true :=
  Protop.Analysis.polyEvalMor_isPure

example : Protop.Analysis.polyShiftMor.isPure = true :=
  Protop.Analysis.polyShiftMor_isPure

example : Protop.Analysis.homPolyEvalMor.isPure = true :=
  Protop.Analysis.homPolyEvalMor_isPure

example : Protop.Analysis.homPolyDescentStepMor.isPure = true :=
  Protop.Analysis.homPolyDescentStepMor_isPure

example : Protop.Analysis.szudzikPairMor.isPure = true :=
  Protop.Analysis.szudzikPairMor_isPure

example : Protop.Analysis.szudzikUnpairMor.isPure = true :=
  Protop.Analysis.szudzikUnpairMor_isPure

example : Protop.Analysis.intToNatMor.isPure = true :=
  Protop.Analysis.intToNatMor_isPure

example : Protop.Analysis.natToIntMor.isPure = true :=
  Protop.Analysis.natToIntMor_isPure

example : Protop.Analysis.encodeDyadicMor.isPure = true :=
  Protop.Analysis.encodeDyadicMor_isPure

example : Protop.Analysis.enumDyadicMor.isPure = true :=
  Protop.Analysis.enumDyadicMor_isPure

example : Protop.Analysis.evalCandSmallMor.isPure = true :=
  Protop.Analysis.evalCandSmallMor_isPure

example : Protop.Analysis.fairEnumStepMor.isPure = true :=
  Protop.Analysis.fairEnumStepMor_isPure

example : Protop.Analysis.fairEnumLoopCurried.isPure = true :=
  Protop.Analysis.fairEnumLoopCurried_isPure
