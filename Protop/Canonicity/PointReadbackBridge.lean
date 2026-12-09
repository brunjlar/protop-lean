import Protop.Canonicity.PointReadback
import Protop.Canonicity.ReadbackTermination
import Protop.Canonicity.Representation

set_option relaxedAutoImplicit false

/-!
# Termination & Representation Bridge for General Five-Shape Point Readback

This module sits in Lean's standard foundational axiom tier
(`[propext, Classical.choice, Quot.sound]`) and proves two main theorem families connecting the
zero-axiom five-shape executable reader `readbackPoint` (`Protop/Canonicity/PointReadback.lean`)
to all-pure normalization (`ReadbackTermination.lean`) and the Uniform Representation Theorem
(`Representation.lean`):

1. **Unconditional All-Pure Point Readback Termination & Error Exclusion (`vmFuel = 0`):**
   - `readbackPoint_terminates`: every pure point `pt : Ob.top ⟶ X.1` terminates under
     `readbackPoint X pt fuel 0` for some finite `fuel`, with no `isCoreReadbackMor` premise.
   - `readbackPoint_no_nonfuel_error`: a pure point can fail at `vmFuel = 0` only with `.outOfFuel`.
   - `readbackPointAuto_terminates`: `readbackPointAuto` reaches `.ok res` after finitely many doubling rounds.

2. **Forgetful Bridge to `PointPresentation` & `pointRepresentationEquiv`:**
   - `ExecPointRep.toRep`: forgets explicit `RawEq` compatibility / syntactic monicity certificates
     to `Representation.lean`'s mathematical `(representation X).Rep`.
   - `execPointRep_decode_bridge` and `readbackPoint_represents` / `readbackPoint_equiv_inv`:
     every certified result `readbackPoint` returns decodes to the exact equivalence class of `pt`
     and matches `(pointRepresentationEquiv X).invFun [pt]` in `Quotient (representation X).setoid`.
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal
open Protop.FreeTopos

-- ============================================================
-- Section 1: Unconditional General Point Readback Termination
-- ============================================================

/-- **Unconditional Termination of General Five-Shape Certified Point Readback**:
    for every pure syntactic object `X : PureOb` and every pure global point `pt : ⊤ ⟶ X`,
    there exist finite `fuel` and `res : PointReadback X pt` such that
    `readbackPoint X pt fuel 0 = .ok res` (with `vmFuel = 0`, no VM fallback, and no
    `isCoreReadbackMor` restriction). -/
theorem readbackPoint_terminates (X : PureOb) (pt : Ob.top ⟶ X.1)
    (hPure : pt.isPure = true) :
    ∃ fuel res, readbackPoint X pt fuel 0 = .ok res := by
  rcases evalNorm_terminates pt.raw pt.wf hPure with ⟨fuel, _, hEval⟩
  refine ⟨fuel, ?_⟩
  cases hOut : readbackPoint X pt fuel 0 with
  | error e =>
    exact False.elim (by
      unfold readbackPoint readbackPointPure at hOut
      rw [checkPureMorFast_true pt.wf hPure] at hOut
      dsimp only at hOut
      erw [hEval] at hOut
      cases hOut)
  | ok resRb => exact ⟨resRb, rfl⟩

/-- **All-Pure Zero-VM Non-`outOfFuel` Error Exclusion (`readbackPoint`)**:
    no pure point `pt : ⊤ ⟶ X` can fail under `readbackPoint X pt fuel 0` with
    `.impureTerm`, `.unsupportedMorph`, `.vmError`, or `.proofCheckFailed`. -/
theorem readbackPoint_no_nonfuel_error (X : PureOb) (pt : Ob.top ⟶ X.1)
    (hPure : pt.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : readbackPoint X pt fuel 0 = .error e) : e = .outOfFuel := by
  unfold readbackPoint readbackPointPure at hErr
  rw [checkPureMorFast_true pt.wf hPure] at hErr
  dsimp only at hErr
  cases hEval : evalNorm fuel 0 (dom := .top) (cod := X.1.raw) pt.raw pt.wf hPure NormVal.top with
  | error e' =>
    erw [hEval] at hErr
    cases hErr
    exact evalNorm_no_nonfuel_error pt.raw pt.wf hPure hEval
  | ok _ =>
    erw [hEval] at hErr
    cases hErr

/-- **Unconditional Eventual Success of Doubling-Fuel Certified Point Readback**:
    for every pure point `pt : ⊤ ⟶ X` and any starting fuel, `readbackPointAuto X pt startFuel maxRounds`
    succeeds with a certified `PointReadback X pt` after finitely many doubling rounds. -/
theorem readbackPointAuto_terminates (X : PureOb) (pt : Ob.top ⟶ X.1)
    (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackPointAuto X pt startFuel maxRounds = .ok res := by
  rcases readbackPoint_terminates X pt hPure with ⟨_, res, hOk⟩
  rcases runDoublingFuel_reaches (fun fuel => readbackPoint X pt fuel 0)
      (fun _ _ _ hle h => readbackPoint_fuel_mono X hle h)
      (fun _ _ hErr => readbackPoint_no_nonfuel_error X pt hPure hErr) hOk startFuel with
    ⟨maxRounds, hAuto⟩
  exact ⟨maxRounds, res, hAuto⟩

-- ============================================================
-- Section 2: Forgetful Bridge to `Representation.lean`
-- ============================================================

private theorem point_transport_eq_mk {X Y : PureOb} (h : X = Y)
    (f : PureMor topPure.1 X.1) (g : PureMor topPure.1 Y.1) (hRaw : f.1.raw = g.1.raw) :
    (h ▸ Quotient.mk (pureMorSetoid topPure.1 X.1) f : Point Y) =
      Quotient.mk (pureMorSetoid topPure.1 Y.1) g := by
  subst h
  exact pureHom_eq_of_raw_eq (X := topPure) (Y := X) hRaw

private theorem pureOb_ofRaw_eq' (X : PureOb) :
    (⟨Ob.ofRaw X.1.raw X.1.wf, X.2⟩ : PureOb) = X :=
  PureOb.ext_raw rfl

private theorem rawOb_fib_isPure_inv_bridge {X Y S : RawOb} {f g : RawMor}
    (h : (RawOb.fib X Y S f g).isPure = true) :
    X.isPure = true ∧ Y.isPure = true ∧ S.isPure = true ∧ f.isPure = true ∧ g.isPure = true :=
  ⟨bool_and_left' (bool_and_left' (bool_and_left' (bool_and_left' h))),
   bool_and_right' (bool_and_left' (bool_and_left' (bool_and_left' h))),
   bool_and_right' (bool_and_left' (bool_and_left' h)),
   bool_and_right' (bool_and_left' h),
   bool_and_right' h⟩

/-- Forget an executable subterminal rep's explicit syntactic kernel-pair proof
    to `Representation.lean`'s categorical `SubterminalRep`. -/
def ExecSubterminalRep.toSubterminalRep (a : ExecSubterminalRep) : SubterminalRep where
  obj := a.obj
  mono :=
    (isMono_iff_rep_kernelPair_eq (X := a.obj) (Y := topPure)
      ⟨Mor.bang a.obj.1, Mor.bang_isPure a.obj.2⟩).mpr ⟨a.mono, a.hMonoPure⟩

theorem subterminalChar_exec_decode (a : ExecSubterminalRep) :
    subterminalChar a.toSubterminalRep =
      Quotient.mk (pureMorSetoid topPure.1 omegaPure.1) ⟨Mor.ofRaw a.decodeRaw a.decodeWf, a.decodePure⟩ := by
  let U := a.obj
  let m : Mor.pi1 (Mor.bang U.1) (Mor.bang U.1) ≅ Mor.pi2 (Mor.bang U.1) (Mor.bang U.1) := a.mono
  let bU : PureMor U.1 topPure.1 := ⟨Mor.bang U.1, Mor.bang_isPure U.2⟩
  let chi₀ : PureMor topPure.1 omegaPure.1 :=
    ⟨Mor.chi m, Mor.chi_isPure (X := U.1) (Y := topPure.1) (f := Mor.bang U.1) (mono := m) bU.2 a.hMonoPure⟩
  let hTrueReflP : (Proof.refl Mor.true).isPure = true := Proof.refl_isPure Mor.true_isPure
  have hPb : IsPullback (C := pureCat)
      (Quotient.mk (pureMorSetoid topPure.1 omegaPure.1) chi₀) truePure (bangPure U) (bangPure U) := by
    refine ⟨pureEq_sound (X := U) (Y := omegaPure) (Proof.chiComm m)
      (Proof.chiComm_isPure (X := U.1) (Y := topPure.1) (f := Mor.bang U.1) (mono := m) bU.2 a.hMonoPure), ?_⟩
    intro Z u v heq
    rcases Quotient.exists_rep u with ⟨u₀, rfl⟩
    rcases Quotient.exists_rep v with ⟨v₀, rfl⟩
    rcases Quotient.exact heq with ⟨pEq, hpEq⟩
    let pBang : (Mor.chi m ∘ u₀.1) ≅ (Mor.true ∘ Mor.bang Z.1) :=
      pEq ⟫ Proof.cong (Proof.refl Mor.true) (Proof.term v₀.1 (Mor.bang Z.1))
    have hpBang : pBang.isPure = true :=
      Proof.trans_isPure hpEq (Proof.cong_isPure hTrueReflP (Proof.term_isPure v₀.2 (Mor.bang_isPure Z.2)))
    let w₀ : PureMor Z.1 U.1 :=
      ⟨Mor.omegaOf m u₀.1 pBang,
        Mor.omegaOf_isPure (f := Mor.bang U.1) (mono := m) bU.2 a.hMonoPure u₀.2 hpBang⟩
    let w : pureCat.Hom Z U := Quotient.mk _ w₀
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · exact pureEq_sound (X := Z) (Y := topPure) (Proof.omegaOfComm m u₀.1 pBang)
        (Proof.omegaOfComm_isPure (f := Mor.bang U.1) (mono := m) a.hMonoPure u₀.2 hpBang)
    · rcases terminal_isTerminal Z with ⟨_, hT⟩
      exact (hT _).trans (hT _).symm
    · intro w' hw1 _
      exact a.toSubterminalRep.mono (hw1.trans
        (pureEq_sound (X := Z) (Y := topPure) (Proof.omegaOfComm m u₀.1 pBang)
          (Proof.omegaOfComm_isPure (f := Mor.bang U.1) (mono := m) a.hMonoPure u₀.2 hpBang)).symm)
  have hChEq : (subterminalChar a.toSubterminalRep : Point omegaPure) =
      Quotient.mk (pureMorSetoid topPure.1 omegaPure.1) chi₀ :=
    (subterminalChar_unique (r := a.toSubterminalRep) hPb).symm
  exact hChEq.trans (pureHom_eq_of_raw_eq (X := topPure) (Y := omegaPure) rfl)

/-- Simultaneous recursive forgetful translation + decoder-agreement witness
    connecting `execPointSpec` to `representationRaw`. -/
noncomputable def execPointRepBridgeRaw :
    (r : RawOb) → (hWf : WfOb r) → (hPure : r.isPure = true) →
    (a : (execPointSpec r hWf hPure).Rep) →
    (b : (representationRaw r hWf hPure).Rep) ×'
      ((representationRaw r hWf hPure).decode b =
        Quotient.mk (pureMorSetoid Ob.top (Ob.ofRaw r hWf))
          ⟨Mor.ofRaw ((execPointSpec r hWf hPure).decodeRaw a)
              ((execPointSpec r hWf hPure).decodeWf a),
            (execPointSpec r hWf hPure).decodePure a⟩)
  | .top, hWf, hPure, () =>
    ⟨(), point_transport_eq_mk (PureOb.ext_raw (X := topPure) (Y := ⟨Ob.ofRaw .top hWf, hPure⟩) rfl)
      ⟨Mor.bang Ob.top, Mor.bang_isPure Ob.top_isPure⟩ _ rfl⟩
  | .nat, hWf, hPure, n =>
    ⟨n, point_transport_eq_mk (PureOb.ext_raw (X := natPure) (Y := ⟨Ob.ofRaw .nat hWf, hPure⟩) rfl)
      ⟨Mor.numeral n, Mor.numeral_isPure n⟩ _ (numeral_raw n)⟩
  | .omega, hWf, hPure, a =>
    ⟨a.toSubterminalRep, by
      change ((PureOb.ext_raw (X := omegaPure) (Y := ⟨Ob.ofRaw .omega hWf, hPure⟩) rfl) ▸
        subterminalChar a.toSubterminalRep : Point ⟨Ob.ofRaw .omega hWf, hPure⟩) = _
      rw [subterminalChar_exec_decode a]
      exact point_transport_eq_mk
        (PureOb.ext_raw (X := omegaPure) (Y := ⟨Ob.ofRaw .omega hWf, hPure⟩) rfl)
        ⟨Mor.ofRaw a.decodeRaw a.decodeWf, a.decodePure⟩ _ rfl⟩
  | .exp Yr Xr, hWf, hPure, a =>
    let hObs := wfOb_exp_inv hWf
    let hY := bool_and_left' hPure
    let hX := bool_and_right' hPure
    let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.2, hX⟩
    let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.1, hY⟩
    let u : PureMor X₀.1 Y₀.1 := ⟨Mor.ofRaw a.raw a.hWf, a.hPure⟩
    ⟨u, point_transport_eq_mk
      (PureOb.ext_raw (X := expPure Y₀ X₀) (Y := ⟨Ob.ofRaw (.exp Yr Xr) hWf, hPure⟩) rfl)
      (expDecodeMor u) _ rfl⟩
  | .fib Xr Yr Sr fr gr, hWf, hPure, a =>
    let hObs := wfOb_fib_inv hWf
    let hP := rawOb_fib_isPure_inv_bridge hPure
    let X₀ : PureOb := ⟨Ob.ofRaw Xr hObs.1, hP.1⟩
    let Y₀ : PureOb := ⟨Ob.ofRaw Yr hObs.2.1, hP.2.1⟩
    let S₀ : PureOb := ⟨Ob.ofRaw Sr hObs.2.2.1, hP.2.2.1⟩
    let f₀ : PureMor X₀.1 S₀.1 := ⟨Mor.ofRaw fr hObs.2.2.2.1, hP.2.2.2.1⟩
    let g₀ : PureMor Y₀.1 S₀.1 := ⟨Mor.ofRaw gr hObs.2.2.2.2, hP.2.2.2.2⟩
    let PA := representationRaw Xr hObs.1 hP.1
    let PB := representationRaw Yr hObs.2.1 hP.2.1
    let SA := execPointSpec Xr hObs.1 hP.1
    let SB := execPointSpec Yr hObs.2.1 hP.2.1
    let resA := execPointRepBridgeRaw Xr hObs.1 hP.1 a.fst
    let resB := execPointRepBridgeRaw Yr hObs.2.1 hP.2.1 a.snd
    let u₀ : PureMor topPure.1 X₀.1 := ⟨Mor.ofRaw (SA.decodeRaw a.fst) (SA.decodeWf a.fst), SA.decodePure a.fst⟩
    let v₀ : PureMor topPure.1 Y₀.1 := ⟨Mor.ofRaw (SB.decodeRaw a.snd) (SB.decodeWf a.snd), SB.decodePure a.snd⟩
    let pComp : (f₀.1 ∘ u₀.1) ≅ (g₀.1 ∘ v₀.1) := Proof.ofRaw a.compat.raw a.compat.hWf
    have hpComp : pComp.isPure = true := a.compat.hPure
    have hCompat :
        pureCat.comp (Quotient.mk (pureMorSetoid X₀.1 S₀.1) f₀) (PA.decode resA.1) =
          pureCat.comp (Quotient.mk (pureMorSetoid Y₀.1 S₀.1) g₀) (PB.decode resB.1) := by
      rw [resA.2, resB.2]
      exact pureEq_sound (X := topPure) (Y := S₀) pComp hpComp
    let bPB : PullbackRep (Quotient.mk (pureMorSetoid X₀.1 S₀.1) f₀)
        (Quotient.mk (pureMorSetoid Y₀.1 S₀.1) g₀) PA PB :=
      ⟨resA.1, resB.1, hCompat⟩
    let fibMor : PureMor topPure.1 (fibPure f₀ g₀).1 :=
      ⟨Mor.fib f₀.1 g₀.1 u₀.1 v₀.1 pComp, Mor.fib_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpComp⟩
    have hFib1 : pureCat.comp (pi1Pure f₀ g₀)
        (Quotient.mk (pureMorSetoid topPure.1 (fibPure f₀ g₀).1) fibMor) = PA.decode bPB.fst := by
      rw [resA.2]
      exact pureEq_sound (X := topPure) (Y := X₀) (Proof.fib1 f₀.1 g₀.1 u₀.1 v₀.1 pComp)
        (Proof.fib1_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpComp)
    have hFib2 : pureCat.comp (pi2Pure f₀ g₀)
        (Quotient.mk (pureMorSetoid topPure.1 (fibPure f₀ g₀).1) fibMor) = PB.decode bPB.snd := by
      rw [resB.2]
      exact pureEq_sound (X := topPure) (Y := Y₀) (Proof.fib2 f₀.1 g₀.1 u₀.1 v₀.1 pComp)
        (Proof.fib2_isPure f₀.2 g₀.2 u₀.2 v₀.2 hpComp)
    have hPbDec :
        pullbackDecode (pullback_of_rep_isPullback f₀ g₀) PA PB bPB =
          Quotient.mk (pureMorSetoid topPure.1 (fibPure f₀ g₀).1) fibMor :=
      (pullbackDecode_unique (pullback_of_rep_isPullback f₀ g₀) PA PB bPB _ hFib1 hFib2).symm
    ⟨bPB, by
      change ((PureOb.ext_raw (X := fibPure f₀ g₀) (Y := ⟨Ob.ofRaw (.fib Xr Yr Sr fr gr) hWf, hPure⟩) rfl) ▸
        pullbackDecode (pullback_of_rep_isPullback f₀ g₀) PA PB bPB :
          Point ⟨Ob.ofRaw (.fib Xr Yr Sr fr gr) hWf, hPure⟩) = _
      rw [hPbDec]
      exact point_transport_eq_mk
        (PureOb.ext_raw (X := fibPure f₀ g₀) (Y := ⟨Ob.ofRaw (.fib Xr Yr Sr fr gr) hWf, hPure⟩) rfl)
        fibMor _ rfl⟩

/-- Forgetful translation from computable five-shape representatives `ExecPointRep X`
    to `Representation.lean`'s mathematical `(representation X).Rep`. -/
noncomputable def ExecPointRep.toRep {X : PureOb} (a : ExecPointRep X) :
    (representation X).Rep :=
  (execPointRepBridgeRaw X.1.raw X.1.wf X.2 a).1

theorem execPointRep_decode_bridge (X : PureOb) (a : ExecPointRep X) :
    (representation X).decode a.toRep = Quotient.mk (pureMorSetoid Ob.top X.1) a.decode := by
  dsimp only [ExecPointRep.toRep]
  change (pureOb_ofRaw_eq' X ▸ (representationRaw X.1.raw X.1.wf X.2).decode
    (execPointRepBridgeRaw X.1.raw X.1.wf X.2 a).1 : Point X) = _
  rw [(execPointRepBridgeRaw X.1.raw X.1.wf X.2 a).2]
  exact point_transport_eq_mk (pureOb_ofRaw_eq' X) _ a.decode rfl

/-- Any successful `readbackPoint` output decodes to the exact point class `[pt]`
    under `representation X`. -/
theorem readbackPoint_represents (X : PureOb) (pt : PureMor Ob.top X.1)
    {fuel vmFuel : Nat} {res : PointReadback X pt.1}
    (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (representation X).decode res.rep.toRep = Quotient.mk (pureMorSetoid Ob.top X.1) pt := by
  let _ := h
  exact (execPointRep_decode_bridge X res.rep).trans
    (Eq.symm (pureEq_sound (X := topPure) (Y := X) (f := pt) (g := res.rep.decode) res.proof res.hPure))

/-- Forward equivalence compatibility between `readbackPoint` and `pointRepresentationEquiv X`. -/
theorem readbackPoint_equiv_symm (X : PureOb) (pt : PureMor Ob.top X.1)
    {fuel vmFuel : Nat} {res : PointReadback X pt.1}
    (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (pointRepresentationEquiv X).toFun (Quotient.mk (representation X).setoid res.rep.toRep) =
      Quotient.mk (pureMorSetoid Ob.top X.1) pt :=
  readbackPoint_represents X pt h

/-- Inverse equivalence compatibility: any successful `readbackPoint` representative realizes
    `(pointRepresentationEquiv X).invFun [pt]` in `Quotient (representation X).setoid`. -/
theorem readbackPoint_equiv_inv (X : PureOb) (pt : PureMor Ob.top X.1)
    {fuel vmFuel : Nat} {res : PointReadback X pt.1}
    (h : readbackPoint X pt.1 fuel vmFuel = .ok res) :
    (pointRepresentationEquiv X).invFun (Quotient.mk (pureMorSetoid Ob.top X.1) pt) =
      Quotient.mk (representation X).setoid res.rep.toRep := by
  rw [← readbackPoint_equiv_symm X pt h]
  exact (pointRepresentationEquiv X).left_inv _

end Protop.Canonicity
