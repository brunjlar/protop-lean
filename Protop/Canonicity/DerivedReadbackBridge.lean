import Protop.Canonicity.DerivedReadback
import Protop.Canonicity.PointReadbackBridge

set_option relaxedAutoImplicit false

/-!
# Termination & Representation Bridge for Derived-Datatype Readback

This module sits in Lean's standard foundational axiom tier
(`[propext, Classical.choice, Quot.sound]`) and proves unconditional all-pure termination,
non-`.outOfFuel` error exclusion, doubling-fuel convergence, and `Representation.lean` bridges for
the derived binary-product (`readbackProdPoint`) and tagged-coproduct (`readbackCoprod`) readers
in `Protop/Canonicity/DerivedReadback.lean`:

1. **Products (`X ×ₜ Y`):**
   - `readbackProdPoint_terminates`, `readbackProdPoint_no_nonfuel_error`,
     `readbackProdPointAuto_terminates`
   - `ProdPointReadback.toProductRep`, `readbackProdPoint_represents`, `readbackProdPoint_equiv_inv`
     (connecting to `prodPresentation (representation X) (representation Y)`).

2. **Tagged Coproducts (`X +ₜ Y`):**
   - `readbackCoprod_terminates`, `readbackCoprod_no_nonfuel_error`,
     `readbackCoprodAuto_terminates`
   - `CoprodReadback.toCoprodRep`, `readbackCoprod_represents`, `readbackCoprod_equiv_inv`
     (connecting to `coprodPresentation (representation X) (representation Y)`).
-/

namespace Protop.Canonicity

open Protop
open Protop.Internal
open Protop.FreeTopos

-- ============================================================
-- Section 1: Product Readback Termination & `prodPresentation` Bridge
-- ============================================================

theorem readbackProdPoint_terminates (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1))
    (hPure : pt.isPure = true) :
    ∃ fuel res, readbackProdPoint X Y pt fuel 0 = .ok res := by
  let P := prodPureOb X Y
  rcases readbackPoint_terminates P pt hPure with ⟨fuel, _, hOk⟩
  refine ⟨fuel, ?_⟩
  cases hOut : readbackProdPoint X Y pt fuel 0 with
  | error e =>
    exact False.elim (by
      unfold readbackProdPoint readbackProdPointPure at hOut
      unfold readbackPoint at hOk
      rw [checkPureMorFast_true pt.wf hPure] at hOut
      erw [checkPureMorFast_true pt.wf hPure] at hOk
      dsimp only at hOk hOut
      rw [hOk] at hOut
      cases hOut)
  | ok resProd => exact ⟨resProd, rfl⟩

theorem readbackProdPoint_no_nonfuel_error (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1))
    (hPure : pt.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : readbackProdPoint X Y pt fuel 0 = .error e) : e = .outOfFuel := by
  cases e with
  | outOfFuel => rfl
  | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ =>
    exfalso
    rcases readbackProdPoint_terminates X Y pt hPure with ⟨fuelOk, _, hOk⟩
    have h1 := readbackProdPoint_nonFuel_mono X Y (Nat.le_max_left fuel fuelOk)
      (by intro hc; cases hc) hErr
    have h2 := readbackProdPoint_fuel_mono X Y (Nat.le_max_right fuel fuelOk) hOk
    rw [h1] at h2
    cases h2

theorem readbackProdPointAuto_terminates (X Y : PureOb) (pt : Ob.top ⟶ (X.1 ×ₜ Y.1))
    (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackProdPointAuto X Y pt startFuel maxRounds = .ok res := by
  rcases readbackProdPoint_terminates X Y pt hPure with ⟨_, res, hOk⟩
  rcases runDoublingFuel_reaches (fun fuel => readbackProdPoint X Y pt fuel 0)
      (fun _ _ _ hle h => readbackProdPoint_fuel_mono X Y hle h)
      (fun _ _ hErr => readbackProdPoint_no_nonfuel_error X Y pt hPure hErr) hOk startFuel with
    ⟨maxRounds, hAuto⟩
  exact ⟨maxRounds, res, hAuto⟩

noncomputable def ProdPointReadback.toProductRep {X Y : PureOb} {pt : Ob.top ⟶ (X.1 ×ₜ Y.1)}
    (r : ProdPointReadback X Y pt) :
    ProductRep (representation X) (representation Y) :=
  ⟨r.fst.toRep, r.snd.toRep⟩

theorem readbackProdPoint_represents (X Y : PureOb) (pt : PureMor Ob.top (X.1 ×ₜ Y.1))
    {fuel vmFuel : Nat} {res : ProdPointReadback X Y pt.1}
    (h : readbackProdPoint X Y pt.1 fuel vmFuel = .ok res) :
    (prodPresentation (representation X) (representation Y)).decode res.toProductRep =
      Quotient.mk (pureMorSetoid Ob.top (X.1 ×ₜ Y.1)) pt := by
  let _ := h
  let PA := representation X
  let PB := representation Y
  let dec : PureMor Ob.top (prodPure X Y).1 := res.decode
  let decHom : Point (prodPure X Y) := Quotient.mk (pureMorSetoid Ob.top (prodPure X Y).1) dec
  have h1 : pureCat.comp fstPure decHom = PA.decode res.fst.toRep := by
    rw [execPointRep_decode_bridge X res.fst]
    exact pureEq_sound (X := topPure) (Y := X)
      (Proof.pair1 res.fst.decode.1 res.snd.decode.1)
      (Proof.pair1_isPure res.fst.decode.2 res.snd.decode.2)
  have h2 : pureCat.comp sndPure decHom = PB.decode res.snd.toRep := by
    rw [execPointRep_decode_bridge Y res.snd]
    exact pureEq_sound (X := topPure) (Y := Y)
      (Proof.pair2 res.fst.decode.1 res.snd.decode.1)
      (Proof.pair2_isPure res.fst.decode.2 res.snd.decode.2)
  have hDecEq : (prodPresentation PA PB).decode res.toProductRep = decHom :=
    (prodDecode_unique PA PB res.toProductRep decHom h1 h2).symm
  exact hDecEq.trans
    (Eq.symm (pureEq_sound (X := topPure) (Y := prodPure X Y) res.proof res.hPure))

theorem readbackProdPoint_equiv_inv (X Y : PureOb) (pt : PureMor Ob.top (X.1 ×ₜ Y.1))
    {fuel vmFuel : Nat} {res : ProdPointReadback X Y pt.1}
    (h : readbackProdPoint X Y pt.1 fuel vmFuel = .ok res) :
    (prodPresentation (representation X) (representation Y)).equiv.invFun
        (Quotient.mk (pureMorSetoid Ob.top (X.1 ×ₜ Y.1)) pt) =
      Quotient.mk (ProductRep.setoid (representation X) (representation Y)) res.toProductRep := by
  rw [← readbackProdPoint_represents X Y pt h]
  exact (prodPresentation (representation X) (representation Y)).equiv.left_inv
    (Quotient.mk (ProductRep.setoid (representation X) (representation Y)) res.toProductRep)

-- ============================================================
-- Section 2: Tagged-Coproduct Termination & `coprodPresentation` Bridge
-- ============================================================

private theorem coprodTag_val_zero_or_one (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hPure : pt.isPure = true) {fuel : Nat} {rTag : NatReadback (coprodTag X.1 Y.1 ∘ pt)}
    (_hTag : readbackNat (coprodTag X.1 Y.1 ∘ pt) fuel 0 = .ok rTag) :
    rTag.val = 0 ∨ rTag.val = 1 := by
  let tag := coprodTag X.1 Y.1
  rcases pure_canonicity_coprod pt hPure with ⟨x, _, px, _⟩ | ⟨y, _, py, _⟩
  · left
    let pZero : (tag ∘ pt) ≅ Mor.numeral 0 :=
      Internal.Proof.compCongR tag px ⟫
      Protop.Proof.sym (Protop.Proof.ass tag (inl (X := X.1) (Y := Y.1)) x) ⟫
      Internal.Proof.compCongL (coprodTagInl X.1 Y.1) x ⟫
      Protop.Proof.ass Mor.zero (Mor.bang X.1) x ⟫
      Internal.Proof.compCongR Mor.zero (Protop.Proof.term (Mor.bang X.1 ∘ x) (Mor.id (X := Ob.top))) ⟫
      Protop.Proof.rightId Mor.zero
    exact Protop.Eff.numeral_injective (Protop.Proof.sym rTag.proof ⟫ pZero)
  · right
    let pOne : (tag ∘ pt) ≅ Mor.numeral 1 :=
      Internal.Proof.compCongR tag py ⟫
      Protop.Proof.sym (Protop.Proof.ass tag (inr (X := X.1) (Y := Y.1)) y) ⟫
      Internal.Proof.compCongL (coprodTagInr X.1 Y.1) y ⟫
      Protop.Proof.ass (Mor.suc ∘ Mor.zero) (Mor.bang Y.1) y ⟫
      Internal.Proof.compCongR (Mor.suc ∘ Mor.zero)
        (Protop.Proof.term (Mor.bang Y.1 ∘ y) (Mor.id (X := Ob.top))) ⟫
      Protop.Proof.rightId (Mor.suc ∘ Mor.zero)
    exact Protop.Eff.numeral_injective (Protop.Proof.sym rTag.proof ⟫ pOne)

private theorem checkEqZero_of_eq : {n : Nat} → (h : n = 0) → checkEqZero n = some ⟨h⟩
  | 0, _ => rfl

private theorem checkEqOne_of_eq : {n : Nat} → (h : n = 1) → checkEqOne n = some ⟨h⟩
  | 1, _ => rfl

private theorem checkEqZero_none_of_one : {n : Nat} → n = 1 → checkEqZero n = none
  | 1, _ => rfl

theorem readbackCoprod_terminates (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hPure : pt.isPure = true) :
    ∃ fuel res, readbackCoprod X Y pt fuel 0 = .ok res := by
  rcases evalNorm_terminates pt.raw pt.wf hPure with ⟨f₁, resEval, hEval⟩
  cases hFast : tryFastCoprod X Y pt hPure resEval with
  | some resFast =>
    refine ⟨f₁, resFast, ?_⟩
    unfold readbackCoprod readbackCoprodPure
    rw [checkPureMorFast_true pt.wf hPure]
    dsimp only
    erw [hEval]
    dsimp only
    rw [hFast]
  | none =>
    have hTagP : (coprodTag X.1 Y.1 ∘ pt).isPure = true :=
      Mor.comp_isPure (coprodTag_isPure X.2 Y.2) hPure
    rcases readbackNat_terminates (coprodTag X.1 Y.1 ∘ pt) hTagP with ⟨f₂, rTag, hTag⟩
    rcases coprodTag_val_zero_or_one X Y pt hPure hTag with hz | ho
    · have hpChi : (coprodLeftProof X Y pt rTag hz).isPure = true :=
        coprodLeftProof_isPure X Y pt hPure rTag hz
      let xPt : Ob.top ⟶ X.1 :=
        Mor.omegaOf (inlMono (X := X.1) (Y := Y.1)) pt (coprodLeftProof X Y pt rTag hz)
      have hxP : xPt.isPure = true :=
        Mor.omegaOf_isPure (f := inl (X := X.1) (Y := Y.1))
          (inl_isPure X.2 Y.2) (inlMono_isPure X.2 Y.2) hPure hpChi
      rcases readbackPoint_terminates X xPt hxP with ⟨f₃, rx, hRx⟩
      let fuel := Nat.max f₁ (Nat.max f₂ f₃)
      have hf1 : f₁ ≤ fuel := Nat.le_max_left f₁ _
      have hf2 : f₂ ≤ fuel := Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ _)
      have hf3 : f₃ ≤ fuel := Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ _)
      have hEval' := evalNorm_fuel_mono hf1 pt.raw pt.wf hPure NormVal.top hEval
      have hTag' := readbackNat_fuel_mono hf2 hTag
      rw [readbackNat_eq_pure hTagP] at hTag'
      have hRx' := readbackPoint_fuel_mono X hf3 hRx
      rw [readbackPoint_eq_pure hxP] at hRx'
      refine ⟨fuel, ?_⟩
      cases hOut : readbackCoprod X Y pt fuel 0 with
      | error e =>
        exact False.elim (by
          unfold readbackCoprod readbackCoprodPure at hOut
          rw [checkPureMorFast_true pt.wf hPure] at hOut
          dsimp only at hOut
          erw [hEval'] at hOut
          dsimp only at hOut
          rw [hFast] at hOut
          dsimp only at hOut
          unfold fallbackCoprod at hOut
          dsimp only at hOut
          rw [hTag'] at hOut
          dsimp only at hOut
          rw [checkEqZero_of_eq hz] at hOut
          dsimp only at hOut
          rw [hRx'] at hOut
          cases hOut)
      | ok res => exact ⟨res, rfl⟩
    · have hpChi : (coprodRightProof X Y pt rTag ho).isPure = true :=
        coprodRightProof_isPure X Y pt hPure rTag ho
      let yPt : Ob.top ⟶ Y.1 :=
        Mor.omegaOf (inrMono (X := X.1) (Y := Y.1)) pt (coprodRightProof X Y pt rTag ho)
      have hyP : yPt.isPure = true :=
        Mor.omegaOf_isPure (f := inr (X := X.1) (Y := Y.1))
          (inr_isPure X.2 Y.2) (inrMono_isPure X.2 Y.2) hPure hpChi
      rcases readbackPoint_terminates Y yPt hyP with ⟨f₃, ry, hRy⟩
      let fuel := Nat.max f₁ (Nat.max f₂ f₃)
      have hf1 : f₁ ≤ fuel := Nat.le_max_left f₁ _
      have hf2 : f₂ ≤ fuel := Nat.le_trans (Nat.le_max_left f₂ f₃) (Nat.le_max_right f₁ _)
      have hf3 : f₃ ≤ fuel := Nat.le_trans (Nat.le_max_right f₂ f₃) (Nat.le_max_right f₁ _)
      have hEval' := evalNorm_fuel_mono hf1 pt.raw pt.wf hPure NormVal.top hEval
      have hTag' := readbackNat_fuel_mono hf2 hTag
      rw [readbackNat_eq_pure hTagP] at hTag'
      have hRy' := readbackPoint_fuel_mono Y hf3 hRy
      rw [readbackPoint_eq_pure hyP] at hRy'
      refine ⟨fuel, ?_⟩
      cases hOut : readbackCoprod X Y pt fuel 0 with
      | error e =>
        exact False.elim (by
          unfold readbackCoprod readbackCoprodPure at hOut
          rw [checkPureMorFast_true pt.wf hPure] at hOut
          dsimp only at hOut
          erw [hEval'] at hOut
          dsimp only at hOut
          rw [hFast] at hOut
          dsimp only at hOut
          unfold fallbackCoprod at hOut
          dsimp only at hOut
          rw [hTag'] at hOut
          dsimp only at hOut
          rw [checkEqZero_none_of_one ho] at hOut
          dsimp only at hOut
          rw [checkEqOne_of_eq ho] at hOut
          dsimp only at hOut
          rw [hRy'] at hOut
          cases hOut)
      | ok res => exact ⟨res, rfl⟩

theorem readbackCoprod_no_nonfuel_error (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hPure : pt.isPure = true) {fuel : Nat} {e : ReadbackError}
    (hErr : readbackCoprod X Y pt fuel 0 = .error e) : e = .outOfFuel := by
  cases e with
  | outOfFuel => rfl
  | impureTerm | vmError _ | unsupportedMorph _ | proofCheckFailed _ =>
    exfalso
    rcases readbackCoprod_terminates X Y pt hPure with ⟨fuelOk, _, hOk⟩
    have h1 := readbackCoprod_nonFuel_mono X Y (Nat.le_max_left fuel fuelOk)
      (by intro hc; cases hc) hErr
    have h2 := readbackCoprod_fuel_mono X Y (Nat.le_max_right fuel fuelOk) hOk
    rw [h1] at h2
    cases h2

theorem readbackCoprodAuto_terminates (X Y : PureOb) (pt : Ob.top ⟶ (X.1 +ₜ Y.1))
    (hPure : pt.isPure = true) (startFuel : Nat := 64) :
    ∃ maxRounds res, readbackCoprodAuto X Y pt startFuel maxRounds = .ok res := by
  rcases readbackCoprod_terminates X Y pt hPure with ⟨_, res, hOk⟩
  rcases runDoublingFuel_reaches (fun fuel => readbackCoprod X Y pt fuel 0)
      (fun _ _ _ hle h => readbackCoprod_fuel_mono X Y hle h)
      (fun _ _ hErr => readbackCoprod_no_nonfuel_error X Y pt hPure hErr) hOk startFuel with
    ⟨maxRounds, hAuto⟩
  exact ⟨maxRounds, res, hAuto⟩

noncomputable def CoprodReadback.toCoprodRep {X Y : PureOb} {pt : Ob.top ⟶ (X.1 +ₜ Y.1)} :
    CoprodReadback X Y pt → CoprodRep (representation X) (representation Y)
  | .left r _ _ _ _ => .inl r.toRep
  | .right r _ _ _ _ => .inr r.toRep

theorem readbackCoprod_represents (X Y : PureOb) (pt : PureMor Ob.top (X.1 +ₜ Y.1))
    {fuel vmFuel : Nat} {res : CoprodReadback X Y pt.1}
    (h : readbackCoprod X Y pt.1 fuel vmFuel = .ok res) :
    (coprodPresentation (representation X) (representation Y)).decode res.toCoprodRep =
      Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt := by
  let _ := h
  cases res with
  | left r rp p hR hP =>
    change pureCat.comp (Quotient.mk (pureMorSetoid X.1 (coprodPure X Y).1) (inlPure X Y))
        ((representation X).decode r.toRep) =
      Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt
    rw [execPointRep_decode_bridge X r]
    exact (pureEq_sound (X := topPure) (Y := coprodPure X Y) p hP).symm
  | right r rp p hR hP =>
    change pureCat.comp (Quotient.mk (pureMorSetoid Y.1 (coprodPure X Y).1) (inrPure X Y))
        ((representation Y).decode r.toRep) =
      Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt
    rw [execPointRep_decode_bridge Y r]
    exact (pureEq_sound (X := topPure) (Y := coprodPure X Y) p hP).symm

theorem readbackCoprod_equiv_inv (X Y : PureOb) (pt : PureMor Ob.top (X.1 +ₜ Y.1))
    {fuel vmFuel : Nat} {res : CoprodReadback X Y pt.1}
    (h : readbackCoprod X Y pt.1 fuel vmFuel = .ok res) :
    (coprodPresentation (representation X) (representation Y)).equiv.invFun
        (Quotient.mk (pureMorSetoid Ob.top (X.1 +ₜ Y.1)) pt) =
      Quotient.mk (CoprodRep.setoid (representation X) (representation Y)) res.toCoprodRep := by
  rw [← readbackCoprod_represents X Y pt h]
  exact (coprodPresentation (representation X) (representation Y)).equiv.left_inv
    (Quotient.mk (CoprodRep.setoid (representation X) (representation Y)) res.toCoprodRep)

end Protop.Canonicity
